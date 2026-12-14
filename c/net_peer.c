#include <lean/lean.h>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

#if defined(__APPLE__) || defined(__FreeBSD__)
#include <sys/event.h>
#define PEER_USE_KQUEUE 1
#define PEER_SEND_FLAGS 0
#elif defined(__linux__)
#include <sys/epoll.h>
#include <sys/eventfd.h>
#define PEER_USE_EPOLL 1
#define PEER_SEND_FLAGS MSG_NOSIGNAL
#else
#error "Unsupported OS: expected macOS/BSD (kqueue) or Linux (epoll)"
#endif

/*
 * Hardened persistent pooled TCP + OpenSSL 3 TLS 1.3 / mTLS framed peer
 * transport for lean-net-core.
 *
 * Wire frame: [8B BE from_id][4B BE payload_len][payload bytes]
 *
 * Wakeup integration:
 * - `lean_net_peer_poll_fd` returns the kqueue/epoll fd monitoring the peer
 *   listener and all accepted inbound peer sockets (plug into
 *   `PortableServer.watchFd`).
 * - On Linux, when `use_eventfd_wakeup != 0`, `lean_net_peer_wake_fd` returns
 *   a genuine `eventfd(2)` (8-byte counter readable via `IORING_OP_READ`),
 *   driven by a zero-busy-spin watcher thread synchronized via `_Atomic int
 *   wake_pending` + `rearm_efd` so proactive `peer_poll` ticks never cause
 *   spurious re-arming or CPU spin.
 */

#define MAX_PEER_CONNS 64
#define MAX_PEER_OUT   64
#define DEFAULT_MAX_PEER_FRAME (32u * 1024u * 1024u)
#define MAX_ALLOWED_PEER_FRAME (128u * 1024u * 1024u)

typedef struct {
    int fd;
    SSL *ssl;
    int tls_ready;
    uint8_t *buf;
    size_t len;
    size_t cap;
} PeerConn;

typedef struct {
    char host[256];
    uint16_t port;
    int fd;
    SSL *ssl;
    uint64_t last_used;
    uint64_t fail_until_ms;
} PeerOut;

typedef struct {
    int closed;
    int listen_fd;
    int ev_fd;
    uint16_t bound_port;
    uint32_t max_frame_bytes;
    int verify_peer_host;
    SSL_CTX *srv_ctx;
    SSL_CTX *cli_ctx;
    PeerConn conns[MAX_PEER_CONNS];
    PeerOut outs[MAX_PEER_OUT];
    uint64_t out_tick;
    int poll_cursor;
    uint64_t last_from_id;
    uint8_t *last_payload;
    size_t last_len;

#ifdef PEER_USE_EPOLL
    /* Optional Linux eventfd wakeup bridge for io_uring `IORING_OP_READ` */
    int wake_efd;
    int rearm_efd;
    int stop_efd;
    _Atomic int wake_pending;
    int watcher_started;
    pthread_t watcher_tid;
#endif
} NetPeer;

static void peer_ignore_sigpipe(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_IGN;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGPIPE, &sa, NULL);
}

static uint64_t peer_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
}

static int peer_set_nb_cloexec(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl < 0) return -1;
    if (fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) return -1;
    int fdfl = fcntl(fd, F_GETFD, 0);
    if (fdfl >= 0) (void)fcntl(fd, F_SETFD, fdfl | FD_CLOEXEC);
    return 0;
}

static void peer_strip_brackets(const char *host, char *out, size_t out_sz) {
    size_t len = host ? strlen(host) : 0;
    if (len >= 2 && host[0] == '[' && host[len - 1] == ']') {
        host++;
        len -= 2;
    }
    if (len >= out_sz) len = out_sz - 1;
    if (len > 0) memcpy(out, host, len);
    out[len] = '\0';
}

static int peer_configure_tls_host_verify(SSL *ssl, const char *host, int verify_host) {
    char norm[256];
    peer_strip_brackets(host, norm, sizeof(norm));
    if (norm[0] == '\0') return verify_host ? -1 : 0;

    struct in_addr v4;
    struct in6_addr v6;
    int is_ip = (inet_pton(AF_INET, norm, &v4) == 1 || inet_pton(AF_INET6, norm, &v6) == 1);
    if (is_ip) {
        /* RFC 6066 §3 forbids IP literals in SNI; verify against IP SAN when enabled. */
        if (verify_host) {
            if (X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), norm) != 1) {
                return -1;
            }
        }
    } else {
        if (SSL_set_tlsext_host_name(ssl, norm) != 1) {
            return -1;
        }
        if (verify_host) {
            if (SSL_set1_host(ssl, norm) != 1) {
                return -1;
            }
        }
    }
    return 0;
}

static void ev_add_read(int ev_fd, int fd) {
    if (ev_fd < 0 || fd < 0) return;
#ifdef PEER_USE_KQUEUE
    struct kevent kev;
    EV_SET(&kev, fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, NULL);
    kevent(ev_fd, &kev, 1, NULL, 0, NULL);
#elif defined(PEER_USE_EPOLL)
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    ev.data.fd = fd;
    epoll_ctl(ev_fd, EPOLL_CTL_ADD, fd, &ev);
#endif
}

static void ev_del_fd(int ev_fd, int fd) {
    if (ev_fd < 0 || fd < 0) return;
#ifdef PEER_USE_EPOLL
    epoll_ctl(ev_fd, EPOLL_CTL_DEL, fd, NULL);
#else
    (void)ev_fd;
    (void)fd;
#endif
}

static void ev_drain(int ev_fd) {
    if (ev_fd < 0) return;
#ifdef PEER_USE_KQUEUE
    struct kevent evs[32];
    struct timespec ts = { 0, 0 };
    while (kevent(ev_fd, NULL, 0, evs, 32, &ts) == 32) {}
#endif
}

#ifdef PEER_USE_EPOLL
static void *peer_eventfd_watcher(void *arg) {
    NetPeer *net = (NetPeer *)arg;
    for (;;) {
        struct pollfd fds[2];
        fds[0].fd = net->ev_fd;
        fds[0].events = POLLIN;
        fds[0].revents = 0;
        fds[1].fd = net->stop_efd;
        fds[1].events = POLLIN;
        fds[1].revents = 0;

        int r = poll(fds, 2, -1);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (fds[1].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL)) {
            break;
        }
        if (fds[0].revents & POLLIN) {
            /* Mark wake_pending BEFORE signaling wake_efd so lean_net_peer_poll only
             * writes rearm_efd when a wake was actually emitted (zero busy-spin). */
            atomic_store_explicit(&net->wake_pending, 1, memory_order_release);
            uint64_t one = 1;
            ssize_t wr = write(net->wake_efd, &one, sizeof(one));
            (void)wr;

            struct pollfd rfds[2];
            rfds[0].fd = net->rearm_efd;
            rfds[0].events = POLLIN;
            rfds[0].revents = 0;
            rfds[1].fd = net->stop_efd;
            rfds[1].events = POLLIN;
            rfds[1].revents = 0;

            for (;;) {
                int rr = poll(rfds, 2, -1);
                if (rr < 0 && errno == EINTR) continue;
                break;
            }
            if (rfds[1].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL)) {
                break;
            }
            if (rfds[0].revents & POLLIN) {
                uint64_t sink = 0;
                ssize_t rd = read(net->rearm_efd, &sink, sizeof(sink));
                (void)rd;
            }
        }
    }
    return NULL;
}
#endif

static void peer_conn_close(NetPeer *net, PeerConn *pc) {
    if (pc->ssl) {
        ERR_clear_error();
        SSL_shutdown(pc->ssl);
        SSL_free(pc->ssl);
        pc->ssl = NULL;
    }
    pc->tls_ready = 0;
    if (pc->fd >= 0) {
        ev_del_fd(net->ev_fd, pc->fd);
        close(pc->fd);
    }
    free(pc->buf);
    pc->fd = -1;
    pc->buf = NULL;
    pc->len = 0;
    pc->cap = 0;
}

static void peer_out_close(PeerOut *slot) {
    if (slot->ssl) {
        ERR_clear_error();
        SSL_shutdown(slot->ssl);
        SSL_free(slot->ssl);
        slot->ssl = NULL;
    }
    if (slot->fd >= 0) {
        close(slot->fd);
        slot->fd = -1;
    }
}

static int peer_conn_append(PeerConn *pc, const uint8_t *src, size_t n, size_t max_buf) {
    if (n == 0) return 0;
    if (n > max_buf || pc->len > max_buf - n) return -1;
    if (pc->len + n > pc->cap) {
        size_t nc = pc->cap ? pc->cap * 2 : 8192;
        while (nc < pc->len + n) {
            if (nc > max_buf / 2) {
                nc = pc->len + n;
                break;
            }
            nc *= 2;
        }
        uint8_t *p = (uint8_t *)realloc(pc->buf, nc);
        if (!p) return -1;
        pc->buf = p;
        pc->cap = nc;
    }
    memcpy(pc->buf + pc->len, src, n);
    pc->len += n;
    return 0;
}

static uint64_t read_u64_be(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  | (uint64_t)p[7];
}

static uint32_t read_u32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static void peer_teardown(NetPeer *net) {
    if (!net || net->closed) return;
    net->closed = 1;

#ifdef PEER_USE_EPOLL
    if (net->watcher_started) {
        uint64_t one = 1;
        if (net->stop_efd >= 0) {
            ssize_t wr = write(net->stop_efd, &one, sizeof(one));
            (void)wr;
        }
        pthread_join(net->watcher_tid, NULL);
        net->watcher_started = 0;
    }
    if (net->wake_efd >= 0) { close(net->wake_efd); net->wake_efd = -1; }
    if (net->rearm_efd >= 0) { close(net->rearm_efd); net->rearm_efd = -1; }
    if (net->stop_efd >= 0) { close(net->stop_efd); net->stop_efd = -1; }
#endif

    for (int i = 0; i < MAX_PEER_CONNS; i++) {
        peer_conn_close(net, &net->conns[i]);
    }
    for (int i = 0; i < MAX_PEER_OUT; i++) {
        peer_out_close(&net->outs[i]);
    }
    free(net->last_payload);
    net->last_payload = NULL;
    net->last_len = 0;

    if (net->listen_fd >= 0) { close(net->listen_fd); net->listen_fd = -1; }
    if (net->ev_fd >= 0) { close(net->ev_fd); net->ev_fd = -1; }
    if (net->srv_ctx) { SSL_CTX_free(net->srv_ctx); net->srv_ctx = NULL; }
    if (net->cli_ctx) { SSL_CTX_free(net->cli_ctx); net->cli_ctx = NULL; }
}

/* ---- Lean External Class ---- */

static lean_external_class *g_net_peer_class = NULL;
static pthread_once_t g_net_peer_once = PTHREAD_ONCE_INIT;

static void net_peer_finalizer(void *ptr) {
    NetPeer *net = (NetPeer *)ptr;
    if (!net) return;
    peer_teardown(net);
    free(net);
}

static void net_peer_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_net_peer_class(void) {
    g_net_peer_class = lean_register_external_class(net_peer_finalizer, net_peer_foreach);
}

static lean_external_class *get_net_peer_class(void) {
    pthread_once(&g_net_peer_once, init_net_peer_class);
    return g_net_peer_class;
}

static NetPeer *unwrap_peer(b_lean_obj_arg obj) {
    NetPeer *net = (NetPeer *)lean_get_external_data(obj);
    if (!net || net->closed) return NULL;
    return net;
}

/* ---- FFI Exports ---- */

LEAN_EXPORT lean_obj_res lean_net_peer_start(b_lean_obj_arg host_obj,
                                             uint16_t port,
                                             b_lean_obj_arg cert_obj,
                                             b_lean_obj_arg key_obj,
                                             b_lean_obj_arg ca_obj,
                                             uint8_t client_cert_auth,
                                             uint8_t verify_peer_host,
                                             uint32_t max_frame_bytes,
                                             uint8_t use_eventfd_wakeup,
                                             lean_obj_arg world) {
    (void)world;
    peer_ignore_sigpipe();

    const char *host = lean_string_cstr(host_obj);
    const char *cert_file = lean_string_cstr(cert_obj);
    const char *key_file = lean_string_cstr(key_obj);
    const char *ca_file = lean_string_cstr(ca_obj);

    uint32_t max_frame = max_frame_bytes ? max_frame_bytes : DEFAULT_MAX_PEER_FRAME;
    if (max_frame > MAX_ALLOWED_PEER_FRAME) max_frame = MAX_ALLOWED_PEER_FRAME;

    SSL_CTX *srv_ctx = NULL;
    SSL_CTX *cli_ctx = NULL;
    if (cert_file && cert_file[0] != '\0' && key_file && key_file[0] != '\0') {
        /* Fail closed: peer TLS requires a trusted CA file so outbound SSL_VERIFY_PEER is never skipped. */
        if (!ca_file || ca_file[0] == '\0') {
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("peer TLS requires trusted CA file (fail-closed)")));
        }
        srv_ctx = SSL_CTX_new(TLS_server_method());
        cli_ctx = SSL_CTX_new(TLS_client_method());
        if (!srv_ctx || !cli_ctx) {
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer SSL_CTX_new failed")));
        }
        SSL_CTX_set_min_proto_version(srv_ctx, TLS1_3_VERSION);
        SSL_CTX_set_min_proto_version(cli_ctx, TLS1_3_VERSION);
        if (SSL_CTX_use_certificate_chain_file(srv_ctx, cert_file) != 1 ||
            SSL_CTX_use_PrivateKey_file(srv_ctx, key_file, SSL_FILETYPE_PEM) != 1 ||
            SSL_CTX_check_private_key(srv_ctx) != 1 ||
            SSL_CTX_use_certificate_chain_file(cli_ctx, cert_file) != 1 ||
            SSL_CTX_use_PrivateKey_file(cli_ctx, key_file, SSL_FILETYPE_PEM) != 1 ||
            SSL_CTX_check_private_key(cli_ctx) != 1) {
            SSL_CTX_free(srv_ctx);
            SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer TLS cert/key load failed")));
        }
        if (SSL_CTX_load_verify_locations(srv_ctx, ca_file, NULL) != 1 ||
            SSL_CTX_load_verify_locations(cli_ctx, ca_file, NULL) != 1) {
            SSL_CTX_free(srv_ctx);
            SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer TLS CA load failed")));
        }
        SSL_CTX_set_verify(cli_ctx, SSL_VERIFY_PEER, NULL);
        if (client_cert_auth) {
            SSL_CTX_set_verify(srv_ctx, SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, NULL);
        }
    }

    char norm_host[256];
    peer_strip_brackets(host, norm_host, sizeof(norm_host));
    struct in6_addr v6addr;
    int is_v6 = (norm_host[0] != '\0' && inet_pton(AF_INET6, norm_host, &v6addr) == 1);

    int fd = -1;
    uint16_t bound_port = port;
    int one = 1;

    if (is_v6) {
        fd = socket(AF_INET6, SOCK_STREAM, 0);
        if (fd < 0) {
            int err = errno;
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer socket")));
        }
        setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        if (strcmp(norm_host, "::") == 0) {
            int zero = 0;
            setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &zero, sizeof(zero));
        }
        struct sockaddr_in6 addr6;
        memset(&addr6, 0, sizeof(addr6));
        addr6.sin6_family = AF_INET6;
        addr6.sin6_port = htons(port);
        addr6.sin6_addr = v6addr;
        if (bind(fd, (struct sockaddr *)&addr6, sizeof(addr6)) != 0) {
            int err = errno;
            close(fd);
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer bind")));
        }
        struct sockaddr_in6 bound6;
        socklen_t blen = sizeof(bound6);
        if (getsockname(fd, (struct sockaddr *)&bound6, &blen) == 0) {
            bound_port = ntohs(bound6.sin6_port);
        }
    } else {
        fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) {
            int err = errno;
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer socket")));
        }
        setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_port = htons(port);
        if (norm_host[0] == '\0' || strcmp(norm_host, "0.0.0.0") == 0) {
            addr.sin_addr.s_addr = htonl(INADDR_ANY);
        } else {
            const char *ip = (strcmp(norm_host, "localhost") == 0) ? "127.0.0.1" : norm_host;
            if (inet_pton(AF_INET, ip, &addr.sin_addr) != 1) {
                struct addrinfo hints, *res = NULL;
                memset(&hints, 0, sizeof(hints));
                hints.ai_family = AF_INET;
                hints.ai_socktype = SOCK_STREAM;
                if (getaddrinfo(norm_host, NULL, &hints, &res) != 0 || !res) {
                    close(fd);
                    if (srv_ctx) SSL_CTX_free(srv_ctx);
                    if (cli_ctx) SSL_CTX_free(cli_ctx);
                    return lean_io_result_mk_error(
                        lean_mk_io_user_error(lean_mk_string("peer bind host resolution failed")));
                }
                addr.sin_addr = ((struct sockaddr_in *)res->ai_addr)->sin_addr;
                freeaddrinfo(res);
            }
        }
        if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) {
            int err = errno;
            close(fd);
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer bind")));
        }
        struct sockaddr_in bound;
        socklen_t blen = sizeof(bound);
        if (getsockname(fd, (struct sockaddr *)&bound, &blen) == 0) {
            bound_port = ntohs(bound.sin_port);
        }
    }

    if (listen(fd, 64) != 0) {
        int err = errno;
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer listen")));
    }
    if (peer_set_nb_cloexec(fd) < 0) {
        int err = errno;
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer fcntl")));
    }

    NetPeer *net = (NetPeer *)calloc(1, sizeof(NetPeer));
    if (!net) {
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer oom")));
    }
    net->listen_fd = fd;
    net->ev_fd = -1;
    net->bound_port = bound_port;
    net->max_frame_bytes = max_frame;
    net->verify_peer_host = verify_peer_host ? 1 : 0;
    net->srv_ctx = srv_ctx;
    net->cli_ctx = cli_ctx;
    for (int i = 0; i < MAX_PEER_CONNS; i++) net->conns[i].fd = -1;
    for (int i = 0; i < MAX_PEER_OUT; i++) net->outs[i].fd = -1;

#ifdef PEER_USE_KQUEUE
    (void)use_eventfd_wakeup;
    net->ev_fd = kqueue();
#elif defined(PEER_USE_EPOLL)
    net->wake_efd = -1;
    net->rearm_efd = -1;
    net->stop_efd = -1;
    atomic_init(&net->wake_pending, 0);
    net->ev_fd = epoll_create1(EPOLL_CLOEXEC);
#endif
    if (net->ev_fd < 0) {
        int err = errno;
        peer_teardown(net);
        free(net);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer event fd")));
    }
    ev_add_read(net->ev_fd, fd);

#ifdef PEER_USE_EPOLL
    if (use_eventfd_wakeup) {
        net->wake_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        net->rearm_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        net->stop_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        if (net->wake_efd < 0 || net->rearm_efd < 0 || net->stop_efd < 0) {
            int err = errno;
            peer_teardown(net);
            free(net);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer eventfd")));
        }
        if (pthread_create(&net->watcher_tid, NULL, peer_eventfd_watcher, net) != 0) {
            int err = errno;
            peer_teardown(net);
            free(net);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer watcher thread")));
        }
        net->watcher_started = 1;
    }
#endif

    return lean_io_result_mk_ok(lean_alloc_external(get_net_peer_class(), net));
}

LEAN_EXPORT lean_obj_res lean_net_peer_stop(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = (NetPeer *)lean_get_external_data(peer_obj);
    if (net) peer_teardown(net);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_peer_bound_port(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    return lean_io_result_mk_ok(lean_box(net ? net->bound_port : 0));
}

LEAN_EXPORT lean_obj_res lean_net_peer_poll_fd(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    int32_t fd = (net && net->ev_fd >= 0) ? (int32_t)net->ev_fd : -1;
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lean_net_peer_wake_fd(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    int32_t fd = -1;
#ifdef PEER_USE_EPOLL
    if (net && net->wake_efd >= 0) fd = (int32_t)net->wake_efd;
#else
    (void)net;
#endif
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

static void peer_accept_all(NetPeer *net) {
    for (;;) {
        int cfd = accept(net->listen_fd, NULL, NULL);
        if (cfd < 0) break;
        if (peer_set_nb_cloexec(cfd) < 0) {
            close(cfd);
            continue;
        }
        int one = 1;
        setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
        setsockopt(cfd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        int placed = 0;
        for (int i = 0; i < MAX_PEER_CONNS; i++) {
            if (net->conns[i].fd < 0) {
                net->conns[i].fd = cfd;
                net->conns[i].len = 0;
                net->conns[i].ssl = NULL;
                net->conns[i].tls_ready = 0;
                if (net->srv_ctx) {
                    SSL *ssl = SSL_new(net->srv_ctx);
                    if (!ssl) {
                        close(cfd);
                        net->conns[i].fd = -1;
                        placed = 1;
                        break;
                    }
                    SSL_set_fd(ssl, cfd);
                    SSL_set_accept_state(ssl);
                    net->conns[i].ssl = ssl;
                }
                ev_add_read(net->ev_fd, cfd);
                placed = 1;
                break;
            }
        }
        if (!placed) close(cfd);
    }
}

LEAN_EXPORT lean_obj_res lean_net_peer_poll(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    if (!net) return lean_io_result_mk_ok(lean_box(0));

    free(net->last_payload);
    net->last_payload = NULL;
    net->last_len = 0;
    net->last_from_id = 0;

    peer_accept_all(net);

    size_t max_buf = (size_t)net->max_frame_bytes + 65536u;
    uint8_t tmp[16384];
    int start = net->poll_cursor % MAX_PEER_CONNS;
    for (int step = 0; step < MAX_PEER_CONNS; step++) {
        int i = (start + step) % MAX_PEER_CONNS;
        PeerConn *pc = &net->conns[i];
        if (pc->fd < 0) continue;

        if (pc->len < 12 || pc->len < 12 + (size_t)read_u32_be(pc->buf + 8)) {
            if (pc->ssl && !pc->tls_ready) {
                ERR_clear_error();
                int r = SSL_accept(pc->ssl);
                if (r == 1) {
                    pc->tls_ready = 1;
                } else {
                    int err = SSL_get_error(pc->ssl, r);
                    if (err != SSL_ERROR_WANT_READ && err != SSL_ERROR_WANT_WRITE) {
                        ERR_clear_error();
                        peer_conn_close(net, pc);
                    }
                    continue;
                }
            }
            for (;;) {
                ssize_t n;
                if (pc->ssl) {
                    ERR_clear_error();
                    int r = SSL_read(pc->ssl, tmp, (int)sizeof(tmp));
                    if (r > 0) {
                        n = (ssize_t)r;
                    } else {
                        int err = SSL_get_error(pc->ssl, r);
                        if (err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE) {
                            break;
                        }
                        ERR_clear_error();
                        peer_conn_close(net, pc);
                        break;
                    }
                } else {
                    n = recv(pc->fd, tmp, sizeof(tmp), 0);
                    if (n == 0) {
                        peer_conn_close(net, pc);
                        break;
                    } else if (n < 0) {
                        if (errno == EINTR) continue;
                        if (errno == EAGAIN || errno == EWOULDBLOCK) break;
                        peer_conn_close(net, pc);
                        break;
                    }
                }
                if (peer_conn_append(pc, tmp, (size_t)n, max_buf) != 0) {
                    peer_conn_close(net, pc);
                    break;
                }
                if (pc->len >= 12) {
                    uint32_t plen = read_u32_be(pc->buf + 8);
                    if (plen > net->max_frame_bytes) {
                        peer_conn_close(net, pc);
                        break;
                    }
                    if (pc->len >= 12 + (size_t)plen) break;
                }
            }
        }
        if (pc->fd >= 0 && pc->len >= 12) {
            uint64_t from_id = read_u64_be(pc->buf);
            uint32_t plen = read_u32_be(pc->buf + 8);
            if (plen > net->max_frame_bytes) {
                peer_conn_close(net, pc);
                continue;
            }
            if (pc->len >= 12 + (size_t)plen) {
                uint8_t *copy = NULL;
                if (plen > 0) {
                    copy = (uint8_t *)malloc(plen);
                    if (!copy) {
                        /* Never deliver a corrupted 0-byte frame on OOM: drop/close cleanly. */
                        peer_conn_close(net, pc);
                        continue;
                    }
                    memcpy(copy, pc->buf + 12, plen);
                }
                net->last_from_id = from_id;
                net->last_len = plen;
                net->last_payload = copy;
                size_t rem = pc->len - (12 + (size_t)plen);
                if (rem > 0) memmove(pc->buf, pc->buf + 12 + plen, rem);
                pc->len = rem;
                net->poll_cursor = (i + 1) % MAX_PEER_CONNS;
                return lean_io_result_mk_ok(lean_box(1));
            }
        }
    }

    ev_drain(net->ev_fd);
#ifdef PEER_USE_EPOLL
    if (net->rearm_efd >= 0 &&
        atomic_exchange_explicit(&net->wake_pending, 0, memory_order_acq_rel) == 1) {
        uint64_t one = 1;
        ssize_t wr = write(net->rearm_efd, &one, sizeof(one));
        (void)wr;
    }
#endif
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_peer_last_from(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    return lean_io_result_mk_ok(lean_box_uint64(net ? net->last_from_id : 0));
}

LEAN_EXPORT lean_obj_res lean_net_peer_last_payload(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    size_t len = net ? net->last_len : 0;
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0 && net->last_payload) {
        memcpy(lean_sarray_cptr(arr), net->last_payload, len);
    }
    return lean_io_result_mk_ok(arr);
}

static int peer_connect_out(const char *host, uint16_t port, SSL_CTX *cli_ctx,
                            int verify_peer_host, SSL **out_ssl) {
    *out_ssl = NULL;
    char norm_host[256];
    peer_strip_brackets(host, norm_host, sizeof(norm_host));
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo *res = NULL;
    if (getaddrinfo(norm_host, port_str, &hints, &res) != 0 || !res) {
        return -1;
    }

    int fd = -1;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) continue;
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        if (peer_set_nb_cloexec(fd) < 0) {
            close(fd);
            fd = -1;
            continue;
        }
        int rc = connect(fd, ai->ai_addr, ai->ai_addrlen);
        if (rc != 0 && errno != EINPROGRESS) {
            close(fd);
            fd = -1;
            continue;
        }
        if (rc != 0) {
            struct pollfd pfd;
            pfd.fd = fd;
            pfd.events = POLLOUT;
            pfd.revents = 0;
            int pr = poll(&pfd, 1, 50);
            int so_err = 0;
            socklen_t so_len = sizeof(so_err);
            if (pr <= 0 || getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &so_len) != 0 || so_err != 0) {
                close(fd);
                fd = -1;
                continue;
            }
        }
        break;
    }
    freeaddrinfo(res);
    if (fd < 0) return -1;

    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) (void)fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
    struct timeval tv;
    tv.tv_sec = 0;
    tv.tv_usec = cli_ctx ? 250000 : 50000;
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

    if (cli_ctx) {
        SSL *ssl = SSL_new(cli_ctx);
        if (!ssl) {
            close(fd);
            return -1;
        }
        if (peer_configure_tls_host_verify(ssl, norm_host, verify_peer_host) != 0) {
            SSL_free(ssl);
            close(fd);
            return -1;
        }
        SSL_set_fd(ssl, fd);
        ERR_clear_error();
        if (SSL_connect(ssl) != 1) {
            ERR_clear_error();
            SSL_free(ssl);
            close(fd);
            return -1;
        }
        *out_ssl = ssl;
    }
    return fd;
}

static int peer_write_all(int fd, SSL *ssl, const uint8_t *buf, size_t total) {
    size_t off = 0;
    while (off < total) {
        ssize_t n;
        if (ssl) {
            size_t chunk = total - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            ERR_clear_error();
            int r = SSL_write(ssl, buf + off, (int)chunk);
            if (r <= 0) {
                ERR_clear_error();
                return -1;
            }
            n = (ssize_t)r;
        } else {
            n = send(fd, buf + off, total - off, PEER_SEND_FLAGS);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

static int peer_sendmsg_coalesced(int fd, const uint8_t *hdr, size_t hlen,
                                  const uint8_t *data, size_t dlen) {
    size_t total = hlen + dlen;
    size_t sent = 0;
    while (sent < total) {
        struct iovec iov[2];
        int iovcnt = 0;
        if (sent < hlen) {
            iov[iovcnt].iov_base = (void *)(hdr + sent);
            iov[iovcnt].iov_len = hlen - sent;
            iovcnt++;
            if (dlen > 0) {
                iov[iovcnt].iov_base = (void *)data;
                iov[iovcnt].iov_len = dlen;
                iovcnt++;
            }
        } else {
            size_t doff = sent - hlen;
            iov[iovcnt].iov_base = (void *)(data + doff);
            iov[iovcnt].iov_len = dlen - doff;
            iovcnt++;
        }
        struct msghdr msg;
        memset(&msg, 0, sizeof(msg));
        msg.msg_iov = iov;
        msg.msg_iovlen = (size_t)iovcnt;
        ssize_t n = sendmsg(fd, &msg, PEER_SEND_FLAGS);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return -1;
        sent += (size_t)n;
    }
    return 0;
}

static int peer_send_frame_fd(int fd, SSL *ssl, uint64_t from_id,
                              const uint8_t *data, size_t len, uint32_t max_frame) {
    if (len > max_frame) return -1;
    uint8_t hdr[12];
    hdr[0] = (uint8_t)((from_id >> 56) & 0xff);
    hdr[1] = (uint8_t)((from_id >> 48) & 0xff);
    hdr[2] = (uint8_t)((from_id >> 40) & 0xff);
    hdr[3] = (uint8_t)((from_id >> 32) & 0xff);
    hdr[4] = (uint8_t)((from_id >> 24) & 0xff);
    hdr[5] = (uint8_t)((from_id >> 16) & 0xff);
    hdr[6] = (uint8_t)((from_id >> 8) & 0xff);
    hdr[7] = (uint8_t)(from_id & 0xff);
    hdr[8] = (uint8_t)((len >> 24) & 0xff);
    hdr[9] = (uint8_t)((len >> 16) & 0xff);
    hdr[10] = (uint8_t)((len >> 8) & 0xff);
    hdr[11] = (uint8_t)(len & 0xff);

    uint8_t stack_buf[4096];
    if (12 + len <= sizeof(stack_buf)) {
        memcpy(stack_buf, hdr, 12);
        if (len > 0) memcpy(stack_buf + 12, data, len);
        return peer_write_all(fd, ssl, stack_buf, 12 + len);
    }

    if (!ssl) {
        return peer_sendmsg_coalesced(fd, hdr, 12, data, len);
    }
    if (peer_write_all(fd, ssl, hdr, 12) != 0) return -1;
    if (len > 0 && peer_write_all(fd, ssl, data, len) != 0) return -1;
    return 0;
}

static PeerOut *peer_get_out_slot(NetPeer *net, const char *host, uint16_t port) {
    net->out_tick++;
    for (int i = 0; i < MAX_PEER_OUT; i++) {
        if (net->outs[i].port == port && strcmp(net->outs[i].host, host) == 0) {
            net->outs[i].last_used = net->out_tick;
            return &net->outs[i];
        }
    }
    int victim = -1;
    for (int i = 0; i < MAX_PEER_OUT; i++) {
        if (net->outs[i].port == 0) {
            victim = i;
            break;
        }
        if (victim < 0 || net->outs[i].last_used < net->outs[victim].last_used) {
            victim = i;
        }
    }
    if (victim < 0) return NULL;
    peer_out_close(&net->outs[victim]);
    strncpy(net->outs[victim].host, host, sizeof(net->outs[victim].host) - 1);
    net->outs[victim].host[sizeof(net->outs[victim].host) - 1] = '\0';
    net->outs[victim].port = port;
    net->outs[victim].fd = -1;
    net->outs[victim].fail_until_ms = 0;
    net->outs[victim].last_used = net->out_tick;
    return &net->outs[victim];
}

LEAN_EXPORT lean_obj_res lean_net_peer_send_pooled(b_lean_obj_arg peer_obj,
                                                   b_lean_obj_arg host_obj,
                                                   uint16_t port,
                                                   uint64_t from_id,
                                                   b_lean_obj_arg payload_obj,
                                                   lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    if (!net) return lean_io_result_mk_ok(lean_box(0));

    const char *host = lean_string_cstr(host_obj);
    const uint8_t *data = lean_sarray_cptr(payload_obj);
    size_t len = lean_sarray_size(payload_obj);
    if (len > net->max_frame_bytes) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    PeerOut *slot = peer_get_out_slot(net, host, port);
    if (!slot) return lean_io_result_mk_ok(lean_box(0));

    uint64_t now_ms = peer_now_ms();
    int had_open = (slot->fd >= 0);
    if (!had_open) {
        if (now_ms < slot->fail_until_ms) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        slot->fd = peer_connect_out(host, port, net->cli_ctx, net->verify_peer_host, &slot->ssl);
        if (slot->fd < 0) {
            slot->fail_until_ms = now_ms + 150;
            return lean_io_result_mk_ok(lean_box(0));
        }
        slot->fail_until_ms = 0;
    }

    if (peer_send_frame_fd(slot->fd, slot->ssl, from_id, data, len, net->max_frame_bytes) != 0) {
        peer_out_close(slot);
        if (had_open) {
            slot->fd = peer_connect_out(host, port, net->cli_ctx, net->verify_peer_host, &slot->ssl);
            if (slot->fd >= 0) {
                slot->fail_until_ms = 0;
                if (peer_send_frame_fd(slot->fd, slot->ssl, from_id, data, len, net->max_frame_bytes) == 0) {
                    return lean_io_result_mk_ok(lean_box(1));
                }
                peer_out_close(slot);
            }
        }
        slot->fail_until_ms = now_ms + 150;
        return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_ok(lean_box(1));
}
