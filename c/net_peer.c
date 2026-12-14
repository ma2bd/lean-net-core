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
 * Hardened non-blocking persistent pooled TCP + OpenSSL 3 TLS 1.3 / mTLS
 * framed peer transport for lean-net-core.
 *
 * Wire frame: [8B BE from_id][4B BE payload_len][payload bytes]
 *
 * Non-blocking outbound engine:
 * - Numeric IPv4/IPv6 peers bypass `getaddrinfo` via `inet_pton`.
 * - Outbound TCP `connect()`, TLS 1.3 / mTLS `SSL_connect()`, and queued
 *   frame flushes are driven completely non-blockingly via `ev_fd`
 *   (kqueue/epoll) inside `lean_net_peer_poll` and opportunistically in
 *   `lean_net_peer_send_pooled` — eliminating reactor-thread tail-latency
 *   spikes when a peer node dies or stalls.
 * - Established idle sockets with empty queues use a zero-copy coalesced
 *   `sendmsg`/`SSL_write` fast path.
 *
 * Wakeup integration:
 * - `lean_net_peer_poll_fd` returns the kqueue/epoll fd monitoring the peer
 *   listener, accepted inbound sockets, and active outbound peer sockets
 *   (plug into `PortableServer.watchFd`).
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
#define MIN_OUT_QUEUE_BYTES    (4u * 1024u * 1024u)
#define MAX_OUT_QUEUE_BYTES    (128u * 1024u * 1024u)
#define OUT_HANDSHAKE_TIMEOUT_MS 2000u
#define OUT_BACKOFF_MS           150u

#define EVF_NONE  0
#define EVF_READ  1
#define EVF_WRITE 2

typedef enum {
    OUT_CLOSED = 0,
    OUT_CONNECTING = 1,
    OUT_TLS_HANDSHAKING = 2,
    OUT_READY = 3
} PeerOutState;

typedef struct {
    int fd;
    int ev_flags;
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
    int ev_flags;
    SSL *ssl;
    PeerOutState state;
    uint8_t *out_buf;
    size_t out_off;
    size_t out_len;
    size_t out_cap;
    uint64_t connect_started_ms;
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

static void ev_update_fd(int ev_fd, int fd, int *cur_flags, int new_flags) {
    if (ev_fd < 0 || fd < 0) {
        if (cur_flags) *cur_flags = EVF_NONE;
        return;
    }
    int old_flags = cur_flags ? *cur_flags : EVF_NONE;
    if (old_flags == new_flags) return;

#ifdef PEER_USE_KQUEUE
    struct kevent kevs[2];
    int n = 0;
    if ((new_flags & EVF_READ) && !(old_flags & EVF_READ)) {
        EV_SET(&kevs[n++], fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, NULL);
    } else if (!(new_flags & EVF_READ) && (old_flags & EVF_READ)) {
        EV_SET(&kevs[n++], fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    }
    if ((new_flags & EVF_WRITE) && !(old_flags & EVF_WRITE)) {
        EV_SET(&kevs[n++], fd, EVFILT_WRITE, EV_ADD | EV_ENABLE, 0, 0, NULL);
    } else if (!(new_flags & EVF_WRITE) && (old_flags & EVF_WRITE)) {
        EV_SET(&kevs[n++], fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    }
    if (n > 0) {
        (void)kevent(ev_fd, kevs, n, NULL, 0, NULL);
    }
#elif defined(PEER_USE_EPOLL)
    if (new_flags == EVF_NONE) {
        if (old_flags != EVF_NONE) {
            (void)epoll_ctl(ev_fd, EPOLL_CTL_DEL, fd, NULL);
        }
    } else {
        struct epoll_event ev;
        memset(&ev, 0, sizeof(ev));
        ev.events = ((new_flags & EVF_READ) ? EPOLLIN : 0u) |
                    ((new_flags & EVF_WRITE) ? EPOLLOUT : 0u);
        ev.data.fd = fd;
        int op = (old_flags == EVF_NONE) ? EPOLL_CTL_ADD : EPOLL_CTL_MOD;
        if (epoll_ctl(ev_fd, op, fd, &ev) != 0 && op == EPOLL_CTL_MOD && errno == ENOENT) {
            (void)epoll_ctl(ev_fd, EPOLL_CTL_ADD, fd, &ev);
        }
    }
#endif
    if (cur_flags) *cur_flags = new_flags;
}

static void ev_add_listen(int ev_fd, int fd) {
    int f = EVF_NONE;
    ev_update_fd(ev_fd, fd, &f, EVF_READ);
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
        ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_NONE);
        close(pc->fd);
    }
    free(pc->buf);
    pc->fd = -1;
    pc->ev_flags = EVF_NONE;
    pc->buf = NULL;
    pc->len = 0;
    pc->cap = 0;
}

static void peer_out_close(NetPeer *net, PeerOut *slot) {
    if (slot->ssl) {
        ERR_clear_error();
        SSL_shutdown(slot->ssl);
        SSL_free(slot->ssl);
        slot->ssl = NULL;
    }
    if (slot->fd >= 0) {
        ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_NONE);
        close(slot->fd);
        slot->fd = -1;
    }
    slot->ev_flags = EVF_NONE;
    slot->state = OUT_CLOSED;
    free(slot->out_buf);
    slot->out_buf = NULL;
    slot->out_off = 0;
    slot->out_len = 0;
    slot->out_cap = 0;
    slot->connect_started_ms = 0;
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

static size_t peer_out_max_queue(const NetPeer *net) {
    size_t q = (size_t)net->max_frame_bytes * 4u;
    if (q < MIN_OUT_QUEUE_BYTES) q = MIN_OUT_QUEUE_BYTES;
    if (q < (size_t)net->max_frame_bytes + 64u) q = (size_t)net->max_frame_bytes + 64u;
    if (q > MAX_OUT_QUEUE_BYTES) q = MAX_OUT_QUEUE_BYTES;
    return q;
}

static int peer_out_append_bytes(PeerOut *slot, const uint8_t *src, size_t n, size_t max_q) {
    if (n == 0) return 0;
    if (slot->out_off == slot->out_len) {
        slot->out_off = 0;
        slot->out_len = 0;
    }
    size_t queued = slot->out_len - slot->out_off;
    if (n > max_q || queued > max_q - n) return -1;
    if (slot->out_len + n > slot->out_cap) {
        if (slot->out_off > 0 && queued + n <= slot->out_cap) {
            memmove(slot->out_buf, slot->out_buf + slot->out_off, queued);
            slot->out_off = 0;
            slot->out_len = queued;
        } else {
            if (slot->out_off > 0) {
                memmove(slot->out_buf, slot->out_buf + slot->out_off, queued);
                slot->out_off = 0;
                slot->out_len = queued;
            }
            size_t need = queued + n;
            size_t nc = slot->out_cap ? slot->out_cap * 2 : 8192;
            while (nc < need) {
                if (nc > max_q / 2) {
                    nc = need;
                    break;
                }
                nc *= 2;
            }
            uint8_t *p = (uint8_t *)realloc(slot->out_buf, nc);
            if (!p) return -1;
            slot->out_buf = p;
            slot->out_cap = nc;
        }
    }
    memcpy(slot->out_buf + slot->out_len, src, n);
    slot->out_len += n;
    return 0;
}

static void encode_peer_hdr(uint8_t hdr[12], uint64_t from_id, size_t len) {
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
}

static int peer_out_enqueue_frame(NetPeer *net, PeerOut *slot, uint64_t from_id,
                                  const uint8_t *data, size_t len) {
    uint8_t hdr[12];
    encode_peer_hdr(hdr, from_id, len);
    size_t max_q = peer_out_max_queue(net);
    size_t queued = slot->out_len - slot->out_off;
    if (12u + len > max_q || queued > max_q - (12u + len)) return -1;
    if (peer_out_append_bytes(slot, hdr, 12, max_q) != 0) return -1;
    if (len > 0 && peer_out_append_bytes(slot, data, len, max_q) != 0) return -1;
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
        peer_out_close(net, &net->outs[i]);
    }
    free(net->last_payload);
    net->last_payload = NULL;
    net->last_len = 0;

    if (net->listen_fd >= 0) { close(net->listen_fd); net->listen_fd = -1; }
    if (net->ev_fd >= 0) { close(net->ev_fd); net->ev_fd = -1; }
    if (net->srv_ctx) { SSL_CTX_free(net->srv_ctx); net->srv_ctx = NULL; }
    if (net->cli_ctx) { SSL_CTX_free(net->cli_ctx); net->cli_ctx = NULL; }
}

/* ---- Non-Blocking Outbound Dial, TLS 1.3 Handshake & Flush Engine ---- */

static int peer_resolve_addr(const char *norm_host, uint16_t port,
                             struct sockaddr_storage *ss, socklen_t *ss_len) {
    memset(ss, 0, sizeof(*ss));
    /* Zero-syscall fast path for numeric IPv4 / IPv6 literals (standard Raft peers). */
    struct in_addr v4;
    if (inet_pton(AF_INET, norm_host, &v4) == 1) {
        struct sockaddr_in *sin = (struct sockaddr_in *)ss;
        sin->sin_family = AF_INET;
        sin->sin_port = htons(port);
        sin->sin_addr = v4;
        *ss_len = sizeof(*sin);
        return 0;
    }
    struct in6_addr v6;
    if (inet_pton(AF_INET6, norm_host, &v6) == 1) {
        struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)ss;
        sin6->sin6_family = AF_INET6;
        sin6->sin6_port = htons(port);
        sin6->sin6_addr = v6;
        *ss_len = sizeof(*sin6);
        return 0;
    }
    /* Fallback to getaddrinfo only for DNS names. */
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
    int rc = -1;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        if ((size_t)ai->ai_addrlen <= sizeof(*ss)) {
            memcpy(ss, ai->ai_addr, ai->ai_addrlen);
            *ss_len = (socklen_t)ai->ai_addrlen;
            rc = 0;
            break;
        }
    }
    freeaddrinfo(res);
    return rc;
}

static int peer_out_init_tls(NetPeer *net, PeerOut *slot, uint64_t now_ms) {
    if (!net->cli_ctx) {
        slot->state = OUT_READY;
        return 0;
    }
    SSL *ssl = SSL_new(net->cli_ctx);
    if (!ssl) {
        peer_out_close(net, slot);
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }
    if (peer_configure_tls_host_verify(ssl, slot->host, net->verify_peer_host) != 0) {
        SSL_free(ssl);
        peer_out_close(net, slot);
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }
    SSL_set_fd(ssl, slot->fd);
    slot->ssl = ssl;
    slot->state = OUT_TLS_HANDSHAKING;
    return 0;
}

/* Begin a completely non-blocking outbound TCP connect (never calls blocking poll). */
static int peer_out_begin_connect(NetPeer *net, PeerOut *slot, uint64_t now_ms) {
    char norm_host[256];
    peer_strip_brackets(slot->host, norm_host, sizeof(norm_host));
    if (norm_host[0] == '\0' || slot->port == 0) {
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }

    struct sockaddr_storage ss;
    socklen_t ss_len = 0;
    if (peer_resolve_addr(norm_host, slot->port, &ss, &ss_len) != 0) {
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }

    int fd = socket(ss.ss_family, SOCK_STREAM, 0);
    if (fd < 0) {
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
    if (peer_set_nb_cloexec(fd) < 0) {
        close(fd);
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }

    int rc = connect(fd, (const struct sockaddr *)&ss, ss_len);
    if (rc != 0 && errno != EINPROGRESS) {
        close(fd);
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }

    slot->fd = fd;
    slot->ev_flags = EVF_NONE;
    slot->connect_started_ms = now_ms;
    slot->fail_until_ms = 0;

    if (rc == 0) {
        if (peer_out_init_tls(net, slot, now_ms) != 0) {
            return -1;
        }
    } else {
        slot->state = OUT_CONNECTING;
        ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
    }
    return 0;
}

/* Advance one outbound slot non-blockingly (connect -> TLS -> flush -> idle EOF probe).
 * Returns 0 if still open/in-progress, -1 if closed due to error/EOF. */
static int peer_out_step(NetPeer *net, PeerOut *slot, uint64_t now_ms) {
    if (slot->fd < 0 || slot->state == OUT_CLOSED) return 0;

    if ((slot->state == OUT_CONNECTING || slot->state == OUT_TLS_HANDSHAKING) &&
        now_ms > slot->connect_started_ms &&
        (now_ms - slot->connect_started_ms) > OUT_HANDSHAKE_TIMEOUT_MS) {
        peer_out_close(net, slot);
        slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
        return -1;
    }

    if (slot->state == OUT_CONNECTING) {
        struct pollfd pfd;
        pfd.fd = slot->fd;
        pfd.events = POLLOUT;
        pfd.revents = 0;
        int pr = poll(&pfd, 1, 0);
        if (pr == 0) {
            ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
            return 0;
        }
        int so_err = 0;
        socklen_t so_len = sizeof(so_err);
        if (pr < 0 ||
            getsockopt(slot->fd, SOL_SOCKET, SO_ERROR, &so_err, &so_len) != 0 ||
            so_err != 0 ||
            (pfd.revents & POLLNVAL)) {
            peer_out_close(net, slot);
            slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
            return -1;
        }
        if (peer_out_init_tls(net, slot, now_ms) != 0) {
            return -1;
        }
    }

    if (slot->state == OUT_TLS_HANDSHAKING) {
        ERR_clear_error();
        int r = SSL_connect(slot->ssl);
        if (r == 1) {
            slot->state = OUT_READY;
            slot->fail_until_ms = 0;
        } else {
            int err = SSL_get_error(slot->ssl, r);
            if (err == SSL_ERROR_WANT_READ) {
                ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_READ);
                return 0;
            }
            if (err == SSL_ERROR_WANT_WRITE) {
                ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
                return 0;
            }
            ERR_clear_error();
            peer_out_close(net, slot);
            slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
            return -1;
        }
    }

    if (slot->state == OUT_READY) {
        while (slot->out_off < slot->out_len) {
            size_t rem = slot->out_len - slot->out_off;
            const uint8_t *ptr = slot->out_buf + slot->out_off;
            if (slot->ssl) {
                size_t chunk = rem > (size_t)INT32_MAX ? (size_t)INT32_MAX : rem;
                ERR_clear_error();
                int r = SSL_write(slot->ssl, ptr, (int)chunk);
                if (r > 0) {
                    slot->out_off += (size_t)r;
                } else {
                    int err = SSL_get_error(slot->ssl, r);
                    if (err == SSL_ERROR_WANT_WRITE) {
                        ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
                        return 0;
                    }
                    if (err == SSL_ERROR_WANT_READ) {
                        ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_READ);
                        return 0;
                    }
                    ERR_clear_error();
                    peer_out_close(net, slot);
                    slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
                    return -1;
                }
            } else {
                ssize_t n = send(slot->fd, ptr, rem, PEER_SEND_FLAGS);
                if (n > 0) {
                    slot->out_off += (size_t)n;
                } else if (n < 0 && errno == EINTR) {
                    continue;
                } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                    ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
                    return 0;
                } else {
                    peer_out_close(net, slot);
                    slot->fail_until_ms = now_ms + OUT_BACKOFF_MS;
                    return -1;
                }
            }
        }

        /* Outbound buffer fully drained */
        slot->out_off = 0;
        slot->out_len = 0;
        if (slot->out_cap > 262144u) {
            free(slot->out_buf);
            slot->out_buf = NULL;
            slot->out_cap = 0;
        }

        /* Non-blocking drain of TLS 1.3 post-handshake messages (e.g. NewSessionTicket)
         * and prompt detection of peer FIN/RST on idle pooled sockets (prevents level-triggered
         * epoll/kqueue busy-spin when peer closes or sends tickets). */
        uint8_t discard[512];
        if (slot->ssl) {
            for (;;) {
                ERR_clear_error();
                int r = SSL_read(slot->ssl, discard, (int)sizeof(discard));
                if (r > 0) {
                    continue;
                }
                int err = SSL_get_error(slot->ssl, r);
                if (err == SSL_ERROR_WANT_READ) {
                    break;
                }
                if (err == SSL_ERROR_WANT_WRITE) {
                    ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
                    return 0;
                }
                /* Clean close_notify (ZERO_RETURN) or peer reset -> close idle slot cleanly
                 * without backoff so next send reconnects immediately. */
                ERR_clear_error();
                peer_out_close(net, slot);
                return -1;
            }
        } else {
            for (;;) {
                ssize_t n = recv(slot->fd, discard, sizeof(discard), 0);
                if (n > 0) {
                    continue;
                }
                if (n == 0) {
                    peer_out_close(net, slot);
                    return -1;
                }
                if (errno == EINTR) continue;
                if (errno == EAGAIN || errno == EWOULDBLOCK) break;
                peer_out_close(net, slot);
                return -1;
            }
        }

        ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_READ);
    }
    return 0;
}

static void peer_step_all_outs(NetPeer *net) {
    uint64_t now_ms = peer_now_ms();
    for (int i = 0; i < MAX_PEER_OUT; i++) {
        if (net->outs[i].fd >= 0) {
            (void)peer_out_step(net, &net->outs[i], now_ms);
        }
    }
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
        long mode = SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER;
        SSL_CTX_set_mode(srv_ctx, mode);
        SSL_CTX_set_mode(cli_ctx, mode);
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
        if (strcmp(norm_host, "::") == 0) {
            int zero = 0;
            (void)setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &zero, sizeof(zero));
        }
        struct sockaddr_in6 addr6;
        memset(&addr6, 0, sizeof(addr6));
        addr6.sin6_family = AF_INET6;
        addr6.sin6_port = htons(port);
        addr6.sin6_addr = v6addr;
        if (bind(fd, (struct sockaddr *)&addr6, sizeof(addr6)) < 0 || listen(fd, 128) < 0) {
            int err = errno;
            close(fd);
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer bind/listen")));
        }
        struct sockaddr_in6 actual6;
        socklen_t alen6 = sizeof(actual6);
        if (getsockname(fd, (struct sockaddr *)&actual6, &alen6) == 0) {
            bound_port = ntohs(actual6.sin6_port);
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

        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_port = htons(port);
        if (norm_host[0] == '\0' || strcmp(norm_host, "0.0.0.0") == 0) {
            addr.sin_addr.s_addr = INADDR_ANY;
        } else if (inet_pton(AF_INET, norm_host, &addr.sin_addr) != 1) {
            close(fd);
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer invalid bind host")));
        }
        if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0 || listen(fd, 128) < 0) {
            int err = errno;
            close(fd);
            if (srv_ctx) SSL_CTX_free(srv_ctx);
            if (cli_ctx) SSL_CTX_free(cli_ctx);
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer bind/listen")));
        }
        struct sockaddr_in actual;
        socklen_t alen = sizeof(actual);
        if (getsockname(fd, (struct sockaddr *)&actual, &alen) == 0) {
            bound_port = ntohs(actual.sin_port);
        }
    }

    if (peer_set_nb_cloexec(fd) < 0) {
        int err = errno;
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer fcntl")));
    }

#ifdef PEER_USE_KQUEUE
    int ev_fd = kqueue();
#elif defined(PEER_USE_EPOLL)
    int ev_fd = epoll_create1(EPOLL_CLOEXEC);
#endif
    if (ev_fd < 0) {
        int err = errno;
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("peer ev_fd")));
    }
#ifdef PEER_USE_KQUEUE
    {
        int fdfl = fcntl(ev_fd, F_GETFD, 0);
        if (fdfl >= 0) (void)fcntl(ev_fd, F_SETFD, fdfl | FD_CLOEXEC);
    }
#endif
    ev_add_listen(ev_fd, fd);

    NetPeer *net = (NetPeer *)calloc(1, sizeof(NetPeer));
    if (!net) {
        close(ev_fd);
        close(fd);
        if (srv_ctx) SSL_CTX_free(srv_ctx);
        if (cli_ctx) SSL_CTX_free(cli_ctx);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer OOM")));
    }
    net->listen_fd = fd;
    net->ev_fd = ev_fd;
    net->bound_port = bound_port;
    net->max_frame_bytes = max_frame;
    net->verify_peer_host = verify_peer_host ? 1 : 0;
    net->srv_ctx = srv_ctx;
    net->cli_ctx = cli_ctx;
    for (int i = 0; i < MAX_PEER_CONNS; i++) {
        net->conns[i].fd = -1;
        net->conns[i].ev_flags = EVF_NONE;
    }
    for (int i = 0; i < MAX_PEER_OUT; i++) {
        net->outs[i].fd = -1;
        net->outs[i].ev_flags = EVF_NONE;
        net->outs[i].state = OUT_CLOSED;
    }

#ifdef PEER_USE_EPOLL
    net->wake_efd = -1;
    net->rearm_efd = -1;
    net->stop_efd = -1;
    atomic_init(&net->wake_pending, 0);
    if (use_eventfd_wakeup) {
        net->wake_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        net->rearm_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        net->stop_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        if (net->wake_efd < 0 || net->rearm_efd < 0 || net->stop_efd < 0) {
            peer_teardown(net);
            free(net);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer eventfd failed")));
        }
        if (pthread_create(&net->watcher_tid, NULL, peer_eventfd_watcher, net) != 0) {
            peer_teardown(net);
            free(net);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("peer watcher thread failed")));
        }
        net->watcher_started = 1;
    }
#else
    (void)use_eventfd_wakeup;
#endif

    lean_obj_res ext = lean_alloc_external(get_net_peer_class(), net);
    return lean_io_result_mk_ok(ext);
}

LEAN_EXPORT lean_obj_res lean_net_peer_stop(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = (NetPeer *)lean_get_external_data(peer_obj);
    if (net && !net->closed) {
        peer_teardown(net);
    }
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
    int32_t fd = net ? (int32_t)net->ev_fd : -1;
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lean_net_peer_wake_fd(b_lean_obj_arg peer_obj, lean_obj_arg world) {
    (void)world;
    NetPeer *net = unwrap_peer(peer_obj);
    int32_t fd = -1;
#ifdef PEER_USE_EPOLL
    if (net && net->wake_efd >= 0) {
        fd = (int32_t)net->wake_efd;
    }
#else
    (void)net;
#endif
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

static void peer_accept_all(NetPeer *net) {
    for (;;) {
        int cfd = accept(net->listen_fd, NULL, NULL);
        if (cfd < 0) {
            if (errno == EINTR) continue;
            break;
        }
        int one = 1;
        setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
        setsockopt(cfd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        if (peer_set_nb_cloexec(cfd) < 0) {
            close(cfd);
            continue;
        }
        int placed = 0;
        for (int i = 0; i < MAX_PEER_CONNS; i++) {
            if (net->conns[i].fd < 0) {
                PeerConn *pc = &net->conns[i];
                pc->fd = cfd;
                pc->ev_flags = EVF_NONE;
                pc->len = 0;
                pc->ssl = NULL;
                pc->tls_ready = 0;
                if (net->srv_ctx) {
                    SSL *ssl = SSL_new(net->srv_ctx);
                    if (!ssl) {
                        close(cfd);
                        pc->fd = -1;
                        break;
                    }
                    SSL_set_fd(ssl, cfd);
                    pc->ssl = ssl;
                }
                ev_update_fd(net->ev_fd, cfd, &pc->ev_flags, EVF_READ);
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

    /* Advance all non-blocking outbound connects, TLS handshakes, and queued flushes first. */
    peer_step_all_outs(net);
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
                    ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_READ);
                } else {
                    int err = SSL_get_error(pc->ssl, r);
                    if (err == SSL_ERROR_WANT_READ) {
                        ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_READ);
                    } else if (err == SSL_ERROR_WANT_WRITE) {
                        ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_WRITE);
                    } else {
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
                        if (err == SSL_ERROR_WANT_READ) {
                            ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_READ);
                            break;
                        }
                        if (err == SSL_ERROR_WANT_WRITE) {
                            ev_update_fd(net->ev_fd, pc->fd, &pc->ev_flags, EVF_WRITE);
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
    peer_out_close(net, &net->outs[victim]);
    strncpy(net->outs[victim].host, host, sizeof(net->outs[victim].host) - 1);
    net->outs[victim].host[sizeof(net->outs[victim].host) - 1] = '\0';
    net->outs[victim].port = port;
    net->outs[victim].fail_until_ms = 0;
    net->outs[victim].last_used = net->out_tick;
    return &net->outs[victim];
}

/* Fast-path non-blocking coalesced direct transmit on an established, empty-queue slot.
 * Returns:
 *   1 : completely sent (zero copy / zero queue)
 *   0 : partially sent or EAGAIN/WANT_WRITE (unsent tail queued into slot->out_buf)
 *  -1 : fatal socket/TLS error (caller should close & try single non-blocking reconnect) */
static int peer_try_direct_send_nb(NetPeer *net, PeerOut *slot, uint64_t from_id,
                                   const uint8_t *data, size_t len) {
    uint8_t hdr[12];
    encode_peer_hdr(hdr, from_id, len);
    size_t total = 12u + len;

    if (!slot->ssl) {
        size_t sent = 0;
        while (sent < total) {
            struct iovec iov[2];
            int iovcnt = 0;
            if (sent < 12u) {
                iov[iovcnt].iov_base = (void *)(hdr + sent);
                iov[iovcnt].iov_len = 12u - sent;
                iovcnt++;
                if (len > 0) {
                    iov[iovcnt].iov_base = (void *)data;
                    iov[iovcnt].iov_len = len;
                    iovcnt++;
                }
            } else {
                size_t doff = sent - 12u;
                iov[iovcnt].iov_base = (void *)(data + doff);
                iov[iovcnt].iov_len = len - doff;
                iovcnt++;
            }
            struct msghdr msg;
            memset(&msg, 0, sizeof(msg));
            msg.msg_iov = iov;
            msg.msg_iovlen = (size_t)iovcnt;
            ssize_t n = sendmsg(slot->fd, &msg, PEER_SEND_FLAGS);
            if (n > 0) {
                sent += (size_t)n;
                continue;
            }
            if (n < 0 && errno == EINTR) continue;
            if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                size_t max_q = peer_out_max_queue(net);
                if (sent < 12u) {
                    if (peer_out_append_bytes(slot, hdr + sent, 12u - sent, max_q) != 0) return -1;
                    if (len > 0 && peer_out_append_bytes(slot, data, len, max_q) != 0) return -1;
                } else {
                    size_t doff = sent - 12u;
                    if (peer_out_append_bytes(slot, data + doff, len - doff, max_q) != 0) return -1;
                }
                ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags, EVF_WRITE);
                return 0;
            }
            return -1;
        }
        return 1;
    }

    /* TLS fast path for small coalesced frames <= 4 KiB */
    if (total <= 4096u) {
        uint8_t stack_buf[4096];
        memcpy(stack_buf, hdr, 12u);
        if (len > 0) memcpy(stack_buf + 12u, data, len);
        size_t sent = 0;
        while (sent < total) {
            ERR_clear_error();
            int r = SSL_write(slot->ssl, stack_buf + sent, (int)(total - sent));
            if (r > 0) {
                sent += (size_t)r;
                continue;
            }
            int err = SSL_get_error(slot->ssl, r);
            if (err == SSL_ERROR_WANT_WRITE || err == SSL_ERROR_WANT_READ) {
                size_t max_q = peer_out_max_queue(net);
                if (peer_out_append_bytes(slot, stack_buf + sent, total - sent, max_q) != 0) {
                    return -1;
                }
                ev_update_fd(net->ev_fd, slot->fd, &slot->ev_flags,
                             err == SSL_ERROR_WANT_WRITE ? EVF_WRITE : EVF_READ);
                return 0;
            }
            ERR_clear_error();
            return -1;
        }
        return 1;
    }

    /* Larger TLS frame: queue and flush via peer_out_step */
    if (peer_out_enqueue_frame(net, slot, from_id, data, len) != 0) return -1;
    return 0;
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

    /* Case 1: Established ready slot with empty backlog -> zero-copy non-blocking fast path. */
    if (slot->state == OUT_READY && slot->fd >= 0 && slot->out_off == slot->out_len) {
        int rc = peer_try_direct_send_nb(net, slot, from_id, data, len);
        if (rc == 1) {
            return lean_io_result_mk_ok(lean_box(1));
        }
        if (rc == 0) {
            if (peer_out_step(net, slot, now_ms) == 0) {
                return lean_io_result_mk_ok(lean_box(1));
            }
            /* If flushing the newly queued frame immediately hit broken pipe, fall through to
             * single non-blocking reconnect below. */
        }
        /* Broken previously-open pooled socket -> close & initiate ONE non-blocking reconnect. */
        peer_out_close(net, slot);
        if (peer_out_begin_connect(net, slot, now_ms) != 0) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        if (peer_out_enqueue_frame(net, slot, from_id, data, len) != 0) {
            peer_out_close(net, slot);
            return lean_io_result_mk_ok(lean_box(0));
        }
        if (peer_out_step(net, slot, now_ms) != 0) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        return lean_io_result_mk_ok(lean_box(1));
    }

    /* Case 2: Slot currently connecting, handshaking, or draining backlog -> step & enqueue. */
    if (slot->fd >= 0 && slot->state != OUT_CLOSED) {
        if (peer_out_step(net, slot, now_ms) != 0) {
            /* If it failed due to backoff, report 0; if clean idle FIN (fail_until_ms == 0),
             * fall through to Case 3 to start a fresh non-blocking connect right away. */
            if (now_ms < slot->fail_until_ms) {
                return lean_io_result_mk_ok(lean_box(0));
            }
        } else {
            if (peer_out_enqueue_frame(net, slot, from_id, data, len) != 0) {
                return lean_io_result_mk_ok(lean_box(0));
            }
            if (peer_out_step(net, slot, now_ms) != 0) {
                return lean_io_result_mk_ok(lean_box(0));
            }
            return lean_io_result_mk_ok(lean_box(1));
        }
    }

    /* Case 3: Disconnected slot -> check backoff, begin non-blocking connect, enqueue & step. */
    if (now_ms < slot->fail_until_ms) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (peer_out_begin_connect(net, slot, now_ms) != 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (peer_out_enqueue_frame(net, slot, from_id, data, len) != 0) {
        peer_out_close(net, slot);
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (peer_out_step(net, slot, now_ms) != 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_ok(lean_box(1));
}
