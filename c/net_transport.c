#include <lean/lean.h>

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

#if defined(__APPLE__) || defined(__FreeBSD__)
#include <sys/event.h>
#define NET_USE_KQUEUE 1
#define NET_SEND_FLAGS 0
#elif defined(__linux__)
#include <sys/epoll.h>
#define NET_USE_EPOLL 1
#define NET_SEND_FLAGS MSG_NOSIGNAL
#else
#error "Unsupported OS: expected macOS/BSD (kqueue) or Linux (epoll)"
#endif

#include <nghttp2/nghttp2.h>
#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509.h>

/*
 * Hardened sans-I/O nghttp2 + HTTP/1.1 + OpenSSL 3 memory-BIO + portable
 * kqueue/epoll transport engine for lean-net-core.
 *
 * Design invariants:
 * - Single-threaded reactor ownership; all handles wrapped in Lean External
 *   objects with explicit closed guards (double-close safe, zero UAF).
 * - Multiplexes plaintext HTTP/1.1 + HTTP/2 prior-knowledge (h2c) AND
 *   OpenSSL 3 memory-BIO TLS 1.3/1.2+ ALPN (h2 + http/1.1) with optional mTLS
 *   client X.509 CN extraction on one listener (IPv4, IPv6, or AF_UNIX).
 * - Supports external_io = 1 sans-I/O mode (e.g. for lean-io-uring LinuxReactor).
 * - Multi-thread-safe, multi-server-safe SIGINT/SIGTERM wakeup via an
 *   async-signal-safe sigaction handler writing 1 byte to active self-pipes,
 *   restoring previous sigactions before closing the last wake pipe.
 */

#define HTTP2_PREFACE "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
#define HTTP2_PREFACE_LEN 24
#define MAX_HTTP1_HEADER 16384u
#define MAX_HTTP1_BODY (16u * 1024u * 1024u)
#define DEFAULT_MAX_GRPC_FRAME (16u * 1024u * 1024u)
#define MAX_ALLOWED_GRPC_FRAME (128u * 1024u * 1024u)
#define DEFAULT_MAX_CONNS 1024u
#define MAX_WIRE_OUT_BYTES (64u * 1024u * 1024u)
#define MAX_PLAIN_IN_BYTES (32u * 1024u * 1024u)
#define MAX_QUEUED_EVENTS 65536u
#define MAX_POLL_EVENTS 64
#define MAX_SIG_WAKE_FDS 8
#define MAX_H2_RESP_HEADERS 64

#define WATCH_FD_SENTINEL   ((void *)(uintptr_t)1)
#define SIG_WAKEUP_SENTINEL ((void *)(uintptr_t)2)

/* ---- Async-Signal-Safe Multi-Server Shutdown Wakeup ---- */

static volatile sig_atomic_t g_shutdown_requested = 0;
static _Atomic int g_sig_wake_fds[MAX_SIG_WAKE_FDS];
static pthread_once_t g_sig_init_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t g_sig_mu = PTHREAD_MUTEX_INITIALIZER;
static int g_sig_refcount = 0;
static struct sigaction g_prev_sigint;
static struct sigaction g_prev_sigterm;

static void init_sig_slots(void) {
    for (int i = 0; i < MAX_SIG_WAKE_FDS; i++) {
        atomic_init(&g_sig_wake_fds[i], -1);
    }
}

static void on_shutdown_signal(int sig) {
    int saved_errno = errno;
    (void)sig;
    g_shutdown_requested = 1;
    for (int i = 0; i < MAX_SIG_WAKE_FDS; i++) {
        int fd = atomic_load_explicit(&g_sig_wake_fds[i], memory_order_acquire);
        if (fd >= 0) {
            uint8_t b = 1;
            ssize_t r = write(fd, &b, 1);
            (void)r;
        }
    }
    errno = saved_errno;
}

static void ignore_sigpipe_once(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_IGN;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGPIPE, &sa, NULL);
}

static int register_sig_wake_fd(int wake_write_fd) {
    pthread_once(&g_sig_init_once, init_sig_slots);
    pthread_mutex_lock(&g_sig_mu);
    int slot = -1;
    for (int i = 0; i < MAX_SIG_WAKE_FDS; i++) {
        if (atomic_load_explicit(&g_sig_wake_fds[i], memory_order_relaxed) < 0) {
            slot = i;
            break;
        }
    }
    if (slot >= 0) {
        if (g_sig_refcount == 0) {
            g_shutdown_requested = 0;
            struct sigaction sa;
            memset(&sa, 0, sizeof(sa));
            sa.sa_handler = on_shutdown_signal;
            sigemptyset(&sa.sa_mask);
            sa.sa_flags = 0;
            sigaction(SIGINT, &sa, &g_prev_sigint);
            sigaction(SIGTERM, &sa, &g_prev_sigterm);
        }
        atomic_store_explicit(&g_sig_wake_fds[slot], wake_write_fd, memory_order_release);
        g_sig_refcount++;
    }
    pthread_mutex_unlock(&g_sig_mu);
    return slot;
}

static void unregister_sig_wake_fd(int slot) {
    if (slot < 0 || slot >= MAX_SIG_WAKE_FDS) return;
    pthread_once(&g_sig_init_once, init_sig_slots);
    pthread_mutex_lock(&g_sig_mu);
    atomic_store_explicit(&g_sig_wake_fds[slot], -1, memory_order_release);
    if (g_sig_refcount > 0) {
        g_sig_refcount--;
        if (g_sig_refcount == 0) {
            /* Restore previous signal handlers BEFORE the caller closes sig_pipe[1]
             * so no in-flight handler can write into a recycled fd. */
            sigaction(SIGINT, &g_prev_sigint, NULL);
            sigaction(SIGTERM, &g_prev_sigterm, NULL);
            g_shutdown_requested = 0;
        }
    }
    pthread_mutex_unlock(&g_sig_mu);
}

static int set_nonblocking_cloexec(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return -1;
    if (fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return -1;
    int fdflags = fcntl(fd, F_GETFD, 0);
    if (fdflags >= 0) {
        (void)fcntl(fd, F_SETFD, fdflags | FD_CLOEXEC);
    }
    return 0;
}

/* ---- Growable ByteBuf with hard upper cap ---- */

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
    size_t off;
} ByteBuf;

static void buf_init(ByteBuf *b) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
    b->off = 0;
}

static void buf_free(ByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
    b->off = 0;
}

static size_t buf_avail(const ByteBuf *b) {
    return b->len - b->off;
}

static const uint8_t *buf_ptr(const ByteBuf *b) {
    return b->data + b->off;
}

static void buf_consume(ByteBuf *b, size_t n) {
    if (n > b->len - b->off) n = b->len - b->off;
    b->off += n;
    if (b->off >= b->len) {
        b->off = 0;
        b->len = 0;
    } else if (b->off > 65536 && b->off * 2 >= b->cap) {
        size_t rem = b->len - b->off;
        memmove(b->data, b->data + b->off, rem);
        b->off = 0;
        b->len = rem;
    }
}

static int buf_append_bounded(ByteBuf *b, const uint8_t *src, size_t n, size_t max_bytes) {
    if (n == 0) return 0;
    size_t avail = buf_avail(b);
    if (n > max_bytes || avail > max_bytes - n) {
        return -1;
    }
    if (b->off > 0 && b->len + n > b->cap) {
        size_t rem = b->len - b->off;
        if (rem > 0) memmove(b->data, b->data + b->off, rem);
        b->off = 0;
        b->len = rem;
    }
    if (b->len + n > b->cap) {
        size_t new_cap = b->cap ? b->cap * 2 : 4096;
        while (new_cap < b->len + n) {
            if (new_cap > max_bytes / 2) {
                new_cap = b->len + n;
                break;
            }
            new_cap *= 2;
        }
        uint8_t *p = (uint8_t *)realloc(b->data, new_cap);
        if (!p) return -1;
        b->data = p;
        b->cap = new_cap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    return 0;
}

static char *xstrdup_n(const char *s, size_t n) {
    char *p = (char *)malloc(n + 1);
    if (!p) return NULL;
    if (n > 0 && s) memcpy(p, s, n);
    p[n] = '\0';
    return p;
}

static char *xstrdup(const char *s) {
    return xstrdup_n(s ? s : "", s ? strlen(s) : 0);
}

/* Overflow-safe decimal parser (avoids glibc 2.38+ __isoc23_strtoull redirects). */
static int parse_u64_dec(const char *s, size_t len, uint64_t *out) {
    if (!s || len == 0) return -1;
    uint64_t acc = 0;
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') return -1;
        uint64_t d = (uint64_t)(c - '0');
        if (acc > (UINT64_MAX - d) / 10u) return -1;
        acc = acc * 10u + d;
    }
    *out = acc;
    return 0;
}

/* Overflow-safe hex parser for HTTP/1.1 chunk sizes (stops at ';', ' ', '\t'). */
static int parse_u64_hex_chunk(const char *s, size_t len, uint64_t *out) {
    if (!s || len == 0) return -1;
    uint64_t acc = 0;
    size_t digits = 0;
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        uint64_t d = 0;
        if (c >= '0' && c <= '9') d = (uint64_t)(c - '0');
        else if (c >= 'a' && c <= 'f') d = (uint64_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') d = (uint64_t)(c - 'A' + 10);
        else if (c == ';' || c == ' ' || c == '\t') break;
        else return -1;
        if (acc > (UINT64_MAX - d) / 16u) return -1;
        acc = acc * 16u + d;
        digits++;
    }
    if (digits == 0) return -1;
    *out = acc;
    return 0;
}

static void strip_ipv6_brackets(const char *host, char *out, size_t out_sz) {
    size_t len = host ? strlen(host) : 0;
    if (len >= 2 && host[0] == '[' && host[len - 1] == ']') {
        host++;
        len -= 2;
    }
    if (len >= out_sz) len = out_sz - 1;
    if (len > 0) memcpy(out, host, len);
    out[len] = '\0';
}

/* ---- Event Queue & Protocol Structures ---- */

typedef struct EventNode {
    uint8_t kind; /* 1=http, 2=grpc_msg, 3=grpc_stream_closed */
    uint64_t id;
    char *method;
    char *path;
    char *token;
    char *cn;
    uint8_t *payload;
    size_t payload_len;
    struct EventNode *next;
} EventNode;

static void event_free_fields(EventNode *ev) {
    free(ev->method);
    free(ev->path);
    free(ev->token);
    free(ev->cn);
    free(ev->payload);
    memset(ev, 0, sizeof(*ev));
}

typedef struct NetServer NetServer;
typedef struct NetConn NetConn;

typedef struct GrpcStream {
    int32_t stream_id;
    char *http_method;
    char *method_path;
    char *token;
    int is_grpc;
    ByteBuf in_buf;
    ByteBuf out_buf;
    int headers_sent;
    int trailers_ready;
    int trailers_submitted;
    uint32_t grpc_status;
    char *grpc_message;
    struct GrpcStream *next;
} GrpcStream;

typedef enum {
    PROTO_DETECT = 0,
    PROTO_HTTP1 = 1,
    PROTO_H2 = 2
} ConnProto;

struct NetConn {
    uint64_t id;
    int fd;
    NetServer *srv;
    ConnProto proto;
    int closing;    /* graceful close requested (clean EOF or Connection: close) */
    int fatal_err;  /* fatal TLS/protocol/buffer error (halt I/O immediately) */
    int want_write;
    int pending_events;

    /* Optional OpenSSL memory-BIO state */
    SSL *ssl;
    BIO *rbio;
    BIO *wbio;
    int tls_done;
    char *peer_cn;

    /* Raw wire write buffer & plaintext read buffer */
    ByteBuf wire_out;
    ByteBuf plain_in;

    /* HTTP/2 session & active streams */
    nghttp2_session *h2;
    GrpcStream *streams;

    struct NetConn *next;
};

struct NetServer {
    int closed;
    int listen_fd;
    int ev_fd;
    int sig_pipe[2];
    int sig_slot;
    int external_io;
    int is_unix;
    uint16_t bound_port;
    char *unix_path;
    SSL_CTX *ssl_ctx;
    int client_cert_auth;
    uint32_t max_conns;
    uint32_t active_conns;
    uint32_t max_grpc_frame;
    uint64_t next_conn_id;

    NetConn *conns;
    EventNode *ev_head;
    EventNode *ev_tail;
    uint32_t ev_count;
    EventNode current_ev;
};

static int push_event(NetServer *srv, uint8_t kind, uint64_t id,
                      const char *method, const char *path,
                      const char *token, const char *cn,
                      const uint8_t *payload, size_t payload_len) {
    if (srv->ev_count >= MAX_QUEUED_EVENTS) return -1;
    EventNode *node = (EventNode *)calloc(1, sizeof(EventNode));
    if (!node) return -1;
    node->kind = kind;
    node->id = id;
    node->method = xstrdup(method ? method : "");
    node->path = xstrdup(path ? path : "");
    node->token = xstrdup(token ? token : "");
    node->cn = xstrdup(cn ? cn : "");
    if (!node->method || !node->path || !node->token || !node->cn) {
        event_free_fields(node);
        free(node);
        return -1;
    }
    if (payload_len > 0 && payload) {
        node->payload = (uint8_t *)malloc(payload_len);
        if (!node->payload) {
            event_free_fields(node);
            free(node);
            return -1;
        }
        memcpy(node->payload, payload, payload_len);
        node->payload_len = payload_len;
    }
    if (srv->ev_tail) {
        srv->ev_tail->next = node;
        srv->ev_tail = node;
    } else {
        srv->ev_head = srv->ev_tail = node;
    }
    srv->ev_count++;
    return 0;
}

static uint64_t make_global_stream_id(uint64_t conn_id, int32_t stream_id) {
    return (conn_id << 32) | ((uint64_t)(uint32_t)stream_id);
}

static NetConn *find_conn(NetServer *srv, uint64_t conn_id) {
    for (NetConn *c = srv->conns; c; c = c->next) {
        if (c->id == conn_id) return c;
    }
    return NULL;
}

static GrpcStream *find_stream(NetConn *c, int32_t stream_id) {
    for (GrpcStream *s = c->streams; s; s = s->next) {
        if (s->stream_id == stream_id) return s;
    }
    return NULL;
}

static GrpcStream *create_stream(NetConn *c, int32_t stream_id) {
    GrpcStream *s = find_stream(c, stream_id);
    if (s) return s;
    s = (GrpcStream *)calloc(1, sizeof(GrpcStream));
    if (!s) return NULL;
    s->stream_id = stream_id;
    buf_init(&s->in_buf);
    buf_init(&s->out_buf);
    s->next = c->streams;
    c->streams = s;
    return s;
}

static void free_stream(GrpcStream *s) {
    if (!s) return;
    free(s->http_method);
    free(s->method_path);
    free(s->token);
    free(s->grpc_message);
    buf_free(&s->in_buf);
    buf_free(&s->out_buf);
    free(s);
}

static void remove_stream(NetConn *c, int32_t stream_id) {
    GrpcStream **pp = &c->streams;
    while (*pp) {
        if ((*pp)->stream_id == stream_id) {
            GrpcStream *dead = *pp;
            *pp = dead->next;
            free_stream(dead);
            return;
        }
        pp = &(*pp)->next;
    }
}

static void update_poll_events(NetConn *c) {
    if (c->srv->external_io || c->srv->ev_fd < 0) return;
    int want = buf_avail(&c->wire_out) > 0;
    if (want == c->want_write) return;
    c->want_write = want;
#ifdef NET_USE_KQUEUE
    struct kevent ev;
    if (want) {
        EV_SET(&ev, c->fd, EVFILT_WRITE, EV_ADD | EV_ENABLE, 0, 0, c);
    } else {
        EV_SET(&ev, c->fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    }
    kevent(c->srv->ev_fd, &ev, 1, NULL, 0, NULL);
#elif defined(NET_USE_EPOLL)
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN | (want ? EPOLLOUT : 0);
    ev.data.ptr = c;
    epoll_ctl(c->srv->ev_fd, EPOLL_CTL_MOD, c->fd, &ev);
#endif
}

static void drain_tls_wbio(NetConn *c) {
    if (!c->wbio) return;
    uint8_t tmp[16384];
    for (;;) {
        int n = BIO_read(c->wbio, tmp, (int)sizeof(tmp));
        if (n > 0) {
            if (buf_append_bounded(&c->wire_out, tmp, (size_t)n, MAX_WIRE_OUT_BYTES) != 0) {
                c->fatal_err = 1;
                c->closing = 1;
                break;
            }
        } else {
            break;
        }
    }
}

static void conn_queue_plain_out(NetConn *c, const uint8_t *data, size_t len) {
    if (len == 0 || c->fatal_err) return;
    if (c->ssl) {
        size_t off = 0;
        int retries = 0;
        while (off < len) {
            size_t chunk = len - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            ERR_clear_error();
            int n = SSL_write(c->ssl, data + off, (int)chunk);
            if (n > 0) {
                off += (size_t)n;
                drain_tls_wbio(c);
                retries = 0;
            } else {
                int err = SSL_get_error(c->ssl, n);
                drain_tls_wbio(c);
                if ((err == SSL_ERROR_WANT_WRITE || err == SSL_ERROR_WANT_READ) && retries < 16) {
                    retries++;
                    continue;
                }
                c->fatal_err = 1;
                c->closing = 1;
                break;
            }
        }
    } else {
        if (buf_append_bounded(&c->wire_out, data, len, MAX_WIRE_OUT_BYTES) != 0) {
            c->fatal_err = 1;
            c->closing = 1;
        }
    }
}

static void conn_try_flush(NetConn *c) {
    if (c->srv->external_io) return;
    while (buf_avail(&c->wire_out) > 0) {
        ssize_t n = send(c->fd, buf_ptr(&c->wire_out), buf_avail(&c->wire_out), NET_SEND_FLAGS);
        if (n > 0) {
            buf_consume(&c->wire_out, (size_t)n);
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            break;
        } else {
            c->fatal_err = 1;
            c->closing = 1;
            break;
        }
    }
    update_poll_events(c);
}

static void h2_flush(NetConn *c) {
    if (!c->h2) return;
    for (;;) {
        const uint8_t *data = NULL;
        nghttp2_ssize n = nghttp2_session_mem_send2(c->h2, &data);
        if (n < 0) {
            c->fatal_err = 1;
            c->closing = 1;
            return;
        }
        if (n == 0) break;
        conn_queue_plain_out(c, data, (size_t)n);
    }
    conn_try_flush(c);
}

static char *extract_token_val(const uint8_t *val, size_t vlen) {
    if (vlen >= 7 && strncasecmp((const char *)val, "Bearer ", 7) == 0) {
        val += 7;
        vlen -= 7;
    }
    return xstrdup_n((const char *)val, vlen);
}

/* ---- nghttp2 Callbacks ---- */

static int on_begin_headers_cb(nghttp2_session *session,
                               const nghttp2_frame *frame, void *user_data) {
    (void)session;
    NetConn *c = (NetConn *)user_data;
    if (frame->hd.type == NGHTTP2_HEADERS &&
        frame->headers.cat == NGHTTP2_HCAT_REQUEST) {
        if (!create_stream(c, frame->hd.stream_id)) {
            return NGHTTP2_ERR_CALLBACK_FAILURE;
        }
    }
    return 0;
}

static int on_header_cb(nghttp2_session *session, const nghttp2_frame *frame,
                        const uint8_t *name, size_t namelen,
                        const uint8_t *value, size_t valuelen,
                        uint8_t flags, void *user_data) {
    (void)session;
    (void)flags;
    NetConn *c = (NetConn *)user_data;
    if (frame->hd.type != NGHTTP2_HEADERS ||
        frame->headers.cat != NGHTTP2_HCAT_REQUEST) {
        return 0;
    }
    GrpcStream *s = find_stream(c, frame->hd.stream_id);
    if (!s) return 0;

    if (namelen == 5 && memcmp(name, ":path", 5) == 0) {
        if (valuelen > MAX_HTTP1_HEADER) return NGHTTP2_ERR_CALLBACK_FAILURE;
        free(s->method_path);
        s->method_path = xstrdup_n((const char *)value, valuelen);
    } else if (namelen == 7 && memcmp(name, ":method", 7) == 0) {
        if (valuelen > 64) return NGHTTP2_ERR_CALLBACK_FAILURE;
        free(s->http_method);
        s->http_method = xstrdup_n((const char *)value, valuelen);
    } else if (namelen == 12 && strncasecmp((const char *)name, "content-type", 12) == 0) {
        if (valuelen >= 16 && strncasecmp((const char *)value, "application/grpc", 16) == 0) {
            s->is_grpc = 1;
        }
    } else if ((namelen == 5 && strncasecmp((const char *)name, "token", 5) == 0) ||
               (namelen == 13 && strncasecmp((const char *)name, "authorization", 13) == 0)) {
        if (valuelen > MAX_HTTP1_HEADER) return NGHTTP2_ERR_CALLBACK_FAILURE;
        free(s->token);
        s->token = extract_token_val(value, valuelen);
    }
    return 0;
}

static void submit_grpc_error_close(NetConn *c, GrpcStream *s, uint32_t code, const char *msg) {
    char status_str[16];
    snprintf(status_str, sizeof(status_str), "%u", code);
    nghttp2_nv nva[4] = {
        { (uint8_t *)":status", (uint8_t *)"200", 7, 3, NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)"content-type", (uint8_t *)"application/grpc", 12, 16, NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)"grpc-status", (uint8_t *)status_str, 11, strlen(status_str), NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)"grpc-message", (uint8_t *)msg, 12, strlen(msg), NGHTTP2_NV_FLAG_NONE }
    };
    s->headers_sent = 1;
    s->trailers_ready = 1;
    s->trailers_submitted = 1;
    nghttp2_submit_headers(c->h2, NGHTTP2_FLAG_END_STREAM, s->stream_id, NULL, nva, 4, NULL);
    h2_flush(c);
}

static void drain_grpc_in_frames(NetConn *c, GrpcStream *s) {
    uint32_t max_frame = c->srv->max_grpc_frame;
    while (buf_avail(&s->in_buf) >= 5) {
        const uint8_t *p = buf_ptr(&s->in_buf);
        uint8_t comp = p[0];
        uint32_t msg_len = ((uint32_t)p[1] << 24) | ((uint32_t)p[2] << 16) |
                           ((uint32_t)p[3] << 8) | (uint32_t)p[4];
        if (comp != 0) {
            buf_consume(&s->in_buf, buf_avail(&s->in_buf));
            submit_grpc_error_close(c, s, 12, "grpc%20compression%20not%20supported");
            return;
        }
        if (msg_len > max_frame) {
            buf_consume(&s->in_buf, buf_avail(&s->in_buf));
            submit_grpc_error_close(c, s, 8, "grpc%20message%20exceeds%20limit");
            return;
        }
        if (buf_avail(&s->in_buf) < 5 + (size_t)msg_len) {
            return;
        }
        if (push_event(c->srv, 2, make_global_stream_id(c->id, s->stream_id),
                       s->method_path ? s->method_path : "",
                       "",
                       s->token ? s->token : "",
                       c->peer_cn ? c->peer_cn : "",
                       p + 5, msg_len) != 0) {
            c->fatal_err = 1;
            c->closing = 1;
            return;
        }
        buf_consume(&s->in_buf, 5 + (size_t)msg_len);
    }
}

static int on_data_chunk_recv_cb(nghttp2_session *session, uint8_t flags,
                                 int32_t stream_id, const uint8_t *data,
                                 size_t len, void *user_data) {
    (void)session;
    (void)flags;
    NetConn *c = (NetConn *)user_data;
    GrpcStream *s = find_stream(c, stream_id);
    if (!s) return 0;
    size_t cap = s->is_grpc ? ((size_t)c->srv->max_grpc_frame + 64u) : MAX_HTTP1_BODY;
    if (buf_append_bounded(&s->in_buf, data, len, cap) != 0) {
        if (s->is_grpc) {
            submit_grpc_error_close(c, s, 8, "grpc%20message%20exceeds%20limit");
            return 0;
        }
        return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
    if (s->is_grpc) {
        drain_grpc_in_frames(c, s);
    }
    return 0;
}

static nghttp2_ssize grpc_data_read_cb(nghttp2_session *session,
                                       int32_t stream_id, uint8_t *buf,
                                       size_t length, uint32_t *data_flags,
                                       nghttp2_data_source *source,
                                       void *user_data);

static int on_frame_recv_cb(nghttp2_session *session,
                            const nghttp2_frame *frame, void *user_data) {
    (void)session;
    NetConn *c = (NetConn *)user_data;
    if ((frame->hd.type == NGHTTP2_HEADERS && frame->headers.cat == NGHTTP2_HCAT_REQUEST &&
         (frame->hd.flags & NGHTTP2_FLAG_END_STREAM)) ||
        (frame->hd.type == NGHTTP2_DATA && (frame->hd.flags & NGHTTP2_FLAG_END_STREAM))) {
        GrpcStream *s = find_stream(c, frame->hd.stream_id);
        if (s && !s->is_grpc && s->method_path) {
            uint64_t tagged_id = (1ULL << 63) | make_global_stream_id(c->id, s->stream_id);
            const char *m = s->http_method ? s->http_method : "GET";
            if (push_event(c->srv, 1, tagged_id, m, s->method_path,
                           s->token ? s->token : "",
                           c->peer_cn ? c->peer_cn : "",
                           buf_ptr(&s->in_buf), buf_avail(&s->in_buf)) != 0) {
                return NGHTTP2_ERR_CALLBACK_FAILURE;
            }
            buf_consume(&s->in_buf, buf_avail(&s->in_buf));
        }
    }
    return 0;
}

static int on_stream_close_cb(nghttp2_session *session, int32_t stream_id,
                              uint32_t error_code, void *user_data) {
    (void)session;
    (void)error_code;
    NetConn *c = (NetConn *)user_data;
    (void)push_event(c->srv, 3, make_global_stream_id(c->id, stream_id),
                     "", "", "", "", NULL, 0);
    remove_stream(c, stream_id);
    return 0;
}

static char *grpc_percent_encode(const char *src) {
    if (!src) return xstrdup("");
    size_t len = strlen(src);
    char *out = (char *)malloc(len * 3 + 1);
    if (!out) return NULL;
    static const char hex[] = "0123456789ABCDEF";
    size_t j = 0;
    for (size_t i = 0; i < len; i++) {
        unsigned char ch = (unsigned char)src[i];
        if (ch >= 0x20 && ch <= 0x7e && ch != '%') {
            out[j++] = (char)ch;
        } else {
            out[j++] = '%';
            out[j++] = hex[(ch >> 4) & 0x0f];
            out[j++] = hex[ch & 0x0f];
        }
    }
    out[j] = '\0';
    return out;
}

static void submit_grpc_trailers(nghttp2_session *session, GrpcStream *s) {
    if (s->trailers_submitted) return;
    s->trailers_submitted = 1;
    char status_buf[16];
    snprintf(status_buf, sizeof(status_buf), "%u", s->grpc_status);
    char *enc_msg = (s->grpc_message && s->grpc_message[0] != '\0')
                        ? grpc_percent_encode(s->grpc_message)
                        : NULL;

    nghttp2_nv trailers[2];
    size_t n = 0;
    trailers[n].name = (uint8_t *)"grpc-status";
    trailers[n].namelen = 11;
    trailers[n].value = (uint8_t *)status_buf;
    trailers[n].valuelen = strlen(status_buf);
    trailers[n].flags = NGHTTP2_NV_FLAG_NONE;
    n++;

    if (enc_msg && enc_msg[0] != '\0') {
        trailers[n].name = (uint8_t *)"grpc-message";
        trailers[n].namelen = 12;
        trailers[n].value = (uint8_t *)enc_msg;
        trailers[n].valuelen = strlen(enc_msg);
        trailers[n].flags = NGHTTP2_NV_FLAG_NONE;
        n++;
    }
    nghttp2_submit_trailer(session, s->stream_id, trailers, n);
    free(enc_msg);
}

static nghttp2_ssize grpc_data_read_cb(nghttp2_session *session,
                                       int32_t stream_id, uint8_t *buf,
                                       size_t length, uint32_t *data_flags,
                                       nghttp2_data_source *source,
                                       void *user_data) {
    (void)source;
    NetConn *c = (NetConn *)user_data;
    GrpcStream *s = find_stream(c, stream_id);
    if (!s) {
        *data_flags |= NGHTTP2_DATA_FLAG_EOF;
        return 0;
    }
    size_t avail = buf_avail(&s->out_buf);
    if (avail > 0) {
        size_t take = avail < length ? avail : length;
        memcpy(buf, buf_ptr(&s->out_buf), take);
        buf_consume(&s->out_buf, take);
        if (buf_avail(&s->out_buf) == 0 && s->trailers_ready) {
            if (s->trailers_submitted) {
                *data_flags |= NGHTTP2_DATA_FLAG_EOF;
            } else {
                *data_flags |= NGHTTP2_DATA_FLAG_EOF | NGHTTP2_DATA_FLAG_NO_END_STREAM;
                submit_grpc_trailers(session, s);
            }
        }
        return (nghttp2_ssize)take;
    }
    if (s->trailers_ready) {
        if (s->trailers_submitted) {
            *data_flags |= NGHTTP2_DATA_FLAG_EOF;
        } else {
            *data_flags |= NGHTTP2_DATA_FLAG_EOF | NGHTTP2_DATA_FLAG_NO_END_STREAM;
            submit_grpc_trailers(session, s);
        }
        return 0;
    }
    return NGHTTP2_ERR_DEFERRED;
}

static int init_h2_session(NetConn *c) {
    if (c->h2) return 0;
    nghttp2_session_callbacks *cbs = NULL;
    if (nghttp2_session_callbacks_new(&cbs) != 0) return -1;
    nghttp2_session_callbacks_set_on_begin_headers_callback(cbs, on_begin_headers_cb);
    nghttp2_session_callbacks_set_on_header_callback(cbs, on_header_cb);
    nghttp2_session_callbacks_set_on_data_chunk_recv_callback(cbs, on_data_chunk_recv_cb);
    nghttp2_session_callbacks_set_on_frame_recv_callback(cbs, on_frame_recv_cb);
    nghttp2_session_callbacks_set_on_stream_close_callback(cbs, on_stream_close_cb);

    int rv = nghttp2_session_server_new(&c->h2, cbs, c);
    nghttp2_session_callbacks_del(cbs);
    if (rv != 0) return -1;

    nghttp2_settings_entry iv[2] = {
        { NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS, 256 },
        { NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE, 1048576 }
    };
    nghttp2_submit_settings(c->h2, NGHTTP2_FLAG_NONE, iv, 2);
    h2_flush(c);
    return 0;
}

/* ---- Hardened HTTP/1.1 Incremental Parser ---- */

static void send_http1_error_close(NetConn *c, const char *resp) {
    conn_queue_plain_out(c, (const uint8_t *)resp, strlen(resp));
    c->fatal_err = 1;
    c->closing = 1;
    conn_try_flush(c);
}

static int try_parse_http1(NetConn *c) {
    size_t avail = buf_avail(&c->plain_in);
    const uint8_t *p = buf_ptr(&c->plain_in);
    size_t hdr_end = 0;
    int found = 0;
    for (size_t i = 0; i + 4 <= avail; i++) {
        if (p[i] == '\r' && p[i + 1] == '\n' && p[i + 2] == '\r' && p[i + 3] == '\n') {
            hdr_end = i;
            found = 1;
            break;
        }
    }
    if (!found) {
        if (avail > MAX_HTTP1_HEADER) {
            send_http1_error_close(c,
                "HTTP/1.1 431 Request Header Fields Too Large\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        }
        return 0;
    }
    if (hdr_end > MAX_HTTP1_HEADER) {
        send_http1_error_close(c,
            "HTTP/1.1 431 Request Header Fields Too Large\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        return 0;
    }

    char *hdr = xstrdup_n((const char *)p, hdr_end);
    if (!hdr) {
        c->fatal_err = 1;
        c->closing = 1;
        return 0;
    }

    char *line_end = strstr(hdr, "\r\n");
    size_t first_len = line_end ? (size_t)(line_end - hdr) : strlen(hdr);
    char *req_line = xstrdup_n(hdr, first_len);
    if (!req_line) {
        free(hdr);
        c->fatal_err = 1;
        c->closing = 1;
        return 0;
    }
    char *sp1 = strchr(req_line, ' ');
    char *sp2 = sp1 ? strchr(sp1 + 1, ' ') : NULL;
    if (!sp1 || !sp2) {
        free(req_line);
        free(hdr);
        send_http1_error_close(c,
            "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        return 0;
    }
    /* Preserve full target including optional ?query consistently with HTTP/2 :path. */
    char *method = xstrdup_n(req_line, (size_t)(sp1 - req_line));
    char *raw_path = xstrdup_n(sp1 + 1, (size_t)(sp2 - (sp1 + 1)));
    free(req_line);
    if (!method || !raw_path) {
        free(method);
        free(raw_path);
        free(hdr);
        c->fatal_err = 1;
        c->closing = 1;
        return 0;
    }

    size_t content_len = 0;
    int has_content_len = 0;
    int is_chunked = 0;
    int unsupported_te = 0;
    int bad_headers = 0;
    char *token = NULL;
    char *cur = line_end ? line_end + 2 : hdr + strlen(hdr);
    while (*cur) {
        char *next = strstr(cur, "\r\n");
        size_t llen = next ? (size_t)(next - cur) : strlen(cur);
        char *colon = (char *)memchr(cur, ':', llen);
        if (colon) {
            size_t nlen = (size_t)(colon - cur);
            const char *v = colon + 1;
            size_t vlen = llen - nlen - 1;
            while (vlen > 0 && (*v == ' ' || *v == '\t')) { v++; vlen--; }
            while (vlen > 0 && (v[vlen - 1] == ' ' || v[vlen - 1] == '\t')) { vlen--; }
            if (nlen == 14 && strncasecmp(cur, "content-length", 14) == 0) {
                uint64_t cl = 0;
                if (parse_u64_dec(v, vlen, &cl) != 0) {
                    bad_headers = 1;
                } else if (has_content_len && content_len != (size_t)cl) {
                    bad_headers = 1;
                } else {
                    content_len = (size_t)cl;
                    has_content_len = 1;
                }
            } else if (nlen == 17 && strncasecmp(cur, "transfer-encoding", 17) == 0) {
                if (vlen == 7 && strncasecmp(v, "chunked", 7) == 0) {
                    is_chunked = 1;
                } else {
                    unsupported_te = 1;
                }
            } else if ((nlen == 13 && strncasecmp(cur, "authorization", 13) == 0) ||
                       (nlen == 5 && strncasecmp(cur, "token", 5) == 0)) {
                free(token);
                token = extract_token_val((const uint8_t *)v, vlen);
            }
        }
        if (!next) break;
        cur = next + 2;
    }
    free(hdr);

    if (unsupported_te) {
        free(method);
        free(raw_path);
        free(token);
        send_http1_error_close(c,
            "HTTP/1.1 501 Not Implemented\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        return 0;
    }

    /* Reject HTTP/1.1 request smuggling (conflicting CL or TE + CL). */
    if (bad_headers || (is_chunked && has_content_len)) {
        free(method);
        free(raw_path);
        free(token);
        send_http1_error_close(c,
            "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        return 0;
    }

    if (is_chunked) {
        size_t pos = hdr_end + 4;
        ByteBuf decoded;
        buf_init(&decoded);
        int done = 0;
        while (pos < avail) {
            const uint8_t *eol = NULL;
            for (size_t i = pos; i + 2 <= avail; i++) {
                if (p[i] == '\r' && p[i + 1] == '\n') { eol = p + i; break; }
            }
            if (!eol) { buf_free(&decoded); free(method); free(raw_path); free(token); return 0; }
            size_t sz_len = (size_t)(eol - (p + pos));
            uint64_t parsed_sz = 0;
            if (parse_u64_hex_chunk((const char *)(p + pos), sz_len, &parsed_sz) != 0) {
                buf_free(&decoded); free(method); free(raw_path); free(token);
                send_http1_error_close(c,
                    "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                return 0;
            }
            size_t chunk_sz = (size_t)parsed_sz;
            pos = (size_t)(eol - p) + 2;
            if (chunk_sz == 0) {
                /* Consume optional chunk trailers until terminating empty CRLF line. */
                for (;;) {
                    if (avail - pos < 2) {
                        buf_free(&decoded); free(method); free(raw_path); free(token);
                        return 0;
                    }
                    if (p[pos] == '\r' && p[pos + 1] == '\n') {
                        pos += 2;
                        done = 1;
                        break;
                    }
                    const uint8_t *teol = NULL;
                    for (size_t i = pos; i + 2 <= avail; i++) {
                        if (p[i] == '\r' && p[i + 1] == '\n') { teol = p + i; break; }
                    }
                    if (!teol) {
                        if (avail - pos > MAX_HTTP1_HEADER) {
                            buf_free(&decoded); free(method); free(raw_path); free(token);
                            send_http1_error_close(c,
                                "HTTP/1.1 431 Request Header Fields Too Large\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                        } else {
                            buf_free(&decoded); free(method); free(raw_path); free(token);
                        }
                        return 0;
                    }
                    pos = (size_t)(teol - p) + 2;
                }
                break;
            }
            if (chunk_sz > MAX_HTTP1_BODY || decoded.len > MAX_HTTP1_BODY - chunk_sz) {
                buf_free(&decoded); free(method); free(raw_path); free(token);
                send_http1_error_close(c,
                    "HTTP/1.1 413 Payload Too Large\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                return 0;
            }
            if (avail - pos < chunk_sz || avail - pos - chunk_sz < 2) {
                buf_free(&decoded); free(method); free(raw_path); free(token); return 0;
            }
            /* Strictly verify CRLF terminator after chunk payload. */
            if (p[pos + chunk_sz] != '\r' || p[pos + chunk_sz + 1] != '\n') {
                buf_free(&decoded); free(method); free(raw_path); free(token);
                send_http1_error_close(c,
                    "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                return 0;
            }
            if (buf_append_bounded(&decoded, p + pos, chunk_sz, MAX_HTTP1_BODY) != 0) {
                buf_free(&decoded); free(method); free(raw_path); free(token);
                c->fatal_err = 1;
                c->closing = 1;
                return 0;
            }
            pos += chunk_sz + 2;
        }
        if (!done) { buf_free(&decoded); free(method); free(raw_path); free(token); return 0; }
        int rc = push_event(c->srv, 1, c->id, method, raw_path,
                            token ? token : "", c->peer_cn ? c->peer_cn : "",
                            buf_ptr(&decoded), buf_avail(&decoded));
        buf_free(&decoded);
        free(method);
        free(raw_path);
        free(token);
        if (rc != 0) {
            c->fatal_err = 1;
            c->closing = 1;
            return 0;
        }
        c->pending_events++;
        buf_consume(&c->plain_in, pos);
        return 1;
    }

    if (content_len > MAX_HTTP1_BODY) {
        free(method);
        free(raw_path);
        free(token);
        send_http1_error_close(c,
            "HTTP/1.1 413 Payload Too Large\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
        return 0;
    }
    size_t total = hdr_end + 4 + content_len;
    if (avail < total) {
        free(method);
        free(raw_path);
        free(token);
        return 0;
    }

    int rc = push_event(c->srv, 1, c->id, method, raw_path,
                        token ? token : "", c->peer_cn ? c->peer_cn : "",
                        p + hdr_end + 4, content_len);
    free(method);
    free(raw_path);
    free(token);
    if (rc != 0) {
        c->fatal_err = 1;
        c->closing = 1;
        return 0;
    }
    c->pending_events++;
    buf_consume(&c->plain_in, total);
    return 1;
}

static void process_plaintext_in(NetConn *c) {
    if (c->fatal_err) return;
    if (c->proto == PROTO_DETECT) {
        size_t avail = buf_avail(&c->plain_in);
        if (avail == 0) return;
        const uint8_t *p = buf_ptr(&c->plain_in);
        size_t cmp_len = avail < HTTP2_PREFACE_LEN ? avail : HTTP2_PREFACE_LEN;
        if (memcmp(p, HTTP2_PREFACE, cmp_len) == 0) {
            if (avail < HTTP2_PREFACE_LEN) return;
            c->proto = PROTO_H2;
            if (init_h2_session(c) != 0) {
                c->fatal_err = 1;
                c->closing = 1;
                return;
            }
        } else {
            c->proto = PROTO_HTTP1;
        }
    }

    if (c->proto == PROTO_H2) {
        size_t avail = buf_avail(&c->plain_in);
        if (avail > 0) {
            nghttp2_ssize rv = nghttp2_session_mem_recv2(
                c->h2, buf_ptr(&c->plain_in), avail);
            if (rv < 0) {
                c->fatal_err = 1;
                c->closing = 1;
                return;
            }
            buf_consume(&c->plain_in, (size_t)rv);
            h2_flush(c);
        }
    } else if (c->proto == PROTO_HTTP1) {
        /* Drain all complete HTTP/1.1 requests even when c->closing == 1 due to
         * clean peer close_notify/EOF, stopping only on fatal errors or incomplete data. */
        while (!c->fatal_err && try_parse_http1(c)) {}
    }
}

static void extract_peer_cn(NetConn *c) {
    if (!c->ssl) return;
    X509 *cert = SSL_get1_peer_certificate(c->ssl);
    if (!cert) return;
    X509_NAME *subj = X509_get_subject_name(cert);
    if (subj) {
        char cn_buf[256];
        int len = X509_NAME_get_text_by_NID(subj, NID_commonName, cn_buf, (int)sizeof(cn_buf));
        if (len > 0) {
            size_t copy_len = ((size_t)len < sizeof(cn_buf) - 1) ? (size_t)len : (sizeof(cn_buf) - 1);
            free(c->peer_cn);
            c->peer_cn = xstrdup_n(cn_buf, copy_len);
        }
    }
    X509_free(cert);
}

static void conn_feed_wire_bytes(NetConn *c, const uint8_t *buf, size_t n) {
    if (n == 0 || c->fatal_err) return;
    if (c->ssl) {
        uint8_t tmp[16384];
        size_t off = 0;
        while (off < n) {
            size_t chunk = n - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            int wn = BIO_write(c->rbio, buf + off, (int)chunk);
            if (wn <= 0) {
                c->fatal_err = 1;
                c->closing = 1;
                return;
            }
            off += (size_t)wn;
        }
        if (!c->tls_done) {
            ERR_clear_error();
            int rv = SSL_accept(c->ssl);
            drain_tls_wbio(c);
            conn_try_flush(c);
            if (rv == 1) {
                c->tls_done = 1;
                extract_peer_cn(c);
                const unsigned char *alpn = NULL;
                unsigned int alpn_len = 0;
                SSL_get0_alpn_selected(c->ssl, &alpn, &alpn_len);
                if (alpn && alpn_len == 2 && memcmp(alpn, "h2", 2) == 0) {
                    c->proto = PROTO_H2;
                    if (init_h2_session(c) != 0) {
                        c->fatal_err = 1;
                        c->closing = 1;
                        return;
                    }
                } else {
                    c->proto = PROTO_DETECT;
                }
            } else {
                int err = SSL_get_error(c->ssl, rv);
                if (err != SSL_ERROR_WANT_READ && err != SSL_ERROR_WANT_WRITE) {
                    ERR_clear_error();
                    c->fatal_err = 1;
                    c->closing = 1;
                    return;
                }
            }
        }
        if (c->tls_done) {
            for (;;) {
                ERR_clear_error();
                int rn = SSL_read(c->ssl, tmp, (int)sizeof(tmp));
                if (rn > 0) {
                    if (buf_append_bounded(&c->plain_in, tmp, (size_t)rn, MAX_PLAIN_IN_BYTES) != 0) {
                        c->fatal_err = 1;
                        c->closing = 1;
                        break;
                    }
                } else {
                    int err = SSL_get_error(c->ssl, rn);
                    drain_tls_wbio(c);
                    conn_try_flush(c);
                    if (err == SSL_ERROR_ZERO_RETURN) {
                        /* Clean TLS close_notify: still process any decrypted bytes in plain_in. */
                        c->closing = 1;
                    } else if (err != SSL_ERROR_WANT_READ && err != SSL_ERROR_WANT_WRITE) {
                        ERR_clear_error();
                        c->fatal_err = 1;
                        c->closing = 1;
                    }
                    break;
                }
            }
            drain_tls_wbio(c);
            conn_try_flush(c);
            if (!c->fatal_err && buf_avail(&c->plain_in) > 0) {
                process_plaintext_in(c);
            }
        }
    } else {
        if (buf_append_bounded(&c->plain_in, buf, n, MAX_PLAIN_IN_BYTES) != 0) {
            c->fatal_err = 1;
            c->closing = 1;
            return;
        }
        process_plaintext_in(c);
    }
}

static void handle_conn_readable(NetConn *c) {
    uint8_t tmp[16384];
    for (;;) {
        ssize_t n = recv(c->fd, tmp, sizeof(tmp), 0);
        if (n > 0) {
            conn_feed_wire_bytes(c, tmp, (size_t)n);
            if (c->fatal_err) break;
        } else if (n == 0) {
            c->closing = 1;
            break;
        } else if (errno == EINTR) {
            continue;
        } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
            break;
        } else {
            c->fatal_err = 1;
            c->closing = 1;
            break;
        }
    }
}

static void close_conn(NetServer *srv, NetConn *c) {
    while (c->streams) {
        GrpcStream *s = c->streams;
        c->streams = s->next;
        (void)push_event(srv, 3, make_global_stream_id(c->id, s->stream_id),
                         "", "", "", "", NULL, 0);
        free_stream(s);
    }
    if (c->h2) nghttp2_session_del(c->h2);
    if (c->ssl) SSL_free(c->ssl);
    free(c->peer_cn);
    buf_free(&c->wire_out);
    buf_free(&c->plain_in);
    if (!srv->external_io) {
#ifdef NET_USE_EPOLL
        if (srv->ev_fd >= 0 && c->fd >= 0) {
            epoll_ctl(srv->ev_fd, EPOLL_CTL_DEL, c->fd, NULL);
        }
#endif
        if (c->fd >= 0) close(c->fd);
    }

    NetConn **pp = &srv->conns;
    while (*pp) {
        if (*pp == c) {
            *pp = c->next;
            if (srv->active_conns > 0) srv->active_conns--;
            break;
        }
        pp = &(*pp)->next;
    }
    free(c);
}

static void server_teardown(NetServer *srv) {
    if (!srv || srv->closed) return;
    srv->closed = 1;
    while (srv->conns) {
        close_conn(srv, srv->conns);
    }
    event_free_fields(&srv->current_ev);
    while (srv->ev_head) {
        EventNode *n = srv->ev_head;
        srv->ev_head = n->next;
        event_free_fields(n);
        free(n);
    }
    srv->ev_tail = NULL;
    srv->ev_count = 0;

    /* Unregister & restore signal handler BEFORE closing sig_pipe[1]. */
    if (srv->sig_slot >= 0) {
        unregister_sig_wake_fd(srv->sig_slot);
        srv->sig_slot = -1;
    }
    if (srv->sig_pipe[1] >= 0) {
        close(srv->sig_pipe[1]);
        srv->sig_pipe[1] = -1;
    }
    if (srv->sig_pipe[0] >= 0) {
        close(srv->sig_pipe[0]);
        srv->sig_pipe[0] = -1;
    }
    if (srv->ev_fd >= 0) {
        close(srv->ev_fd);
        srv->ev_fd = -1;
    }
    if (srv->listen_fd >= 0) {
        close(srv->listen_fd);
        srv->listen_fd = -1;
    }
    if (srv->is_unix && srv->unix_path) {
        unlink(srv->unix_path);
    }
    free(srv->unix_path);
    srv->unix_path = NULL;
    if (srv->ssl_ctx) {
        SSL_CTX_free(srv->ssl_ctx);
        srv->ssl_ctx = NULL;
    }
}

static void accept_clients(NetServer *srv) {
    for (;;) {
        int fd = accept(srv->listen_fd, NULL, NULL);
        if (fd < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (srv->active_conns >= srv->max_conns) {
            close(fd);
            continue;
        }
        if (set_nonblocking_cloexec(fd) < 0) {
            close(fd);
            continue;
        }
        int one = 1;
#ifdef SO_NOSIGPIPE
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        if (!srv->is_unix) {
            setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        }
        NetConn *c = (NetConn *)calloc(1, sizeof(NetConn));
        if (!c) {
            close(fd);
            continue;
        }
        c->id = srv->next_conn_id++;
        c->fd = fd;
        c->srv = srv;
        c->proto = PROTO_DETECT;
        buf_init(&c->wire_out);
        buf_init(&c->plain_in);

        if (srv->ssl_ctx) {
            c->ssl = SSL_new(srv->ssl_ctx);
            c->rbio = BIO_new(BIO_s_mem());
            c->wbio = BIO_new(BIO_s_mem());
            if (!c->ssl || !c->rbio || !c->wbio) {
                if (c->ssl) SSL_free(c->ssl);
                else {
                    if (c->rbio) BIO_free(c->rbio);
                    if (c->wbio) BIO_free(c->wbio);
                }
                close(fd);
                free(c);
                continue;
            }
            SSL_set_bio(c->ssl, c->rbio, c->wbio);
            SSL_set_accept_state(c->ssl);
        }

#ifdef NET_USE_KQUEUE
        struct kevent ev;
        EV_SET(&ev, fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, c);
        if (kevent(srv->ev_fd, &ev, 1, NULL, 0, NULL) < 0) {
            if (c->ssl) SSL_free(c->ssl);
            close(fd);
            free(c);
            continue;
        }
#elif defined(NET_USE_EPOLL)
        struct epoll_event ev;
        memset(&ev, 0, sizeof(ev));
        ev.events = EPOLLIN;
        ev.data.ptr = c;
        if (epoll_ctl(srv->ev_fd, EPOLL_CTL_ADD, fd, &ev) < 0) {
            if (c->ssl) SSL_free(c->ssl);
            close(fd);
            free(c);
            continue;
        }
#endif
        c->next = srv->conns;
        srv->conns = c;
        srv->active_conns++;
    }
}

/* OpenSSL ALPN callback: prefer "h2", fallback to "http/1.1" */
static int alpn_select_cb(SSL *ssl, const unsigned char **out,
                          unsigned char *outlen, const unsigned char *in,
                          unsigned int inlen, void *arg) {
    (void)ssl;
    (void)arg;
    static const unsigned char server_protos[] = {
        2, 'h', '2',
        8, 'h', 't', 't', 'p', '/', '1', '.', '1'
    };
    if (SSL_select_next_proto((unsigned char **)out, outlen,
                              server_protos, sizeof(server_protos),
                              in, inlen) == OPENSSL_NPN_NEGOTIATED) {
        return SSL_TLSEXT_ERR_OK;
    }
    return SSL_TLSEXT_ERR_NOACK;
}

static SSL_CTX *create_ssl_ctx(const char *cert_file, const char *key_file,
                               const char *ca_file, int client_cert_auth,
                               int min_tls13) {
    if (client_cert_auth && (!ca_file || ca_file[0] == '\0')) {
        return NULL;
    }
    SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
    if (!ctx) return NULL;
    SSL_CTX_set_min_proto_version(ctx, min_tls13 ? TLS1_3_VERSION : TLS1_2_VERSION);
    if (SSL_CTX_use_certificate_chain_file(ctx, cert_file) != 1 ||
        SSL_CTX_use_PrivateKey_file(ctx, key_file, SSL_FILETYPE_PEM) != 1 ||
        SSL_CTX_check_private_key(ctx) != 1) {
        SSL_CTX_free(ctx);
        return NULL;
    }
    SSL_CTX_set_alpn_select_cb(ctx, alpn_select_cb, NULL);
    if (ca_file && ca_file[0] != '\0') {
        if (SSL_CTX_load_verify_locations(ctx, ca_file, NULL) != 1) {
            SSL_CTX_free(ctx);
            return NULL;
        }
    }
    if (client_cert_auth) {
        SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, NULL);
    }
    return ctx;
}

/* ---- Lean External Class ---- */

static lean_external_class *g_net_server_class = NULL;
static pthread_once_t g_net_server_once = PTHREAD_ONCE_INIT;

static void net_server_finalizer(void *ptr) {
    NetServer *srv = (NetServer *)ptr;
    if (!srv) return;
    server_teardown(srv);
    free(srv);
}

static void net_server_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_net_server_class(void) {
    g_net_server_class = lean_register_external_class(net_server_finalizer, net_server_foreach);
}

static lean_external_class *get_net_server_class(void) {
    pthread_once(&g_net_server_once, init_net_server_class);
    return g_net_server_class;
}

static NetServer *unwrap_server(b_lean_obj_arg obj) {
    NetServer *srv = (NetServer *)lean_get_external_data(obj);
    if (!srv || srv->closed) return NULL;
    return srv;
}

static uint32_t clamp_max_grpc_frame(uint32_t v) {
    if (v == 0) return DEFAULT_MAX_GRPC_FRAME;
    if (v > MAX_ALLOWED_GRPC_FRAME) return MAX_ALLOWED_GRPC_FRAME;
    return v;
}

static uint32_t clamp_max_conns(uint32_t v) {
    if (v == 0) return DEFAULT_MAX_CONNS;
    if (v > 65536u) return 65536u;
    return v;
}

static uint8_t pop_event(NetServer *srv) {
    event_free_fields(&srv->current_ev);
    if (!srv->ev_head) return 0;
    EventNode *node = srv->ev_head;
    srv->ev_head = node->next;
    if (!srv->ev_head) srv->ev_tail = NULL;
    if (srv->ev_count > 0) srv->ev_count--;
    srv->current_ev = *node;
    srv->current_ev.next = NULL;
    free(node);
    return srv->current_ev.kind;
}

/* ---- Lean FFI Exports ---- */

LEAN_EXPORT lean_obj_res lean_net_transport_start(b_lean_obj_arg host_obj,
                                                  uint16_t port,
                                                  b_lean_obj_arg unix_path_obj,
                                                  b_lean_obj_arg cert_obj,
                                                  b_lean_obj_arg key_obj,
                                                  b_lean_obj_arg ca_obj,
                                                  uint8_t client_cert_auth,
                                                  uint8_t min_tls13,
                                                  uint32_t max_conns,
                                                  uint32_t max_grpc_frame,
                                                  lean_obj_arg world) {
    (void)world;
    ignore_sigpipe_once();

    const char *host = lean_string_cstr(host_obj);
    const char *unix_path = lean_string_cstr(unix_path_obj);
    const char *cert = lean_string_cstr(cert_obj);
    const char *key = lean_string_cstr(key_obj);
    const char *ca = lean_string_cstr(ca_obj);

    NetServer *srv = (NetServer *)calloc(1, sizeof(NetServer));
    if (!srv) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory")));
    }
    srv->listen_fd = -1;
    srv->ev_fd = -1;
    srv->sig_pipe[0] = -1;
    srv->sig_pipe[1] = -1;
    srv->sig_slot = -1;
    srv->next_conn_id = 1;
    srv->client_cert_auth = client_cert_auth ? 1 : 0;
    srv->max_conns = clamp_max_conns(max_conns);
    srv->max_grpc_frame = clamp_max_grpc_frame(max_grpc_frame);

    if (cert[0] != '\0' && key[0] != '\0') {
        srv->ssl_ctx = create_ssl_ctx(cert, key, ca, srv->client_cert_auth, min_tls13 ? 1 : 0);
        if (!srv->ssl_ctx) {
            free(srv);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("failed to initialize OpenSSL TLS context")));
        }
    }

    if (pipe(srv->sig_pipe) != 0) goto fail_errno;
    if (set_nonblocking_cloexec(srv->sig_pipe[0]) < 0 ||
        set_nonblocking_cloexec(srv->sig_pipe[1]) < 0) {
        goto fail_errno;
    }

    int fd = -1;
    if (unix_path[0] != '\0') {
        struct sockaddr_un addr;
        if (strlen(unix_path) >= sizeof(addr.sun_path)) {
            server_teardown(srv);
            free(srv);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("unix socket path too long")));
        }
        srv->is_unix = 1;
        srv->unix_path = xstrdup(unix_path);
        unlink(unix_path);
        fd = socket(AF_UNIX, SOCK_STREAM, 0);
        if (fd < 0) goto fail_errno;
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        strncpy(addr.sun_path, unix_path, sizeof(addr.sun_path) - 1);
        if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
            int err = errno;
            close(fd);
            errno = err;
            goto fail_errno;
        }
    } else {
        char norm_host[256];
        strip_ipv6_brackets(host, norm_host, sizeof(norm_host));
        struct sockaddr_storage bind_ss;
        socklen_t bind_len = 0;
        memset(&bind_ss, 0, sizeof(bind_ss));
        int is_v6_any = 0;

        if (norm_host[0] == '\0' || strcmp(norm_host, "0.0.0.0") == 0) {
            struct sockaddr_in *sin = (struct sockaddr_in *)&bind_ss;
            sin->sin_family = AF_INET;
            sin->sin_port = htons(port);
            sin->sin_addr.s_addr = htonl(INADDR_ANY);
            bind_len = sizeof(*sin);
        } else if (strcmp(norm_host, "localhost") == 0) {
            struct sockaddr_in *sin = (struct sockaddr_in *)&bind_ss;
            sin->sin_family = AF_INET;
            sin->sin_port = htons(port);
            sin->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            bind_len = sizeof(*sin);
        } else {
            struct in_addr v4;
            struct in6_addr v6;
            if (inet_pton(AF_INET, norm_host, &v4) == 1) {
                struct sockaddr_in *sin = (struct sockaddr_in *)&bind_ss;
                sin->sin_family = AF_INET;
                sin->sin_port = htons(port);
                sin->sin_addr = v4;
                bind_len = sizeof(*sin);
            } else if (inet_pton(AF_INET6, norm_host, &v6) == 1) {
                struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)&bind_ss;
                sin6->sin6_family = AF_INET6;
                sin6->sin6_port = htons(port);
                sin6->sin6_addr = v6;
                bind_len = sizeof(*sin6);
                if (strcmp(norm_host, "::") == 0) is_v6_any = 1;
            } else {
                char port_str[16];
                snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);
                struct addrinfo hints;
                memset(&hints, 0, sizeof(hints));
                hints.ai_family = AF_UNSPEC;
                hints.ai_socktype = SOCK_STREAM;
                struct addrinfo *res = NULL;
                int resolved = 0;
                if (getaddrinfo(norm_host, port_str, &hints, &res) == 0 && res) {
                    for (struct addrinfo *ai = res; ai; ai = ai->ai_next) {
                        if ((size_t)ai->ai_addrlen <= sizeof(bind_ss)) {
                            memcpy(&bind_ss, ai->ai_addr, ai->ai_addrlen);
                            bind_len = (socklen_t)ai->ai_addrlen;
                            resolved = 1;
                            break;
                        }
                    }
                    freeaddrinfo(res);
                }
                if (!resolved) {
                    server_teardown(srv);
                    free(srv);
                    return lean_io_result_mk_error(
                        lean_mk_io_user_error(lean_mk_string("invalid bind host (expected IPv4, IPv6, or resolvable hostname)")));
                }
            }
        }

        int one = 1;
        fd = socket(bind_ss.ss_family, SOCK_STREAM, 0);
        if (fd < 0) goto fail_errno;
        setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        if (bind_ss.ss_family == AF_INET6 && is_v6_any) {
            int zero = 0;
            setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &zero, sizeof(zero));
        }
        if (bind(fd, (struct sockaddr *)&bind_ss, bind_len) < 0) {
            int err = errno;
            close(fd);
            errno = err;
            goto fail_errno;
        }
        struct sockaddr_storage bound_ss;
        socklen_t blen = sizeof(bound_ss);
        if (getsockname(fd, (struct sockaddr *)&bound_ss, &blen) == 0) {
            if (bound_ss.ss_family == AF_INET) {
                srv->bound_port = ntohs(((struct sockaddr_in *)&bound_ss)->sin_port);
            } else if (bound_ss.ss_family == AF_INET6) {
                srv->bound_port = ntohs(((struct sockaddr_in6 *)&bound_ss)->sin6_port);
            } else {
                srv->bound_port = port;
            }
        } else {
            srv->bound_port = port;
        }
    }

    if (listen(fd, 256) < 0) {
        int err = errno;
        close(fd);
        errno = err;
        goto fail_errno;
    }
    if (set_nonblocking_cloexec(fd) < 0) {
        int err = errno;
        close(fd);
        errno = err;
        goto fail_errno;
    }
    srv->listen_fd = fd;

#ifdef NET_USE_KQUEUE
    srv->ev_fd = kqueue();
    if (srv->ev_fd < 0) goto fail_errno;
    struct kevent evs[2];
    EV_SET(&evs[0], srv->listen_fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, NULL);
    EV_SET(&evs[1], srv->sig_pipe[0], EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, SIG_WAKEUP_SENTINEL);
    if (kevent(srv->ev_fd, evs, 2, NULL, 0, NULL) < 0) goto fail_errno;
#elif defined(NET_USE_EPOLL)
    srv->ev_fd = epoll_create1(EPOLL_CLOEXEC);
    if (srv->ev_fd < 0) goto fail_errno;
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    ev.data.ptr = NULL;
    if (epoll_ctl(srv->ev_fd, EPOLL_CTL_ADD, srv->listen_fd, &ev) < 0) goto fail_errno;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    ev.data.ptr = SIG_WAKEUP_SENTINEL;
    if (epoll_ctl(srv->ev_fd, EPOLL_CTL_ADD, srv->sig_pipe[0], &ev) < 0) goto fail_errno;
#endif

    srv->sig_slot = register_sig_wake_fd(srv->sig_pipe[1]);
    return lean_io_result_mk_ok(lean_alloc_external(get_net_server_class(), srv));

fail_errno: {
    int err = errno;
    server_teardown(srv);
    free(srv);
    return lean_io_result_mk_error(lean_decode_io_error(err, lean_mk_string("net_transport_start")));
}
}

LEAN_EXPORT lean_obj_res lean_net_transport_start_sansio(b_lean_obj_arg cert_obj,
                                                         b_lean_obj_arg key_obj,
                                                         b_lean_obj_arg ca_obj,
                                                         uint8_t client_cert_auth,
                                                         uint8_t min_tls13,
                                                         uint32_t max_conns,
                                                         uint32_t max_grpc_frame,
                                                         lean_obj_arg world) {
    (void)world;
    ignore_sigpipe_once();

    const char *cert = lean_string_cstr(cert_obj);
    const char *key = lean_string_cstr(key_obj);
    const char *ca = lean_string_cstr(ca_obj);

    NetServer *srv = (NetServer *)calloc(1, sizeof(NetServer));
    if (!srv) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory")));
    }
    srv->listen_fd = -1;
    srv->ev_fd = -1;
    srv->sig_pipe[0] = -1;
    srv->sig_pipe[1] = -1;
    srv->sig_slot = -1;
    srv->external_io = 1;
    srv->next_conn_id = 1;
    srv->client_cert_auth = client_cert_auth ? 1 : 0;
    srv->max_conns = clamp_max_conns(max_conns);
    srv->max_grpc_frame = clamp_max_grpc_frame(max_grpc_frame);

    if (cert[0] != '\0' && key[0] != '\0') {
        srv->ssl_ctx = create_ssl_ctx(cert, key, ca, srv->client_cert_auth, min_tls13 ? 1 : 0);
        if (!srv->ssl_ctx) {
            free(srv);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("failed to initialize OpenSSL TLS context")));
        }
    }
    return lean_io_result_mk_ok(lean_alloc_external(get_net_server_class(), srv));
}

LEAN_EXPORT lean_obj_res lean_net_transport_stop(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = (NetServer *)lean_get_external_data(srv_obj);
    if (srv) server_teardown(srv);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_bound_port(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    return lean_io_result_mk_ok(lean_box(srv ? srv->bound_port : 0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_watch_fd(b_lean_obj_arg srv_obj,
                                                     uint32_t fd_bits,
                                                     lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    int wfd = (int)(int32_t)fd_bits;
    if (srv && !srv->external_io && srv->ev_fd >= 0 && wfd >= 0) {
#ifdef NET_USE_KQUEUE
        struct kevent kev;
        EV_SET(&kev, wfd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, WATCH_FD_SENTINEL);
        kevent(srv->ev_fd, &kev, 1, NULL, 0, NULL);
#elif defined(NET_USE_EPOLL)
        struct epoll_event ev;
        memset(&ev, 0, sizeof(ev));
        ev.events = EPOLLIN;
        ev.data.ptr = WATCH_FD_SENTINEL;
        epoll_ctl(srv->ev_fd, EPOLL_CTL_ADD, wfd, &ev);
#endif
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_unwatch_fd(b_lean_obj_arg srv_obj,
                                                       uint32_t fd_bits,
                                                       lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    int wfd = (int)(int32_t)fd_bits;
    if (srv && !srv->external_io && srv->ev_fd >= 0 && wfd >= 0) {
#ifdef NET_USE_KQUEUE
        struct kevent kev;
        EV_SET(&kev, wfd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
        kevent(srv->ev_fd, &kev, 1, NULL, 0, NULL);
#elif defined(NET_USE_EPOLL)
        epoll_ctl(srv->ev_fd, EPOLL_CTL_DEL, wfd, NULL);
#endif
    }
    return lean_io_result_mk_ok(lean_box(0));
}

static void drain_sig_pipe(NetServer *srv) {
    if (srv->sig_pipe[0] < 0) return;
    uint8_t sink[64];
    while (read(srv->sig_pipe[0], sink, sizeof(sink)) > 0) {}
}

LEAN_EXPORT lean_obj_res lean_net_transport_poll(b_lean_obj_arg srv_obj,
                                                 uint32_t timeout_ms,
                                                 lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv || srv->external_io) return lean_io_result_mk_ok(lean_box(0));

    if (g_shutdown_requested) {
        drain_sig_pipe(srv);
        if (srv->is_unix && srv->unix_path) {
            unlink(srv->unix_path);
        }
        return lean_io_result_mk_ok(lean_box(5));
    }
    if (srv->ev_head) {
        return lean_io_result_mk_ok(lean_box(pop_event(srv)));
    }

    int watch_ready = 0;
    int sig_ready = 0;
#ifdef NET_USE_KQUEUE
    struct kevent events[MAX_POLL_EVENTS];
    struct timespec ts;
    ts.tv_sec = timeout_ms / 1000;
    ts.tv_nsec = (long)(timeout_ms % 1000) * 1000000L;
    int n = kevent(srv->ev_fd, NULL, 0, events, MAX_POLL_EVENTS, &ts);
    if (n > 0) {
        for (int i = 0; i < n; i++) {
            if (events[i].udata == NULL) {
                accept_clients(srv);
            } else if (events[i].udata == WATCH_FD_SENTINEL) {
                watch_ready = 1;
            } else if (events[i].udata == SIG_WAKEUP_SENTINEL) {
                drain_sig_pipe(srv);
                sig_ready = 1;
            } else {
                NetConn *c = (NetConn *)events[i].udata;
                int live = 0;
                for (NetConn *it = srv->conns; it; it = it->next) {
                    if (it == c) { live = 1; break; }
                }
                if (!live) continue;
                if (events[i].filter == EVFILT_READ) {
                    handle_conn_readable(c);
                } else if (events[i].filter == EVFILT_WRITE) {
                    conn_try_flush(c);
                }
                if (events[i].flags & EV_EOF) {
                    c->closing = 1;
                }
                if ((c->fatal_err || (c->closing && c->pending_events == 0)) &&
                    buf_avail(&c->wire_out) == 0) {
                    close_conn(srv, c);
                }
            }
        }
    }
#elif defined(NET_USE_EPOLL)
    struct epoll_event events[MAX_POLL_EVENTS];
    int n = epoll_wait(srv->ev_fd, events, MAX_POLL_EVENTS, (int)timeout_ms);
    if (n > 0) {
        for (int i = 0; i < n; i++) {
            if (events[i].data.ptr == NULL) {
                accept_clients(srv);
            } else if (events[i].data.ptr == WATCH_FD_SENTINEL) {
                watch_ready = 1;
            } else if (events[i].data.ptr == SIG_WAKEUP_SENTINEL) {
                drain_sig_pipe(srv);
                sig_ready = 1;
            } else {
                NetConn *c = (NetConn *)events[i].data.ptr;
                int live = 0;
                for (NetConn *it = srv->conns; it; it = it->next) {
                    if (it == c) { live = 1; break; }
                }
                if (!live) continue;
                if (events[i].events & EPOLLIN) handle_conn_readable(c);
                if (events[i].events & EPOLLOUT) conn_try_flush(c);
                if (events[i].events & (EPOLLHUP | EPOLLERR)) c->closing = 1;
                if ((c->fatal_err || (c->closing && c->pending_events == 0)) &&
                    buf_avail(&c->wire_out) == 0) {
                    close_conn(srv, c);
                }
            }
        }
    }
#endif

    if (sig_ready || g_shutdown_requested) {
        drain_sig_pipe(srv);
        if (srv->is_unix && srv->unix_path) {
            unlink(srv->unix_path);
        }
        return lean_io_result_mk_ok(lean_box(5));
    }

    uint8_t evk = pop_event(srv);
    if (evk == 0 && watch_ready) return lean_io_result_mk_ok(lean_box(4));
    return lean_io_result_mk_ok(lean_box(evk));
}

LEAN_EXPORT lean_obj_res lean_net_transport_pop_event(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) return lean_io_result_mk_ok(lean_box(0));
    return lean_io_result_mk_ok(lean_box(pop_event(srv)));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_id(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    return lean_io_result_mk_ok(lean_box_uint64(srv ? srv->current_ev.id : 0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_method(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    const char *s = (srv && srv->current_ev.method) ? srv->current_ev.method : "";
    return lean_io_result_mk_ok(lean_mk_string(s));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_path(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    const char *s = (srv && srv->current_ev.path) ? srv->current_ev.path : "";
    return lean_io_result_mk_ok(lean_mk_string(s));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_token(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    const char *s = (srv && srv->current_ev.token) ? srv->current_ev.token : "";
    return lean_io_result_mk_ok(lean_mk_string(s));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_cn(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    const char *s = (srv && srv->current_ev.cn) ? srv->current_ev.cn : "";
    return lean_io_result_mk_ok(lean_mk_string(s));
}

LEAN_EXPORT lean_obj_res lean_net_transport_ev_payload(b_lean_obj_arg srv_obj, lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    size_t len = srv ? srv->current_ev.payload_len : 0;
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0 && srv->current_ev.payload) {
        memcpy(lean_sarray_cptr(arr), srv->current_ev.payload, len);
    }
    return lean_io_result_mk_ok(arr);
}

static int is_h2_forbidden_resp_header(const char *name) {
    return (name[0] == '\0' || name[0] == ':' ||
            strcmp(name, "connection") == 0 ||
            strcmp(name, "transfer-encoding") == 0 ||
            strcmp(name, "keep-alive") == 0 ||
            strcmp(name, "proxy-connection") == 0 ||
            strcmp(name, "upgrade") == 0 ||
            strcmp(name, "content-length") == 0);
}

LEAN_EXPORT lean_obj_res lean_net_transport_send_http1(b_lean_obj_arg srv_obj,
                                                       uint64_t conn_id,
                                                       b_lean_obj_arg raw_obj,
                                                       uint8_t close_after,
                                                       lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) return lean_io_result_mk_ok(lean_box(0));
    const uint8_t *raw = lean_sarray_cptr(raw_obj);
    size_t raw_len = lean_sarray_size(raw_obj);

    if ((conn_id & (1ULL << 63)) != 0) {
        uint64_t gsid = conn_id & ~(1ULL << 63);
        uint64_t cid = gsid >> 32;
        int32_t sid = (int32_t)(gsid & 0xffffffffu);
        NetConn *c = find_conn(srv, cid);
        if (!c || !c->h2) return lean_io_result_mk_ok(lean_box(0));
        GrpcStream *s = find_stream(c, sid);
        if (!s) return lean_io_result_mk_ok(lean_box(0));

        char status_str[8] = "200";
        const uint8_t *body = raw;
        size_t body_len = 0;
        char *hdr_copy = NULL;
        nghttp2_nv nva[MAX_H2_RESP_HEADERS];
        size_t n_hdr = 0;
        nva[n_hdr++] = (nghttp2_nv){ (uint8_t *)":status", (uint8_t *)status_str, 7, 3, NGHTTP2_NV_FLAG_NONE };
        int has_ct = 0;

        for (size_t i = 0; i + 4 <= raw_len; i++) {
            if (raw[i] == '\r' && raw[i + 1] == '\n' && raw[i + 2] == '\r' && raw[i + 3] == '\n') {
                body = raw + i + 4;
                body_len = raw_len - (i + 4);
                if (i >= 12 && memcmp(raw, "HTTP/1.", 7) == 0) {
                    const uint8_t *sp = (const uint8_t *)memchr(raw, ' ', i);
                    if (sp && (size_t)(sp - raw) + 4 <= i) {
                        memcpy(status_str, sp + 1, 3);
                        status_str[3] = '\0';
                        nva[0].valuelen = strlen(status_str);
                    }
                }
                hdr_copy = xstrdup_n((const char *)raw, i);
                if (hdr_copy) {
                    char *line = strstr(hdr_copy, "\r\n");
                    while (line && n_hdr < MAX_H2_RESP_HEADERS) {
                        line += 2;
                        char *next = strstr(line, "\r\n");
                        if (next) *next = '\0';
                        char *colon = strchr(line, ':');
                        if (colon) {
                            *colon = '\0';
                            char *k = line;
                            while (*k == ' ' || *k == '\t') k++;
                            size_t kl = strlen(k);
                            while (kl > 0 && (k[kl - 1] == ' ' || k[kl - 1] == '\t')) k[--kl] = '\0';
                            for (size_t j = 0; j < kl; j++) k[j] = (char)tolower((unsigned char)k[j]);

                            char *v = colon + 1;
                            while (*v == ' ' || *v == '\t') v++;
                            size_t vl = strlen(v);
                            while (vl > 0 && (v[vl - 1] == ' ' || v[vl - 1] == '\t')) v[--vl] = '\0';

                            if (!is_h2_forbidden_resp_header(k)) {
                                if (strcmp(k, "content-type") == 0) has_ct = 1;
                                nva[n_hdr++] = (nghttp2_nv){
                                    (uint8_t *)k, (uint8_t *)v, kl, vl, NGHTTP2_NV_FLAG_NONE
                                };
                            }
                        }
                        line = next;
                    }
                }
                break;
            }
        }
        if (!has_ct && n_hdr < MAX_H2_RESP_HEADERS) {
            nva[n_hdr++] = (nghttp2_nv){
                (uint8_t *)"content-type", (uint8_t *)"application/json", 12, 16, NGHTTP2_NV_FLAG_NONE
            };
        }
        if (buf_append_bounded(&s->out_buf, body, body_len, MAX_WIRE_OUT_BYTES) != 0) {
            free(hdr_copy);
            c->fatal_err = 1;
            c->closing = 1;
            return lean_io_result_mk_ok(lean_box(0));
        }
        s->headers_sent = 1;
        s->trailers_ready = 1;
        s->trailers_submitted = 1;
        nghttp2_data_provider2 prd;
        prd.source.ptr = s;
        prd.read_callback = grpc_data_read_cb;
        nghttp2_submit_response2(c->h2, sid, nva, n_hdr, &prd);
        free(hdr_copy);
        h2_flush(c);
        return lean_io_result_mk_ok(lean_box(0));
    }

    NetConn *c = find_conn(srv, conn_id);
    if (c) {
        if (c->pending_events > 0) c->pending_events--;
        conn_queue_plain_out(c, raw, raw_len);
        if (close_after) c->closing = 1;
        conn_try_flush(c);
        if (!srv->external_io && c->closing && buf_avail(&c->wire_out) == 0 && c->pending_events == 0) {
            close_conn(srv, c);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_grpc_send_msg(b_lean_obj_arg srv_obj,
                                                          uint64_t global_stream_id,
                                                          b_lean_obj_arg payload_obj,
                                                          lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) return lean_io_result_mk_ok(lean_box(0));

    uint64_t conn_id = global_stream_id >> 32;
    int32_t stream_id = (int32_t)(global_stream_id & 0xffffffffu);
    NetConn *c = find_conn(srv, conn_id);
    if (!c || !c->h2) return lean_io_result_mk_ok(lean_box(0));

    GrpcStream *s = find_stream(c, stream_id);
    if (!s) return lean_io_result_mk_ok(lean_box(0));

    const uint8_t *data = lean_sarray_cptr(payload_obj);
    size_t len = lean_sarray_size(payload_obj);
    if (len > srv->max_grpc_frame) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("gRPC outbound payload exceeds maxGrpcFrameBytes")));
    }

    uint8_t hdr5[5];
    hdr5[0] = 0;
    hdr5[1] = (uint8_t)((len >> 24) & 0xff);
    hdr5[2] = (uint8_t)((len >> 16) & 0xff);
    hdr5[3] = (uint8_t)((len >> 8) & 0xff);
    hdr5[4] = (uint8_t)(len & 0xff);
    if (buf_append_bounded(&s->out_buf, hdr5, 5, MAX_WIRE_OUT_BYTES) != 0 ||
        buf_append_bounded(&s->out_buf, data, len, MAX_WIRE_OUT_BYTES) != 0) {
        c->fatal_err = 1;
        c->closing = 1;
        return lean_io_result_mk_ok(lean_box(0));
    }

    if (!s->headers_sent) {
        s->headers_sent = 1;
        nghttp2_nv nva[2] = {
            { (uint8_t *)":status", (uint8_t *)"200", 7, 3, NGHTTP2_NV_FLAG_NONE },
            { (uint8_t *)"content-type", (uint8_t *)"application/grpc", 12, 16, NGHTTP2_NV_FLAG_NONE }
        };
        nghttp2_data_provider2 prd;
        prd.source.ptr = s;
        prd.read_callback = grpc_data_read_cb;
        nghttp2_submit_response2(c->h2, stream_id, nva, 2, &prd);
    } else {
        nghttp2_session_resume_data(c->h2, stream_id);
    }
    h2_flush(c);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_grpc_close(b_lean_obj_arg srv_obj,
                                                       uint64_t global_stream_id,
                                                       uint32_t grpc_status,
                                                       b_lean_obj_arg msg_obj,
                                                       lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) return lean_io_result_mk_ok(lean_box(0));

    uint64_t conn_id = global_stream_id >> 32;
    int32_t stream_id = (int32_t)(global_stream_id & 0xffffffffu);
    NetConn *c = find_conn(srv, conn_id);
    if (!c || !c->h2) return lean_io_result_mk_ok(lean_box(0));

    GrpcStream *s = find_stream(c, stream_id);
    if (!s) return lean_io_result_mk_ok(lean_box(0));

    s->grpc_status = grpc_status;
    free(s->grpc_message);
    s->grpc_message = xstrdup(lean_string_cstr(msg_obj));
    s->trailers_ready = 1;

    if (!s->headers_sent) {
        s->headers_sent = 1;
        s->trailers_submitted = 1;
        char status_buf[16];
        snprintf(status_buf, sizeof(status_buf), "%u", grpc_status);
        nghttp2_nv nva[4];
        size_t n = 0;
        nva[n++] = (nghttp2_nv){ (uint8_t *)":status", (uint8_t *)"200", 7, 3, NGHTTP2_NV_FLAG_NONE };
        nva[n++] = (nghttp2_nv){ (uint8_t *)"content-type", (uint8_t *)"application/grpc", 12, 16, NGHTTP2_NV_FLAG_NONE };
        nva[n++] = (nghttp2_nv){ (uint8_t *)"grpc-status", (uint8_t *)status_buf, 11, strlen(status_buf), NGHTTP2_NV_FLAG_NONE };
        if (s->grpc_message && s->grpc_message[0] != '\0') {
            char *enc_msg = grpc_percent_encode(s->grpc_message);
            if (enc_msg && enc_msg[0] != '\0') {
                nva[n++] = (nghttp2_nv){ (uint8_t *)"grpc-message", (uint8_t *)enc_msg, 12, strlen(enc_msg), NGHTTP2_NV_FLAG_NONE };
            }
            nghttp2_submit_response2(c->h2, stream_id, nva, n, NULL);
            free(enc_msg);
        } else {
            nghttp2_submit_response2(c->h2, stream_id, nva, n, NULL);
        }
    } else {
        nghttp2_session_resume_data(c->h2, stream_id);
    }
    h2_flush(c);
    return lean_io_result_mk_ok(lean_box(0));
}

/* ---- Sans-I/O External Event-Loop Seam ---- */

LEAN_EXPORT lean_obj_res lean_net_transport_conn_open(b_lean_obj_arg srv_obj,
                                                      uint32_t fd_bits,
                                                      lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("closed transport handle")));
    }
    if (srv->active_conns >= srv->max_conns) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("maxConnections reached")));
    }
    NetConn *c = (NetConn *)calloc(1, sizeof(NetConn));
    if (!c) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory")));
    }
    c->id = srv->next_conn_id++;
    c->fd = (int)(int32_t)fd_bits;
    c->srv = srv;
    c->proto = PROTO_DETECT;
    buf_init(&c->wire_out);
    buf_init(&c->plain_in);
    if (srv->ssl_ctx) {
        c->ssl = SSL_new(srv->ssl_ctx);
        c->rbio = BIO_new(BIO_s_mem());
        c->wbio = BIO_new(BIO_s_mem());
        if (!c->ssl || !c->rbio || !c->wbio) {
            if (c->ssl) SSL_free(c->ssl);
            else {
                if (c->rbio) BIO_free(c->rbio);
                if (c->wbio) BIO_free(c->wbio);
            }
            free(c);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("failed to allocate OpenSSL BIO")));
        }
        SSL_set_bio(c->ssl, c->rbio, c->wbio);
        SSL_set_accept_state(c->ssl);
    }
    c->next = srv->conns;
    srv->conns = c;
    srv->active_conns++;
    return lean_io_result_mk_ok(lean_box_uint64(c->id));
}

LEAN_EXPORT lean_obj_res lean_net_transport_conn_feed(b_lean_obj_arg srv_obj,
                                                      uint64_t conn_id,
                                                      b_lean_obj_arg data_obj,
                                                      lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    if (!srv) return lean_io_result_mk_ok(lean_box(0));
    NetConn *c = find_conn(srv, conn_id);
    if (!c) return lean_io_result_mk_ok(lean_box(0));
    const uint8_t *data = lean_sarray_cptr(data_obj);
    size_t len = lean_sarray_size(data_obj);
    if (len == 0) {
        c->closing = 1;
    } else {
        conn_feed_wire_bytes(c, data, len);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_transport_conn_take_out(b_lean_obj_arg srv_obj,
                                                          uint64_t conn_id,
                                                          uint32_t max_bytes,
                                                          lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    NetConn *c = srv ? find_conn(srv, conn_id) : NULL;
    size_t avail = c ? buf_avail(&c->wire_out) : 0;
    size_t take = avail < (size_t)max_bytes ? avail : (size_t)max_bytes;
    lean_obj_res arr = lean_alloc_sarray(1, take, take);
    if (take > 0) {
        memcpy(lean_sarray_cptr(arr), buf_ptr(&c->wire_out), take);
        buf_consume(&c->wire_out, take);
    }
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res lean_net_transport_conn_should_close(b_lean_obj_arg srv_obj,
                                                              uint64_t conn_id,
                                                              lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    NetConn *c = srv ? find_conn(srv, conn_id) : NULL;
    uint8_t sc = 0;
    if (!c || ((c->fatal_err || (c->closing && c->pending_events == 0)) && buf_avail(&c->wire_out) == 0)) {
        sc = 1;
    }
    return lean_io_result_mk_ok(lean_box(sc));
}

LEAN_EXPORT lean_obj_res lean_net_transport_conn_close(b_lean_obj_arg srv_obj,
                                                       uint64_t conn_id,
                                                       lean_obj_arg world) {
    (void)world;
    NetServer *srv = unwrap_server(srv_obj);
    NetConn *c = srv ? find_conn(srv, conn_id) : NULL;
    if (c) close_conn(srv, c);
    return lean_io_result_mk_ok(lean_box(0));
}
