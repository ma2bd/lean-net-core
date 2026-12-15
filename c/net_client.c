#include <lean/lean.h>

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

#include <nghttp2/nghttp2.h>
#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

#if defined(__linux__)
#define CLI_SEND_FLAGS MSG_NOSIGNAL
#else
#define CLI_SEND_FLAGS 0
#endif

/*
 * Native HTTP/2 gRPC (unary, server-streaming, bidi-streaming) + HTTP/1.1 +
 * OpenSSL 3 TLS 1.3 / mTLS client for lean-net-core.
 *
 * - Non-blocking socket + poll(2) deadlines + OpenSSL memory BIOs + nghttp2
 *   client session (`h2c` prior-knowledge OR TLS ALPN `h2`, IPv4/IPv6/`unix://`).
 * - Strict TLS hostname / IP verification (`SSL_set1_host` / `X509_VERIFY_PARAM_set1_ip_asc`)
 *   and strict ALPN `"h2"` verification for TLS gRPC.
 * - Hardened HTTP/1.1 client rejecting CRLF/NUL header injection, framing complete
 *   `Content-Length` / `chunked` responses without hanging on keep-alive servers,
 *   and failing cleanly on I/O errors.
 */

#define DEFAULT_MAX_MSG_BYTES (16u * 1024u * 1024u)
#define MAX_ALLOWED_MSG_BYTES (128u * 1024u * 1024u)
#define MAX_WIRE_BUF (64u * 1024u * 1024u)

static void cli_ignore_sigpipe(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_IGN;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGPIPE, &sa, NULL);
}

static uint64_t cli_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
}

static int cli_set_nb_cloexec(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl < 0) return -1;
    if (fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) return -1;
    int fdfl = fcntl(fd, F_GETFD, 0);
    if (fdfl >= 0) (void)fcntl(fd, F_SETFD, fdfl | FD_CLOEXEC);
    return 0;
}

static void cli_strip_brackets(const char *host, char *out, size_t out_sz) {
    size_t len = host ? strlen(host) : 0;
    if (len >= 2 && host[0] == '[' && host[len - 1] == ']') {
        host++;
        len -= 2;
    }
    if (len >= out_sz) len = out_sz - 1;
    if (len > 0) memcpy(out, host, len);
    out[len] = '\0';
}

static int cli_parse_u64_dec(const char *s, size_t len, uint64_t *out) {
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

static int cli_parse_u64_hex_chunk(const char *s, size_t len, uint64_t *out) {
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

/* Validate Lean String has no embedded NUL, CR, LF (and optional disallow spaces/colon). */
static int cli_validate_http_str(b_lean_obj_arg str_obj, int allow_empty,
                                 int allow_space, int allow_colon) {
    const char *s = lean_string_cstr(str_obj);
    size_t byte_len = lean_string_size(str_obj);
    /* lean_string_size includes trailing NUL terminator */
    if (byte_len == 0) return -1;
    size_t len = byte_len - 1;
    if (!allow_empty && len == 0) return -1;
    for (size_t i = 0; i < len; i++) {
        unsigned char ch = (unsigned char)s[i];
        if (ch == '\0' || ch == '\r' || ch == '\n') return -1;
        if (!allow_space && (ch == ' ' || ch == '\t')) return -1;
        if (!allow_colon && ch == ':') return -1;
    }
    return 0;
}

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
    size_t off;
} CliBuf;

static void cbuf_init(CliBuf *b) { memset(b, 0, sizeof(*b)); }
static void cbuf_free(CliBuf *b) { free(b->data); memset(b, 0, sizeof(*b)); }
static size_t cbuf_avail(const CliBuf *b) { return b->len - b->off; }
static const uint8_t *cbuf_ptr(const CliBuf *b) { return b->data + b->off; }

static void cbuf_consume(CliBuf *b, size_t n) {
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

static int cbuf_append(CliBuf *b, const uint8_t *src, size_t n, size_t max_bytes) {
    if (n == 0) return 0;
    size_t avail = cbuf_avail(b);
    if (n > max_bytes || avail > max_bytes - n) return -1;
    if (b->off > 0 && b->len + n > b->cap) {
        size_t rem = b->len - b->off;
        if (rem > 0) memmove(b->data, b->data + b->off, rem);
        b->off = 0;
        b->len = rem;
    }
    if (b->len + n > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 4096;
        while (nc < b->len + n) {
            if (nc > max_bytes / 2) { nc = b->len + n; break; }
            nc *= 2;
        }
        uint8_t *p = (uint8_t *)realloc(b->data, nc);
        if (!p) return -1;
        b->data = p;
        b->cap = nc;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    return 0;
}

static char *cxstrdup_n(const char *s, size_t n) {
    char *p = (char *)malloc(n + 1);
    if (!p) return NULL;
    if (n > 0 && s) memcpy(p, s, n);
    p[n] = '\0';
    return p;
}

static char *cxstrdup(const char *s) {
    return cxstrdup_n(s ? s : "", s ? strlen(s) : 0);
}

/* ---- Socket & TLS Memory-BIO Helpers ---- */

static int cli_connect_socket(const char *host, uint16_t port, const char *unix_path,
                              uint32_t timeout_ms) {
    int fd = -1;
    if (unix_path && unix_path[0] != '\0') {
        struct sockaddr_un addr;
        if (strlen(unix_path) >= sizeof(addr.sun_path)) return -1;
        fd = socket(AF_UNIX, SOCK_STREAM, 0);
        if (fd < 0) return -1;
        if (cli_set_nb_cloexec(fd) < 0) { close(fd); return -1; }
#ifdef SO_NOSIGPIPE
        int one = 1;
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        memset(&addr, 0, sizeof(addr));
        addr.sun_family = AF_UNIX;
        strncpy(addr.sun_path, unix_path, sizeof(addr.sun_path) - 1);
        int rc = connect(fd, (struct sockaddr *)&addr, sizeof(addr));
        if (rc != 0 && errno != EINPROGRESS) { close(fd); return -1; }
        if (rc != 0) {
            struct pollfd pfd = { fd, POLLOUT, 0 };
            int pr = poll(&pfd, 1, (int)(timeout_ms ? timeout_ms : 5000));
            int so_err = 0;
            socklen_t sl = sizeof(so_err);
            if (pr <= 0 || getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &sl) != 0 || so_err != 0) {
                close(fd);
                return -1;
            }
        }
        return fd;
    }

    char norm_host[256];
    cli_strip_brackets(host, norm_host, sizeof(norm_host));
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);
    const char *dial_host = (strcmp(norm_host, "localhost") == 0) ? "127.0.0.1" : norm_host;
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(dial_host, port_str, &hints, &res) != 0 || !res) return -1;

    uint64_t deadline = cli_now_ms() + (timeout_ms ? timeout_ms : 5000);
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) continue;
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
        if (cli_set_nb_cloexec(fd) < 0) { close(fd); fd = -1; continue; }
        int rc = connect(fd, ai->ai_addr, ai->ai_addrlen);
        if (rc != 0 && errno != EINPROGRESS) { close(fd); fd = -1; continue; }
        if (rc != 0) {
            uint64_t now = cli_now_ms();
            int rem = (now < deadline) ? (int)(deadline - now) : 1;
            struct pollfd pfd = { fd, POLLOUT, 0 };
            int pr = poll(&pfd, 1, rem);
            int so_err = 0;
            socklen_t sl = sizeof(so_err);
            if (pr <= 0 || getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &sl) != 0 || so_err != 0) {
                close(fd);
                fd = -1;
                continue;
            }
        }
        break;
    }
    freeaddrinfo(res);
    return fd;
}

static SSL_CTX *cli_create_ssl_ctx(const char *ca_file, const char *cert_file,
                                   const char *key_file, int verify_peer,
                                   int min_tls13, const uint8_t *alpn, unsigned int alpn_len) {
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    if (!ctx) return NULL;
    SSL_CTX_set_min_proto_version(ctx, min_tls13 ? TLS1_3_VERSION : TLS1_2_VERSION);
    if (alpn && alpn_len > 0) {
        if (SSL_CTX_set_alpn_protos(ctx, alpn, alpn_len) != 0) {
            SSL_CTX_free(ctx);
            return NULL;
        }
    }
    if (ca_file && ca_file[0] != '\0') {
        if (SSL_CTX_load_verify_locations(ctx, ca_file, NULL) != 1) {
            SSL_CTX_free(ctx);
            return NULL;
        }
    } else if (verify_peer) {
        SSL_CTX_set_default_verify_paths(ctx);
    }
    if (verify_peer) {
        SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    } else {
        SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
    }
    if (cert_file && cert_file[0] != '\0' && key_file && key_file[0] != '\0') {
        if (SSL_CTX_use_certificate_chain_file(ctx, cert_file) != 1 ||
            SSL_CTX_use_PrivateKey_file(ctx, key_file, SSL_FILETYPE_PEM) != 1 ||
            SSL_CTX_check_private_key(ctx) != 1) {
            SSL_CTX_free(ctx);
            return NULL;
        }
    }
    return ctx;
}

static int cli_configure_tls_host_verify(SSL *ssl, const char *target_host, int verify_peer) {
    char norm[256];
    cli_strip_brackets(target_host, norm, sizeof(norm));
    if (norm[0] == '\0') return verify_peer ? -1 : 0;

    struct in_addr v4;
    struct in6_addr v6;
    int is_ip = (inet_pton(AF_INET, norm, &v4) == 1 || inet_pton(AF_INET6, norm, &v6) == 1);
    if (is_ip) {
        /* RFC 6066 §3 forbids IP literals in SNI; verify against IP SAN when verify_peer != 0. */
        if (verify_peer) {
            if (X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), norm) != 1) {
                return -1;
            }
        }
    } else {
        if (SSL_set_tlsext_host_name(ssl, norm) != 1) {
            return -1;
        }
        if (verify_peer) {
            if (SSL_set1_host(ssl, norm) != 1) {
                return -1;
            }
        }
    }
    return 0;
}

/* ---- gRPC HTTP/2 Client ---- */

typedef struct MsgNode {
    uint8_t *data;
    size_t len;
    struct MsgNode *next;
} MsgNode;

typedef struct CliStream {
    int32_t stream_id;
    CliBuf in_buf;
    CliBuf out_buf;
    int send_eof;
    int closed;
    int has_grpc_status;
    uint32_t grpc_status;
    char *grpc_message;
    MsgNode *msg_head;
    MsgNode *msg_tail;
    struct CliStream *next;
} CliStream;

typedef struct {
    int closed;
    int fd;
    int use_tls;
    int broken;
    char *authority;
    uint32_t io_timeout_ms;
    uint32_t max_msg_bytes;

    SSL_CTX *ssl_ctx;
    SSL *ssl;
    BIO *rbio;
    BIO *wbio;
    CliBuf wire_out;

    nghttp2_session *h2;
    CliStream *streams;

    uint8_t *ev_payload;
    size_t ev_payload_len;
    uint32_t ev_grpc_status;
    char *ev_grpc_message;
} NetClient;

static CliStream *cli_find_stream(NetClient *cli, int32_t sid) {
    for (CliStream *s = cli->streams; s; s = s->next) {
        if (s->stream_id == sid) return s;
    }
    return NULL;
}

static void cli_free_stream(CliStream *s) {
    if (!s) return;
    cbuf_free(&s->in_buf);
    cbuf_free(&s->out_buf);
    free(s->grpc_message);
    while (s->msg_head) {
        MsgNode *n = s->msg_head;
        s->msg_head = n->next;
        free(n->data);
        free(n);
    }
    free(s);
}

static void cli_push_msg(CliStream *s, const uint8_t *data, size_t len) {
    MsgNode *n = (MsgNode *)calloc(1, sizeof(MsgNode));
    if (!n) return;
    if (len > 0) {
        n->data = (uint8_t *)malloc(len);
        if (!n->data) { free(n); return; }
        memcpy(n->data, data, len);
        n->len = len;
    }
    if (s->msg_tail) {
        s->msg_tail->next = n;
        s->msg_tail = n;
    } else {
        s->msg_head = s->msg_tail = n;
    }
}

static void cli_drain_wbio(NetClient *cli) {
    if (!cli->wbio) return;
    uint8_t tmp[16384];
    for (;;) {
        int n = BIO_read(cli->wbio, tmp, (int)sizeof(tmp));
        if (n > 0) {
            if (cbuf_append(&cli->wire_out, tmp, (size_t)n, MAX_WIRE_BUF) != 0) {
                cli->broken = 1;
                break;
            }
        } else {
            break;
        }
    }
}

static void cli_queue_plain_out(NetClient *cli, const uint8_t *data, size_t len) {
    if (len == 0 || cli->broken) return;
    if (cli->ssl) {
        size_t off = 0;
        int retries = 0;
        while (off < len) {
            size_t chunk = len - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            ERR_clear_error();
            int n = SSL_write(cli->ssl, data + off, (int)chunk);
            if (n > 0) {
                off += (size_t)n;
                cli_drain_wbio(cli);
                retries = 0;
            } else {
                int err = SSL_get_error(cli->ssl, n);
                cli_drain_wbio(cli);
                if ((err == SSL_ERROR_WANT_WRITE || err == SSL_ERROR_WANT_READ) && retries < 16) {
                    retries++;
                    continue;
                }
                ERR_clear_error();
                cli->broken = 1;
                break;
            }
        }
    } else {
        if (cbuf_append(&cli->wire_out, data, len, MAX_WIRE_BUF) != 0) {
            cli->broken = 1;
        }
    }
}

static void cli_h2_pull_out(NetClient *cli) {
    if (!cli->h2 || cli->broken) return;
    for (;;) {
        const uint8_t *data = NULL;
        nghttp2_ssize n = nghttp2_session_mem_send2(cli->h2, &data);
        if (n < 0) {
            cli->broken = 1;
            return;
        }
        if (n == 0) break;
        cli_queue_plain_out(cli, data, (size_t)n);
    }
}

static int cli_try_write_wire(NetClient *cli) {
    while (cbuf_avail(&cli->wire_out) > 0) {
        ssize_t n = send(cli->fd, cbuf_ptr(&cli->wire_out), cbuf_avail(&cli->wire_out), CLI_SEND_FLAGS);
        if (n > 0) {
            cbuf_consume(&cli->wire_out, (size_t)n);
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            return 0;
        } else {
            cli->broken = 1;
            return -1;
        }
    }
    return 0;
}

static int cli_flush_all(NetClient *cli, uint64_t deadline) {
    cli_h2_pull_out(cli);
    while (!cli->broken && cbuf_avail(&cli->wire_out) > 0) {
        if (cli_try_write_wire(cli) != 0) return -1;
        if (cbuf_avail(&cli->wire_out) == 0) break;
        uint64_t now = cli_now_ms();
        if (now >= deadline) return -1;
        struct pollfd pfd = { cli->fd, POLLOUT, 0 };
        int pr = poll(&pfd, 1, (int)(deadline - now));
        if (pr < 0 && errno == EINTR) continue;
        if (pr <= 0) return -1;
    }
    return cli->broken ? -1 : 0;
}

static int cli_feed_wire_in(NetClient *cli, const uint8_t *buf, size_t n) {
    if (n == 0) return 0;
    if (cli->ssl) {
        size_t off = 0;
        while (off < n) {
            size_t chunk = n - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            int wn = BIO_write(cli->rbio, buf + off, (int)chunk);
            if (wn <= 0) { cli->broken = 1; return -1; }
            off += (size_t)wn;
        }
        uint8_t plain[16384];
        for (;;) {
            ERR_clear_error();
            int rn = SSL_read(cli->ssl, plain, (int)sizeof(plain));
            if (rn > 0) {
                nghttp2_ssize rv = nghttp2_session_mem_recv2(cli->h2, plain, (size_t)rn);
                if (rv < 0) { cli->broken = 1; return -1; }
            } else {
                int err = SSL_get_error(cli->ssl, rn);
                cli_drain_wbio(cli);
                if (err != SSL_ERROR_WANT_READ && err != SSL_ERROR_WANT_WRITE) {
                    ERR_clear_error();
                    cli->broken = 1;
                    return -1;
                }
                break;
            }
        }
        cli_drain_wbio(cli);
    } else {
        nghttp2_ssize rv = nghttp2_session_mem_recv2(cli->h2, buf, n);
        if (rv < 0) { cli->broken = 1; return -1; }
    }
    cli_h2_pull_out(cli);
    (void)cli_try_write_wire(cli);
    return 0;
}

/* ---- nghttp2 Client Callbacks ---- */

static int cli_on_header_cb(nghttp2_session *session, const nghttp2_frame *frame,
                            const uint8_t *name, size_t namelen,
                            const uint8_t *value, size_t valuelen,
                            uint8_t flags, void *user_data) {
    (void)session;
    (void)flags;
    NetClient *cli = (NetClient *)user_data;
    if (frame->hd.type != NGHTTP2_HEADERS) return 0;
    CliStream *s = cli_find_stream(cli, frame->hd.stream_id);
    if (!s) return 0;
    if (namelen == 11 && strncasecmp((const char *)name, "grpc-status", 11) == 0) {
        uint32_t code = 0;
        int ok = (valuelen > 0);
        for (size_t i = 0; i < valuelen; i++) {
            unsigned char ch = value[i];
            if (ch < '0' || ch > '9') { ok = 0; break; }
            uint32_t d = (uint32_t)(ch - '0');
            if (code > (UINT32_MAX - d) / 10u) { ok = 0; break; }
            code = code * 10u + d;
        }
        if (ok) {
            s->grpc_status = code;
            s->has_grpc_status = 1;
        }
    } else if (namelen == 12 && strncasecmp((const char *)name, "grpc-message", 12) == 0) {
        free(s->grpc_message);
        s->grpc_message = cxstrdup_n((const char *)value, valuelen);
    }
    return 0;
}

static int cli_on_data_chunk_cb(nghttp2_session *session, uint8_t flags,
                                int32_t stream_id, const uint8_t *data,
                                size_t len, void *user_data) {
    (void)session;
    (void)flags;
    NetClient *cli = (NetClient *)user_data;
    CliStream *s = cli_find_stream(cli, stream_id);
    if (!s) return 0;
    if (cbuf_append(&s->in_buf, data, len, (size_t)cli->max_msg_bytes + 64u) != 0) {
        s->closed = 1;
        s->has_grpc_status = 1;
        s->grpc_status = 8;
        free(s->grpc_message);
        s->grpc_message = cxstrdup("response message exceeds limit");
        return 0;
    }
    while (cbuf_avail(&s->in_buf) >= 5) {
        const uint8_t *p = cbuf_ptr(&s->in_buf);
        uint8_t comp = p[0];
        uint32_t mlen = ((uint32_t)p[1] << 24) | ((uint32_t)p[2] << 16) |
                        ((uint32_t)p[3] << 8) | (uint32_t)p[4];
        if (comp != 0) {
            cbuf_consume(&s->in_buf, cbuf_avail(&s->in_buf));
            s->closed = 1;
            s->has_grpc_status = 1;
            s->grpc_status = 12;
            free(s->grpc_message);
            s->grpc_message = cxstrdup("compressed gRPC response not supported");
            return 0;
        }
        if (mlen > cli->max_msg_bytes) {
            cbuf_consume(&s->in_buf, cbuf_avail(&s->in_buf));
            s->closed = 1;
            s->has_grpc_status = 1;
            s->grpc_status = 8;
            free(s->grpc_message);
            s->grpc_message = cxstrdup("response message exceeds limit");
            return 0;
        }
        if (cbuf_avail(&s->in_buf) < 5 + (size_t)mlen) break;
        cli_push_msg(s, p + 5, mlen);
        cbuf_consume(&s->in_buf, 5 + (size_t)mlen);
    }
    return 0;
}

static int cli_on_stream_close_cb(nghttp2_session *session, int32_t stream_id,
                                  uint32_t error_code, void *user_data) {
    (void)session;
    NetClient *cli = (NetClient *)user_data;
    CliStream *s = cli_find_stream(cli, stream_id);
    if (!s) return 0;
    s->closed = 1;
    if (!s->has_grpc_status) {
        s->has_grpc_status = 1;
        s->grpc_status = (error_code == NGHTTP2_NO_ERROR) ? 0u : 13u;
    }
    return 0;
}

static nghttp2_ssize cli_data_read_cb(nghttp2_session *session, int32_t stream_id,
                                      uint8_t *buf, size_t length, uint32_t *data_flags,
                                      nghttp2_data_source *source, void *user_data) {
    (void)session;
    (void)source;
    NetClient *cli = (NetClient *)user_data;
    CliStream *s = cli_find_stream(cli, stream_id);
    if (!s) {
        *data_flags |= NGHTTP2_DATA_FLAG_EOF;
        return 0;
    }
    size_t avail = cbuf_avail(&s->out_buf);
    if (avail > 0) {
        size_t take = avail < length ? avail : length;
        memcpy(buf, cbuf_ptr(&s->out_buf), take);
        cbuf_consume(&s->out_buf, take);
        if (cbuf_avail(&s->out_buf) == 0 && s->send_eof) {
            *data_flags |= NGHTTP2_DATA_FLAG_EOF;
        }
        return (nghttp2_ssize)take;
    }
    if (s->send_eof) {
        *data_flags |= NGHTTP2_DATA_FLAG_EOF;
        return 0;
    }
    return NGHTTP2_ERR_DEFERRED;
}

static void client_teardown(NetClient *cli) {
    if (!cli || cli->closed) return;
    cli->closed = 1;
    while (cli->streams) {
        CliStream *s = cli->streams;
        cli->streams = s->next;
        cli_free_stream(s);
    }
    if (cli->h2) { nghttp2_session_del(cli->h2); cli->h2 = NULL; }
    if (cli->ssl) { SSL_free(cli->ssl); cli->ssl = NULL; cli->rbio = NULL; cli->wbio = NULL; }
    if (cli->ssl_ctx) { SSL_CTX_free(cli->ssl_ctx); cli->ssl_ctx = NULL; }
    cbuf_free(&cli->wire_out);
    if (cli->fd >= 0) { close(cli->fd); cli->fd = -1; }
    free(cli->authority);
    cli->authority = NULL;
    free(cli->ev_payload);
    cli->ev_payload = NULL;
    cli->ev_payload_len = 0;
    free(cli->ev_grpc_message);
    cli->ev_grpc_message = NULL;
}

static lean_external_class *g_net_client_class = NULL;
static pthread_once_t g_net_client_once = PTHREAD_ONCE_INIT;

static void net_client_finalizer(void *ptr) {
    NetClient *cli = (NetClient *)ptr;
    if (!cli) return;
    client_teardown(cli);
    free(cli);
}

static void net_client_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_net_client_class(void) {
    g_net_client_class = lean_register_external_class(net_client_finalizer, net_client_foreach);
}

static lean_external_class *get_net_client_class(void) {
    pthread_once(&g_net_client_once, init_net_client_class);
    return g_net_client_class;
}

static NetClient *unwrap_client(b_lean_obj_arg obj) {
    NetClient *cli = (NetClient *)lean_get_external_data(obj);
    if (!cli || cli->closed) return NULL;
    return cli;
}

static int cli_tls_handshake(int fd, SSL *ssl, BIO *rbio, BIO *wbio,
                             CliBuf *wire_out, uint64_t deadline) {
    uint8_t tmp[16384];
    for (;;) {
        ERR_clear_error();
        int rv = SSL_connect(ssl);
        for (;;) {
            int n = BIO_read(wbio, tmp, (int)sizeof(tmp));
            if (n > 0) {
                if (cbuf_append(wire_out, tmp, (size_t)n, MAX_WIRE_BUF) != 0) return -1;
            } else break;
        }
        while (cbuf_avail(wire_out) > 0) {
            ssize_t sn = send(fd, cbuf_ptr(wire_out), cbuf_avail(wire_out), CLI_SEND_FLAGS);
            if (sn > 0) cbuf_consume(wire_out, (size_t)sn);
            else if (sn < 0 && errno == EINTR) continue;
            else if (sn < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
            else return -1;
        }
        if (rv == 1) return 0;
        int err = SSL_get_error(ssl, rv);
        if (err != SSL_ERROR_WANT_READ && err != SSL_ERROR_WANT_WRITE) {
            ERR_clear_error();
            return -1;
        }

        uint64_t now = cli_now_ms();
        if (now >= deadline) return -1;
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = POLLIN | (cbuf_avail(wire_out) > 0 ? POLLOUT : 0);
        pfd.revents = 0;
        int pr = poll(&pfd, 1, (int)(deadline - now));
        if (pr < 0 && errno == EINTR) continue;
        if (pr <= 0) return -1;
        if (pfd.revents & (POLLERR | POLLHUP | POLLNVAL)) {
            if (!(pfd.revents & POLLIN)) return -1;
        }
        if (pfd.revents & POLLIN) {
            ssize_t rn = recv(fd, tmp, sizeof(tmp), 0);
            if (rn <= 0) {
                if (rn < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
                return -1;
            }
            if (BIO_write(rbio, tmp, (int)rn) <= 0) return -1;
        }
    }
}

static void format_host_port_header(const char *host, uint16_t port, const char *unix_path,
                                    char *out, size_t out_sz) {
    if (unix_path && unix_path[0] != '\0') {
        snprintf(out, out_sz, "localhost");
        return;
    }
    char norm[256];
    cli_strip_brackets(host, norm, sizeof(norm));
    const char *h = norm[0] ? norm : "localhost";
    if (strchr(h, ':') != NULL) {
        snprintf(out, out_sz, "[%s]:%u", h, (unsigned)port);
    } else {
        snprintf(out, out_sz, "%s:%u", h, (unsigned)port);
    }
}

/* ---- FFI Exports: gRPC HTTP/2 Client ---- */

LEAN_EXPORT lean_obj_res lean_net_client_connect(b_lean_obj_arg host_obj,
                                                 uint16_t port,
                                                 b_lean_obj_arg unix_path_obj,
                                                 uint8_t use_tls,
                                                 b_lean_obj_arg ca_obj,
                                                 b_lean_obj_arg cert_obj,
                                                 b_lean_obj_arg key_obj,
                                                 b_lean_obj_arg server_name_obj,
                                                 uint8_t verify_peer,
                                                 uint8_t min_tls13,
                                                 uint32_t connect_timeout_ms,
                                                 uint32_t io_timeout_ms,
                                                 uint32_t max_msg_bytes,
                                                 lean_obj_arg world) {
    (void)world;
    cli_ignore_sigpipe();

    const char *host = lean_string_cstr(host_obj);
    const char *unix_path = lean_string_cstr(unix_path_obj);
    const char *ca = lean_string_cstr(ca_obj);
    const char *cert = lean_string_cstr(cert_obj);
    const char *key = lean_string_cstr(key_obj);
    const char *sni = lean_string_cstr(server_name_obj);

    uint32_t cto = connect_timeout_ms ? connect_timeout_ms : 5000;
    uint32_t ito = io_timeout_ms ? io_timeout_ms : 30000;
    uint32_t mmsg = max_msg_bytes ? max_msg_bytes : DEFAULT_MAX_MSG_BYTES;
    if (mmsg > MAX_ALLOWED_MSG_BYTES) mmsg = MAX_ALLOWED_MSG_BYTES;

    int fd = cli_connect_socket(host, port, unix_path, cto);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client connect failed")));
    }

    NetClient *cli = (NetClient *)calloc(1, sizeof(NetClient));
    if (!cli) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory")));
    }
    cli->fd = fd;
    cli->use_tls = use_tls ? 1 : 0;
    cli->io_timeout_ms = ito;
    cli->max_msg_bytes = mmsg;
    cbuf_init(&cli->wire_out);

    char auth_buf[300];
    format_host_port_header(host, port, unix_path, auth_buf, sizeof(auth_buf));
    cli->authority = cxstrdup(auth_buf);

    uint64_t deadline = cli_now_ms() + cto;
    if (cli->use_tls) {
        static const uint8_t alpn_h2[] = { 2, 'h', '2' };
        cli->ssl_ctx = cli_create_ssl_ctx(ca, cert, key, verify_peer ? 1 : 0,
                                          min_tls13 ? 1 : 0, alpn_h2, sizeof(alpn_h2));
        if (!cli->ssl_ctx) {
            client_teardown(cli);
            free(cli);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("failed to initialize client TLS context")));
        }
        cli->ssl = SSL_new(cli->ssl_ctx);
        cli->rbio = BIO_new(BIO_s_mem());
        cli->wbio = BIO_new(BIO_s_mem());
        if (!cli->ssl || !cli->rbio || !cli->wbio) {
            if (cli->ssl) SSL_free(cli->ssl);
            else {
                if (cli->rbio) BIO_free(cli->rbio);
                if (cli->wbio) BIO_free(cli->wbio);
            }
            cli->ssl = NULL; cli->rbio = NULL; cli->wbio = NULL;
            client_teardown(cli);
            free(cli);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client BIO alloc failed")));
        }
        SSL_set_bio(cli->ssl, cli->rbio, cli->wbio);
        const char *target = (sni && sni[0] != '\0') ? sni : (host[0] ? host : "localhost");
        if (cli_configure_tls_host_verify(cli->ssl, target, verify_peer ? 1 : 0) != 0) {
            client_teardown(cli);
            free(cli);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("failed to configure client TLS host verification")));
        }
        if (cli_tls_handshake(cli->fd, cli->ssl, cli->rbio, cli->wbio, &cli->wire_out, deadline) != 0) {
            client_teardown(cli);
            free(cli);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client TLS handshake failed")));
        }
        /* Fail closed for TLS gRPC if server did not negotiate ALPN "h2". */
        const unsigned char *alpn = NULL;
        unsigned int alpn_len = 0;
        SSL_get0_alpn_selected(cli->ssl, &alpn, &alpn_len);
        if (!alpn || alpn_len != 2 || memcmp(alpn, "h2", 2) != 0) {
            client_teardown(cli);
            free(cli);
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("server did not negotiate ALPN h2 for TLS gRPC")));
        }
    }

    nghttp2_session_callbacks *cbs = NULL;
    if (nghttp2_session_callbacks_new(&cbs) != 0) {
        client_teardown(cli);
        free(cli);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("nghttp2 callbacks failed")));
    }
    nghttp2_session_callbacks_set_on_header_callback(cbs, cli_on_header_cb);
    nghttp2_session_callbacks_set_on_data_chunk_recv_callback(cbs, cli_on_data_chunk_cb);
    nghttp2_session_callbacks_set_on_stream_close_callback(cbs, cli_on_stream_close_cb);
    int rv = nghttp2_session_client_new(&cli->h2, cbs, cli);
    nghttp2_session_callbacks_del(cbs);
    if (rv != 0) {
        client_teardown(cli);
        free(cli);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("nghttp2 client init failed")));
    }

    nghttp2_settings_entry iv[2] = {
        { NGHTTP2_SETTINGS_ENABLE_PUSH, 0 },
        { NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE, 1048576 }
    };
    nghttp2_submit_settings(cli->h2, NGHTTP2_FLAG_NONE, iv, 2);
    if (cli_flush_all(cli, cli_now_ms() + ito) != 0) {
        client_teardown(cli);
        free(cli);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client preface flush failed")));
    }

    return lean_io_result_mk_ok(lean_alloc_external(get_net_client_class(), cli));
}

LEAN_EXPORT lean_obj_res lean_net_client_close(b_lean_obj_arg cli_obj, lean_obj_arg world) {
    (void)world;
    NetClient *cli = (NetClient *)lean_get_external_data(cli_obj);
    if (cli) client_teardown(cli);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_client_stream_open(b_lean_obj_arg cli_obj,
                                                     b_lean_obj_arg method_path_obj,
                                                     b_lean_obj_arg hdr_names_obj,
                                                     b_lean_obj_arg hdr_vals_obj,
                                                     lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    if (!cli || cli->broken) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client connection closed")));
    }
    const char *mpath = lean_string_cstr(method_path_obj);
    size_t n_extra = lean_array_size(hdr_names_obj);
    if (lean_array_size(hdr_vals_obj) < n_extra) n_extra = lean_array_size(hdr_vals_obj);
    if (n_extra > 64) n_extra = 64;

    const char *scheme = cli->use_tls ? "https" : "http";
    nghttp2_nv nva[6 + 64];
    size_t n = 0;
    nva[n++] = (nghttp2_nv){ (uint8_t *)":method", (uint8_t *)"POST", 7, 4, NGHTTP2_NV_FLAG_NONE };
    nva[n++] = (nghttp2_nv){ (uint8_t *)":scheme", (uint8_t *)scheme, 7, strlen(scheme), NGHTTP2_NV_FLAG_NONE };
    nva[n++] = (nghttp2_nv){ (uint8_t *)":path", (uint8_t *)mpath, 5, strlen(mpath), NGHTTP2_NV_FLAG_NONE };
    nva[n++] = (nghttp2_nv){ (uint8_t *)":authority", (uint8_t *)cli->authority, 10, strlen(cli->authority), NGHTTP2_NV_FLAG_NONE };
    nva[n++] = (nghttp2_nv){ (uint8_t *)"content-type", (uint8_t *)"application/grpc", 12, 16, NGHTTP2_NV_FLAG_NONE };
    nva[n++] = (nghttp2_nv){ (uint8_t *)"te", (uint8_t *)"trailers", 2, 8, NGHTTP2_NV_FLAG_NONE };

    for (size_t i = 0; i < n_extra; i++) {
        const char *k = lean_string_cstr(lean_array_get_core(hdr_names_obj, i));
        const char *v = lean_string_cstr(lean_array_get_core(hdr_vals_obj, i));
        nva[n++] = (nghttp2_nv){ (uint8_t *)k, (uint8_t *)v, strlen(k), strlen(v), NGHTTP2_NV_FLAG_NONE };
    }

    CliStream *s = (CliStream *)calloc(1, sizeof(CliStream));
    if (!s) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory")));
    }
    cbuf_init(&s->in_buf);
    cbuf_init(&s->out_buf);

    nghttp2_data_provider2 prd;
    prd.source.ptr = s;
    prd.read_callback = cli_data_read_cb;

    int32_t sid = nghttp2_submit_request2(cli->h2, NULL, nva, n, &prd, s);
    if (sid <= 0) {
        cli_free_stream(s);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("nghttp2_submit_request2 failed")));
    }
    s->stream_id = sid;
    s->next = cli->streams;
    cli->streams = s;

    if (cli_flush_all(cli, cli_now_ms() + cli->io_timeout_ms) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client stream open flush failed")));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)sid));
}

LEAN_EXPORT lean_obj_res lean_net_client_stream_send(b_lean_obj_arg cli_obj,
                                                     uint32_t sid_bits,
                                                     b_lean_obj_arg payload_obj,
                                                     lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    if (!cli || cli->broken) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client connection closed")));
    }
    CliStream *s = cli_find_stream(cli, (int32_t)sid_bits);
    if (!s || s->send_eof) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("invalid or half-closed stream")));
    }
    const uint8_t *data = lean_sarray_cptr(payload_obj);
    size_t len = lean_sarray_size(payload_obj);
    if (len > cli->max_msg_bytes) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client message exceeds maxMessageBytes")));
    }
    uint8_t hdr5[5];
    hdr5[0] = 0;
    hdr5[1] = (uint8_t)((len >> 24) & 0xff);
    hdr5[2] = (uint8_t)((len >> 16) & 0xff);
    hdr5[3] = (uint8_t)((len >> 8) & 0xff);
    hdr5[4] = (uint8_t)(len & 0xff);
    if (cbuf_append(&s->out_buf, hdr5, 5, MAX_WIRE_BUF) != 0 ||
        cbuf_append(&s->out_buf, data, len, MAX_WIRE_BUF) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client send buffer full")));
    }
    nghttp2_session_resume_data(cli->h2, s->stream_id);
    if (cli_flush_all(cli, cli_now_ms() + cli->io_timeout_ms) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client stream send flush failed")));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_client_stream_half_close(b_lean_obj_arg cli_obj,
                                                           uint32_t sid_bits,
                                                           lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    if (!cli || cli->broken) return lean_io_result_mk_ok(lean_box(0));
    CliStream *s = cli_find_stream(cli, (int32_t)sid_bits);
    if (!s) return lean_io_result_mk_ok(lean_box(0));
    s->send_eof = 1;
    nghttp2_session_resume_data(cli->h2, s->stream_id);
    (void)cli_flush_all(cli, cli_now_ms() + cli->io_timeout_ms);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_client_stream_cancel(b_lean_obj_arg cli_obj,
                                                       uint32_t sid_bits,
                                                       lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    if (!cli || cli->broken) return lean_io_result_mk_ok(lean_box(0));
    nghttp2_submit_rst_stream(cli->h2, NGHTTP2_FLAG_NONE, (int32_t)sid_bits, NGHTTP2_CANCEL);
    (void)cli_flush_all(cli, cli_now_ms() + cli->io_timeout_ms);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_client_stream_recv(b_lean_obj_arg cli_obj,
                                                     uint32_t sid_bits,
                                                     uint32_t timeout_ms,
                                                     lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    if (!cli) return lean_io_result_mk_ok(lean_box(2));

    free(cli->ev_payload);
    cli->ev_payload = NULL;
    cli->ev_payload_len = 0;
    cli->ev_grpc_status = 0;
    free(cli->ev_grpc_message);
    cli->ev_grpc_message = NULL;

    int32_t sid = (int32_t)sid_bits;
    uint32_t to = timeout_ms ? timeout_ms : cli->io_timeout_ms;
    uint64_t deadline = cli_now_ms() + to;

    for (;;) {
        CliStream *s = cli_find_stream(cli, sid);
        if (!s) {
            cli->ev_grpc_status = 13;
            cli->ev_grpc_message = cxstrdup("stream not found");
            return lean_io_result_mk_ok(lean_box(2));
        }
        if (s->msg_head) {
            MsgNode *m = s->msg_head;
            s->msg_head = m->next;
            if (!s->msg_head) s->msg_tail = NULL;
            cli->ev_payload = m->data;
            cli->ev_payload_len = m->len;
            free(m);
            return lean_io_result_mk_ok(lean_box(1));
        }
        if (s->closed || cli->broken) {
            cli->ev_grpc_status = s->has_grpc_status ? s->grpc_status : 14u;
            cli->ev_grpc_message = cxstrdup(s->grpc_message ? s->grpc_message :
                                            (cli->broken ? "connection closed" : ""));
            CliStream **pp = &cli->streams;
            while (*pp) {
                if (*pp == s) { *pp = s->next; cli_free_stream(s); break; }
                pp = &(*pp)->next;
            }
            return lean_io_result_mk_ok(lean_box(2));
        }

        cli_h2_pull_out(cli);
        (void)cli_try_write_wire(cli);

        uint64_t now = cli_now_ms();
        if (now >= deadline) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        struct pollfd pfd;
        pfd.fd = cli->fd;
        pfd.events = POLLIN | (cbuf_avail(&cli->wire_out) > 0 ? POLLOUT : 0);
        pfd.revents = 0;
        int pr = poll(&pfd, 1, (int)(deadline - now));
        if (pr < 0) {
            if (errno == EINTR) continue;
            cli->broken = 1;
            continue;
        }
        if (pr == 0) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        if (pfd.revents & POLLOUT) {
            (void)cli_try_write_wire(cli);
        }
        if (pfd.revents & (POLLIN | POLLHUP | POLLERR)) {
            uint8_t tmp[16384];
            for (;;) {
                ssize_t rn = recv(cli->fd, tmp, sizeof(tmp), 0);
                if (rn > 0) {
                    if (cli_feed_wire_in(cli, tmp, (size_t)rn) != 0) break;
                } else if (rn == 0) {
                    cli->broken = 1;
                    break;
                } else if (errno == EINTR) {
                    continue;
                } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                    break;
                } else {
                    cli->broken = 1;
                    break;
                }
            }
        }
    }
}

LEAN_EXPORT lean_obj_res lean_net_client_ev_payload(b_lean_obj_arg cli_obj, lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    size_t len = cli ? cli->ev_payload_len : 0;
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0 && cli->ev_payload) {
        memcpy(lean_sarray_cptr(arr), cli->ev_payload, len);
    }
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res lean_net_client_ev_grpc_status(b_lean_obj_arg cli_obj, lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    return lean_io_result_mk_ok(lean_box_uint32(cli ? cli->ev_grpc_status : 13u));
}

LEAN_EXPORT lean_obj_res lean_net_client_ev_grpc_message(b_lean_obj_arg cli_obj, lean_obj_arg world) {
    (void)world;
    NetClient *cli = unwrap_client(cli_obj);
    const char *s = (cli && cli->ev_grpc_message) ? cli->ev_grpc_message : "";
    return lean_io_result_mk_ok(lean_mk_string(s));
}

/* ---- HTTP/1.1 Response Framing Completion Check ---- */

/* Returns 1 if complete (setting *out_consumed to total chunked body bytes),
 * 0 if incomplete, -1 on malformed chunked framing. */
static int http1_chunked_is_complete(const uint8_t *body, size_t len, size_t *out_consumed) {
    size_t pos = 0;
    while (pos < len) {
        const uint8_t *eol = NULL;
        for (size_t i = pos; i + 2 <= len; i++) {
            if (body[i] == '\r' && body[i + 1] == '\n') { eol = body + i; break; }
        }
        if (!eol) return 0;
        size_t sz_len = (size_t)(eol - (body + pos));
        uint64_t chunk_sz = 0;
        if (cli_parse_u64_hex_chunk((const char *)(body + pos), sz_len, &chunk_sz) != 0) {
            return -1;
        }
        pos = (size_t)(eol - body) + 2;
        if (chunk_sz == 0) {
            /* Consume optional trailers until empty CRLF line. */
            for (;;) {
                if (len - pos < 2) return 0;
                if (body[pos] == '\r' && body[pos + 1] == '\n') {
                    if (out_consumed) *out_consumed = pos + 2;
                    return 1;
                }
                const uint8_t *teol = NULL;
                for (size_t i = pos; i + 2 <= len; i++) {
                    if (body[i] == '\r' && body[i + 1] == '\n') { teol = body + i; break; }
                }
                if (!teol) return 0;
                pos = (size_t)(teol - body) + 2;
            }
        }
        if (chunk_sz > len - pos || (len - pos) - (size_t)chunk_sz < 2) return 0;
        if (body[pos + (size_t)chunk_sz] != '\r' || body[pos + (size_t)chunk_sz + 1] != '\n') {
            return -1;
        }
        pos += (size_t)chunk_sz + 2;
    }
    return 0;
}

typedef struct {
    int headers_parsed;
    size_t hdr_end;
    int status_code;
    int http_minor;
    int peer_close;
    int has_content_len;
    uint64_t content_len;
    int is_chunked;
    int has_explicit_len;
    size_t total_len;
} Http1RespFraming;

/* Returns 1 if full HTTP/1.1 response is buffered (setting st->total_len),
 * 0 if more bytes needed, -1 on malformed framing. */
static int http1_resp_check_complete(const CliBuf *buf, int is_head, Http1RespFraming *st) {
    const uint8_t *p = cbuf_ptr(buf);
    size_t avail = cbuf_avail(buf);
    if (!st->headers_parsed) {
        size_t hdr_end = 0;
        int found = 0;
        for (size_t i = 0; i + 4 <= avail; i++) {
            if (p[i] == '\r' && p[i + 1] == '\n' && p[i + 2] == '\r' && p[i + 3] == '\n') {
                hdr_end = i;
                found = 1;
                break;
            }
        }
        if (!found) return 0;
        st->headers_parsed = 1;
        st->hdr_end = hdr_end;
        st->http_minor = 1;

        char *hdr = cxstrdup_n((const char *)p, hdr_end);
        if (!hdr) return -1;

        /* Parse status line: HTTP/1.x <status> ... */
        char *first_eol = strstr(hdr, "\r\n");
        if (first_eol) *first_eol = '\0';
        if (strncasecmp(hdr, "HTTP/1.", 7) == 0 && hdr[7] == '0') {
            st->http_minor = 0;
        }
        char *sp = strchr(hdr, ' ');
        if (sp) {
            while (*sp == ' ') sp++;
            uint64_t sc = 0;
            size_t slen = 0;
            while (sp[slen] >= '0' && sp[slen] <= '9') slen++;
            if (slen > 0 && cli_parse_u64_dec(sp, slen, &sc) == 0 && sc <= 999) {
                st->status_code = (int)sc;
            }
        }

        int saw_conn_close = 0;
        int saw_conn_keepalive = 0;
        char *line = first_eol ? (first_eol + 2) : NULL;
        while (line && *line != '\0') {
            char *next = strstr(line, "\r\n");
            if (next) *next = '\0';
            char *colon = strchr(line, ':');
            if (colon) {
                size_t kl = (size_t)(colon - line);
                const char *v = colon + 1;
                while (*v == ' ' || *v == '\t') v++;
                size_t vl = strlen(v);
                while (vl > 0 && (v[vl - 1] == ' ' || v[vl - 1] == '\t')) vl--;
                if (kl == 14 && strncasecmp(line, "content-length", 14) == 0) {
                    uint64_t cl = 0;
                    if (cli_parse_u64_dec(v, vl, &cl) == 0) {
                        st->has_content_len = 1;
                        st->content_len = cl;
                    }
                } else if (kl == 17 && strncasecmp(line, "transfer-encoding", 17) == 0) {
                    char *tmp = cxstrdup_n(v, vl);
                    if (tmp) {
                        for (char *q = tmp; *q; q++) *q = (char)tolower((unsigned char)*q);
                        if (strstr(tmp, "chunked") != NULL) st->is_chunked = 1;
                        free(tmp);
                    }
                } else if (kl == 10 && strncasecmp(line, "connection", 10) == 0) {
                    char *tmp = cxstrdup_n(v, vl);
                    if (tmp) {
                        for (char *q = tmp; *q; q++) *q = (char)tolower((unsigned char)*q);
                        if (strstr(tmp, "close") != NULL) saw_conn_close = 1;
                        if (strstr(tmp, "keep-alive") != NULL) saw_conn_keepalive = 1;
                        free(tmp);
                    }
                }
            }
            line = next ? (next + 2) : NULL;
        }
        free(hdr);

        if (saw_conn_close || (st->http_minor == 0 && !saw_conn_keepalive)) {
            st->peer_close = 1;
        }
    }

    if (is_head || st->status_code == 204 || st->status_code == 304) {
        st->has_explicit_len = 1;
        st->total_len = st->hdr_end + 4;
        return 1;
    }

    size_t body_avail = avail - (st->hdr_end + 4);
    if (st->is_chunked) {
        size_t consumed = 0;
        int rc = http1_chunked_is_complete(p + st->hdr_end + 4, body_avail, &consumed);
        if (rc > 0) {
            st->has_explicit_len = 1;
            st->total_len = st->hdr_end + 4 + consumed;
        }
        return rc;
    }
    if (st->has_content_len) {
        st->has_explicit_len = 1;
        if (body_avail >= st->content_len) {
            st->total_len = st->hdr_end + 4 + (size_t)st->content_len;
            return 1;
        }
        return 0;
    }
    return 0;
}

/* Shared validated HTTP/1.1 request serializer.
 * Returns 0 on success, -1 on validation error, -2 on buffer overflow/OOM. */
static int http1_validate_and_build_req(const char *host, uint16_t port, const char *unix_path,
                                        b_lean_obj_arg method_obj, b_lean_obj_arg path_obj,
                                        b_lean_obj_arg hdr_names_obj, b_lean_obj_arg hdr_vals_obj,
                                        b_lean_obj_arg body_obj, int keep_alive,
                                        CliBuf *req, int *out_caller_wants_close) {
    if (out_caller_wants_close) *out_caller_wants_close = 0;
    if (cli_validate_http_str(method_obj, 0, 0, 0) != 0 ||
        cli_validate_http_str(path_obj, 0, 0, 1) != 0) {
        return -1;
    }
    size_t nh = lean_array_size(hdr_names_obj);
    if (lean_array_size(hdr_vals_obj) < nh) nh = lean_array_size(hdr_vals_obj);
    int caller_has_host = 0;
    int caller_has_conn = 0;
    for (size_t i = 0; i < nh; i++) {
        b_lean_obj_arg k_obj = lean_array_get_core(hdr_names_obj, i);
        b_lean_obj_arg v_obj = lean_array_get_core(hdr_vals_obj, i);
        if (cli_validate_http_str(k_obj, 0, 0, 0) != 0 ||
            cli_validate_http_str(v_obj, 1, 1, 1) != 0) {
            return -1;
        }
        const char *ks = lean_string_cstr(k_obj);
        const char *vs = lean_string_cstr(v_obj);
        if (strcasecmp(ks, "host") == 0) {
            caller_has_host = 1;
        } else if (strcasecmp(ks, "connection") == 0) {
            caller_has_conn = 1;
            if (out_caller_wants_close) {
                char *tmp = cxstrdup(vs);
                if (tmp) {
                    for (char *q = tmp; *q; q++) *q = (char)tolower((unsigned char)*q);
                    if (strstr(tmp, "close") != NULL) *out_caller_wants_close = 1;
                    free(tmp);
                }
            }
        }
    }

    const char *method = lean_string_cstr(method_obj);
    const char *path = lean_string_cstr(path_obj);
    const uint8_t *body = lean_sarray_cptr(body_obj);
    size_t body_len = lean_sarray_size(body_obj);

    if (cbuf_append(req, (const uint8_t *)method, strlen(method), MAX_WIRE_BUF) != 0 ||
        cbuf_append(req, (const uint8_t *)" ", 1, MAX_WIRE_BUF) != 0 ||
        cbuf_append(req, (const uint8_t *)path, strlen(path), MAX_WIRE_BUF) != 0 ||
        cbuf_append(req, (const uint8_t *)" HTTP/1.1\r\n", 11, MAX_WIRE_BUF) != 0) {
        return -2;
    }
    if (!caller_has_host) {
        char host_hdr[300];
        format_host_port_header(host, port, unix_path, host_hdr, sizeof(host_hdr));
        if (cbuf_append(req, (const uint8_t *)"Host: ", 6, MAX_WIRE_BUF) != 0 ||
            cbuf_append(req, (const uint8_t *)host_hdr, strlen(host_hdr), MAX_WIRE_BUF) != 0 ||
            cbuf_append(req, (const uint8_t *)"\r\n", 2, MAX_WIRE_BUF) != 0) {
            return -2;
        }
    }
    for (size_t i = 0; i < nh; i++) {
        const char *k = lean_string_cstr(lean_array_get_core(hdr_names_obj, i));
        const char *v = lean_string_cstr(lean_array_get_core(hdr_vals_obj, i));
        if (cbuf_append(req, (const uint8_t *)k, strlen(k), MAX_WIRE_BUF) != 0 ||
            cbuf_append(req, (const uint8_t *)": ", 2, MAX_WIRE_BUF) != 0 ||
            cbuf_append(req, (const uint8_t *)v, strlen(v), MAX_WIRE_BUF) != 0 ||
            cbuf_append(req, (const uint8_t *)"\r\n", 2, MAX_WIRE_BUF) != 0) {
            return -2;
        }
    }
    char cl_line[160];
    int cl_n;
    if (caller_has_conn) {
        cl_n = snprintf(cl_line, sizeof(cl_line), "Content-Length: %zu\r\n\r\n", body_len);
    } else {
        cl_n = snprintf(cl_line, sizeof(cl_line), "Content-Length: %zu\r\nConnection: %s\r\n\r\n",
                        body_len, keep_alive ? "keep-alive" : "close");
    }
    if (cl_n <= 0 ||
        cbuf_append(req, (const uint8_t *)cl_line, (size_t)cl_n, MAX_WIRE_BUF) != 0 ||
        cbuf_append(req, body, body_len, MAX_WIRE_BUF) != 0) {
        return -2;
    }
    return 0;
}

/* Perform one HTTP/1.1 exchange over an open socket (optional TLS memory BIOs).
 * Returns:
 *   0  : success (raw_resp contains response; *out_comp > 0 if framed complete, *out_peer_eof if EOF)
 *  -1  : I/O or TLS error (*out_got_resp_bytes indicates whether any response bytes were received)
 *  -2  : timeout */
static int http1_exchange_once(int fd, SSL *ssl, BIO *rbio, BIO *wbio,
                               const uint8_t *req_data, size_t req_len,
                               int is_head, uint32_t max_resp, uint64_t deadline,
                               CliBuf *raw_resp, Http1RespFraming *framing,
                               int *out_comp, int *out_peer_eof, int *out_got_resp_bytes) {
    *out_comp = 0;
    *out_peer_eof = 0;
    *out_got_resp_bytes = 0;

    CliBuf wire_out;
    cbuf_init(&wire_out);

    if (ssl) {
        size_t off = 0;
        uint8_t tmp[16384];
        while (off < req_len) {
            size_t chunk = req_len - off;
            if (chunk > (size_t)INT32_MAX) chunk = (size_t)INT32_MAX;
            ERR_clear_error();
            int wn = SSL_write(ssl, req_data + off, (int)chunk);
            if (wn <= 0) {
                ERR_clear_error();
                cbuf_free(&wire_out);
                return -1;
            }
            off += (size_t)wn;
            for (;;) {
                int bn = BIO_read(wbio, tmp, (int)sizeof(tmp));
                if (bn > 0) {
                    if (cbuf_append(&wire_out, tmp, (size_t)bn, MAX_WIRE_BUF) != 0) {
                        cbuf_free(&wire_out);
                        return -1;
                    }
                } else {
                    break;
                }
            }
        }
    } else {
        if (cbuf_append(&wire_out, req_data, req_len, MAX_WIRE_BUF) != 0) {
            cbuf_free(&wire_out);
            return -1;
        }
    }

    int done_read = 0;
    uint8_t tmp[16384];

    /* Check if pre-buffered leftover bytes already contain a full response. */
    if (cbuf_avail(raw_resp) > 0) {
        *out_got_resp_bytes = 1;
        int comp = http1_resp_check_complete(raw_resp, is_head, framing);
        if (comp < 0) { cbuf_free(&wire_out); return -1; }
        if (comp > 0) { *out_comp = comp; done_read = 1; }
    }

    while (!done_read) {
        while (cbuf_avail(&wire_out) > 0) {
            ssize_t sn = send(fd, cbuf_ptr(&wire_out), cbuf_avail(&wire_out), CLI_SEND_FLAGS);
            if (sn > 0) cbuf_consume(&wire_out, (size_t)sn);
            else if (sn < 0 && errno == EINTR) continue;
            else if (sn < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
            else { cbuf_free(&wire_out); return -1; }
        }
        uint64_t now = cli_now_ms();
        if (now >= deadline) { cbuf_free(&wire_out); return -2; }
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = POLLIN | (cbuf_avail(&wire_out) > 0 ? POLLOUT : 0);
        pfd.revents = 0;
        int pr = poll(&pfd, 1, (int)(deadline - now));
        if (pr < 0 && errno == EINTR) continue;
        if (pr <= 0) { cbuf_free(&wire_out); return -2; }
        if (pfd.revents & (POLLIN | POLLHUP | POLLERR)) {
            for (;;) {
                ssize_t rn = recv(fd, tmp, sizeof(tmp), 0);
                if (rn > 0) {
                    if (ssl) {
                        if (BIO_write(rbio, tmp, (int)rn) <= 0) { cbuf_free(&wire_out); return -1; }
                        uint8_t plain[16384];
                        for (;;) {
                            ERR_clear_error();
                            int sr = SSL_read(ssl, plain, (int)sizeof(plain));
                            if (sr > 0) {
                                *out_got_resp_bytes = 1;
                                if (cbuf_append(raw_resp, plain, (size_t)sr, max_resp) != 0) {
                                    cbuf_free(&wire_out); return -1;
                                }
                            } else {
                                int err = SSL_get_error(ssl, sr);
                                if (err == SSL_ERROR_ZERO_RETURN) {
                                    *out_peer_eof = 1;
                                    done_read = 1;
                                    break;
                                }
                                if (err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE) break;
                                ERR_clear_error();
                                cbuf_free(&wire_out);
                                return -1;
                            }
                        }
                    } else {
                        *out_got_resp_bytes = 1;
                        if (cbuf_append(raw_resp, tmp, (size_t)rn, max_resp) != 0) {
                            cbuf_free(&wire_out); return -1;
                        }
                    }
                    int comp = http1_resp_check_complete(raw_resp, is_head, framing);
                    if (comp < 0) { cbuf_free(&wire_out); return -1; }
                    if (comp > 0) {
                        *out_comp = comp;
                        done_read = 1;
                        break;
                    }
                } else if (rn == 0) {
                    *out_peer_eof = 1;
                    done_read = 1;
                    break;
                } else if (errno == EINTR) {
                    continue;
                } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                    break;
                } else {
                    cbuf_free(&wire_out);
                    return -1;
                }
            }
        }
    }

    cbuf_free(&wire_out);
    return 0;
}

/* ---- Native One-Shot HTTP/1.1 + TLS 1.3 / mTLS Client ---- */

LEAN_EXPORT lean_obj_res lean_net_http1_request(b_lean_obj_arg host_obj,
                                                uint16_t port,
                                                b_lean_obj_arg unix_path_obj,
                                                uint8_t use_tls,
                                                b_lean_obj_arg ca_obj,
                                                b_lean_obj_arg cert_obj,
                                                b_lean_obj_arg key_obj,
                                                b_lean_obj_arg server_name_obj,
                                                uint8_t verify_peer,
                                                uint8_t min_tls13,
                                                b_lean_obj_arg method_obj,
                                                b_lean_obj_arg path_obj,
                                                b_lean_obj_arg hdr_names_obj,
                                                b_lean_obj_arg hdr_vals_obj,
                                                b_lean_obj_arg body_obj,
                                                uint32_t timeout_ms,
                                                uint32_t max_resp_bytes,
                                                lean_obj_arg world) {
    (void)world;
    cli_ignore_sigpipe();

    const char *host = lean_string_cstr(host_obj);
    const char *unix_path = lean_string_cstr(unix_path_obj);
    const char *ca = lean_string_cstr(ca_obj);
    const char *cert = lean_string_cstr(cert_obj);
    const char *key = lean_string_cstr(key_obj);
    const char *sni = lean_string_cstr(server_name_obj);
    const char *method = lean_string_cstr(method_obj);
    int is_head = (strcasecmp(method, "HEAD") == 0);

    CliBuf req;
    cbuf_init(&req);
    int vrc = http1_validate_and_build_req(host, port, unix_path, method_obj, path_obj,
                                           hdr_names_obj, hdr_vals_obj, body_obj, 0, &req, NULL);
    if (vrc == -1) {
        cbuf_free(&req);
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("http1 invalid method, path, or header (CRLF/NUL/space rejected)")));
    }
    if (vrc != 0) {
        cbuf_free(&req);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 request build failed")));
    }

    uint32_t to = timeout_ms ? timeout_ms : 15000;
    uint32_t max_resp = max_resp_bytes ? max_resp_bytes : DEFAULT_MAX_MSG_BYTES;
    if (max_resp > MAX_ALLOWED_MSG_BYTES) max_resp = MAX_ALLOWED_MSG_BYTES;
    uint64_t deadline = cli_now_ms() + to;

    int fd = cli_connect_socket(host, port, unix_path, to);
    if (fd < 0) {
        cbuf_free(&req);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 connect failed")));
    }

    SSL_CTX *ctx = NULL;
    SSL *ssl = NULL;
    BIO *rbio = NULL;
    BIO *wbio = NULL;
    CliBuf wire_out;
    CliBuf raw_resp;
    cbuf_init(&wire_out);
    cbuf_init(&raw_resp);

    if (use_tls) {
        static const uint8_t alpn_h1[] = { 8, 'h', 't', 't', 'p', '/', '1', '.', '1' };
        ctx = cli_create_ssl_ctx(ca, cert, key, verify_peer ? 1 : 0,
                                 min_tls13 ? 1 : 0, alpn_h1, sizeof(alpn_h1));
        if (!ctx) goto fail_tls;
        ssl = SSL_new(ctx);
        rbio = BIO_new(BIO_s_mem());
        wbio = BIO_new(BIO_s_mem());
        if (!ssl || !rbio || !wbio) {
            if (ssl) SSL_free(ssl);
            else { if (rbio) BIO_free(rbio); if (wbio) BIO_free(wbio); }
            ssl = NULL;
            goto fail_tls;
        }
        SSL_set_bio(ssl, rbio, wbio);
        const char *target = (sni && sni[0] != '\0') ? sni : (host[0] ? host : "localhost");
        if (cli_configure_tls_host_verify(ssl, target, verify_peer ? 1 : 0) != 0) goto fail_tls;
        if (cli_tls_handshake(fd, ssl, rbio, wbio, &wire_out, deadline) != 0) goto fail_tls;
    }

    Http1RespFraming framing;
    memset(&framing, 0, sizeof(framing));
    int comp = 0, peer_eof = 0, got_bytes = 0;
    int erc = http1_exchange_once(fd, ssl, rbio, wbio, cbuf_ptr(&req), cbuf_avail(&req),
                                  is_head, max_resp, deadline, &raw_resp, &framing,
                                  &comp, &peer_eof, &got_bytes);
    cbuf_free(&req);
    if (erc == -2) goto fail_timeout;
    if (erc != 0) goto fail_io;

    size_t rlen = (comp > 0 && framing.total_len <= cbuf_avail(&raw_resp))
                  ? framing.total_len : cbuf_avail(&raw_resp);
    lean_obj_res out = lean_alloc_sarray(1, rlen, rlen);
    if (rlen > 0) memcpy(lean_sarray_cptr(out), cbuf_ptr(&raw_resp), rlen);

    cbuf_free(&raw_resp);
    cbuf_free(&wire_out);
    if (ssl) SSL_free(ssl);
    if (ctx) SSL_CTX_free(ctx);
    close(fd);
    return lean_io_result_mk_ok(out);

fail_tls:
    cbuf_free(&req);
    cbuf_free(&raw_resp);
    cbuf_free(&wire_out);
    if (ssl) SSL_free(ssl);
    if (ctx) SSL_CTX_free(ctx);
    close(fd);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 TLS handshake failed")));

fail_timeout:
    cbuf_free(&raw_resp);
    cbuf_free(&wire_out);
    if (ssl) SSL_free(ssl);
    if (ctx) SSL_CTX_free(ctx);
    close(fd);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 request timed out")));

fail_io:
    cbuf_free(&raw_resp);
    cbuf_free(&wire_out);
    if (ssl) SSL_free(ssl);
    if (ctx) SSL_CTX_free(ctx);
    close(fd);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 I/O failed")));
}

/* ---- Persistent Keep-Alive HTTP/1.1 + TLS 1.3 / mTLS Client Session ---- */

#define HTTP1_SESSION_IDLE_TIMEOUT_MS 60000ULL

typedef struct {
    int closed;
    char *host;
    uint16_t port;
    char *unix_path;
    int use_tls;
    char *server_name;
    int verify_peer;
    uint32_t connect_timeout_ms;
    uint32_t io_timeout_ms;
    uint32_t max_resp_bytes;

    SSL_CTX *ssl_ctx;
    int fd;
    SSL *ssl;
    BIO *rbio;
    BIO *wbio;
    CliBuf rx_extra;
    uint64_t last_used_ms;
} NetHttpSession;

static void http1_session_disconnect(NetHttpSession *s) {
    if (s->ssl) {
        ERR_clear_error();
        SSL_free(s->ssl);
        s->ssl = NULL;
        s->rbio = NULL;
        s->wbio = NULL;
    }
    if (s->fd >= 0) {
        close(s->fd);
        s->fd = -1;
    }
    cbuf_free(&s->rx_extra);
    cbuf_init(&s->rx_extra);
    s->last_used_ms = 0;
}

static void http1_session_teardown(NetHttpSession *s) {
    if (!s || s->closed) return;
    s->closed = 1;
    http1_session_disconnect(s);
    if (s->ssl_ctx) { SSL_CTX_free(s->ssl_ctx); s->ssl_ctx = NULL; }
    free(s->host); s->host = NULL;
    free(s->unix_path); s->unix_path = NULL;
    free(s->server_name); s->server_name = NULL;
}

static lean_external_class *g_net_http1_class = NULL;
static pthread_once_t g_net_http1_once = PTHREAD_ONCE_INIT;

static void net_http1_finalizer(void *ptr) {
    NetHttpSession *s = (NetHttpSession *)ptr;
    if (!s) return;
    http1_session_teardown(s);
    free(s);
}

static void net_http1_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_net_http1_class(void) {
    g_net_http1_class = lean_register_external_class(net_http1_finalizer, net_http1_foreach);
}

static lean_external_class *get_net_http1_class(void) {
    pthread_once(&g_net_http1_once, init_net_http1_class);
    return g_net_http1_class;
}

static NetHttpSession *unwrap_http1_session(b_lean_obj_arg obj) {
    NetHttpSession *s = (NetHttpSession *)lean_get_external_data(obj);
    if (!s || s->closed) return NULL;
    return s;
}

/* Check whether an idle keep-alive socket is still healthy; silently drains TLS 1.3
 * post-handshake control records (e.g. NewSessionTicket) if readable, and marks the
 * socket stale (returns 1) on EOF, errors, or ANY unsolicited readable application bytes
 * (e.g. server idle-timeout 408 Request Timeout) so the next request never desyncs. */
static int http1_session_is_stale(NetHttpSession *s, uint64_t now_ms) {
    if (s->fd < 0) return 1;
    if (cbuf_avail(&s->rx_extra) > 0) return 1;
    if (s->last_used_ms > 0 && now_ms > s->last_used_ms &&
        (now_ms - s->last_used_ms) > HTTP1_SESSION_IDLE_TIMEOUT_MS) {
        return 1;
    }
    struct pollfd pfd;
    pfd.fd = s->fd;
    pfd.events = POLLIN | POLLERR | POLLHUP;
    pfd.revents = 0;
    int pr = poll(&pfd, 1, 0);
    if (pr < 0) return 1;
    if (pr == 0) return 0;
    if (pfd.revents & (POLLERR | POLLHUP | POLLNVAL)) return 1;
    if (pfd.revents & POLLIN) {
        if (!s->ssl) {
            /* On an idle non-pipelined plaintext HTTP/1.1 socket, POLLIN means either
             * peer FIN/EOF or unsolicited response bytes (e.g. 408); reconnect cleanly. */
            return 1;
        }
        /* For TLS, consume non-application records (e.g. TLS 1.3 NewSessionTicket).
         * Any decrypted application byte (sr > 0), close_notify, or EOF marks stale! */
        uint8_t tmp[4096];
        for (;;) {
            ssize_t rn = recv(s->fd, tmp, sizeof(tmp), 0);
            if (rn > 0) {
                if (BIO_write(s->rbio, tmp, (int)rn) <= 0) return 1;
                uint8_t plain[256];
                for (;;) {
                    ERR_clear_error();
                    int sr = SSL_read(s->ssl, plain, (int)sizeof(plain));
                    if (sr > 0) {
                        /* Unsolicited decrypted application data (e.g. 408) -> stale! */
                        return 1;
                    }
                    int err = SSL_get_error(s->ssl, sr);
                    if (err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE) break;
                    ERR_clear_error();
                    return 1;
                }
            } else if (rn == 0) {
                return 1;
            } else if (errno == EINTR) {
                continue;
            } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                break;
            } else {
                return 1;
            }
        }
    }
    return 0;
}

static int http1_session_ensure_connected(NetHttpSession *s, uint64_t deadline, int *out_reused) {
    uint64_t now = cli_now_ms();
    if (s->fd >= 0 && !http1_session_is_stale(s, now)) {
        *out_reused = 1;
        return 0;
    }
    http1_session_disconnect(s);
    *out_reused = 0;

    if (now >= deadline) return -2;
    uint64_t rem = deadline - now;
    uint32_t cto = s->connect_timeout_ms;
    if (rem < cto) cto = (uint32_t)rem;
    if (cto == 0) cto = 1;

    int fd = cli_connect_socket(s->host, s->port, s->unix_path, cto);
    if (fd < 0) return -1;

    if (s->use_tls) {
        SSL *ssl = SSL_new(s->ssl_ctx);
        BIO *rbio = BIO_new(BIO_s_mem());
        BIO *wbio = BIO_new(BIO_s_mem());
        if (!ssl || !rbio || !wbio) {
            if (ssl) SSL_free(ssl);
            else { if (rbio) BIO_free(rbio); if (wbio) BIO_free(wbio); }
            close(fd);
            return -3;
        }
        SSL_set_bio(ssl, rbio, wbio);
        const char *target = (s->server_name && s->server_name[0] != '\0')
                             ? s->server_name : (s->host[0] ? s->host : "localhost");
        if (cli_configure_tls_host_verify(ssl, target, s->verify_peer) != 0) {
            SSL_free(ssl);
            close(fd);
            return -3;
        }
        CliBuf wire_out;
        cbuf_init(&wire_out);
        uint64_t hs_deadline = now + cto;
        if (hs_deadline > deadline) hs_deadline = deadline;
        int hrc = cli_tls_handshake(fd, ssl, rbio, wbio, &wire_out, hs_deadline);
        cbuf_free(&wire_out);
        if (hrc != 0) {
            SSL_free(ssl);
            close(fd);
            return -3;
        }
        s->ssl = ssl;
        s->rbio = rbio;
        s->wbio = wbio;
    }
    s->fd = fd;
    s->last_used_ms = cli_now_ms();
    return 0;
}

LEAN_EXPORT lean_obj_res lean_net_http1_session_new(b_lean_obj_arg host_obj,
                                                    uint16_t port,
                                                    b_lean_obj_arg unix_path_obj,
                                                    uint8_t use_tls,
                                                    b_lean_obj_arg ca_obj,
                                                    b_lean_obj_arg cert_obj,
                                                    b_lean_obj_arg key_obj,
                                                    b_lean_obj_arg server_name_obj,
                                                    uint8_t verify_peer,
                                                    uint8_t min_tls13,
                                                    uint32_t connect_timeout_ms,
                                                    uint32_t io_timeout_ms,
                                                    uint32_t max_resp_bytes,
                                                    lean_obj_arg world) {
    (void)world;
    cli_ignore_sigpipe();

    const char *host = lean_string_cstr(host_obj);
    const char *unix_path = lean_string_cstr(unix_path_obj);
    const char *ca = lean_string_cstr(ca_obj);
    const char *cert = lean_string_cstr(cert_obj);
    const char *key = lean_string_cstr(key_obj);
    const char *sni = lean_string_cstr(server_name_obj);

    SSL_CTX *ctx = NULL;
    if (use_tls) {
        static const uint8_t alpn_h1[] = { 8, 'h', 't', 't', 'p', '/', '1', '.', '1' };
        ctx = cli_create_ssl_ctx(ca, cert, key, verify_peer ? 1 : 0,
                                 min_tls13 ? 1 : 0, alpn_h1, sizeof(alpn_h1));
        if (!ctx) {
            return lean_io_result_mk_error(
                lean_mk_io_user_error(lean_mk_string("http1 session SSL_CTX init failed")));
        }
    }

    NetHttpSession *s = (NetHttpSession *)calloc(1, sizeof(NetHttpSession));
    if (!s) {
        if (ctx) SSL_CTX_free(ctx);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 session OOM")));
    }
    s->host = cxstrdup(host);
    s->port = port;
    s->unix_path = cxstrdup(unix_path);
    s->use_tls = use_tls ? 1 : 0;
    s->server_name = cxstrdup(sni);
    s->verify_peer = verify_peer ? 1 : 0;
    s->connect_timeout_ms = connect_timeout_ms ? connect_timeout_ms : 5000u;
    s->io_timeout_ms = io_timeout_ms ? io_timeout_ms : 15000u;
    s->max_resp_bytes = max_resp_bytes ? max_resp_bytes : DEFAULT_MAX_MSG_BYTES;
    if (s->max_resp_bytes > MAX_ALLOWED_MSG_BYTES) s->max_resp_bytes = MAX_ALLOWED_MSG_BYTES;
    s->ssl_ctx = ctx;
    s->fd = -1;
    cbuf_init(&s->rx_extra);

    if (!s->host || !s->unix_path || !s->server_name) {
        http1_session_teardown(s);
        free(s);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 session OOM")));
    }

    lean_obj_res ext = lean_alloc_external(get_net_http1_class(), s);
    return lean_io_result_mk_ok(ext);
}

LEAN_EXPORT lean_obj_res lean_net_http1_session_close(b_lean_obj_arg sess_obj, lean_obj_arg world) {
    (void)world;
    NetHttpSession *s = (NetHttpSession *)lean_get_external_data(sess_obj);
    if (s && !s->closed) {
        http1_session_teardown(s);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_net_http1_session_request(b_lean_obj_arg sess_obj,
                                                        b_lean_obj_arg method_obj,
                                                        b_lean_obj_arg path_obj,
                                                        b_lean_obj_arg hdr_names_obj,
                                                        b_lean_obj_arg hdr_vals_obj,
                                                        b_lean_obj_arg body_obj,
                                                        uint32_t timeout_ms,
                                                        lean_obj_arg world) {
    (void)world;
    NetHttpSession *s = unwrap_http1_session(sess_obj);
    if (!s) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 session closed")));
    }

    const char *method = lean_string_cstr(method_obj);
    int is_head = (strcasecmp(method, "HEAD") == 0);
    int caller_wants_close = 0;

    CliBuf req;
    cbuf_init(&req);
    int vrc = http1_validate_and_build_req(s->host, s->port, s->unix_path, method_obj, path_obj,
                                           hdr_names_obj, hdr_vals_obj, body_obj, 1,
                                           &req, &caller_wants_close);
    if (vrc == -1) {
        cbuf_free(&req);
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("http1 invalid method, path, or header (CRLF/NUL/space rejected)")));
    }
    if (vrc != 0) {
        cbuf_free(&req);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 request build failed")));
    }

    uint32_t to = timeout_ms ? timeout_ms : s->io_timeout_ms;
    uint64_t deadline = cli_now_ms() + to;

    for (int attempt = 0; attempt < 2; attempt++) {
        int reused = 0;
        int crc = http1_session_ensure_connected(s, deadline, &reused);
        if (crc != 0) {
            cbuf_free(&req);
            if (crc == -2) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 connect timed out")));
            if (crc == -3) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 TLS handshake failed")));
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 connect failed")));
        }

        CliBuf raw_resp;
        cbuf_init(&raw_resp);
        if (cbuf_avail(&s->rx_extra) > 0) {
            if (cbuf_append(&raw_resp, cbuf_ptr(&s->rx_extra), cbuf_avail(&s->rx_extra), s->max_resp_bytes) != 0) {
                cbuf_free(&raw_resp);
                http1_session_disconnect(s);
                if (reused && attempt == 0) continue;
                cbuf_free(&req);
                return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 buffer error")));
            }
            cbuf_free(&s->rx_extra);
            cbuf_init(&s->rx_extra);
        }

        Http1RespFraming framing;
        memset(&framing, 0, sizeof(framing));
        int comp = 0, peer_eof = 0, got_bytes = 0;
        int erc = http1_exchange_once(s->fd, s->ssl, s->rbio, s->wbio,
                                      cbuf_ptr(&req), cbuf_avail(&req),
                                      is_head, s->max_resp_bytes, deadline,
                                      &raw_resp, &framing, &comp, &peer_eof, &got_bytes);

        /* Transparent single retry if a reused keep-alive socket died BEFORE any response bytes arrived. */
        if ((erc == -1 || (erc == 0 && peer_eof && !got_bytes)) && reused && !got_bytes && attempt == 0) {
            cbuf_free(&raw_resp);
            http1_session_disconnect(s);
            continue;
        }

        if (erc != 0) {
            cbuf_free(&raw_resp);
            cbuf_free(&req);
            http1_session_disconnect(s);
            if (erc == -2) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 request timed out")));
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 I/O failed")));
        }

        size_t avail = cbuf_avail(&raw_resp);
        size_t rlen = (comp > 0 && framing.total_len <= avail) ? framing.total_len : avail;
        lean_obj_res out = lean_alloc_sarray(1, rlen, rlen);
        if (rlen > 0) memcpy(lean_sarray_cptr(out), cbuf_ptr(&raw_resp), rlen);

        int keep = (!peer_eof && !framing.peer_close && framing.has_explicit_len &&
                    !caller_wants_close && comp > 0);
        if (keep) {
            if (avail > rlen) {
                if (cbuf_append(&s->rx_extra, cbuf_ptr(&raw_resp) + rlen, avail - rlen, s->max_resp_bytes) != 0) {
                    http1_session_disconnect(s);
                } else {
                    s->last_used_ms = cli_now_ms();
                }
            } else {
                s->last_used_ms = cli_now_ms();
            }
        } else {
            http1_session_disconnect(s);
        }

        cbuf_free(&raw_resp);
        cbuf_free(&req);
        return lean_io_result_mk_ok(out);
    }

    cbuf_free(&req);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("http1 I/O failed")));
}
