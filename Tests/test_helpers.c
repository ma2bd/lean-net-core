/*
 * Tests/test_helpers.c
 *
 * Test-only C FFI helpers linked exclusively into `netcore_test` (NEVER into
 * `libnetcore_ffi` or downstream production TCBs).
 *
 * Provides:
 * - `lean_netcore_test_send_sigterm`: self-deliver SIGTERM for graceful shutdown tests
 * - `lean_netcore_test_poll_fd_readable`: `poll(POLLIN)` probe for Linux `eventfd` wakeFd tests
 * - `lean_netcore_test_drain_eventfd`: non-blocking 8-byte `eventfd` drain returning counter
 * - `lean_netcore_test_raw_tcp_exchange`: raw TCP request/response (supports IPv4 & IPv6)
 * - `lean_netcore_test_tls_send_and_close_notify`: sends TLS 1.3 request + immediate `close_notify`
 * - `lean_netcore_test_h2c_http_get`: minimal `nghttp2` HTTP/2 non-gRPC GET returning response headers + body
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <lean/lean.h>

#include <arpa/inet.h>
#include <errno.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <unistd.h>

#include <nghttp2/nghttp2.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

static int test_tcp_connect(const char *host, uint16_t port) {
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    if (getaddrinfo(host, port_str, &hints, &res) != 0 || !res) {
        return -1;
    }

    int fd = -1;
    for (struct addrinfo *rp = res; rp; rp = rp->ai_next) {
        fd = socket(rp->ai_family, rp->ai_socktype, rp->ai_protocol);
        if (fd < 0) continue;
        struct timeval tv;
        tv.tv_sec = 3;
        tv.tv_usec = 0;
        setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        if (connect(fd, rp->ai_addr, rp->ai_addrlen) == 0) {
            break;
        }
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);
    return fd;
}

static lean_obj_res mk_byte_array(const uint8_t *data, size_t len) {
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(arr), data, len);
    }
    return arr;
}

/* 1. Self-deliver SIGTERM */
LEAN_EXPORT lean_obj_res lean_netcore_test_send_sigterm(lean_obj_arg world) {
    (void)world;
    kill(getpid(), SIGTERM);
    return lean_io_result_mk_ok(lean_box(0));
}

/* 2. Poll an fd for readability (POLLIN) up to timeout_ms */
LEAN_EXPORT lean_obj_res lean_netcore_test_poll_fd_readable(uint32_t fd_bits,
                                                            uint32_t timeout_ms,
                                                            lean_obj_arg world) {
    (void)world;
    int fd = (int)(int32_t)fd_bits;
    if (fd < 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    struct pollfd pfd;
    memset(&pfd, 0, sizeof(pfd));
    pfd.fd = fd;
    pfd.events = POLLIN;
    int rc;
    do {
        rc = poll(&pfd, 1, (int)timeout_ms);
    } while (rc < 0 && errno == EINTR);
    uint8_t ready = (rc > 0 && (pfd.revents & POLLIN)) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(ready));
}

/* 3. Non-blocking drain of an 8-byte Linux eventfd */
LEAN_EXPORT lean_obj_res lean_netcore_test_drain_eventfd(uint32_t fd_bits, lean_obj_arg world) {
    (void)world;
    int fd = (int)(int32_t)fd_bits;
    uint64_t val = 0;
    if (fd >= 0) {
        ssize_t n = read(fd, &val, sizeof(val));
        if (n != (ssize_t)sizeof(val)) {
            val = 0;
        }
    }
    return lean_io_result_mk_ok(lean_box_uint64(val));
}

/* 4. Raw TCP send + optional shutdown(WR) + read response */
LEAN_EXPORT lean_obj_res lean_netcore_test_raw_tcp_exchange(b_lean_obj_arg host_obj,
                                                            uint16_t port,
                                                            b_lean_obj_arg req_obj,
                                                            lean_obj_arg world) {
    (void)world;
    const char *host = lean_string_cstr(host_obj);
    const uint8_t *req = lean_sarray_cptr(req_obj);
    size_t req_len = lean_sarray_size(req_obj);

    int fd = test_tcp_connect(host, port);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("raw_tcp_exchange connect failed")));
    }

    size_t sent = 0;
    while (sent < req_len) {
        ssize_t n = send(fd, req + sent, req_len - sent, 0);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            close(fd);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("raw_tcp_exchange send failed")));
        }
        sent += (size_t)n;
    }

    uint8_t buf[65536];
    size_t got = 0;
    while (got < sizeof(buf)) {
        ssize_t n = recv(fd, buf + got, sizeof(buf) - got, 0);
        if (n > 0) {
            got += (size_t)n;
            /* Stop early once we have a complete Content-Length response if connection stays open */
            buf[got < sizeof(buf) ? got : sizeof(buf) - 1] = '\0';
        } else if (n == 0) {
            break;
        } else {
            if (errno == EINTR) continue;
            break;
        }
    }
    close(fd);
    return lean_io_result_mk_ok(mk_byte_array(buf, got));
}

/* 5. TLS 1.3 request + immediate TLS close_notify (SSL_shutdown) in same flow */
LEAN_EXPORT lean_obj_res lean_netcore_test_tls_send_and_close_notify(b_lean_obj_arg host_obj,
                                                                     uint16_t port,
                                                                     b_lean_obj_arg ca_obj,
                                                                     b_lean_obj_arg cert_obj,
                                                                     b_lean_obj_arg key_obj,
                                                                     b_lean_obj_arg req_obj,
                                                                     lean_obj_arg world) {
    (void)world;
    const char *host = lean_string_cstr(host_obj);
    const char *ca_file = lean_string_cstr(ca_obj);
    const char *cert_file = lean_string_cstr(cert_obj);
    const char *key_file = lean_string_cstr(key_obj);
    const uint8_t *req = lean_sarray_cptr(req_obj);
    size_t req_len = lean_sarray_size(req_obj);

    int fd = test_tcp_connect(host, port);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("tls_close_notify connect failed")));
    }

    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    if (!ctx) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("SSL_CTX_new failed")));
    }
    SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION);
    if (ca_file[0] != '\0') {
        if (SSL_CTX_load_verify_locations(ctx, ca_file, NULL) != 1) {
            SSL_CTX_free(ctx);
            close(fd);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("CA load failed")));
        }
    }
    if (cert_file[0] != '\0' && key_file[0] != '\0') {
        if (SSL_CTX_use_certificate_chain_file(ctx, cert_file) != 1 ||
            SSL_CTX_use_PrivateKey_file(ctx, key_file, SSL_FILETYPE_PEM) != 1) {
            SSL_CTX_free(ctx);
            close(fd);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("client cert/key load failed")));
        }
    }
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);

    SSL *ssl = SSL_new(ctx);
    if (!ssl) {
        SSL_CTX_free(ctx);
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("SSL_new failed")));
    }
    struct in_addr v4;
    struct in6_addr v6;
    if (inet_pton(AF_INET, host, &v4) == 1 || inet_pton(AF_INET6, host, &v6) == 1) {
        X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), host);
    } else {
        SSL_set_tlsext_host_name(ssl, host);
        SSL_set1_host(ssl, host);
    }
    SSL_set_fd(ssl, fd);

    ERR_clear_error();
    if (SSL_connect(ssl) != 1) {
        SSL_free(ssl);
        SSL_CTX_free(ctx);
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("tls_close_notify SSL_connect failed")));
    }

    size_t sent = 0;
    while (sent < req_len) {
        ERR_clear_error();
        int n = SSL_write(ssl, req + sent, (int)(req_len - sent));
        if (n <= 0) {
            SSL_free(ssl);
            SSL_CTX_free(ctx);
            close(fd);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("tls_close_notify SSL_write failed")));
        }
        sent += (size_t)n;
    }

    /* Immediately send TLS close_notify right after the request bytes! */
    ERR_clear_error();
    (void)SSL_shutdown(ssl);

    /* Now read the server's response that must still be processed despite immediate close_notify */
    uint8_t resp[65536];
    size_t got = 0;
    while (got < sizeof(resp)) {
        ERR_clear_error();
        int n = SSL_read(ssl, resp + got, (int)(sizeof(resp) - got));
        if (n > 0) {
            got += (size_t)n;
        } else {
            break;
        }
    }

    SSL_free(ssl);
    SSL_CTX_free(ctx);
    close(fd);
    return lean_io_result_mk_ok(mk_byte_array(resp, got));
}

/* 6. Minimal h2c HTTP/2 non-gRPC GET probe returning "name: value\n...\n\n<body>" */
typedef struct {
    char headers[8192];
    size_t headers_len;
    uint8_t body[16384];
    size_t body_len;
    int done;
} H2ProbeState;

static int h2_probe_on_header(nghttp2_session *session,
                              const nghttp2_frame *frame,
                              const uint8_t *name, size_t namelen,
                              const uint8_t *value, size_t valuelen,
                              uint8_t flags, void *user_data) {
    (void)session;
    (void)flags;
    H2ProbeState *st = (H2ProbeState *)user_data;
    if (frame->hd.type == NGHTTP2_HEADERS) {
        size_t need = namelen + 2 + valuelen + 1;
        if (st->headers_len + need < sizeof(st->headers)) {
            memcpy(st->headers + st->headers_len, name, namelen);
            st->headers_len += namelen;
            st->headers[st->headers_len++] = ':';
            st->headers[st->headers_len++] = ' ';
            memcpy(st->headers + st->headers_len, value, valuelen);
            st->headers_len += valuelen;
            st->headers[st->headers_len++] = '\n';
        }
    }
    return 0;
}

static int h2_probe_on_data(nghttp2_session *session, uint8_t flags,
                            int32_t stream_id, const uint8_t *data, size_t len,
                            void *user_data) {
    (void)session;
    (void)flags;
    (void)stream_id;
    H2ProbeState *st = (H2ProbeState *)user_data;
    size_t avail = sizeof(st->body) - st->body_len;
    size_t cp = len < avail ? len : avail;
    if (cp > 0) {
        memcpy(st->body + st->body_len, data, cp);
        st->body_len += cp;
    }
    return 0;
}

static int h2_probe_on_stream_close(nghttp2_session *session, int32_t stream_id,
                                    uint32_t error_code, void *user_data) {
    (void)session;
    (void)stream_id;
    (void)error_code;
    H2ProbeState *st = (H2ProbeState *)user_data;
    st->done = 1;
    return 0;
}

LEAN_EXPORT lean_obj_res lean_netcore_test_h2c_http_get(b_lean_obj_arg host_obj,
                                                        uint16_t port,
                                                        b_lean_obj_arg path_obj,
                                                        lean_obj_arg world) {
    (void)world;
    const char *host = lean_string_cstr(host_obj);
    const char *path = lean_string_cstr(path_obj);

    int fd = test_tcp_connect(host, port);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("h2c_http_get connect failed")));
    }

    H2ProbeState st;
    memset(&st, 0, sizeof(st));

    nghttp2_session_callbacks *cbs = NULL;
    nghttp2_session_callbacks_new(&cbs);
    nghttp2_session_callbacks_set_on_header_callback(cbs, h2_probe_on_header);
    nghttp2_session_callbacks_set_on_data_chunk_recv_callback(cbs, h2_probe_on_data);
    nghttp2_session_callbacks_set_on_stream_close_callback(cbs, h2_probe_on_stream_close);

    nghttp2_session *sess = NULL;
    if (nghttp2_session_client_new(&sess, cbs, &st) != 0) {
        nghttp2_session_callbacks_del(cbs);
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("nghttp2_session_client_new failed")));
    }
    nghttp2_session_callbacks_del(cbs);

    nghttp2_submit_settings(sess, NGHTTP2_FLAG_NONE, NULL, 0);

    char auth[128];
    snprintf(auth, sizeof(auth), "%s:%u", host, (unsigned)port);
    nghttp2_nv nva[4] = {
        { (uint8_t *)":method", (uint8_t *)"GET", 7, 3, NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)":scheme", (uint8_t *)"http", 7, 4, NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)":authority", (uint8_t *)auth, 10, strlen(auth), NGHTTP2_NV_FLAG_NONE },
        { (uint8_t *)":path", (uint8_t *)path, 5, strlen(path), NGHTTP2_NV_FLAG_NONE }
    };
    int32_t sid = nghttp2_submit_request(sess, NULL, nva, 4, NULL, NULL);
    if (sid <= 0) {
        nghttp2_session_del(sess);
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("nghttp2_submit_request failed")));
    }

    for (int iter = 0; iter < 64 && !st.done; iter++) {
        for (;;) {
            const uint8_t *out = NULL;
            ssize_t olen = nghttp2_session_mem_send(sess, &out);
            if (olen <= 0) break;
            size_t sent = 0;
            while (sent < (size_t)olen) {
                ssize_t n = send(fd, out + sent, (size_t)olen - sent, 0);
                if (n <= 0) break;
                sent += (size_t)n;
            }
        }
        if (st.done) break;
        uint8_t tmp[4096];
        ssize_t r = recv(fd, tmp, sizeof(tmp), 0);
        if (r <= 0) break;
        if (nghttp2_session_mem_recv(sess, tmp, (size_t)r) < 0) break;
    }

    nghttp2_session_del(sess);
    close(fd);

    size_t total = st.headers_len + 1 + st.body_len;
    lean_obj_res arr = lean_alloc_sarray(1, total, total);
    uint8_t *dst = lean_sarray_cptr(arr);
    if (st.headers_len > 0) memcpy(dst, st.headers, st.headers_len);
    dst[st.headers_len] = '\n';
    if (st.body_len > 0) memcpy(dst + st.headers_len + 1, st.body, st.body_len);
    return lean_io_result_mk_ok(arr);
}
