/* Graceful uv_shutdown queues behind pending writes. Aborting must wake
 * those writes even when the peer has stopped reading. */
#include <lean/lean.h>

#if defined(TLS13_TCP_REQUIRE_435) && TLS13_TCP_REQUIRE_435
#ifdef __APPLE__
#include <dlfcn.h>
#endif
#include <errno.h>
#include <string.h>
#include <sys/socket.h>

#if !defined(LEAN_VERSION_MAJOR) || LEAN_VERSION_MAJOR != 4 || \
    !defined(LEAN_VERSION_MINOR) || LEAN_VERSION_MINOR != 35 || \
    !defined(LEAN_VERSION_PATCH) || LEAN_VERSION_PATCH != 0 || \
    !defined(LEAN_VERSION_IS_RELEASE) || LEAN_VERSION_IS_RELEASE != 1 || \
    !defined(LEAN_SPECIAL_VERSION_DESC)
#error "The descriptor backend requires stable Lean 4.35.0"
#endif
_Static_assert(sizeof(LEAN_SPECIAL_VERSION_DESC) == 1, "The descriptor backend requires stable Lean 4.35.0");
#define TLS13_TCP_FD435
#elif defined(TLS13_HAVE_LEAN_UV_TCP_CLOSE) && TLS13_HAVE_LEAN_UV_TCP_CLOSE && \
      defined(LEAN_VERSION_MAJOR) && LEAN_VERSION_MAJOR == 4 && \
      defined(LEAN_VERSION_MINOR) && LEAN_VERSION_MINOR >= 37
#define TLS13_TCP_CLOSE
#endif

#if defined(TLS13_TCP_FD435) || defined(TLS13_TCP_CLOSE)

/* The TCP external class itself is private to the runtime. */
extern lean_obj_res lean_uv_tcp_new(void);
extern lean_obj_res lean_uv_tcp_getpeername(b_lean_obj_arg socket);

#ifdef TLS13_TCP_FD435
/* Lean does not install uv.h. Use libuv's public POSIX accessor. libuv
 * can be a transitive dependency of libleanshared. Darwin's two-level
 * namespace requires looking up that symbol at runtime. */
struct uv_handle_s;
typedef int uv_fileno_fn(const struct uv_handle_s *, int *);
#ifndef __APPLE__
#ifdef __ELF__
#pragma weak uv_fileno
#endif
extern uv_fileno_fn uv_fileno;
#endif
#endif

/* Get the runtime's class from an unbound socket. Concurrent first calls
 * may each create a probe, but all obtain the same process-wide class. */
static bool is_tcp_socket(b_lean_obj_arg socket) {
  static _Atomic(lean_external_class *) tcp_class;
  if (lean_is_scalar(socket) || !lean_is_external(socket)) return false;
  if (!tcp_class) {
    lean_object *probe = lean_uv_tcp_new();
    if (lean_io_result_is_ok(probe))
      tcp_class = lean_get_external_class(lean_io_result_get_value(probe));
    lean_dec(probe);
  }
  return tcp_class && lean_get_external_class(socket) == tcp_class;
}

#ifdef TLS13_TCP_FD435
static int stop_direction(int fd, int direction) {
  int rc;
  do {
    rc = shutdown(fd, direction);
  } while (rc < 0 && errno == EINTR);
  return rc == 0 || errno == ENOTCONN ? 0 : errno;
}

static lean_obj_res abort_tcp(lean_obj_arg socket, lean_obj_arg descriptor, lean_obj_arg world) {
  (void)world;
  int fd = (int)lean_unbox(descriptor);
  /* Attempt both halves even if a peer FIN has already closed one. */
  int read_error = stop_direction(fd, SHUT_RD);
  int write_error = stop_direction(fd, SHUT_WR);
  /* This reference prevents finalization and fd reuse until both calls
   * return. Only Lean's finalizer calls uv_close. The descriptor is boxed
   * as an immediate scalar. */
  lean_dec(socket);
  if (read_error || write_error)
    return lean_io_result_mk_error(lean_decode_io_error(read_error ? read_error : write_error, NULL));
  return lean_io_result_mk_ok(lean_box(0));
}
#else
extern lean_obj_res lean_uv_tcp_close(b_lean_obj_arg socket);

static lean_obj_res abort_tcp(lean_obj_arg socket, lean_obj_arg world) {
  (void)world;
  lean_obj_res result = lean_uv_tcp_close(socket);
  lean_dec(socket);
  return result;
}
#endif

LEAN_EXPORT lean_obj_res tls13_tcp_abort_action(lean_obj_arg socket) {
  if (!is_tcp_socket(socket)) {
    lean_dec(socket);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("TLS requires a Lean TCP socket")));
  }

  /* Check that the socket is connected. On Lean 4.35.0 this also
   * synchronizes descriptor capture with the loop.
   * lean_uv_tcp_getpeername takes and releases the same global_ev mutex
   * held across uv_run. Lean stops reading before resolving recv?, but
   * libuv can still update UV_HANDLE_READ_PARTIAL after the callback.
   * This barrier waits for that work. The caller owns an idle socket:
   * no pending requests, no read watcher and no new I/O until we return.
   * The strong reference also excludes the finalizer, so the handle is
   * now quiescent even though the loop can service other sockets. */
  lean_object *peer = lean_uv_tcp_getpeername(socket);
  if (!lean_io_result_is_ok(peer)) {
    lean_dec(socket);
    return peer;
  }
  lean_dec(peer);

#ifdef TLS13_TCP_FD435
  /* lean_uv_tcp_socket_object starts with m_uv_tcp. Copy just the pointer
   * without aliasing the private struct. */
  const struct uv_handle_s *handle;
  memcpy(&handle, lean_get_external_data(socket), sizeof(handle));
#ifdef __APPLE__
  uv_fileno_fn *get_fd = (uv_fileno_fn *)dlsym(RTLD_DEFAULT, "uv_fileno");
#else
  uv_fileno_fn *get_fd = uv_fileno;
#endif
  if (!get_fd) {
    lean_dec(socket);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("TLS cannot resolve libuv's uv_fileno")));
  }
  int fd;
  if (get_fd(handle, &fd) != 0 || fd < 0) {
    lean_dec(socket);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("TLS cannot obtain the TCP socket descriptor")));
  }
  lean_object *action = lean_alloc_closure((void *)abort_tcp, 3, 2);
  lean_closure_set(action, 0, socket);
  lean_closure_set(action, 1, lean_box((size_t)fd));
#else
  lean_object *action = lean_alloc_closure((void *)abort_tcp, 2, 1);
  lean_closure_set(action, 0, socket);
#endif
  return lean_io_result_mk_ok(action);
}

#else
LEAN_EXPORT lean_obj_res tls13_tcp_abort_action(lean_obj_arg socket) {
  lean_dec(socket);
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(
      "Tls.IO.Transport.ofTCP is unavailable on this Lean build. "
      "Use stable Lean 4.35.0, a supported Lean 4.37+ build with native TCP close, "
      "or a custom Tls.IO.Transport.")));
}
#endif
