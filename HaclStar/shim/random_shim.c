/* The only system entropy boundary. Never publish a short read. */
#include <lean/lean.h>

#if defined(__linux__)
#include <errno.h>
#include <stdio.h>
#include <sys/random.h>
#include "lib_memzero0.h"
#elif defined(__APPLE__)
#include <stdlib.h>
#else
#error "tls13_os_random_bytes needs Linux or macOS"
#endif

LEAN_EXPORT lean_obj_res tls13_os_random_bytes(size_t len) {
  if (len > 1048576) {
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("OS randomness request exceeds 1 MiB")));
  }
  lean_object *out = lean_alloc_sarray(1, len, len);
  uint8_t *buf = lean_sarray_cptr(out);
#if defined(__linux__)
  size_t remaining = len;
  while (remaining > 0) {
    ssize_t count = getrandom(buf, remaining, 0);
    if (count < 0 && errno == EINTR) continue;
    if (count <= 0) {
      int error = count < 0 ? errno : EIO;
      Lib_Memzero0_memzero0(lean_sarray_cptr(out), len);
      lean_dec(out);
      char message[64];
      snprintf(message, sizeof(message), "getrandom failed (errno %d)", error);
      return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
    }
    remaining -= (size_t)count;
    buf += count;
  }
#elif defined(__APPLE__)
  arc4random_buf(buf, len);
#endif
  return lean_io_result_mk_ok(out);
}
