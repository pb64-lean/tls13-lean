/* NIST ECDSA and ECDH on SEC 1 uncompressed points and big-endian scalars.
 * Nonces are explicit inputs. The shim clears its workspaces before return.
 * HACL's exponentiation routine can leave intermediates in its own stack
 * frame, outside the shim's control. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#include "nist_ec_curve.h"
#include "nist_ec_scalar.h"

static int digest_width(size_t size, int handshake) {
  return size == 32 || size == 48 || size == 64 || (handshake && size == 20);
}

static lean_obj_res some_bytes(const uint8_t *bytes, size_t size) {
  lean_object *array = lean_alloc_sarray(1, size, size);
  memcpy(lean_sarray_cptr(array), bytes, size);
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, array);
  return some;
}

/* Runtime counterpart of the Lean validScalar predicate. In particular the
 * private-scalar guards in Lean never construct a variable-size Nat. */
LEAN_EXPORT uint8_t tls13_ecdsa_valid_scalar(uint8_t tag, b_lean_obj_arg bytes) {
  const nist_curve *curve = nist_get_curve(tag);
  if (!curve || lean_sarray_size(bytes) != curve->width) return 0;

  ec_scalar n, value;
  scalar_from_be(n, curve->n, curve->width);
  scalar_from_be(value, lean_sarray_cptr(bytes), curve->width);
  uint8_t valid = scalar_in_range(scalar_limbs(curve), n, value);
  Lib_Memzero0_memzero0(value, sizeof(value));
  Lib_Memzero0_memzero0(n, sizeof(n));
  return valid;
}

LEAN_EXPORT lean_obj_res tls13_ecdsa_public_key(uint8_t tag, b_lean_obj_arg scalar) {
  const nist_curve *curve = nist_get_curve(tag);
  if (!curve || tag == 0 || !tls13_ecdsa_valid_scalar(tag, scalar)) return lean_box(0);

  struct { nist_point g, q; uint8_t encoded[133]; } t;
  nist_generator(curve, &t.g);
  nist_point_mul(curve, &t.q, &t.g, lean_sarray_cptr(scalar));
  int ok = nist_point_encode(curve, t.encoded, &t.q);
  lean_obj_res result = ok ? some_bytes(t.encoded, 1 + 2 * curve->width) : lean_box(0);
  Lib_Memzero0_memzero0(&t, sizeof(t));
  return result;
}

/* Both r and s must have passed the order check, and q must be a finite
 * group point. Complete addition also covers cancellation and doubling. */
static int verify_signature(const nist_curve *curve, ec_order *order, const nist_point *q,
                            const uint8_t *digest, size_t size, ec_scalar r, ec_scalar s) {
  struct {
    ec_scalar z, inverse, u1, u2, reduced_x;
    nist_point g, first, second, sum;
    uint8_t bytes[66];
  } t;
  digest_scalar(t.z, order, curve, digest, size);
  scalar_inverse(t.inverse, order, curve, s);
  scalar_mul_mod(t.u1, order, t.z, t.inverse);
  scalar_mul_mod(t.u2, order, r, t.inverse);
  nist_generator(curve, &t.g);
  scalar_to_be(t.bytes, curve->width, t.u1);
  nist_point_mul(curve, &t.first, &t.g, t.bytes);
  scalar_to_be(t.bytes, curve->width, t.u2);
  nist_point_mul(curve, &t.second, q, t.bytes);
  nist_point_add(curve, &t.sum, &t.first, &t.second);
  int ok = nist_point_x(curve, t.bytes, &t.sum);
  if (ok) {
    scalar_reduce_be(t.reduced_x, order, t.bytes, curve->width);
    ok = (int)(Hacl_Bignum64_eq_mask(order->mont.len, t.reduced_x, r) & 1);
  }
  Lib_Memzero0_memzero0(&t, sizeof(t));
  return ok;
}

static lean_obj_res sign_digest(uint8_t tag, b_lean_obj_arg private_bytes,
                               b_lean_obj_arg digest, b_lean_obj_arg nonce, int handshake) {
  const nist_curve *curve = nist_get_curve(tag);
  size_t size = lean_sarray_size(digest);
  if (!curve || (tag == 0 && !handshake) || !digest_width(size, handshake) ||
      lean_sarray_size(private_bytes) != curve->width || lean_sarray_size(nonce) != curve->width)
    return lean_box(0);

  struct {
    ec_order order;
    ec_scalar d, k, inverse, r, s, z, rd, sum;
    nist_point g, nonce_point, q;
    uint8_t bytes[132];
  } t;
  lean_obj_res result = lean_box(0);
  order_init(&t.order, curve);
  uint32_t len = t.order.mont.len;
  scalar_from_be(t.d, lean_sarray_cptr(private_bytes), curve->width);
  scalar_from_be(t.k, lean_sarray_cptr(nonce), curve->width);
  if (!(scalar_in_range(len, t.order.n, t.d) & scalar_in_range(len, t.order.n, t.k))) goto done;

  nist_generator(curve, &t.g);
  nist_point_mul(curve, &t.nonce_point, &t.g, lean_sarray_cptr(nonce));
  if (!nist_point_x(curve, t.bytes, &t.nonce_point)) goto done;
  scalar_reduce_be(t.r, &t.order, t.bytes, curve->width);
  digest_scalar(t.z, &t.order, curve, lean_sarray_cptr(digest), size);
  scalar_mul_mod(t.rd, &t.order, t.r, t.d);
  Hacl_Bignum64_add_mod(len, t.order.n, t.z, t.rd, t.sum);
  scalar_inverse(t.inverse, &t.order, curve, t.k);
  scalar_mul_mod(t.s, &t.order, t.inverse, t.sum);
  if (!(scalar_in_range(len, t.order.n, t.r) & scalar_in_range(len, t.order.n, t.s))) goto done;

  nist_point_mul(curve, &t.q, &t.g, lean_sarray_cptr(private_bytes));
  if (!verify_signature(curve, &t.order, &t.q, lean_sarray_cptr(digest), size, t.r, t.s)) goto done;
  scalar_to_be(t.bytes, curve->width, t.r);
  scalar_to_be(t.bytes + curve->width, curve->width, t.s);
  result = some_bytes(t.bytes, 2 * curve->width);
done:
  Lib_Memzero0_memzero0(&t, sizeof(t));
  return result;
}

LEAN_EXPORT lean_obj_res tls13_ecdsa_sign_digest(uint8_t tag, b_lean_obj_arg scalar,
                                                 b_lean_obj_arg digest, b_lean_obj_arg nonce) {
  return sign_digest(tag, scalar, digest, nonce, 0);
}

LEAN_EXPORT lean_obj_res tls13_ecdsa_sign_handshake_digest(uint8_t tag, b_lean_obj_arg scalar,
                                                           b_lean_obj_arg digest, b_lean_obj_arg nonce) {
  return sign_digest(tag, scalar, digest, nonce, 1);
}

LEAN_EXPORT uint8_t tls13_ecdsa_verify_digest(uint8_t tag, b_lean_obj_arg point,
                                              b_lean_obj_arg digest, b_lean_obj_arg r, b_lean_obj_arg s) {
  const nist_curve *curve = nist_get_curve(tag);
  size_t size = lean_sarray_size(digest);
  if (!curve || !digest_width(size, 1) || lean_sarray_size(point) != 1 + 2 * curve->width ||
      lean_sarray_size(r) != curve->width || lean_sarray_size(s) != curve->width) return 0;
  struct { ec_order order; nist_point q; ec_scalar r, s; } t;
  uint8_t ok = 0;
  if (!nist_point_decode(curve, &t.q, lean_sarray_cptr(point))) goto done;
  order_init(&t.order, curve);
  scalar_from_be(t.r, lean_sarray_cptr(r), curve->width);
  scalar_from_be(t.s, lean_sarray_cptr(s), curve->width);
  if (scalar_in_range(t.order.mont.len, t.order.n, t.r) &&
      scalar_in_range(t.order.mont.len, t.order.n, t.s))
    ok = (uint8_t)verify_signature(curve, &t.order, &t.q, lean_sarray_cptr(digest), size, t.r, t.s);
done:
  Lib_Memzero0_memzero0(&t, sizeof(t));
  return ok;
}

LEAN_EXPORT lean_obj_res tls13_ecdh(uint8_t tag, b_lean_obj_arg scalar, b_lean_obj_arg peer) {
  const nist_curve *curve = nist_get_curve(tag);
  if (!curve || (tag != 1 && tag != 2) || lean_sarray_size(peer) != 1 + 2 * curve->width ||
      !tls13_ecdsa_valid_scalar(tag, scalar)) return lean_box(0);

  struct { nist_point q, shared; uint8_t x[66]; } t;
  lean_obj_res result = lean_box(0);
  if (nist_point_decode(curve, &t.q, lean_sarray_cptr(peer))) {
    nist_point_mul(curve, &t.shared, &t.q, lean_sarray_cptr(scalar));
    if (nist_point_x(curve, t.x, &t.shared))
      result = some_bytes(t.x, curve->width);
  }
  Lib_Memzero0_memzero0(&t, sizeof(t));
  return result;
}
