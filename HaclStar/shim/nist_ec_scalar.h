#ifndef TLS13_NIST_EC_SCALAR_H
#define TLS13_NIST_EC_SCALAR_H

#include "Hacl_Bignum64.h"
#include "internal/Hacl_Bignum.h"
#include "lib_memzero0.h"
#include "nist_ec_curve.h"
#include "p384_scalar_64.c"

/* Order arithmetic uses ordinary little-endian radix-2^64 limbs. These are
 * independent of the chosen representation for the curve's base field. */
typedef uint64_t ec_scalar[9];

typedef struct {
  ec_scalar n, r2, n_minus_two;
  Hacl_Bignum_MontArithmetic_bn_mont_ctx_u64 mont;
} ec_order;

static void scalar_from_be(ec_scalar out, const uint8_t *bytes, size_t size) {
  memset(out, 0, sizeof(ec_scalar));
  for (size_t i = 0; i < size; ++i)
    out[i / 8] |= (uint64_t)bytes[size - 1 - i] << (8 * (i % 8));
}

static void scalar_to_be(uint8_t *out, size_t width, const ec_scalar value) {
  for (size_t i = 0; i < width; ++i)
    out[width - 1 - i] = (uint8_t)(value[i / 8] >> (8 * (i % 8)));
}

static uint32_t scalar_limbs(const nist_curve *curve) {
  return (curve->bits + 63) / 64;
}

static void order_init(ec_order *order, const nist_curve *curve) {
  uint32_t len = scalar_limbs(curve);
  scalar_from_be(order->n, curve->n, curve->width);
  memcpy(order->n_minus_two, order->n, sizeof(ec_scalar));
  /* Every supported order has low limb >= 2, so there is no borrow. */
  order->n_minus_two[0] -= 2;
  /* Same public Montgomery parameters as Hacl_Bignum64_mont_ctx_init,
   * with caller-owned storage. n has exactly len significant limbs. */
  Hacl_Bignum_Montgomery_bn_precomp_r2_mod_n_u64(len, 64 * (len - 1),
                                                 order->n, order->r2);
  order->mont = (Hacl_Bignum_MontArithmetic_bn_mont_ctx_u64){
    .len = len, .n = order->n, .r2 = order->r2,
    .mu = Hacl_Bignum_ModInvLimb_mod_inv_uint64(order->n[0])
  };
}

static uint8_t scalar_in_range(uint32_t len, ec_scalar n, ec_scalar value) {
  ec_scalar zero = {0};
  uint64_t valid = Hacl_Bignum64_lt_mask(len, value, n)
                 & ~Hacl_Bignum64_eq_mask(len, value, zero);
  return (uint8_t)(valid & 1);
}

/* HACL's reducer takes a double-width little-endian operand. Loading the
 * bytes into the low half zero-extends short digests and affine x values. */
static void scalar_reduce_be(ec_scalar out, ec_order *order,
                             const uint8_t *bytes, size_t size) {
  uint64_t value[2 * 9] = {0};
  scalar_from_be(value, bytes, size);
  Hacl_Bignum64_mod_precomp(&order->mont, value, out);
  Lib_Memzero0_memzero0(value, sizeof(value));
}

static void digest_scalar(ec_scalar out, ec_order *order, const nist_curve *curve,
                          const uint8_t *digest, size_t size) {
  /* When truncation is necessary the order size is byte-aligned. Even the
   * longest admitted digest (512 bits) fits P-521 without a shift. */
  size_t used = size < curve->width ? size : curve->width;
  scalar_reduce_be(out, order, digest, used);
}

static void scalar_mul_mod(ec_scalar out, ec_order *order, ec_scalar a, ec_scalar b) {
  if (order->mont.len == 6) {  /* P-384 */
    struct { fiat_p384_scalar_montgomery_domain_field_element a, b, product; } t;
    fiat_p384_scalar_to_montgomery(t.a, a);
    fiat_p384_scalar_to_montgomery(t.b, b);
    fiat_p384_scalar_mul(t.product, t.a, t.b);
    fiat_p384_scalar_from_montgomery(out, t.product);
    Lib_Memzero0_memzero0(&t, sizeof(t));
  } else {
    uint64_t product[2 * 9];
    Hacl_Bignum64_mul(order->mont.len, a, b, product);
    Hacl_Bignum64_mod_precomp(&order->mont, product, out);
    Lib_Memzero0_memzero0(product, sizeof(product));
  }
}

static void scalar_inverse(ec_scalar out, ec_order *order,
                           const nist_curve *curve, ec_scalar a) {
  Hacl_Bignum64_mod_exp_consttime_precomp(&order->mont, a, curve->bits,
                                          order->n_minus_two, out);
}

#endif
