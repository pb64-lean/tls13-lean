/* Bounded, blinded raw RSA. All bignum arithmetic uses the pinned HACL*
 * implementation. Encoded lengths, n, e and the raw/CRT choice are public.
 * Private value checks accumulate a mask until both public images are checked.
 * The caller supplies independent fresh blinding for each operation. */
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "Hacl_Bignum64.h"
#include "internal/Hacl_Bignum.h"
#include "lib_memzero0.h"

#define MAX_RSA_BYTES 1025U

typedef Hacl_Bignum_MontArithmetic_bn_mont_ctx_u64 MontCtx;

static int component_width(b_lean_obj_arg v, size_t bound) {
  size_t len = lean_sarray_size(v);
  return len > 0 && len <= bound;
}

static int positive_bytes(b_lean_obj_arg v, size_t bound) {
  return component_width(v, bound) && lean_sarray_cptr(v)[0] != 0;
}

static uint32_t limb_count(b_lean_obj_arg v) {
  return ((uint32_t)lean_sarray_size(v) + 7U) / 8U;
}

/* Optimizing Clang can turn masks in HACL's Karatsuba corrections and
 * almost-Montgomery carry correction into branches. An odd storage length
 * selects HACL's schoolbook multiplication and squaring at every size.
 * At least one zero guard limb gives N < R/2^64, with R the Montgomery
 * radix. REDC computes (T + j*N)/R, j < R. For exponentiation the operands
 * are < 2N, so T < 4N^2 < R*N: REDC stays < 2N, its carry past R is
 * always zero, and the bound holds inductively. The same headroom is
 * enforced on the independent reductions below. */
static uint32_t storage_limbs(uint32_t value_limbs) {
  return (value_limbs + 1U) | 1U;
}

/* Widths have been checked before decoding. No private allocation or
 * alignment requirement for the borrowed big-endian byte strings. */
static void decode(b_lean_obj_arg v, uint32_t len, uint64_t *out) {
  const uint8_t *bytes = lean_sarray_cptr(v);
  size_t width = lean_sarray_size(v);
  memset(out, 0, len * sizeof(*out));
  for (size_t i = 0; i < width; ++i)
    out[i / 8] |= (uint64_t)bytes[width - 1 - i] << (8 * (i % 8));
}

/* Same verified precomputations as Hacl_Bignum64_mont_ctx_init. Borrow
 * caller-owned limbs so every copy, including mu and R^2, can be wiped.
 * Canonical odd moduli > 1 have 2^(64*(value_limbs-1)) < modulus. */
static void mont_context(MontCtx *ctx, uint32_t value_limbs, uint64_t *modulus, uint64_t *r2) {
  uint32_t len = storage_limbs(value_limbs);
  Hacl_Bignum_Montgomery_bn_precomp_r2_mod_n_u64(len, 64U * (value_limbs - 1U), modulus, r2);
  ctx->len = len;
  ctx->n = modulus;
  ctx->mu = Hacl_Bignum_ModInvLimb_mod_inv_uint64(modulus[0]);
  ctx->r2 = r2;
}

/* The first operand is reduced. Even if a malformed CRT coefficient
 * fills the second operand's storage, T < N*R and REDC < 2N. */
static void mul_mod(MontCtx *ctx, uint64_t *a, uint64_t *b, uint64_t *out) {
  uint64_t wide[2U * ctx->len];
  Hacl_Bignum64_mul(ctx->len, a, b, wide);
  Hacl_Bignum64_mod_precomp(ctx, wide, out);
  Lib_Memzero0_memzero0(wide, sizeof(wide));
}

/* Keep GCC and Clang from turning a secret bitmask back into conditional
 * control flow. This empty register constraint emits no instructions. */
static inline uint64_t mask_barrier(uint64_t mask) {
  __asm__("" : "+r"(mask));
  return mask;
}

/* Private field widths are checked before entering the worker. Evaluate
 * the remaining positive_bytes condition as a mask for each field. */
static uint64_t canonical_mask(b_lean_obj_arg value) {
  return mask_barrier(0ULL - (uint64_t)(lean_sarray_cptr(value)[0] != 0));
}

/* Binary extended GCD. Maintain u = a*r and v = inv*r modulo n, with v
 * odd. For odd u, move the smaller operand to v and subtract it from u.
 * Halving u preserves the gcd and at least halves u*v every round. Initially
 * u*v < 2^(128*value_limbs), so u reaches zero within the fixed loop. The remaining
 * rounds preserve v (the gcd) and its coefficient inv. */
static uint64_t inverse_mask(MontCtx *ctx, uint32_t value_limbs, uint64_t *r, uint64_t *inv) {
  const uint32_t len = ctx->len;
  const size_t bytes = len * sizeof(uint64_t);
  uint64_t u[len], v[len], a[len], du[len], da[len], wide[2U * len];
  memcpy(u, r, bytes);
  memcpy(v, ctx->n, bytes);
  memset(a, 0, bytes);
  a[0] = 1;
  memset(inv, 0, bytes);

  for (uint32_t round = 0; round < 128U * value_limbs; ++round) {
    const uint64_t odd = mask_barrier(0ULL - (u[0] & 1U));
    const uint64_t borrow = Hacl_Bignum64_sub(len, u, v, du);
    const uint64_t swap = mask_barrier(odd & (0ULL - borrow));
    for (uint32_t i = 0; i < len; ++i) {
      const uint64_t uv = (u[i] ^ v[i]) & swap;
      u[i] ^= uv;
      v[i] ^= uv;
      const uint64_t ab = (a[i] ^ inv[i]) & swap;
      a[i] ^= ab;
      inv[i] ^= ab;
      wide[i] = v[i] & odd;
      wide[len + i] = inv[i] & odd;
    }
    Hacl_Bignum64_sub(len, u, wide, du);
    Hacl_Bignum64_sub_mod(len, ctx->n, a, wide + len, da);
    /* Divide the coefficient modulo odd n. The addition may carry above
     * the top limb even when both inputs are reduced. */
    const uint64_t add_n = mask_barrier(0ULL - (da[0] & 1U));
    for (uint32_t i = 0; i < len; ++i)
      wide[i] = ctx->n[i] & add_n;
    uint64_t a_hi = Hacl_Bignum64_add(len, da, wide, wide + len) << 63;
    uint64_t u_hi = 0;
    for (uint32_t i = len; i-- > 0;) {
      u[i] = (du[i] >> 1) | u_hi;
      u_hi = du[i] << 63;
      a[i] = (wide[len + i] >> 1) | a_hi;
      a_hi = wide[len + i] << 63;
    }
  }
  mul_mod(ctx, r, inv, du);
  memset(a, 0, bytes);
  a[0] = 1;
  uint64_t ok = Hacl_Bignum64_eq_mask(len, v, a) & Hacl_Bignum64_eq_mask(len, du, a);
  Lib_Memzero0_memzero0(u, sizeof(u));
  Lib_Memzero0_memzero0(v, sizeof(v));
  Lib_Memzero0_memzero0(a, sizeof(a));
  Lib_Memzero0_memzero0(du, sizeof(du));
  Lib_Memzero0_memzero0(da, sizeof(da));
  Lib_Memzero0_memzero0(wide, sizeof(wide));
  return ok;
}

/* Reduce double value-width chunks, keeping the guard limbs zero.
 * T < (R/2^64)^2 gives T/R + N < R, even in the initial reduction.
 * With a smaller factor, append successive chunks to the remainder. */
static void reduce_limbs(MontCtx *ctx, uint32_t chunk, uint32_t input_len,
                         uint64_t *input, uint64_t *out) {
  uint32_t offset = input_len <= 2U * chunk ? 0 : (input_len - chunk - 1U) / chunk * chunk;
  uint64_t wide[2U * ctx->len];
  memset(wide, 0, sizeof(wide));
  memcpy(wide, input + offset, (input_len - offset) * sizeof(*wide));
  Hacl_Bignum64_mod_precomp(ctx, wide, out);
  while (offset != 0) {
    offset -= chunk;
    memcpy(wide + chunk, out, chunk * sizeof(*wide));
    memcpy(wide, input + offset, chunk * sizeof(*wide));
    Hacl_Bignum64_mod_precomp(ctx, wide, out);
  }
  Lib_Memzero0_memzero0(wide, sizeof(wide));
}

typedef struct {
  b_lean_obj_arg n, e, d, p, q, dp, dq, qi, input, blind;
  uint8_t *out;
  int crt;
  uint64_t ok;
} Request;

/* For an invalid modulus, substitute an odd full-width value > 1 before
 * Montgomery setup. The validation mask still rejects the result. */
static uint64_t factor_mask(b_lean_obj_arg encoded, uint64_t *factor, uint64_t *one) {
  uint32_t len = limb_count(encoded);
  uint64_t ok = canonical_mask(encoded) & (0ULL - (factor[0] & 1U)) &
                Hacl_Bignum64_lt_mask(len, one, factor);
  uint64_t invalid = mask_barrier(~ok);
  for (uint32_t i = 0; i < len; ++i)
    factor[i] |= invalid;
  return ok;
}

static uint64_t crt_private(Request *req, MontCtx *n, uint64_t *blinded,
                            uint64_t *one, uint64_t *sig) {
  const uint32_t len = n->len, plen = limb_count(req->p), qlen = limb_count(req->q);
  uint64_t p[len], q[len], dp[len], dq[len], qi[len], product[2U * len], zero[len];
  decode(req->p, len, p);
  decode(req->q, len, q);
  decode(req->dp, len, dp);
  decode(req->dq, len, dq);
  decode(req->qi, len, qi);
  memset(zero, 0, sizeof(zero));
  uint64_t ok = canonical_mask(req->dp) & canonical_mask(req->dq) & canonical_mask(req->qi);
  /* Compare at full modulus width, including the high limbs of dp/dq/qi.
   * Narrowing these fields first could accept oversized invalid values. */
  ok &= Hacl_Bignum64_lt_mask(len, p, n->n) & Hacl_Bignum64_lt_mask(len, q, n->n);
  ok &= Hacl_Bignum64_lt_mask(len, dp, p) & Hacl_Bignum64_lt_mask(len, dq, q);
  ok &= Hacl_Bignum64_lt_mask(len, qi, p);
  Hacl_Bignum64_mul(len, p, q, product);
  ok &= Hacl_Bignum64_eq_mask(len, product, n->n) & Hacl_Bignum64_eq_mask(len, product + len, zero);
  ok &= factor_mask(req->p, p, one);
  ok &= factor_mask(req->q, q, one);

  const uint32_t ps = storage_limbs(plen), qs = storage_limbs(qlen);
  uint64_t pr2[ps], qr2[qs], bp[ps], bq[qs], m1[ps], diff[ps], m2[len], h[len];
  MontCtx mp, mq;
  mont_context(&mp, plen, p, pr2);
  mont_context(&mq, qlen, q, qr2);
  reduce_limbs(&mp, plen, limb_count(req->n), blinded, bp);
  reduce_limbs(&mq, qlen, limb_count(req->n), blinded, bq);
  Hacl_Bignum64_mod_exp_consttime_precomp(&mp, bp, 64U * plen, dp, m1);
  memset(m2, 0, sizeof(m2));
  Hacl_Bignum64_mod_exp_consttime_precomp(&mq, bq, 64U * qlen, dq, m2);
  reduce_limbs(&mp, plen, qlen, m2, bp);
  Hacl_Bignum64_sub_mod(ps, p, m1, bp, diff);
  memset(h, 0, sizeof(h));
  mul_mod(&mp, diff, qi, h);
  Hacl_Bignum64_mul(len, h, q, product);
  uint64_t carry = Hacl_Bignum64_add(len, product, m2, sig);
  ok &= (carry - 1U) & Hacl_Bignum64_eq_mask(len, product + len, zero);
  Lib_Memzero0_memzero0(&mp, sizeof(mp));
  Lib_Memzero0_memzero0(&mq, sizeof(mq));
  Lib_Memzero0_memzero0(p, sizeof(p));
  Lib_Memzero0_memzero0(q, sizeof(q));
  Lib_Memzero0_memzero0(dp, sizeof(dp));
  Lib_Memzero0_memzero0(dq, sizeof(dq));
  Lib_Memzero0_memzero0(qi, sizeof(qi));
  Lib_Memzero0_memzero0(product, sizeof(product));
  Lib_Memzero0_memzero0(pr2, sizeof(pr2));
  Lib_Memzero0_memzero0(qr2, sizeof(qr2));
  Lib_Memzero0_memzero0(bp, sizeof(bp));
  Lib_Memzero0_memzero0(bq, sizeof(bq));
  Lib_Memzero0_memzero0(m1, sizeof(m1));
  Lib_Memzero0_memzero0(diff, sizeof(diff));
  Lib_Memzero0_memzero0(m2, sizeof(m2));
  Lib_Memzero0_memzero0(h, sizeof(h));
  return ok;
}

/* Enforce the HACL exponentiation precondition on all paths, including
 * fault checks. Preserve the original range decision in the returned mask. */
static uint64_t require_reduced(uint32_t len, uint64_t *value, uint64_t *modulus) {
  uint64_t ok = mask_barrier(Hacl_Bignum64_lt_mask(len, value, modulus));
  for (uint32_t i = 0; i < len; ++i)
    value[i] &= ok;
  return ok;
}

static void *private_worker(void *arg) {
  Request *req = arg;
  const uint32_t value_limbs = limb_count(req->n), len = storage_limbs(value_limbs);
  uint64_t n[len], e, d[len], original[len], r[len], r2[len], one[len];
  uint64_t inv[len], re[len], blinded[len], sig_blinded[len], verified[len], sig[len];
  MontCtx mn;
  decode(req->n, len, n);
  decode(req->e, 1, &e);
  memset(one, 0, sizeof(one));
  one[0] = 1;
  if (!(n[0] & 1U) || !Hacl_Bignum64_lt_mask(len, one, n) ||
      !(e & 1U) || e <= 1U || e >= (1ULL << 31))
    goto cleanup;

  decode(req->d, len, d);
  decode(req->input, len, original);
  decode(req->blind, len, r);
  uint64_t ok = canonical_mask(req->d);
  ok &= Hacl_Bignum64_lt_mask(len, d, n) & Hacl_Bignum64_lt_mask(len, one, r);
  ok &= require_reduced(len, original, n);
  ok &= require_reduced(len, r, n);
  mont_context(&mn, value_limbs, n, r2);
  ok &= inverse_mask(&mn, value_limbs, r, inv);
  Hacl_Bignum64_mod_exp_consttime_precomp(&mn, r, 31U, &e, re);
  mul_mod(&mn, original, re, blinded);

  if (req->crt)
    ok &= crt_private(req, &mn, blinded, one, sig_blinded);
  else
    Hacl_Bignum64_mod_exp_consttime_precomp(&mn, blinded, 64U * value_limbs, d, sig_blinded);

  ok &= require_reduced(len, sig_blinded, n);
  Hacl_Bignum64_mod_exp_consttime_precomp(&mn, sig_blinded, 31U, &e, verified);
  ok &= Hacl_Bignum64_eq_mask(len, verified, blinded);
  mul_mod(&mn, sig_blinded, inv, sig);
  ok &= require_reduced(len, sig, n);
  Hacl_Bignum64_mod_exp_consttime_precomp(&mn, sig, 31U, &e, verified);
  ok &= Hacl_Bignum64_eq_mask(len, verified, original);
  Hacl_Bignum64_bn_to_bytes_be((uint32_t)lean_sarray_size(req->n), sig, req->out);
  req->ok = ok;
cleanup:
  Lib_Memzero0_memzero0(&mn, sizeof(mn));
  Lib_Memzero0_memzero0(d, sizeof(d));
  Lib_Memzero0_memzero0(original, sizeof(original));
  Lib_Memzero0_memzero0(r, sizeof(r));
  Lib_Memzero0_memzero0(r2, sizeof(r2));
  Lib_Memzero0_memzero0(inv, sizeof(inv));
  Lib_Memzero0_memzero0(re, sizeof(re));
  Lib_Memzero0_memzero0(blinded, sizeof(blinded));
  Lib_Memzero0_memzero0(sig_blinded, sizeof(sig_blinded));
  Lib_Memzero0_memzero0(verified, sizeof(verified));
  Lib_Memzero0_memzero0(sig, sizeof(sig));
  return NULL;
}

/* The shim wipes its own private buffers on both macOS and Linux. On Linux
 * we also run the operation on a guard-paged worker stack and erase it after
 * join to cover compiler spills and HACL's private VLAs (including a 16-entry
 * Montgomery table).
 * At 131 storage limbs the table occupies < 17 KiB, with ample room for nested
 * products, reductions, CRT operands and pthread overhead. */
static void run_on_wipeable_stack(Request *req) {
#if defined(__APPLE__)
  /* Run directly on the calling stack on macOS. The explicit wipes above
   * cover shim locals only. Upstream HACL scratch frames remain out of reach. */
  private_worker(req);
#else
  const size_t stack_size = 256U * 1024U;
  long page = sysconf(_SC_PAGESIZE);
  if (page <= 0 || stack_size % (size_t)page != 0)
    return;
  size_t map_size = (size_t)page + stack_size;
  uint8_t *mapping = mmap(NULL, map_size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mapping == MAP_FAILED)
    return;
  uint8_t *stack = mapping + page;
  if (mprotect(stack, stack_size, PROT_READ | PROT_WRITE) == 0) {
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) == 0) {
      pthread_t worker;
      if (pthread_attr_setstack(&attr, stack, stack_size) == 0 &&
          pthread_create(&worker, &attr, private_worker, req) == 0) {
        /* This thread owns the only handle to its joinable child. */
        if (pthread_join(worker, NULL) != 0)
          abort();
        Lib_Memzero0_memzero0(stack, stack_size);
      }
      pthread_attr_destroy(&attr);
    }
  }
  munmap(mapping, map_size);
#endif
}

LEAN_EXPORT lean_obj_res tls13_rsa_private(
    b_lean_obj_arg nb, b_lean_obj_arg eb, b_lean_obj_arg db, b_lean_obj_arg pb,
    b_lean_obj_arg qb, b_lean_obj_arg dpb, b_lean_obj_arg dqb, b_lean_obj_arg qib,
    b_lean_obj_arg input, b_lean_obj_arg blind) {
  const size_t width = lean_sarray_size(nb);
  if (!positive_bytes(nb, MAX_RSA_BYTES) || !positive_bytes(eb, 4U) ||
      !component_width(db, width) || lean_sarray_size(input) != width ||
      lean_sarray_size(blind) != width)
    return lean_box(0);
  int crt = lean_sarray_size(pb) || lean_sarray_size(qb) || lean_sarray_size(dpb) ||
            lean_sarray_size(dqb) || lean_sarray_size(qib);
  if (crt && (!component_width(pb, width) || !component_width(qb, width) ||
              !component_width(dpb, width) || !component_width(dqb, width) ||
              !component_width(qib, width)))
    return lean_box(0);

  /* Protect the worker's borrowed Lean arrays and stack until join and
   * cleanup, even if called from a POSIX-cancellable thread. */
  int old_cancel;
  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &old_cancel) != 0)
    return lean_box(0);
  lean_object *out = lean_alloc_sarray(1, width, width);
  Request req = { nb, eb, db, pb, qb, dpb, dqb, qib, input, blind,
                  lean_sarray_cptr(out), crt, 0 };
  run_on_wipeable_stack(&req);
  lean_object *result;
  if (req.ok == UINT64_MAX) {
    result = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(result, 0, out);
  } else {
    Lib_Memzero0_memzero0(lean_sarray_cptr(out), width);
    lean_dec(out);
    result = lean_box(0);
  }
  pthread_setcancelstate(old_cancel, NULL);
  return result;
}
