/*
 * PBKDF2-HMAC-SHA256 (RFC 8018 §5.2) FFI shim backed by tls13-lean's verified
 * HACL* SHA-256 implementation (including Vale SHA-NI acceleration on x86_64).
 *
 * Precomputes the HMAC ipad/opad SHA-256 midstates once per derivation and
 * feeds every 96-byte (64-byte pad + 32-byte digest) inner/outer compression
 * directly through Hacl_Hash_SHA2_sha256_update_nblocks so the hot loop runs
 * with zero heap allocations, 2 SHA-256 compressions per iteration, and full
 * Vale SHA-NI dispatch where supported by the CPU.
 */

#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "Hacl_Hash_SHA2.h"
#include "internal/Hacl_Hash_SHA2.h"
#include "lib_memzero0.h"

#define TLS13_PBKDF2_MAX_DK_LEN 4096U
#define TLS13_PBKDF2_MAX_SALT_LEN (UINT32_MAX - 68U)

static inline lean_object *tls13_pbkdf2_alloc_bytes(size_t n) {
  return lean_alloc_sarray(1, n, n);
}

LEAN_EXPORT lean_object *tls13_hacl_pbkdf2_hmac_sha256(b_lean_obj_arg password,
                                                       b_lean_obj_arg salt,
                                                       uint32_t iterations,
                                                       uint32_t dk_len) {
  size_t pw_len = lean_sarray_size(password);
  size_t salt_len = lean_sarray_size(salt);
  if (iterations == 0U || dk_len == 0U ||
      dk_len > TLS13_PBKDF2_MAX_DK_LEN ||
      pw_len > UINT32_MAX || salt_len > TLS13_PBKDF2_MAX_SALT_LEN) {
    return tls13_pbkdf2_alloc_bytes(0);
  }

  uint8_t *pw_ptr = lean_sarray_cptr(password);
  uint8_t *salt_ptr = lean_sarray_cptr(salt);

  /* RFC 2104 key normalization into a 64-byte SHA-256 block. */
  uint8_t key_block[64];
  memset(key_block, 0, sizeof(key_block));
  if (pw_len > 64U) {
    Hacl_Hash_SHA2_hash_256(key_block, pw_ptr, (uint32_t)pw_len);
  } else if (pw_len > 0U) {
    memcpy(key_block, pw_ptr, pw_len);
  }

  uint8_t ipad[64];
  uint8_t opad[64];
  for (size_t i = 0; i < 64U; i++) {
    ipad[i] = (uint8_t)(key_block[i] ^ 0x36U);
    opad[i] = (uint8_t)(key_block[i] ^ 0x5cU);
  }

  /* Precompute SHA-256 midstates after compressing ipad and opad once. */
  uint32_t ipad_st[8];
  uint32_t opad_st[8];
  Hacl_Hash_SHA2_sha256_init(ipad_st);
  Hacl_Hash_SHA2_sha256_update_nblocks(64U, ipad, ipad_st);
  Hacl_Hash_SHA2_sha256_init(opad_st);
  Hacl_Hash_SHA2_sha256_update_nblocks(64U, opad, opad_st);

  /* Fixed second 64-byte block for hashing 64-byte pad || 32-byte digest:
   * total length = 96 bytes = 768 bits = 0x0000000000000300. */
  uint8_t padded_block[64];
  memset(padded_block, 0, sizeof(padded_block));
  padded_block[32] = 0x80U;
  padded_block[62] = 0x03U;

  lean_object *out = tls13_pbkdf2_alloc_bytes(dk_len);
  uint8_t *out_ptr = lean_sarray_cptr(out);

  uint32_t st[8];
  uint8_t tail[68];
  uint8_t u[32];
  uint8_t t[32];
  memset(st, 0, sizeof(st));
  memset(tail, 0, sizeof(tail));
  memset(u, 0, sizeof(u));
  memset(t, 0, sizeof(t));

  uint32_t full_salt = (uint32_t)(salt_len & ~(size_t)63U);
  uint32_t rem_salt = (uint32_t)(salt_len - full_salt);
  uint64_t inner_totlen = 64ULL + (uint64_t)salt_len + 4ULL;
  uint32_t tail_len = rem_salt + 4U;

  uint32_t remaining = dk_len;
  uint32_t offset = 0U;
  uint32_t block_count = (dk_len + 31U) / 32U;

  for (uint32_t block_idx = 1U; block_idx <= block_count; block_idx++) {
    /* U_1 = HMAC-SHA256(password, salt || INT_32_BE(block_idx)) */
    memcpy(st, ipad_st, sizeof(st));
    if (full_salt > 0U) {
      Hacl_Hash_SHA2_sha256_update_nblocks(full_salt, salt_ptr, st);
    }
    if (rem_salt > 0U) {
      memcpy(tail, salt_ptr + full_salt, rem_salt);
    }
    tail[rem_salt + 0U] = (uint8_t)(block_idx >> 24);
    tail[rem_salt + 1U] = (uint8_t)(block_idx >> 16);
    tail[rem_salt + 2U] = (uint8_t)(block_idx >> 8);
    tail[rem_salt + 3U] = (uint8_t)(block_idx);
    if (tail_len >= 64U) {
      Hacl_Hash_SHA2_sha256_update_nblocks(64U, tail, st);
      Hacl_Hash_SHA2_sha256_update_last(inner_totlen, tail_len - 64U,
                                        tail + 64U, st);
    } else {
      Hacl_Hash_SHA2_sha256_update_last(inner_totlen, tail_len, tail, st);
    }
    Hacl_Hash_SHA2_sha256_finish(st, padded_block);

    memcpy(st, opad_st, sizeof(st));
    Hacl_Hash_SHA2_sha256_update_nblocks(64U, padded_block, st);
    Hacl_Hash_SHA2_sha256_finish(st, u);
    memcpy(t, u, 32U);

    /* U_2 .. U_c via Vale SHA-NI-dispatched single-block compressions. */
    for (uint32_t iter = 1U; iter < iterations; iter++) {
      memcpy(padded_block, u, 32U);
      memcpy(st, ipad_st, sizeof(st));
      Hacl_Hash_SHA2_sha256_update_nblocks(64U, padded_block, st);
      Hacl_Hash_SHA2_sha256_finish(st, padded_block);

      memcpy(st, opad_st, sizeof(st));
      Hacl_Hash_SHA2_sha256_update_nblocks(64U, padded_block, st);
      Hacl_Hash_SHA2_sha256_finish(st, u);

      for (size_t j = 0; j < 32U; j++) {
        t[j] ^= u[j];
      }
    }

    uint32_t take = remaining < 32U ? remaining : 32U;
    memcpy(out_ptr + offset, t, take);
    offset += take;
    remaining -= take;
  }

  Lib_Memzero0_memzero0(key_block, sizeof(key_block));
  Lib_Memzero0_memzero0(ipad, sizeof(ipad));
  Lib_Memzero0_memzero0(opad, sizeof(opad));
  Lib_Memzero0_memzero0(ipad_st, sizeof(ipad_st));
  Lib_Memzero0_memzero0(opad_st, sizeof(opad_st));
  Lib_Memzero0_memzero0(st, sizeof(st));
  Lib_Memzero0_memzero0(padded_block, sizeof(padded_block));
  Lib_Memzero0_memzero0(tail, sizeof(tail));
  Lib_Memzero0_memzero0(u, sizeof(u));
  Lib_Memzero0_memzero0(t, sizeof(t));

  return out;
}
