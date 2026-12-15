/* One-shot TLS AES-GCM. Inputs are borrowed Lean ByteArrays. */
#include <lean/lean.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "bearssl_aead.h"
#include "lib_memzero0.h"

#if defined(__x86_64__)
#include <cpuid.h>
#elif defined(__aarch64__) && defined(__linux__)
#include <asm/hwcap.h>
#include <sys/auxv.h>
#elif defined(__aarch64__) && defined(__APPLE__)
#include <sys/types.h>
#include <sys/sysctl.h>

static bool arm_feature(const char *name) {
  int enabled = 0;
  size_t len = sizeof(enabled);
  return sysctlbyname(name, &enabled, &len, NULL, 0) == 0 &&
         len == sizeof(enabled) && enabled != 0;
}
#endif

#if defined(__x86_64__) && defined(TLS13_HACL_VALE_AESGCM) && !defined(TLS13_HACL_FORCE_SCALAR)
#define TLS13_USE_VALE_AESGCM
#include "internal/Vale.h"
#endif

enum { NONCE_BYTES = 12, TAG_BYTES = 16, MAX_PLAIN_BYTES = 16640, MAX_AAD_BYTES = 65535 };

/* Raw ISA flags, independent of the selected backend and build options. */
LEAN_EXPORT lean_obj_res tls13_hardware_features(void) {
  uint8_t flags = 0;
#if defined(__x86_64__)
  unsigned int eax, ebx, ecx, edx;
  if (__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
    if (ecx & bit_AES) flags |= 1;
    if (ecx & bit_PCLMUL) flags |= 2;
    if (ecx & bit_SSE4_1) flags |= 4;
    if (ecx & bit_SSSE3) flags |= 8;
  }
#elif defined(__aarch64__) && defined(__linux__)
  unsigned long caps = getauxval(AT_HWCAP);
  if (caps & HWCAP_AES) flags |= 1;
  if (caps & HWCAP_PMULL) flags |= 2;
#elif defined(__aarch64__) && defined(__APPLE__)
  if (arm_feature("hw.optional.arm.FEAT_AES")) flags |= 1;
  if (arm_feature("hw.optional.arm.FEAT_PMULL")) flags |= 2;
#endif
  return lean_io_result_mk_ok(lean_box(flags));
}

LEAN_EXPORT uint32_t tls13_aes_gcm_backend(void) {
#ifdef TLS13_USE_VALE_AESGCM
  static _Atomic int cached_backend = -1;
  int selected = atomic_load_explicit(&cached_backend, memory_order_relaxed);
  if (selected >= 0) return (uint32_t)selected;

  unsigned int eax, ebx, ecx, edx;
  const unsigned int required_ecx = bit_AES | bit_PCLMUL | bit_AVX | bit_XSAVE |
                                    bit_OSXSAVE | bit_SSSE3 | bit_SSE4_1 | bit_MOVBE;
  const unsigned int required_edx = bit_SSE | bit_SSE2;
  selected = 0;
  if (__get_cpuid(1, &eax, &ebx, &ecx, &edx) &&
      (ecx & required_ecx) == required_ecx && (edx & required_edx) == required_edx) {
    /* XGETBV is legal after the OSXSAVE check. XCR0[2:1] enables YMM and XMM. */
    __asm__ volatile ("xgetbv" : "=a"(eax), "=d"(edx) : "c"(0));
    selected = (eax & 6U) == 6U;
  }
  /* Concurrent probes compute the same value and publish no other state. */
  atomic_store_explicit(&cached_backend, selected, memory_order_relaxed);
  return (uint32_t)selected;
#else
  return 0U;
#endif
}

#ifdef TLS13_USE_VALE_AESGCM
static bool vale_gcm(bool encrypt, uint8_t *key, size_t key_len, uint8_t *nonce,
                     uint8_t *aad, size_t aad_len, uint8_t *input, size_t len,
                     uint8_t *out, uint8_t *tag) {
  /* EverCrypt_AEAD's layout: 176/240 bytes of AES round keys, 128 of GHASH
   * keys, two padded tail blocks, and 144 bytes of assembly workspace. */
  _Alignas(16) uint8_t expanded[544] = {0};
  _Alignas(16) uint8_t iv[16] = {0};
  uint8_t *hash_keys = expanded + (key_len == 16 ? 176 : 240);
  uint8_t *data_tail = hash_keys + 128;
  uint8_t *aad_tail = data_tail + 16;
  uint8_t *scratch = aad_tail + 16;
  __typeof__(&gcm128_encrypt_opt) process;
  if (key_len == 16) {
    aes128_key_expansion(key, expanded);
    aes128_keyhash_init(expanded, hash_keys);
    process = encrypt ? gcm128_encrypt_opt : gcm128_decrypt_opt;
  } else {
    aes256_key_expansion(key, expanded);
    aes256_keyhash_init(expanded, hash_keys);
    process = encrypt ? gcm256_encrypt_opt : gcm256_decrypt_opt;
  }

  memcpy(iv, nonce, NONCE_BYTES);
  compute_iv_stdcall(nonce, NONCE_BYTES, 0, iv, iv, hash_keys);
  size_t blocks = len / 16;
  size_t aad_blocks = aad_len / 16;
  memcpy(data_tail, input + blocks * 16, len % 16);
  memcpy(aad_tail, aad + aad_blocks * 16, aad_len % 16);

  /* Vale counts six-block batches in units of individual 16-byte blocks. */
  size_t batch_blocks = blocks / 6 * 6;
  if (batch_blocks < (encrypt ? 18U : 6U)) batch_blocks = 0;
  size_t batch_bytes = batch_blocks * 16;
  uint64_t result = process(aad, aad_len, aad_blocks, expanded, iv, hash_keys, aad_tail,
                            input, out, batch_blocks, input + batch_bytes, out + batch_bytes,
                            blocks - batch_blocks, data_tail, len, scratch, tag);
  /* The decryption routine compares the whole tag and returns zero on success. */
  bool ok = encrypt || result == 0;
  if (ok) memcpy(out + blocks * 16, data_tail, len % 16);
  Lib_Memzero0_memzero0(iv, sizeof(iv));
  Lib_Memzero0_memzero0(expanded, sizeof(expanded));
  return ok;
}
#endif

/* BearSSL 0.6 GCM only calls the CTR vtable's run method. Its stock ct64
 * table casts the function pointer to an incompatible type. Adapt the
 * first-member pointer back to its enclosing context in a typed call. */
static uint32_t tls13_aes_ct64_ctr_run_thunk(const br_block_ctr_class *const *ctx,
                                             const void *iv, uint32_t cc, void *data, size_t len) {
  return br_aes_ct64_ctr_run((const br_aes_ct64_ctr_keys *)ctx, iv, cc, data, len);
}

static const br_block_ctr_class tls13_aes_ct64_ctr_vtable = {
  .context_size = sizeof(br_aes_ct64_ctr_keys),
  .block_size = 16,
  .log_block_size = 4,
  .init = NULL,  /* Already initialized directly in crypt_record. */
  .run = tls13_aes_ct64_ctr_run_thunk,
};

static bool crypt_record(bool encrypt, b_lean_obj_arg key, b_lean_obj_arg nonce,
                         b_lean_obj_arg aad, b_lean_obj_arg input, size_t len, lean_object *out) {
  uint8_t *dst = lean_sarray_cptr(out);
  uint8_t *src = lean_sarray_cptr(input);
  uint8_t *tag = (encrypt ? dst : src) + len;
#ifdef TLS13_USE_VALE_AESGCM
  if (tls13_aes_gcm_backend()) {
    return vale_gcm(encrypt, lean_sarray_cptr(key), lean_sarray_size(key), lean_sarray_cptr(nonce),
                    lean_sarray_cptr(aad), lean_sarray_size(aad), src, len, dst, tag);
  }
#endif
  br_aes_ct64_ctr_keys bc;
  br_gcm_context gc;
  br_aes_ct64_ctr_init(&bc, lean_sarray_cptr(key), lean_sarray_size(key));
  bc.vtable = &tls13_aes_ct64_ctr_vtable;
  br_gcm_init(&gc, &bc.vtable, br_ghash_ctmul64);
  br_gcm_reset(&gc, lean_sarray_cptr(nonce), NONCE_BYTES);
  br_gcm_aad_inject(&gc, lean_sarray_cptr(aad), lean_sarray_size(aad));
  br_gcm_flip(&gc);
  memcpy(dst, src, len);
  br_gcm_run(&gc, encrypt, dst, len);
  bool ok = true;
  if (encrypt) {
    br_gcm_get_tag(&gc, tag);
  } else {
    ok = br_gcm_check_tag(&gc, tag) != 0;
  }
  Lib_Memzero0_memzero0(&gc, sizeof(gc));
  Lib_Memzero0_memzero0(&bc, sizeof(bc));
  return ok;
}

static bool valid_parameters(uint8_t size, b_lean_obj_arg key, b_lean_obj_arg nonce,
                             b_lean_obj_arg aad) {
  return size <= 1 && lean_sarray_size(key) == (size == 0 ? 16U : 32U) &&
         lean_sarray_size(nonce) == NONCE_BYTES && lean_sarray_size(aad) <= MAX_AAD_BYTES;
}

LEAN_EXPORT lean_obj_res tls13_aes_gcm_seal(uint8_t size, b_lean_obj_arg key, b_lean_obj_arg nonce,
                                           b_lean_obj_arg aad, b_lean_obj_arg input) {
  size_t len = lean_sarray_size(input);
  if (!valid_parameters(size, key, nonce, aad) || len > MAX_PLAIN_BYTES) {
    return lean_alloc_sarray(1, 0, 0);
  }
  lean_object *out = lean_alloc_sarray(1, len + TAG_BYTES, len + TAG_BYTES);
  crypt_record(true, key, nonce, aad, input, len, out);
  return out;
}

LEAN_EXPORT lean_obj_res tls13_aes_gcm_open(uint8_t size, b_lean_obj_arg key, b_lean_obj_arg nonce,
                                           b_lean_obj_arg aad, b_lean_obj_arg input) {
  size_t total = lean_sarray_size(input);
  if (!valid_parameters(size, key, nonce, aad) || total < TAG_BYTES ||
      total > MAX_PLAIN_BYTES + TAG_BYTES) {
    return lean_box(0);
  }
  size_t len = total - TAG_BYTES;
  lean_object *out = lean_alloc_sarray(1, len, len);
  if (!crypt_record(false, key, nonce, aad, input, len, out)) {
    Lib_Memzero0_memzero0(lean_sarray_cptr(out), len);
    lean_dec_ref(out);
    return lean_box(0);
  }
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, out);
  return some;
}
