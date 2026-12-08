/* ML-KEM-768 with explicit seed and coins. Inputs are borrowed, and outputs
 * are copied into fresh Lean ByteArrays before clearing the stack buffers.
 * mlkem-native validates the public coefficients during encapsulation and
 * the embedded public-key hash during decapsulation. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#include "mlkem_native.h"

#if MLK_CONFIG_PARAMETER_SET != 768 || !defined(MLK_CONFIG_NO_RANDOMIZED_API) || \
    defined(MLK_CONFIG_USE_NATIVE_BACKEND_ARITH) || \
    defined(MLK_CONFIG_USE_NATIVE_BACKEND_FIPS202) || defined(MLK_CONFIG_KEYGEN_PCT)
#error "ML-KEM requires the portable deterministic-only configuration"
#endif

_Static_assert(MLKEM768_PUBLICKEYBYTES == 1184 && MLKEM768_SECRETKEYBYTES == 2400 &&
               MLKEM768_CIPHERTEXTBYTES == 1088 && MLKEM_SYMBYTES == 32 && MLKEM_BYTES == 32,
               "ML-KEM-768 ABI widths changed");

static void clear_bytes(void *bytes, size_t length) {
  volatile unsigned char *cursor = bytes;
  while (length != 0) {
    *cursor++ = 0;
    --length;
  }
}

static lean_obj_res copy_bytes(const uint8_t *bytes, size_t length) {
  lean_object *out = lean_alloc_sarray(1, length, length);
  memcpy(lean_sarray_cptr(out), bytes, length);
  return out;
}

static lean_obj_res some(lean_obj_arg value) {
  lean_object *option = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(option, 0, value);
  return option;
}

/* KeyPair and Encapsulation both contain two ByteArrays in declaration order. */
static lean_obj_res some_pair(const uint8_t *first, size_t first_length,
                              const uint8_t *second, size_t second_length) {
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, copy_bytes(first, first_length));
  lean_ctor_set(pair, 1, copy_bytes(second, second_length));
  return some(pair);
}

LEAN_EXPORT lean_obj_res tls13_mlkem768_keygen(b_lean_obj_arg seed) {
  if (lean_sarray_size(seed) != 2 * MLKEM_SYMBYTES) {
    return lean_box(0);
  }
  uint8_t public_key[MLKEM768_PUBLICKEYBYTES];
  uint8_t private_key[MLKEM768_SECRETKEYBYTES];
  int status = tls13_mlkem768_keypair_derand(public_key, private_key, lean_sarray_cptr(seed));
  lean_object *result = status == 0
      ? some_pair(public_key, sizeof(public_key), private_key, sizeof(private_key))
      : lean_box(0);
  clear_bytes(private_key, sizeof(private_key));
  clear_bytes(public_key, sizeof(public_key));
  return result;
}

LEAN_EXPORT lean_obj_res tls13_mlkem768_encapsulate(b_lean_obj_arg public_key,
                                                   b_lean_obj_arg coins) {
  if (lean_sarray_size(public_key) != MLKEM768_PUBLICKEYBYTES ||
      lean_sarray_size(coins) != MLKEM_SYMBYTES) {
    return lean_box(0);
  }
  uint8_t ciphertext[MLKEM768_CIPHERTEXTBYTES];
  uint8_t secret[MLKEM_BYTES];
  int status = tls13_mlkem768_enc_derand(ciphertext, secret, lean_sarray_cptr(public_key),
                                         lean_sarray_cptr(coins));
  lean_object *result = status == 0
      ? some_pair(ciphertext, sizeof(ciphertext), secret, sizeof(secret))
      : lean_box(0);
  clear_bytes(secret, sizeof(secret));
  clear_bytes(ciphertext, sizeof(ciphertext));
  return result;
}

LEAN_EXPORT lean_obj_res tls13_mlkem768_decapsulate(b_lean_obj_arg private_key,
                                                   b_lean_obj_arg ciphertext) {
  if (lean_sarray_size(private_key) != MLKEM768_SECRETKEYBYTES ||
      lean_sarray_size(ciphertext) != MLKEM768_CIPHERTEXTBYTES) {
    return lean_box(0);
  }
  uint8_t secret[MLKEM_BYTES];
  int status = tls13_mlkem768_dec(secret, lean_sarray_cptr(ciphertext),
                                  lean_sarray_cptr(private_key));
  lean_object *result = status == 0 ? some(copy_bytes(secret, sizeof(secret))) : lean_box(0);
  clear_bytes(secret, sizeof(secret));
  return result;
}
