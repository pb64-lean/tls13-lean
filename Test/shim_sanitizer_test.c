/* Run via scripts/run_shim_sanitizers.sh. Exercise the C boundary directly,
 * including malformed arguments that would be rejected by the Lean wrappers. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The runner supplies the expected mode independently of the shim's guards.
 * Leave unavailable APIs undefined so that accidental calls fail to link. */
#define TCP_FD435 1
#define TCP_CLOSE 2
#define TCP_NONE 3
#if TLS13_TEST_TCP_MODE == TCP_FD435
#include <sys/socket.h>
#include <unistd.h>
#elif TLS13_TEST_TCP_MODE != TCP_CLOSE && TLS13_TEST_TCP_MODE != TCP_NONE
#error "Set TLS13_TEST_TCP_MODE to TCP_FD435, TCP_CLOSE or TCP_NONE"
#endif
#if defined(__linux__)
#include <errno.h>
#include <sys/random.h>
#endif

typedef lean_object *Obj;

Obj tls13_hacl_sha256(Obj);
Obj tls13_hacl_sha384(Obj);
Obj tls13_hacl_sha512(Obj);
Obj tls13_hacl_hmac_sha256(Obj, Obj);
Obj tls13_hacl_hmac_sha384(Obj, Obj);
Obj tls13_hacl_hmac_sha512(Obj, Obj);
Obj tls13_hacl_hkdf_extract_sha256(Obj, Obj);
Obj tls13_hacl_hkdf_extract_sha384(Obj, Obj);
Obj tls13_hacl_hkdf_expand_sha256(Obj, Obj, uint32_t);
Obj tls13_hacl_hkdf_expand_sha384(Obj, Obj, uint32_t);
Obj tls13_hacl_pbkdf2_hmac_sha256(Obj, Obj, uint32_t, uint32_t);
Obj tls13_hacl_x25519_base(Obj);
Obj tls13_hacl_x25519_ecdh(Obj, Obj);
Obj tls13_hacl_p256_public_key(Obj);
Obj tls13_hacl_p256_ecdh(Obj, Obj);
Obj tls13_hacl_chachapoly_encrypt(Obj, Obj, Obj, Obj);
Obj tls13_hacl_chachapoly_decrypt(Obj, Obj, Obj, Obj);
Obj tls13_aes_gcm_seal(uint8_t, Obj, Obj, Obj, Obj);
Obj tls13_aes_gcm_open(uint8_t, Obj, Obj, Obj, Obj);
Obj tls13_hardware_features(void);
uint32_t tls13_aes_gcm_backend(void);
Obj tls13_hacl_ed25519_sign(Obj, Obj);
uint8_t tls13_hacl_ed25519_verify(Obj, Obj, Obj);
Obj tls13_hacl_p256_ecdsa_sha256_sign(Obj, Obj, Obj);
uint8_t tls13_hacl_p256_ecdsa_sha256_verify(Obj, Obj, Obj, Obj);
uint8_t tls13_ecdsa_valid_scalar(uint8_t, Obj);
Obj tls13_ecdsa_public_key(uint8_t, Obj);
Obj tls13_ecdsa_sign_digest(uint8_t, Obj, Obj, Obj);
Obj tls13_ecdsa_sign_handshake_digest(uint8_t, Obj, Obj, Obj);
uint8_t tls13_ecdsa_verify_digest(uint8_t, Obj, Obj, Obj, Obj);
Obj tls13_ecdh(uint8_t, Obj, Obj);
Obj tls13_rsa_private(Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj);
Obj tls13_mlkem768_keygen(Obj);
Obj tls13_mlkem768_encapsulate(Obj, Obj);
Obj tls13_mlkem768_decapsulate(Obj, Obj);
Obj tls13_os_random_bytes(size_t);
Obj tls13_tcp_abort_action(Obj);

/* No arena or object pooling. The byte following a payload (even a zero-byte
 * payload) lands in an ASan red zone. Track leaks even on systems without LSan. */
static size_t live_objects;
static size_t expected_wipe = SIZE_MAX;

#if defined(__linux__)
struct random_step {
  int result; /* Byte count or negated errno. */
  uint8_t fill;
};
static struct random_script {
  const struct random_step *next;
  size_t remaining, written;
  uint8_t *buffer;
} entropy;

ssize_t __real_getrandom(void *, size_t, unsigned int);
ssize_t __wrap_getrandom(void *buf, size_t len, unsigned int flags) {
  if (!entropy.next) return __real_getrandom(buf, len, flags);
  assert(entropy.remaining > 0 && flags == 0 && len == 32 - entropy.written);
  if (!entropy.buffer) entropy.buffer = buf;
  assert(buf == entropy.buffer + entropy.written);
  struct random_step step = *entropy.next++;
  --entropy.remaining;
  if (step.result < 0) {
    errno = -step.result;
    return -1;
  }
  assert((size_t)step.result <= len);
  memset(buf, step.fill, step.result);
  entropy.written += step.result;
  return step.result;
}
#endif

#ifdef TLS13_CHECK_ASAN_HEAP
/* ASan's allocator interface also covers malloc/calloc inside dependencies.
 * Each case returns to a single thread with all RSA workers joined. */
extern size_t __sanitizer_get_current_allocated_bytes(void);
static size_t initial_heap_bytes;
#endif

static Obj allocate(size_t size, unsigned tag, unsigned other) {
  Obj o = malloc(size);
  assert(o != NULL);
  *o = (lean_object){.m_rc = 1, .m_tag = tag, .m_other = other};
  ++live_objects;
  return o;
}

Obj lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) {
  assert(elem_size == 1 && size <= capacity && capacity <= SIZE_MAX - sizeof(lean_sarray_object));
  Obj o = allocate(sizeof(lean_sarray_object) + capacity, LeanScalarArray, elem_size);
  lean_sarray_object *a = (lean_sarray_object *)o;
  a->m_size = size;
  a->m_capacity = capacity;
  memset(a->m_data, 0xa5, capacity);
  return o;
}

Obj lean_alloc_ctor(unsigned tag, unsigned fields, unsigned scalar_size) {
  assert(tag <= LeanMaxCtorTag && fields <= 2 && scalar_size == 0);
  Obj o = allocate(sizeof(lean_ctor_object) + fields * sizeof(Obj), tag, fields);
  for (unsigned i = 0; i < fields; ++i) ((lean_ctor_object *)o)->m_objs[i] = NULL;
  return o;
}

void lean_ctor_set(Obj o, unsigned i, Obj value) {
  assert(o->m_tag <= LeanMaxCtorTag && i < o->m_other && value != NULL);
  Obj *slot = &((lean_ctor_object *)o)->m_objs[i];
  assert(!*slot);
  *slot = value;
}

static Obj field(Obj o, unsigned tag, unsigned i) {
  assert(!lean_is_scalar(o) && o->m_tag == tag && i < o->m_other);
  Obj value = ((lean_ctor_object *)o)->m_objs[i];
  assert(value != NULL);
  return value;
}

void lean_dec_ref(Obj o) {
  assert(!lean_is_scalar(o) && o->m_rc == 1);
  if (o->m_tag <= LeanMaxCtorTag) {
    for (unsigned i = 0; i < o->m_other; ++i) lean_dec(field(o, o->m_tag, i));
  } else if (o->m_tag == LeanScalarArray) {
    if (expected_wipe != SIZE_MAX) {
#if defined(__linux__)
      if (entropy.next) {
        assert(lean_sarray_cptr(o) == entropy.buffer);
        entropy.buffer = NULL;
      }
#endif
      assert(lean_sarray_size(o) == expected_wipe);
      for (size_t i = 0; i < expected_wipe; ++i) assert(lean_sarray_cptr(o)[i] == 0);
      expected_wipe = SIZE_MAX;
    }
  } else if (o->m_tag == LeanClosure) {
    lean_closure_object *c = (lean_closure_object *)o;
    for (unsigned i = 0; i < c->m_num_fixed; ++i) lean_dec(c->m_objs[i]);
  } else {
    assert(o->m_tag == LeanString || o->m_tag == LeanExternal);
  }
  --live_objects;
  free(o);
}

Obj lean_mk_string(const char *s) {
  size_t size = strlen(s) + 1;
  Obj o = allocate(sizeof(lean_string_object) + size, LeanString, 0);
  lean_string_object *str = (lean_string_object *)o;
  str->m_size = str->m_capacity = size;
  str->m_length = size - 1; /* Error messages in random_shim.c are ASCII. */
  memcpy(str->m_data, s, size);
  return o;
}

static Obj unary(unsigned tag, Obj value) {
  Obj o = lean_alloc_ctor(tag, 1, 0);
  lean_ctor_set(o, 0, value);
  return o;
}

Obj lean_mk_io_user_error(Obj message) { return unary(18, message); }
Obj lean_io_result_mk_ok(Obj value) { return unary(0, value); }
Obj lean_io_result_mk_error(Obj error) { return unary(1, error); }

/* Register only caller-owned roots. Borrowed fields are released recursively
 * with their parent. A leak inside a shim will fail the live_objects check. */
static Obj roots[128];
static size_t count;

static Obj own(Obj o) {
  assert(o != NULL && !lean_is_scalar(o) && count < sizeof(roots) / sizeof(*roots));
  roots[count++] = o;
  return o;
}

static void finish_case(void) {
  while (count) {
    lean_dec(roots[--count]);
    roots[count] = NULL;
  }
  assert(live_objects == 0 && expected_wipe == SIZE_MAX);
#ifdef TLS13_CHECK_ASAN_HEAP
  assert(__sanitizer_get_current_allocated_bytes() == initial_heap_bytes);
#endif
}

static Obj bytes(size_t n, uint8_t fill) {
  Obj a = own(lean_alloc_sarray(1, n, n));
  memset(lean_sarray_cptr(a), fill, n);
  return a;
}

static Obj hex(const char *s) {
  size_t n = strlen(s) / 2;
  assert(strlen(s) == 2 * n);
  Obj a = bytes(n, 0);
  for (size_t i = 0; i < n; ++i)
    assert(sscanf(s + 2 * i, "%2hhx", &lean_sarray_cptr(a)[i]) == 1);
  return a;
}

static Obj slice(Obj a, size_t start, size_t n) {
  assert(start <= lean_sarray_size(a) && n <= lean_sarray_size(a) - start);
  Obj out = bytes(n, 0);
  memcpy(lean_sarray_cptr(out), lean_sarray_cptr(a) + start, n);
  return out;
}

static bool equal(Obj a, Obj b) {
  return lean_sarray_size(a) == lean_sarray_size(b) &&
         !memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), lean_sarray_size(a));
}

static Obj result(Obj o, size_t n) {
  assert(lean_sarray_size(o) == n);
  return own(o);
}

static Obj some(Obj option) { return field(own(option), 1, 0); }

static Obj some_bytes(Obj option, size_t n) {
  Obj a = some(option);
  assert(lean_sarray_size(a) == n);
  return a;
}

#define NONE(expr) assert((expr) == lean_box(0))
#define EXPECT_WIPE(n, expr) do { \
  expected_wipe = (n);            \
  NONE(expr);                     \
  assert(expected_wipe == SIZE_MAX); \
} while (0)

static void test_hashes(void) {
  static const struct {
    uint32_t width;
    Obj (*hash)(Obj);
    Obj (*mac)(Obj, Obj);
    Obj (*extract)(Obj, Obj);
    Obj (*expand)(Obj, Obj, uint32_t);
    const char *abc;
  } vectors[] = {
    {32, tls13_hacl_sha256, tls13_hacl_hmac_sha256,
     tls13_hacl_hkdf_extract_sha256, tls13_hacl_hkdf_expand_sha256,
     "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
    {48, tls13_hacl_sha384, tls13_hacl_hmac_sha384,
     tls13_hacl_hkdf_extract_sha384, tls13_hacl_hkdf_expand_sha384,
     "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed"
     "8086072ba1e7cc2358baeca134c825a7"},
    {64, tls13_hacl_sha512, tls13_hacl_hmac_sha512, NULL, NULL,
     "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
     "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"}
  };

  for (size_t i = 0; i < sizeof(vectors) / sizeof(*vectors); ++i) {
    uint32_t n = vectors[i].width;
    Obj empty = bytes(0, 0), key = bytes(129, 0x5a), msg = hex("616263");
    /* Force guards on >4 GiB inputs without allocating the payload. The
     * test runtime fails immediately if a shim asks for this data pointer. */
    Obj huge = bytes(0, 0);
    ((lean_sarray_object *)huge)->m_size = (size_t)UINT32_MAX + 1;
    assert(equal(result(vectors[i].hash(msg), n), hex(vectors[i].abc)));
    result(vectors[i].hash(empty), n);
    result(vectors[i].hash(huge), 0);
    Obj mac = result(vectors[i].mac(key, msg), n);
    assert(!equal(mac, result(vectors[i].mac(empty, empty), n)));
    result(vectors[i].mac(huge, msg), 0);
    result(vectors[i].mac(key, huge), 0);

    if (vectors[i].extract) {
      Obj prk = result(vectors[i].extract(key, msg), n);
      assert(equal(prk, mac));
      result(vectors[i].extract(huge, empty), 0);
      /* RFC 5869 with empty info has T(1) = HMAC(PRK, 0x01). */
      Obj first = result(vectors[i].mac(prk, hex("01")), n);
      Obj expanded = result(vectors[i].expand(prk, empty, 255 * n), 255 * n);
      assert(equal(first, slice(expanded, 0, n)));
      result(vectors[i].expand(prk, empty, 0), 0);
      result(vectors[i].expand(prk, empty, 255 * n + 1), 0);
      result(vectors[i].expand(prk, bytes(514, 0), n + 1), n + 1);
      result(vectors[i].expand(prk, bytes(515, 0), n), 0);
      result(vectors[i].expand(bytes(n - 1, 0), empty, n), 0);
      result(vectors[i].expand(huge, empty, n), 0);
    }
    finish_case();
  }

  Obj pw = hex("70617373776f7264"), salt = hex("73616c74");
  Obj dk = result(tls13_hacl_pbkdf2_hmac_sha256(pw, salt, 2, 32), 32);
  assert(equal(dk, hex("ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43")));
  /* Hash an oversize password and straddle the salt || INT(i) block boundary. */
  result(tls13_hacl_pbkdf2_hmac_sha256(bytes(65, 1), bytes(127, 2), 2, 4096), 4096);
  result(tls13_hacl_pbkdf2_hmac_sha256(pw, bytes(60, 1), 1, 33), 33);
  result(tls13_hacl_pbkdf2_hmac_sha256(pw, salt, 0, 32), 0);
  result(tls13_hacl_pbkdf2_hmac_sha256(pw, salt, 1, 0), 0);
  result(tls13_hacl_pbkdf2_hmac_sha256(pw, salt, 1, 4097), 0);
  finish_case();
}

static void test_aead(void) {
  Obj flags = field(own(tls13_hardware_features()), 0, 0);
  assert(lean_is_scalar(flags) && ((uintptr_t)flags >> 1) <= 15);
  assert(tls13_aes_gcm_backend() == 0); /* Exercise the portable BearSSL vtable. */
  finish_case();

  static const size_t lengths[] = {0, 1, 15, 16, 17, 63, 64, 65, 16640};
  for (uint8_t alg = 0; alg < 3; ++alg) {
    bool chacha = alg == 2;
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
      size_t n = lengths[i];
      Obj key = bytes(alg ? 32 : 16, 1), iv = bytes(12, 2);
      Obj aad = bytes(n == 0 ? 0 : n == 16640 ? 65535 : 5, 3), msg = bytes(n, 4);
      Obj ct = result(chacha ? tls13_hacl_chachapoly_encrypt(key, iv, aad, msg)
                             : tls13_aes_gcm_seal(alg, key, iv, aad, msg), n + 16);
      Obj out = some_bytes(chacha ? tls13_hacl_chachapoly_decrypt(key, iv, aad, ct)
                                  : tls13_aes_gcm_open(alg, key, iv, aad, ct), n);
      assert(equal(out, msg));
      lean_sarray_cptr(ct)[n + 15] ^= 1;
      EXPECT_WIPE(n, chacha ? tls13_hacl_chachapoly_decrypt(key, iv, aad, ct)
                            : tls13_aes_gcm_open(alg, key, iv, aad, ct));
      finish_case();
    }
  }

  Obj k = bytes(32, 1), iv = bytes(12, 2), bad = bytes(15, 3), aad = bytes(5, 4);
  result(tls13_hacl_chachapoly_encrypt(bad, iv, aad, bad), 0);
  result(tls13_hacl_chachapoly_encrypt(k, bad, aad, bad), 0);
  NONE(tls13_hacl_chachapoly_decrypt(k, iv, aad, bad));
  NONE(tls13_hacl_chachapoly_decrypt(k, bad, aad, k));
  result(tls13_aes_gcm_seal(0, k, iv, aad, bad), 0);
  result(tls13_aes_gcm_seal(2, k, iv, aad, bad), 0);
  result(tls13_aes_gcm_seal(1, k, bad, aad, bad), 0);
  result(tls13_aes_gcm_seal(1, k, iv, bytes(65536, 0), bad), 0);
  result(tls13_aes_gcm_seal(1, k, iv, aad, bytes(16641, 0)), 0);
  NONE(tls13_aes_gcm_open(1, k, iv, aad, bad));
  NONE(tls13_aes_gcm_open(1, k, iv, aad, bytes(16657, 0)));
  finish_case();
}

static void test_curve25519(void) {
  /* RFC 7748 section 6.1. */
  Obj sk = hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
  Obj peer = hex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f");
  Obj pub = result(tls13_hacl_x25519_base(sk), 32);
  assert(equal(pub, hex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")));
  Obj shared = some_bytes(tls13_hacl_x25519_ecdh(sk, peer), 32);
  assert(equal(shared, hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")));
  Obj short_key = bytes(31, 0), low = bytes(32, 0);
  result(tls13_hacl_x25519_base(short_key), 0);
  NONE(tls13_hacl_x25519_ecdh(sk, short_key));
  EXPECT_WIPE(32, tls13_hacl_x25519_ecdh(sk, low));
  lean_sarray_cptr(low)[0] = 1;
  EXPECT_WIPE(32, tls13_hacl_x25519_ecdh(sk, low));

  /* RFC 8032 section 7.1, test 1. */
  Obj seed = hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60");
  Obj pk = hex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
  Obj msg = bytes(0, 0);
  Obj sig = result(tls13_hacl_ed25519_sign(seed, msg), 64);
  assert(equal(sig, hex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
                        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")));
  assert(tls13_hacl_ed25519_verify(pk, msg, sig));
  assert(!tls13_hacl_ed25519_verify(short_key, msg, sig));
  assert(!tls13_hacl_ed25519_verify(pk, msg, short_key));
  lean_sarray_cptr(sig)[63] ^= 1;
  assert(!tls13_hacl_ed25519_verify(pk, msg, sig));
  result(tls13_hacl_ed25519_sign(short_key, msg), 0);
  finish_case();
}

static void test_nist(void) {
  static const size_t widths[] = {32, 48, 66, 28}; /* P-256, P-384, P-521, P-224 */
  for (uint8_t tag = 0; tag < 4; ++tag) {
    size_t n = widths[tag];
    Obj d = bytes(n, 0), k = bytes(n, 0), zero = bytes(n, 0), bad = bytes(n - 1, 0);
    lean_sarray_cptr(d)[n - 1] = 1;
    lean_sarray_cptr(k)[n - 1] = 2;
    assert(tls13_ecdsa_valid_scalar(tag, d));
    assert(!tls13_ecdsa_valid_scalar(tag, zero));
    assert(!tls13_ecdsa_valid_scalar(tag, bytes(n, 0xff)));
    assert(!tls13_ecdsa_valid_scalar(tag, bad));
    assert(!tls13_ecdsa_valid_scalar(4, d));
    Obj msg = hex("616263");
    Obj digest = tag == 1 ? result(tls13_hacl_sha384(msg), 48)
               : tag == 2 ? result(tls13_hacl_sha512(msg), 64)
                          : result(tls13_hacl_sha256(msg), 32);
    Obj pub, sig;
    if (tag == 0) {
      pub = some_bytes(tls13_hacl_p256_public_key(d), 65);
      sig = some_bytes(tls13_hacl_p256_ecdsa_sha256_sign(d, msg, k), 64);
      NONE(tls13_hacl_p256_public_key(zero));
      NONE(tls13_hacl_p256_public_key(bad));
      NONE(tls13_hacl_p256_ecdsa_sha256_sign(d, msg, zero));
      NONE(tls13_hacl_p256_ecdsa_sha256_sign(d, msg, bad));
      NONE(tls13_ecdsa_public_key(tag, d));
      NONE(tls13_ecdsa_sign_digest(tag, d, digest, k));
    } else {
      pub = some_bytes(tls13_ecdsa_public_key(tag, d), 1 + 2 * n);
      sig = some_bytes(tls13_ecdsa_sign_digest(tag, d, digest, k), 2 * n);
      NONE(tls13_ecdsa_public_key(tag, zero));
      NONE(tls13_ecdsa_public_key(tag, bad));
      NONE(tls13_ecdsa_sign_digest(tag, d, digest, zero));
      NONE(tls13_ecdsa_sign_digest(tag, d, bad, k));
    }
    Obj hs = some_bytes(tls13_ecdsa_sign_handshake_digest(tag, d, digest, k), 2 * n);
    assert(equal(sig, hs));
    NONE(tls13_ecdsa_sign_handshake_digest(tag, zero, digest, k));
    NONE(tls13_ecdsa_sign_handshake_digest(tag, d, digest, bad));
    Obj r = slice(sig, 0, n), s = slice(sig, n, n);
    assert(tls13_ecdsa_verify_digest(tag, pub, digest, r, s));
    assert(!tls13_ecdsa_verify_digest(tag, pub, digest, r, bad));
    assert(!tls13_ecdsa_verify_digest(tag, pub, digest, zero, s));
    if (tag == 0) {
      assert(tls13_hacl_p256_ecdsa_sha256_verify(pub, msg, r, s));
      assert(!tls13_hacl_p256_ecdsa_sha256_verify(pub, msg, r, bad));
    }
    lean_sarray_cptr(s)[n - 1] ^= 1;
    assert(!tls13_ecdsa_verify_digest(tag, pub, digest, r, s));
    if (tag == 0) assert(!tls13_hacl_p256_ecdsa_sha256_verify(pub, msg, r, s));

    /* d = 1. The shared secret is the generator's x coordinate. */
    Obj x = slice(pub, 1, n), invalid = bytes(1 + 2 * n, 0);
    lean_sarray_cptr(invalid)[0] = 4;
    if (tag == 0) {
      assert(equal(x, some_bytes(tls13_hacl_p256_ecdh(d, pub), n)));
      NONE(tls13_hacl_p256_ecdh(d, invalid));
      NONE(tls13_hacl_p256_ecdh(zero, pub));
      NONE(tls13_hacl_p256_ecdh(d, bad));
    }
    if (tag == 1 || tag == 2) {
      assert(equal(x, some_bytes(tls13_ecdh(tag, d, pub), n)));
      NONE(tls13_ecdh(tag, d, invalid));
      NONE(tls13_ecdh(tag, zero, pub));
      NONE(tls13_ecdh(tag, d, bad));
    } else {
      /* P-256 is handled by HACL* above. P-224 is signing-only. */
      NONE(tls13_ecdh(tag, d, pub));
    }
    finish_case();
  }
}

static void test_mlkem(void) {
  Obj seed = bytes(64, 1), coins = bytes(32, 2);
  Obj keys = some(tls13_mlkem768_keygen(seed));
  Obj pk = field(keys, 0, 0), sk = field(keys, 0, 1);
  assert(lean_sarray_size(pk) == 1184 && lean_sarray_size(sk) == 2400);
  Obj enc = some(tls13_mlkem768_encapsulate(pk, coins));
  Obj ct = field(enc, 0, 0), secret = field(enc, 0, 1);
  assert(lean_sarray_size(ct) == 1088 && lean_sarray_size(secret) == 32);
  assert(equal(some_bytes(tls13_mlkem768_decapsulate(sk, ct), 32), secret));
  lean_sarray_cptr(ct)[1087] ^= 1;
  Obj rejected = some_bytes(tls13_mlkem768_decapsulate(sk, ct), 32);
  assert(!equal(rejected, secret));
  assert(equal(rejected, some_bytes(tls13_mlkem768_decapsulate(sk, ct), 32)));
  NONE(tls13_mlkem768_keygen(bytes(63, 0)));
  NONE(tls13_mlkem768_encapsulate(pk, bytes(33, 0)));
  NONE(tls13_mlkem768_encapsulate(bytes(1183, 0), coins));
  NONE(tls13_mlkem768_decapsulate(sk, bytes(1087, 0)));
  NONE(tls13_mlkem768_decapsulate(bytes(2399, 0), ct));
  lean_sarray_cptr(pk)[0] = 1; /* Little-endian 12-bit coefficient 0xd01 = 3329 */
  lean_sarray_cptr(pk)[1] = 0x0d;
  NONE(tls13_mlkem768_encapsulate(pk, coins));
  lean_sarray_cptr(sk)[2400 - 64] ^= 1; /* Inconsistent embedded public-key hash */
  NONE(tls13_mlkem768_decapsulate(sk, ct));
  finish_case();
}

#if defined(__linux__)
static void test_scripted_random(void) {
  static const struct {
    struct random_step steps[4];
    size_t count;
    int error;
  } cases[] = {
    {{{7, 0x11}, {-EINTR, 0}, {11, 0x22}, {14, 0x33}}, 4, 0},
    {{{13, 0xa5}, {-ENOSYS, 0}}, 2, ENOSYS},
    {{{9, 0x5a}, {0, 0}}, 2, EIO},
    {{{-EAGAIN, 0}}, 1, EAGAIN}
  };
  for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i) {
    entropy = (struct random_script){.next = cases[i].steps, .remaining = cases[i].count};
    /* The allocator poisons even the unread tail with 0xa5. */
    if (cases[i].error) expected_wipe = 32;
    Obj io = own(tls13_os_random_bytes(32));
    assert(entropy.remaining == 0);
    if (cases[i].error) {
      assert(expected_wipe == SIZE_MAX && entropy.buffer == NULL);
      Obj message = field(field(io, 1, 0), 18, 0);
      assert(message->m_tag == LeanString);
      char expected[64];
      snprintf(expected, sizeof(expected), "getrandom failed (errno %d)", cases[i].error);
      assert(!strcmp(((lean_string_object *)message)->m_data, expected));
    } else {
      Obj out = field(io, 0, 0);
      assert(lean_sarray_size(out) == 32 && entropy.written == 32);
      for (size_t j = 0; j < 32; ++j)
        assert(lean_sarray_cptr(out)[j] == (j < 7 ? 0x11 : j < 18 ? 0x22 : 0x33));
    }
    entropy = (struct random_script){0};
    finish_case();
  }
}
#endif

static void test_random(void) {
  static const size_t sizes[] = {0, 32, 1048576};
  for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) {
    Obj out = field(own(tls13_os_random_bytes(sizes[i])), 0, 0);
    assert(lean_sarray_size(out) == sizes[i]);
  }
  Obj error = field(own(tls13_os_random_bytes(1048577)), 1, 0);
  Obj message = field(error, 18, 0);
  assert(message->m_tag == LeanString);
  assert(!strcmp(((lean_string_object *)message)->m_data, "OS randomness request exceeds 1 MiB"));
  finish_case();
#if defined(__linux__)
  test_scripted_random();
#endif
}

static void test_rsa(void) {
  /* Test/RsaTest.lean's rsa2048 key with CRT parameters expanded. */
  Obj n = hex(
      "ad3a3a88cade0e32515ae55803ee16e2a942787294b416a2e7ab302c171bf36a"
      "b80eed07cf41b1b0c68dee75c255302873a80ccb02f72ba51e2f0462b2e744de"
      "bb28675bf930e1e7767342cd895bd1503b2da5442525ee848cf88c326c01e13c"
      "3af109443c0f446551b8619799c986eb048fdcd45102970fb610739f93075f2e"
      "3e7bce53f4ab8d599716997b35486d9a7d21ff60343a0859eb1ccb0f9cdae74b"
      "a4637c32958f8b293a88cfa4b0fff6981ceb885c889124f442cb3f18f9352b94"
      "1320f47484bf391ec7715ac5ba8411323655ac9a746fac32e6ba07cc0f120359"
      "54e93eecd332726871e5bb54c94600162834071e1177d49933e3f044584317ad");
  Obj d = hex(
      "8673a2891804803a57e0d80f97854da801bdc0e5163c2d31a5e4be100aa3bc2c"
      "01ce3bf58acd2f90c89bd310fd93c73c2e80a9e54c58f23c479030b436adc04b"
      "ac3270fef70c14dae59a12a89b4b73cbf512b9aa89b6c649856d48cbbdff3b85"
      "d72dcc8674a358efd71ce84a95a7d09b4b402a2374f930ac962070cdd37dae46"
      "5c31f2077ca4081603c2b567ab6d43e572011bdb2bfebdb447cd7bc388e2eac1"
      "a25b905963c35984b0b1dbf25b35fac6a3959e77170619fc2b79031bce72116f"
      "2f638a8b50bc23366c2e576468f0d2b474f86ff2654ebafe7153e59c5d23ae88"
      "9aa4d0d2f7059998de731a64377e1a07d5e0958938193ab9cd8361070662c0a1");
  Obj p = hex(
      "c9de02907ee859b498dbc855517d00d72237851a709b9a79d5fac7c180a4af74"
      "f3d46c917bf5ce23250e083d39f4a5370fcb5751812e220453492f2ee1827305"
      "2cead79c8067d9c9700af2c1931ea5d61b7b0e229777a7d2caaace529f136582"
      "85610b729f0dca604555031d21bd690c0663aa5297332849d1d8b53afd9465b5");
  Obj q = hex(
      "dbae2044154d73c80ab3c722d0cfbdc6c5da8a278739fcc8e10ce0ab758681d1"
      "287b99d7ed0fea637c3d7dfb04d6fa3fd4118033095facbaeefe69bc0905f7cc"
      "598d8bf277b44fe7bc906d3f19c19c5a1e5cc17de945f1415534561062aecb45"
      "eeb9094f278b1d5a45d6ff5a7c8eb508f473a84fdd8fd29e7c7c246c250a2519");
  Obj dp = hex(
      "6c50b8b589b2e8b753b1d25b9d3ee29d8cd9978ce95144e10ce4e41c3b07a2b1"
      "b14790fdbb32d869d92f1f52a2ef575b2519697fed3db0b8fb6b706aca4bf1a5"
      "9c45626db224872264012be29c2b3cb696c63f7e6621a9261ce2eb943f90ebcd"
      "cdfd9563ea5e3ef1cb21e36ad538c9cdcefbd95f398c14990f85253142f14665");
  Obj dq = hex(
      "03afec82b808d0c4aec94db25be6e0bc915d95ac0c2d00fd2e29d52b8b917264"
      "5c5596c3750b2b57f821e01772815939f1094a299122b5f77d436feae40be198"
      "e077ebbd6a1cf0aa6713d58195a1164abcefb99faf66a921fb982149ad1e59f3"
      "168aac895394962d89b68e1aaab48a7d57fd08fa2e31d7cb2933bc38c4766321");
  Obj qi = hex(
      "19e735535d6ad6ab6dbbef626699e8d0b9be8dcbb160d7f55e030cac05c757c6"
      "0a18c003529a0d461edc25c88f374caec118c9dcf44d253fdc3b55da20736c1a"
      "ab8bf204fc55012a02669a9ccb362fc2f68733486d00447aee3c7c215201cdc0"
      "3a4963c79d0766f75edbfaa556e9e5c520f70b27c0ca91972b1aa1ea521bcee3");
  Obj e = hex("010001"), empty = bytes(0, 0);
  Obj msg = bytes(256, 0), blind = bytes(256, 0);
  lean_sarray_cptr(msg)[255] = 65;
  lean_sarray_cptr(blind)[255] = 2;
  Obj crt = some_bytes(tls13_rsa_private(n, e, d, p, q, dp, dq, qi, msg, blind), 256);
  Obj raw = some_bytes(tls13_rsa_private(n, e, d, empty, empty, empty, empty, empty, msg, blind), 256);
  assert(equal(crt, raw) && !equal(crt, msg));

  /* Width checks before allocation, then rejected private operations with an
   * owned output that must be erased and freed (including worker early exit). */
  NONE(tls13_rsa_private(n, e, d, p, q, empty, dq, qi, msg, blind));
  NONE(tls13_rsa_private(n, e, d, p, q, dp, dq, qi, msg, empty));
  EXPECT_WIPE(256, tls13_rsa_private(n, e, d, p, q, dp, dq, qi, n, blind));
  lean_sarray_cptr(qi)[127] ^= 1;
  EXPECT_WIPE(256, tls13_rsa_private(n, e, d, p, q, dp, dq, qi, msg, blind));
  lean_sarray_cptr(n)[255] &= 0xfe;
  EXPECT_WIPE(256, tls13_rsa_private(n, e, d, p, q, dp, dq, qi, msg, blind));
  finish_case();
}

static const char *user_error(Obj io) {
  Obj message = field(field(io, 1, 0), 18, 0);
  assert(message->m_tag == LeanString);
  return ((lean_string_object *)message)->m_data;
}

#if TLS13_TEST_TCP_MODE == TCP_NONE
static void test_tcp_abort(void) {
  Obj socket = allocate(sizeof(lean_object), LeanExternal, 0);
  const char *message = user_error(own(tls13_tcp_abort_action(socket)));
  assert(live_objects == 3); /* Only the IO result, user error and message remain. */
  assert(strstr(message, "Tls.IO.Transport.ofTCP is unavailable on this Lean build"));
  assert(strstr(message, "stable Lean 4.35.0") && strstr(message, "Lean 4.37+"));
  assert(strstr(message, "native TCP close") && strstr(message, "custom Tls.IO.Transport"));
  finish_case();
}
#else
/* Model the runtime's class and connected-socket check for both backends. */
struct uv_handle_s { int fd; };
struct lean_external_class { int tag; };
static lean_external_class tcp_class, other_class;
static const struct uv_handle_s *synchronized_handle;

typedef struct {
  lean_object header;
  lean_external_class *cls;
  const struct uv_handle_s *handle;
} test_socket;

static Obj make_external(lean_external_class *cls, const struct uv_handle_s *handle) {
  test_socket *s = (test_socket *)allocate(sizeof(test_socket), LeanExternal, 0);
  s->cls = cls;
  s->handle = handle;
  return &s->header;
}

lean_external_class *lean_get_external_class(Obj o) {
  assert(lean_is_external(o));
  return ((test_socket *)o)->cls;
}

Obj lean_uv_tcp_new(void) {
  return lean_io_result_mk_ok(make_external(&tcp_class, NULL));
}

Obj lean_uv_tcp_getpeername(Obj o) {
  assert(lean_get_external_class(o) == &tcp_class);
  assert(!synchronized_handle);
  synchronized_handle = ((test_socket *)o)->handle;
  if (!synchronized_handle)
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("not connected")));
  return lean_io_result_mk_ok(lean_box(0));
}

Obj lean_alloc_closure(void *fun, unsigned arity, unsigned fixed) {
  unsigned captures = TLS13_TEST_TCP_MODE == TCP_FD435 ? 2 : 1;
  assert(fun && arity == captures + 1 && fixed == captures);
  Obj o = allocate(sizeof(lean_closure_object) + fixed * sizeof(Obj), LeanClosure, 0);
  lean_closure_object *c = (lean_closure_object *)o;
  c->m_fun = fun;
  c->m_arity = arity;
  c->m_num_fixed = fixed;
  for (unsigned i = 0; i < fixed; ++i) c->m_objs[i] = NULL;
  return o;
}

void lean_closure_set(Obj o, unsigned i, Obj value) {
  lean_closure_object *c = (lean_closure_object *)o;
  assert(o->m_tag == LeanClosure && i < c->m_num_fixed && !c->m_objs[i] && value);
  c->m_objs[i] = value;
}

static void test_tcp_rejections(void) {
  assert(own(tls13_tcp_abort_action(lean_box(0)))->m_tag == 1);
  assert(own(tls13_tcp_abort_action(lean_mk_string("")))->m_tag == 1);
  assert(own(tls13_tcp_abort_action(make_external(&other_class, NULL)))->m_tag == 1);
  Obj unconnected = own(tls13_tcp_abort_action(make_external(&tcp_class, NULL)));
  assert(!strcmp(user_error(unconnected), "not connected"));
  finish_case();
}

#if TLS13_TEST_TCP_MODE == TCP_FD435
void *lean_get_external_data(Obj o) {
  assert(lean_get_external_class(o) == &tcp_class);
  return &((test_socket *)o)->handle;
}

int uv_fileno(const struct uv_handle_s *handle, int *fd) {
  assert(handle && handle == synchronized_handle);
  synchronized_handle = NULL;
  *fd = handle->fd;
  return *fd < 0 ? -1 : 0;
}

Obj lean_decode_io_error(int error, Obj file) {
  assert(error != 0 && file == NULL);
  fprintf(stderr, "TCP shutdown failed: %s\n", strerror(error));
  return lean_mk_io_user_error(lean_mk_string("socket shutdown failed"));
}

static void test_tcp_abort(void) {
  test_tcp_rejections();
  int sockets[2];
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  for (int mode = 0; mode < 3; ++mode) {
    struct uv_handle_s handle = {mode == 0 ? -1 : sockets[0]};
    Obj socket = make_external(&tcp_class, &handle);
    Obj result = own(tls13_tcp_abort_action(socket));
    assert(result->m_tag == (mode == 0 ? 1 : 0));
    /* Mode 1 drops the action without invoking it. Mode 2 transfers
     * ownership of the captured arguments to the callback. */
    if (mode == 2) {
      lean_closure_object *c = (lean_closure_object *)field(result, 0, 0);
      assert(c->m_header.m_tag == LeanClosure && c->m_objs[0] == socket);
      assert(lean_unbox(c->m_objs[1]) == (size_t)sockets[0]);
      c->m_num_fixed = 0;
      Obj (*run)(Obj, Obj, Obj) = c->m_fun;
      Obj done = own(run(c->m_objs[0], c->m_objs[1], lean_box(0)));
      assert(field(done, 0, 0) == lean_box(0));
      char byte;
      assert(recv(sockets[1], &byte, 1, MSG_DONTWAIT) == 0);
    }
    assert(!synchronized_handle);
    finish_case();
  }
  /* Only the runtime owns close, even after invoking the action. */
  assert(close(sockets[0]) == 0 && close(sockets[1]) == 0);
}
#else
static Obj expected_socket, close_result;
static unsigned close_calls;

Obj lean_uv_tcp_close(Obj socket) {
  assert(socket == expected_socket && socket->m_rc == 1);
  assert(lean_get_external_class(socket) == &tcp_class);
  assert(synchronized_handle && ((test_socket *)socket)->handle == synchronized_handle);
  ++close_calls;
  return close_result; /* Borrow the socket. The callback must release it. */
}

static void test_tcp_abort(void) {
  test_tcp_rejections();
  assert(close_calls == 0);
  enum { DROP, SUCCEED, FAIL };
  for (int mode = DROP; mode <= FAIL; ++mode) {
    struct uv_handle_s handle = {0};
    expected_socket = make_external(&tcp_class, &handle);
    close_calls = 0;
    Obj result = own(tls13_tcp_abort_action(expected_socket));
    lean_closure_object *c = (lean_closure_object *)field(result, 0, 0);
    assert(c->m_header.m_tag == LeanClosure && c->m_objs[0] == expected_socket);
    assert(synchronized_handle == &handle && close_calls == 0);
    if (mode != DROP) {
      close_result = mode == SUCCEED ? lean_io_result_mk_ok(lean_box(0))
          : lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("close failed")));
      c->m_num_fixed = 0; /* Transfer the captured socket to the callback. */
      Obj (*run)(Obj, Obj) = c->m_fun;
      Obj done = own(run(c->m_objs[0], lean_box(0)));
      assert(close_calls == 1 && done == close_result);
      if (mode == SUCCEED) assert(field(done, 0, 0) == lean_box(0));
      else assert(!strcmp(user_error(done), "close failed"));
    }
    finish_case();
    assert(close_calls == (mode != DROP));
    synchronized_handle = NULL;
  }
}
#endif
#endif

int main(void) {
#ifdef TLS13_CHECK_ASAN_HEAP
  initial_heap_bytes = __sanitizer_get_current_allocated_bytes();
#endif
  test_hashes();
  test_curve25519();
  test_aead();
  test_nist();
  test_mlkem();
  test_random();
  test_rsa();
  test_tcp_abort();
  puts("All 36 Lean FFI bindings passed sanitizer and ownership checks.");
  return 0;
}
