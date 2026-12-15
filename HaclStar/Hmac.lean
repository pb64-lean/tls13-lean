module

public section

/-!
HMAC-SHA256/SHA384/SHA512, via HACL*'s `Hacl_HMAC_compute_sha2_*`. The key may be any
native-sized length (hashed if longer than the hash block, padded otherwise). This is the
building block of HKDF and of the Finished message MAC in TLS 1.3.
-/

namespace HaclStar

/-- HMAC-SHA256 of `data` under `key` (32-byte tag). An input too large for
HACL's `uint32_t` length API returns the empty `ByteArray` misuse sentinel. -/
@[extern "tls13_hacl_hmac_sha256"]
opaque hmacSha256 (key data : @& ByteArray) : ByteArray

/-- HMAC-SHA384 of `data` under `key` (48-byte tag). Inputs outside HACL's
`uint32_t` length domain return the empty misuse sentinel. -/
@[extern "tls13_hacl_hmac_sha384"]
opaque hmacSha384 (key data : @& ByteArray) : ByteArray

/-- HMAC-SHA512 for deterministic P-521 signing. Inputs outside HACL's
`uint32_t` length domain return the empty misuse sentinel. -/
@[extern "tls13_hacl_hmac_sha512"]
opaque hmacSha512 (key data : @& ByteArray) : ByteArray

end HaclStar
