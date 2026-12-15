module

public section

/-!
HKDF-SHA256/SHA384 (RFC 5869), via HACL*'s `Hacl_HKDF` functions.
These two operations are the whole of the TLS 1.3 key schedule's cryptographic
core; the labelled derivations in RFC 8446 §7.1 are built on top in pure Lean.
-/

namespace HaclStar
namespace Hkdf

/-- HKDF-Extract: derive a 32-byte pseudorandom key from input keying material
`ikm` and a `salt`. An input too large for HACL's `uint32_t` length API returns
the empty `ByteArray` misuse sentinel. -/
@[extern "tls13_hacl_hkdf_extract_sha256"]
opaque extractSha256 (salt ikm : @& ByteArray) : ByteArray

/-- HKDF-Expand: stretch a pseudorandom key `prk` to `len` bytes bound to
`info`. RFC 5869 requires at least 32 bytes of PRK and at most 255·32 = 8160
bytes of output. The TLS HkdfLabel limit of 514 bytes for `info` bounds HACL's
temporary stack buffer. Violating these limits or exceeding HACL's `uint32_t`
length API returns the empty `ByteArray` misuse sentinel. Since this is also
the valid result for `len = 0`, callers that need to distinguish misuse must
check the inputs first. -/
@[extern "tls13_hacl_hkdf_expand_sha256"]
opaque expandSha256 (prk info : @& ByteArray) (len : UInt32) : ByteArray

/-- HKDF-Extract-SHA384 (48-byte PRK). Oversized native inputs return the
empty misuse sentinel, as for `extractSha256`. -/
@[extern "tls13_hacl_hkdf_extract_sha384"]
opaque extractSha384 (salt ikm : @& ByteArray) : ByteArray

/-- HKDF-Expand-SHA384. Requires at least 48 bytes of PRK, output ≤255·48 =
12240 bytes and info ≤514 bytes. Invalid inputs return empty, as does the
valid request for zero output bytes. -/
@[extern "tls13_hacl_hkdf_expand_sha384"]
opaque expandSha384 (prk info : @& ByteArray) (len : UInt32) : ByteArray

end Hkdf
end HaclStar
