import HaclStar.ConstantTime
import HaclStar.Hex
import HaclStar.Hmac
import HaclStar.Pbkdf2

open HaclStar.Pbkdf2

private def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError s!"PBKDF2/ConstantTime test failed: {msg}")

/-- Pure-Lean RFC 8018 reference implementation using `HaclStar.hmacSha256` directly,
used to cross-check every edge-case password/salt/dkLen boundary against the C shim. -/
private def refPbkdf2 (password salt : ByteArray) (iterations dkLen : Nat) : ByteArray := Id.run do
  let blocks := (dkLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity dkLen
  for b in [1:blocks + 1] do
    let be := ByteArray.mk #[
      UInt8.ofNat ((b >>> 24) &&& 0xff),
      UInt8.ofNat ((b >>> 16) &&& 0xff),
      UInt8.ofNat ((b >>> 8) &&& 0xff),
      UInt8.ofNat (b &&& 0xff)
    ]
    let mut u := HaclStar.hmacSha256 password (salt ++ be)
    let mut t := u
    for _ in [1:iterations] do
      u := HaclStar.hmacSha256 password u
      let mut next := ByteArray.emptyWithCapacity 32
      for j in [:32] do
        next := next.push (t.get! j ^^^ u.get! j)
      t := next
    let take := min 32 (dkLen - out.size)
    out := out ++ t.extract 0 take
  return out

private def checkVector (label : String) (password salt : ByteArray)
    (iterations dkLen : Nat) (expectedHex : String) : IO Unit := do
  match hmacSha256 password salt iterations dkLen with
  | .error err => throw (IO.userError s!"{label}: unexpected error {err}")
  | .ok dk =>
    ensure (dk.size == dkLen) s!"{label}: length {dk.size} != {dkLen}"
    let actualHex := HaclStar.Hex.encode dk
    ensure (actualHex == expectedHex) s!"{label}: got {actualHex}, expected {expectedHex}"

private def patternBytes (n : Nat) (seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (UInt8.ofNat ((i * 31 + seed) &&& 0xff))
  return out

def main : IO Unit := do
  -- 1. Standard RFC 6070 / SHA-256 test vectors (verified against Python hashlib & OpenSSL)
  checkVector "rfc-c1" "password".toUTF8 "salt".toUTF8 1 32
    "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
  checkVector "rfc-c2" "password".toUTF8 "salt".toUTF8 2 32
    "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"
  checkVector "rfc-c4096" "password".toUTF8 "salt".toUTF8 4096 32
    "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"
  checkVector "rfc-long-multiblock" "passwordPASSWORDpassword".toUTF8
    "saltSALTsaltSALTsaltSALTsaltSALTsalt".toUTF8 4096 40
    "348c89dbcbd32b2f32d814b8116e84cf2b17347ebc1800181c4e2a1fb8dd53e1c635518c7dac47e9"
  checkVector "rfc-embedded-nul"
    (ByteArray.mk #[0x70, 0x61, 0x73, 0x73, 0x00, 0x77, 0x6f, 0x72, 0x64])
    (ByteArray.mk #[0x73, 0x61, 0x00, 0x6c, 0x74]) 4096 16
    "89b69d0516f829893c696226650a8687"

  -- 2. SHA-256 64-byte block-boundary fuzzing across password, salt, and multi-block dkLen
  for pwLen in [0, 1, 63, 64, 65, 128, 129] do
    let pw := patternBytes pwLen 7
    for saltLen in [0, 1, 55, 56, 59, 60, 61, 63, 64, 65, 124, 128, 130] do
      let salt := patternBytes saltLen 13
      let dkLen := if saltLen % 2 == 0 then 32 else 65
      let expected := refPbkdf2 pw salt 3 dkLen
      match hmacSha256 pw salt 3 dkLen with
      | .error err => throw (IO.userError s!"boundary ({pwLen},{saltLen}): error {err}")
      | .ok actual =>
        ensure (actual == expected) s!"boundary ({pwLen},{saltLen},{dkLen}) mismatch"

  -- 3. Multi-block boundary lengths (1, 31, 32, 33, 64, 65, 100)
  for dkLen in [1, 31, 32, 33, 64, 65, 100] do
    let pw := "multi-block-key".toUTF8
    let salt := "multi-block-salt".toUTF8
    let expected := refPbkdf2 pw salt 7 dkLen
    match hmacSha256 pw salt 7 dkLen with
    | .error err => throw (IO.userError s!"dkLen {dkLen}: error {err}")
    | .ok actual => ensure (actual == expected) s!"dkLen {dkLen} mismatch"

  -- 4. Exact 600,000-iteration OpenSSL parity vector + timing
  let hexInput := HaclStar.Hex.encode "alice-password-123".toUTF8
  let sampleSalt := HaclStar.Hex.decode! "0123456789abcdef0123456789abcdef"
  let t0 ← IO.monoMsNow
  checkVector "600k-openssl-parity" hexInput.toUTF8 sampleSalt 600000 32
    "411a6c56295b2dd411fd7f8f5497fec302ab094a7c58eaaad1723e726920bc35"
  let elapsedMs := (← IO.monoMsNow) - t0
  IO.println s!"600,000-iteration PBKDF2-HMAC-SHA256 completed in {elapsedMs} ms"

  -- 5. Fail-closed parameter validation
  let expectErr (label : String) (res : Except Pbkdf2Error ByteArray) (want : Pbkdf2Error) : IO Unit := do
    match res with
    | .error got => ensure (got == want) s!"{label}: got {got}, expected {want}"
    | .ok _ => throw (IO.userError s!"{label}: expected error {want}, got ok")
  expectErr "zero iterations rejected" (hmacSha256 "pw".toUTF8 "salt".toUTF8 0 32) .zeroIterations
  expectErr "zero dkLen rejected" (hmacSha256 "pw".toUTF8 "salt".toUTF8 1 0) .invalidDerivedKeyLength
  expectErr "oversized dkLen rejected" (hmacSha256 "pw".toUTF8 "salt".toUTF8 1 (maxDerivedKeyLength + 1)) .invalidDerivedKeyLength
  expectErr "u32-overflow iterations rejected" (hmacSha256 "pw".toUTF8 "salt".toUTF8 UInt32.size 32) .inputTooLarge

  -- 6. ConstantTime equality checks
  ensure (HaclStar.ConstantTime.bytesEqual ByteArray.empty ByteArray.empty) "empty bytes equal"
  ensure (HaclStar.ConstantTime.bytesEqual "abc".toUTF8 "abc".toUTF8) "matching bytes equal"
  ensure (!HaclStar.ConstantTime.bytesEqual "abc".toUTF8 "abd".toUTF8) "differing byte rejected"
  ensure (!HaclStar.ConstantTime.bytesEqual "abc".toUTF8 "abcd".toUTF8) "differing length rejected"
  ensure (HaclStar.ConstantTime.stringEqual "secret-token" "secret-token") "matching strings equal"
  ensure (!HaclStar.ConstantTime.stringEqual "secret-token" "secret-tokeN") "differing strings rejected"

  IO.println "HaclStar PBKDF2 & ConstantTime tests passed!"
