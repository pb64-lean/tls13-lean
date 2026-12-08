import HaclStar.MLKEM768

open HaclStar
open HaclStar.MLKEM768

/-! Independent expected values reproduce the 100-case short form of pinned
Go 1.24.8 crypto/mlkem TestAccumulated. A separate Lean fixture generator drives
pinned OpenSSL 3.5.9 and verifies Go's SHAKE128 aggregate before publishing this
bundle. Each 3520-byte record contains seed64, coins32, public1184, ciphertext1088,
secret32, invalidCiphertext1088, implicitRejectionSecret32. All seed/secret bytes
are public disposable test material. This tests native arithmetic and ABI behavior;
the wrapper proofs establish guards and widths, not native functional correctness. -/

@[nospecialize] private def same [BEq α] (left right : α) : Bool := BEq.beq left right
local infix:50 (priority := high) " == " => same

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

private def need (value : Option α) (label : String) : IO α :=
  match value with
  | some value => pure value
  | none => throw (IO.userError label)

private def bytes (size : Nat) (value : UInt8) : ByteArray :=
  ⟨Array.replicate size value⟩

private def field (bundle : ByteArray) (index start length : Nat) : ByteArray :=
  bundle.extract (index * 3520 + start) (index * 3520 + start + length)

private def vector (bundle : ByteArray) (index : Nat) : IO Unit := do
  let seed := field bundle index 0 64
  let coins := field bundle index 64 32
  let publicKey := field bundle index 96 1184
  let ciphertext := field bundle index 1280 1088
  let expectedSecret := field bundle index 2368 32
  let invalidCiphertext := field bundle index 2400 1088
  let expectedRejection := field bundle index 3488 32
  let pair ← need (keygen seed) s!"vector {index}: keygen rejected seed"
  check (pair.publicKey == publicKey) s!"vector {index}: independent public key"
  check (pair.privateKey.size == 2400) s!"vector {index}: private-key width"
  check (validPublicKey publicKey) s!"vector {index}: canonical public key"
  check (pair.privateKey.extract 1152 2336 == publicKey)
    s!"vector {index}: expanded key's embedded public key"
  check (Native.keygen seed == some pair) s!"vector {index}: native keygen ABI/determinism"
  let output ← need (encapsulate publicKey coins) s!"vector {index}: encapsulation rejected input"
  check (output.ciphertext == ciphertext) s!"vector {index}: independent ciphertext"
  check (output.sharedSecret == expectedSecret) s!"vector {index}: independent secret"
  check (Native.encapsulate publicKey coins == some output)
    s!"vector {index}: native encapsulation ABI/determinism"
  check (decapsulate pair.privateKey ciphertext == some expectedSecret)
    s!"vector {index}: valid decapsulation"
  check (Native.decapsulate pair.privateKey ciphertext == some expectedSecret)
    s!"vector {index}: native decapsulation ABI"
  check (decapsulate pair.privateKey invalidCiphertext == some expectedRejection)
    s!"vector {index}: independent implicit rejection"
  check (Native.decapsulate pair.privateKey invalidCiphertext == some expectedRejection)
    s!"vector {index}: native implicit rejection"

/-- Rewrite one packed 12-bit coefficient without changing its neighbor. -/
private def withCoefficient (publicKey : ByteArray) (index value : Nat) : ByteArray :=
  let offset := (index / 2) * 3
  if index % 2 == 0 then
    (publicKey.set! offset (value % 256).toUInt8).set! (offset + 1)
      ((publicKey[offset + 1]!.toNat &&& 240) ||| (value / 256)).toUInt8
  else
    (publicKey.set! (offset + 1)
      ((publicKey[offset + 1]!.toNat &&& 15) ||| ((value % 16) * 16)).toUInt8).set!
      (offset + 2) (value / 16).toUInt8

private def malformed (bundle : ByteArray) : IO Unit := do
  let seed := field bundle 0 0 64
  let coins := field bundle 0 64 32
  let ciphertext := field bundle 0 1280 1088
  let pair ← need (keygen seed) "malformed setup keygen"

  for size in [0:64] do
    let bad := seed.extract 0 size
    check ((keygen bad).isNone && (Native.keygen bad).isNone) "short seed accepted"
  check ((keygen (seed.push 0)).isNone && (Native.keygen (seed.push 0)).isNone)
    "long seed accepted"
  for size in [0:32] do
    let bad := coins.extract 0 size
    check ((encapsulate pair.publicKey bad).isNone &&
      (Native.encapsulate pair.publicKey bad).isNone) "short coins accepted"
  check ((encapsulate pair.publicKey (coins.push 0)).isNone &&
    (Native.encapsulate pair.publicKey (coins.push 0)).isNone) "long coins accepted"
  for size in [0:1184] do
    let bad := pair.publicKey.extract 0 size
    check (!validPublicKey bad && (encapsulate bad coins).isNone &&
      (Native.encapsulate bad coins).isNone) "short public key accepted"
  let longPublic := pair.publicKey.push 0
  check (!validPublicKey longPublic && (encapsulate longPublic coins).isNone &&
    (Native.encapsulate longPublic coins).isNone) "long public key accepted"
  for size in [0:2400] do
    let bad := pair.privateKey.extract 0 size
    check ((decapsulate bad ciphertext).isNone &&
      (Native.decapsulate bad ciphertext).isNone) "short expanded private key accepted"
  let longPrivate := pair.privateKey.push 0
  check ((decapsulate longPrivate ciphertext).isNone &&
    (Native.decapsulate longPrivate ciphertext).isNone) "long expanded private key accepted"
  for size in [0:1088] do
    let bad := ciphertext.extract 0 size
    check ((decapsulate pair.privateKey bad).isNone &&
      (Native.decapsulate pair.privateKey bad).isNone) "short ciphertext accepted"
  let longCiphertext := ciphertext.push 0
  check ((decapsulate pair.privateKey longCiphertext).isNone &&
    (Native.decapsulate pair.privateKey longCiphertext).isNone) "long ciphertext accepted"

  -- Both packed positions in every polynomial are tested at q-1, q and 2^12-1.
  -- The independent native modulus check must agree with the executable guard.
  for index in [0:768] do
    let accepted := withCoefficient pair.publicKey index 3328
    check (validPublicKey accepted && (Native.encapsulate accepted coins).isSome)
      s!"coefficient {index}: q-1 rejected"
    for value in #[3329, 4095] do
      let rejected := withCoefficient pair.publicKey index value
      check (!validPublicKey rejected && (encapsulate rejected coins).isNone &&
        (Native.encapsulate rejected coins).isNone)
        s!"coefficient {index}: noncanonical value {value} accepted"
  let arbitraryRho := pair.publicKey.extract 0 1152 ++ bytes 32 255
  check (validPublicKey arbitraryRho && (Native.encapsulate arbitraryRho coins).isSome)
    "public-key rho incorrectly constrained as a polynomial"

  -- Expanded keys produced by keygen are the supported production inputs.
  -- The native FIPS203 H(pk) check also rejects corrupted stored hash/public data.
  for offset in #[1152, 2336, 2367] do
    let corrupt := pair.privateKey.set! offset (pair.privateKey[offset]! ^^^ 1)
    check ((decapsulate corrupt ciphertext).isNone &&
      (Native.decapsulate corrupt ciphertext).isNone) "corrupt embedded public hash accepted"
  let changedCiphertext := ciphertext.set! 0 (ciphertext[0]! ^^^ 1)
  let rejected ← need (decapsulate pair.privateKey changedCiphertext)
    "well-sized malformed ciphertext must use implicit rejection"
  check (rejected.size == 32) "implicit rejection changed secret width"
  check (some rejected == Native.decapsulate pair.privateKey changedCiphertext)
    "implicit rejection must be deterministic"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the pinned ML-KEM vector bundle path")
  let bundle ← IO.FS.readBinFile path
  check (bundle.size == 352000) "invalid ML-KEM vector bundle length"
  for index in [0:100] do vector bundle index
  malformed bundle
  IO.println "ML-KEM-768: 100 independent vectors, implicit rejection and malformed boundaries passed"
