module

public import HaclStar.ECDSA
public import HaclStar.MLKEM768
public import HaclStar.RSA

public section

namespace HaclStar.Random

@[extern "tls13_os_random_bytes"]
opaque rawBytes (len : USize) : IO ByteArray

/-- Check the bound before conversion to native size and the exact width on
return. Every entropy failure propagates to the caller as an IO error. -/
def bytes (len : Nat) : IO ByteArray := do
  if len == 0 then return .empty
  if len > 1048576 then throw (IO.userError "OS randomness request exceeds 1 MiB")
  let out ← rawBytes len.toUSize
  unless out.size == len do throw (IO.userError "short OS randomness result")
  return out

/-- X25519 clamps this input internally. -/
def sampleX25519Private : IO ByteArray := bytes 32

def sampleMLKEMSeed : IO ByteArray := bytes MLKEM768.seedBytes
def sampleMLKEMCoins : IO ByteArray := bytes MLKEM768.coinsBytes

/-- Draw a fixed-width unsigned integer with exactly `bits` random low bits. -/
private def sampleBits (bits : Nat) : IO ByteArray := do
  let width := (bits + 7) / 8
  let out ← bytes width
  let mask := (0xff : UInt8) >>> (width * 8 - bits).toUInt8
  return out.set! 0 (out[0]! &&& mask)

/-- Each candidate is uniform before the range check. Exhaustion of the
retry budget signals failure instead of using a biased fallback. -/
def sampleScalar (curve : ECDSA.Curve) : IO ByteArray := do
  for _ in [:128] do
    let candidate ← sampleBits curve.bits
    if ECDSA.validScalar curve candidate then return candidate
  throw (IO.userError "ECDSA scalar sampling failed")

/-- Uniform on the invertible residues other than 1, at the input modulus
width. Reject degenerate inputs before entering the sampling loop. -/
def sampleRSABlinding (modulus : ByteArray) : IO ByteArray := do
  if modulus.size > RSA.maxBytes then throw (IO.userError "RSA modulus too large")
  let n := ECDSA.scalarValue modulus
  if n ≤ 2 then throw (IO.userError "RSA modulus too small for blinding")
  let bits := n.log2 + 1
  for _ in [:1024] do
    let candidate ← sampleBits bits
    let r := ECDSA.scalarValue candidate
    if 1 < r && r < n && Nat.gcd r n == 1 then
      let padding : ByteArray := ⟨Array.replicate (modulus.size - candidate.size) 0⟩
      return padding ++ candidate
  throw (IO.userError "RSA blinding sampling failed")

end HaclStar.Random
