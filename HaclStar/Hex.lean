module

import CommonUtils.Codecs.Hex

public section

/-!
Hex encoding/decoding for `ByteArray`. Used pervasively by crypto known-answer
tests and for rendering keys/transcripts while debugging the handshake.
-/

namespace HaclStar
namespace Hex

/-- Decode a hex string into bytes. Returns `none` on odd length or a non-hex
character. Whitespace is not permitted. -/
def decode? (s : String) : Option ByteArray :=
  CommonUtils.Codecs.Hex.decode? s

/-- Decode a hex literal, panicking on malformed input. For test vectors. -/
def decode! (s : String) : ByteArray :=
  match decode? s with
  | some b => b
  | none => panic! s!"Hex.decode!: malformed hex string {s}"

/-- Lowercase hex encoding, two characters per byte. -/
def encode (bs : ByteArray) : String :=
  CommonUtils.Codecs.Hex.encodeLower bs

end Hex
end HaclStar
