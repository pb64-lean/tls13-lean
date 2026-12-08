module

/- Adapted from Go 1.24.8 src/strconv/quote.go.
Copyright 2009 The Go Authors. BSD-3-Clause; see GO-LICENSE. -/
public import TLS13.X509.PeerUnicode

set_option backward.do.legacy true
public section

namespace TLS13.X509.PeerQuote
private def hexadecimal (value width : Nat) : String := Id.run do
  let alphabet := "0123456789abcdef".toUTF8
  let mut text := ""
  for index in [:width] do
    text := text.push (Char.ofNat alphabet[(value / 16 ^ (width - index - 1)) % 16]!.toNat)
  return text

private def quotedRune (rune : Char) : String :=
  let value := rune.toNat
  if value == 34 then "\\\""
  else if value == 92 then "\\\\"
  else if PeerUnicode.isPrint value then String.singleton rune
  else if value == 7 then "\\a"
  else if value == 8 then "\\b"
  else if value == 12 then "\\f"
  else if value == 10 then "\\n"
  else if value == 13 then "\\r"
  else if value == 9 then "\\t"
  else if value == 11 then "\\v"
  else if value < 32 || value == 127 then "\\x" ++ hexadecimal value 2
  else if value < 65536 then "\\u" ++ hexadecimal value 4
  else "\\U" ++ hexadecimal value 8

/-- Preserve Go's valid-rune versus malformed-byte distinction. A malformed
UTF8 sequence consumes one byte, while a genuine U+FFFD remains printable. -/
private def runeAt (input : ByteArray) (offset : Nat) : Option (Char × Nat) := do
  for width in [1, 2, 3, 4] do
    if offset + width ≤ input.size then
      if let some string := String.fromUTF8? (input.extract offset (offset + width)) then
        if let [rune] := string.toList then return (rune, width)
  none

/-- strconv.Quote used by NumError.Error (not QuoteToASCII). Valid printable
Unicode survives, nonprintable runes use Go escapes, malformed UTF8 uses hex
byte escapes. The source tables are pinned with their licensing notice. -/
def goQuote (input : ByteArray) : String := Id.run do
  let mut output := "\""
  let mut cursor := 0
  for index in [:input.size] do
    if index ≥ cursor then
      match runeAt input index with
      | some (rune, width) =>
        output := output ++ quotedRune rune
        cursor := index + width
      | none =>
        output := output ++ "\\x" ++ hexadecimal input[index]!.toNat 2
        cursor := index + 1
  return output ++ "\""

end TLS13.X509.PeerQuote
