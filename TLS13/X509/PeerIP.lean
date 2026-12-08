module

public import TLS13.X509.PeerQuote

set_option backward.do.legacy true
public section
/- Receiving IP parsing and host/port splitting adapted from Go 1.24.8
net/netip/netip.go and net/ipsock.go. Copyright The Go Authors;
BSD-3-Clause. See GO-LICENSE. -/
namespace TLS13.X509.PeerIP

structure Address where
  private mk ::
  bytes : ByteArray
  zone : ByteArray
  width : bytes.size = 4 ∨ bytes.size = 16
  ipv4Zone : bytes.size = 4 → zone.isEmpty = true

def Address.is4 (address : Address) : Bool := address.bytes.size == 4

def Address.is4In6 (address : Address) : Bool :=
  address.bytes.size == 16 && (List.range 10).all (fun i => address.bytes[i]! == 0) &&
    address.bytes[10]! == 255 && address.bytes[11]! == 255

private def finish (bytes zone : ByteArray) : Except ByteArray Address :=
  if width : bytes.size = 4 ∨ bytes.size = 16 then
    if ipv4Zone : bytes.size = 4 → zone.isEmpty = true then .ok ⟨bytes,zone,width,ipv4Zone⟩
    else .error "invalid IPv4 zone".toUTF8
  else .error "invalid IP address width".toUTF8

theorem address_width (address : Address) : address.bytes.size = 4 ∨ address.bytes.size = 16 :=
  address.width

theorem ipv4_zone_empty (address : Address) (ipv4 : address.is4 = true) : address.zone.isEmpty = true := by
  apply address.ipv4Zone
  simpa [Address.is4] using ipv4

private def first (bytes : ByteArray) (value : UInt8) : Option Nat := Id.run do
  for i in [:bytes.size] do
    if bytes[i]! == value then return some i
  return none

private def last (bytes : ByteArray) (value : UInt8) : Option Nat := Id.run do
  let mut found := none
  for i in [:bytes.size] do
    if bytes[i]! == value then found := some i
  return found

private def failure (input : ByteArray) (message : String) (atBytes : ByteArray := .empty) : ByteArray :=
  ("ParseAddr(" ++ PeerQuote.goQuote input ++ "): " ++ message ++
    if atBytes.isEmpty then "" else " (at " ++ PeerQuote.goQuote atBytes ++ ")").toUTF8

private def parseIPv4Fields (input : ByteArray) (start stop : Nat) : Except ByteArray ByteArray := do
  let bytes := input.extract start stop
  let mut value := 0
  let mut digits := 0
  let mut fields := ByteArray.empty
  for i in [:bytes.size] do
    let byte := bytes[i]!
    if 48 ≤ byte && byte ≤ 57 then
      if digits == 1 && value == 0 then throw (failure input "IPv4 field has octet with leading zero")
      value := value*10 + byte.toNat-48
      digits := digits+1
      if value > 255 then throw (failure input "IPv4 field has value >255")
    else if byte == 46 then
      if i == 0 || i == bytes.size-1 || bytes[i-1]! == 46 then
        throw (failure input "IPv4 field must have at least one digit" (bytes.extract i bytes.size))
      if fields.size == 3 then throw (failure input "IPv4 address too long")
      fields := fields.push (UInt8.ofNat value)
      value := 0
      digits := 0
    else throw (failure input "unexpected character" (bytes.extract i bytes.size))
  if fields.size < 3 then throw (failure input "IPv4 address too short")
  return fields.push (UInt8.ofNat value)

def parseIPv4 (input : ByteArray) : Except ByteArray Address := do
  finish (← parseIPv4Fields input 0 input.size) .empty

private def hexDigit (byte : UInt8) : Option Nat :=
  if 48 ≤ byte && byte ≤ 57 then some (byte.toNat-48)
  else if 97 ≤ byte && byte ≤ 102 then some (byte.toNat-97+10)
  else if 65 ≤ byte && byte ≤ 70 then some (byte.toNat-65+10)
  else none

def parseIPv6 (input : ByteArray) : Except ByteArray Address := do
  let (base,zone) ← match first input 37 with
    | none => pure (input,ByteArray.empty)
    | some i =>
      let zone := input.extract (i+1) input.size
      if zone.isEmpty then throw (failure input "zone must be a non-empty string")
      else pure (input.extract 0 i,zone)
  let mut bytes := base
  let mut ellipsis : Option Nat := none
  let mut address := ByteArray.empty
  if bytes[0]? == some 58 && bytes[1]? == some 58 then
    ellipsis := some 0
    bytes := bytes.extract 2 bytes.size
    if bytes.isEmpty then return ← finish ⟨Array.replicate 16 0⟩ zone
  -- At most eight hexadecimal fields fit; each successful iteration appends
  -- two bytes, or appends the final four-byte IPv4 tail and leaves the loop.
  for _ in [:8] do
    if address.size ≥ 16 then break
    let mut offset := 0
    let mut value := 0
    for i in [:bytes.size] do
      let some digit := hexDigit bytes[i]! | break
      value := value*16+digit
      if i > 3 then throw (failure input "each group must have 4 or less digits" bytes)
      if value > 65535 then throw (failure input "IPv6 field has value >=2^16" bytes)
      offset := i+1
    if offset == 0 then throw (failure input "each colon-separated field must have at least one digit" bytes)
    if offset < bytes.size && bytes[offset]! == 46 then
      if ellipsis.isNone && address.size != 12 then
        throw (failure input "embedded IPv4 address must replace the final 2 fields of the address" bytes)
      if address.size+4 > 16 then
        throw (failure input "too many hex fields to fit an embedded IPv4 at the end of the address" bytes)
      address := address ++ (← parseIPv4Fields input (base.size-bytes.size) base.size)
      bytes := .empty
      break
    address := (address.push (UInt8.ofNat (value/256))).push (UInt8.ofNat value)
    bytes := bytes.extract offset bytes.size
    if bytes.isEmpty then break
    if bytes[0]! != 58 then throw (failure input "unexpected character, want colon" bytes)
    else if bytes.size == 1 then throw (failure input "colon must be followed by more characters" bytes)
    bytes := bytes.extract 1 bytes.size
    if bytes[0]! == 58 then
      if ellipsis.isSome then throw (failure input "multiple :: in address" bytes)
      ellipsis := some address.size
      bytes := bytes.extract 1 bytes.size
      if bytes.isEmpty then break
  if !bytes.isEmpty then throw (failure input "trailing garbage after address" bytes)
  if address.size < 16 then
    let some index := ellipsis | throw (failure input "address string too short")
    address := address.extract 0 index ++ ⟨Array.replicate (16-address.size) 0⟩ ++ address.extract index address.size
  else if ellipsis.isSome then throw (failure input "the :: must expand to at least one field of zeros")
  finish address zone

inductive Syntax where
  | ipv4 | ipv6 | missingIPv6 | unknown
  deriving BEq, DecidableEq

/-- The first '.', ':' or '%' selects the source parser, before checking any
other byte. This ordering is observable on inputs malformed in several ways. -/
def classify (bytes : ByteArray) : Syntax := Id.run do
  for byte in bytes do
    if byte == 46 then return .ipv4
    if byte == 58 then return .ipv6
    if byte == 37 then return .missingIPv6
  return .unknown

def parseAddr (bytes : ByteArray) : Except ByteArray Address :=
  match classify bytes with
  | .ipv4 => parseIPv4 bytes
  | .ipv6 => parseIPv6 bytes
  | .missingIPv6 => .error (failure bytes "missing IPv6 address")
  | .unknown => .error (failure bytes "unable to parse IP")

theorem parse_ipv4_source (bytes : ByteArray) (selected : classify bytes = .ipv4) :
    parseAddr bytes = parseIPv4 bytes := by rw [parseAddr,selected]

theorem parse_ipv6_source (bytes : ByteArray) (selected : classify bytes = .ipv6) :
    parseAddr bytes = parseIPv6 bytes := by rw [parseAddr,selected]

/-- AddrError.Error does not quote or UTF-8-normalize the supplied address. -/
def addressError (address : ByteArray) (message : String) : ByteArray :=
  if address.isEmpty then message.toUTF8
  else "address ".toUTF8 ++ address ++ ": ".toUTF8 ++ message.toUTF8

def splitHostPort (input : ByteArray) : Except ByteArray (ByteArray × ByteArray) := do
  let some colon := last input 58 | throw (addressError input "missing port in address")
  let mut host := ByteArray.empty
  let mut openStart := 0
  let mut closeStart := 0
  if input[0]? == some 91 then
    let some close := first input 93 | throw (addressError input "missing ']' in address")
    if close+1 == input.size then throw (addressError input "missing port in address")
    else if close+1 != colon then
      if input[close+1]! == 58 then throw (addressError input "too many colons in address")
      else throw (addressError input "missing port in address")
    host := input.extract 1 close
    openStart := 1
    closeStart := close+1
  else
    host := input.extract 0 colon
    if (first host 58).isSome then throw (addressError input "too many colons in address")
  if (first (input.extract openStart input.size) 91).isSome then throw (addressError input "unexpected '[' in address")
  if (first (input.extract closeStart input.size) 93).isSome then throw (addressError input "unexpected ']' in address")
  return (host,input.extract (colon+1) input.size)

theorem address_error_bytes (address : ByteArray) (message : String) (nonempty : address.isEmpty = false) :
    addressError address message = "address ".toUTF8 ++ address ++ ": ".toUTF8 ++ message.toUTF8 := by
  simp [addressError,nonempty]

end TLS13.X509.PeerIP
