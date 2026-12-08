module

public import TLS13.X509.DER

set_option backward.do.legacy true

public section

/-!
Strict RFC 5280 validity-time parsing.

Certificate times are kept both as their calendar fields and as signed Unix
seconds. The latter is deliberately a plain `Int`: path validation only needs
a stable, comparable UTC instant and does not need the platform time-zone
types.
-/

namespace TLS13
namespace X509

/-- A UTC calendar instant and its comparable Unix epoch value. -/
structure Timestamp where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  unixSeconds : Int
  /-- Receiving time-zone offset, retained for source-compatible diagnostics. -/
  offsetSeconds : Int := 0
  deriving Repr, BEq, Inhabited

namespace Time

def isLeapYear (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def daysInMonth (year month : Nat) : Option Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => some 31
  | 4 | 6 | 9 | 11 => some 30
  | 2 => some (if isLeapYear year then 29 else 28)
  | _ => none

/-- Validate a UTC calendar value and compute signed Unix seconds.

Second 60 is accepted for ASN.1 leap-second notation and naturally normalizes
to the first Unix second of the following minute. -/
def ofComponents (year month day hour minute second : Nat) :
    Except String Timestamp := do
  let some monthDays := daysInMonth year month
    | throw s!"X.509 time has invalid month {month}"
  if day == 0 || day > monthDays then
    throw s!"X.509 time has invalid day {day} for {year}-{month}"
  if hour > 23 then
    throw s!"X.509 time has invalid hour {hour}"
  if minute > 59 then
    throw s!"X.509 time has invalid minute {minute}"
  if second > 60 then
    throw s!"X.509 time has invalid second {second}"
  -- Proleptic Gregorian days-from-civil calculation. It covers the complete
  -- four-digit GeneralizedTime range, including ASN.1 year 0000.
  let calendarYear : Int := Int.ofNat year
  let adjustedYear := if month > 2 then calendarYear else calendarYear - 1
  let era := (if adjustedYear ≥ 0 then adjustedYear else adjustedYear - 399).tdiv 400
  let yearOfEra := adjustedYear - era * 400
  let adjustedMonth : Int :=
    Int.ofNat month + (if month > 2 then -3 else 9)
  let dayOfYear := (153 * adjustedMonth + 2).tdiv 5 + Int.ofNat day - 1
  let dayOfEra :=
    yearOfEra * 365 + yearOfEra.tdiv 4 - yearOfEra.tdiv 100 + dayOfYear
  let days := era * 146097 + dayOfEra - 719468
  let unixSeconds :=
    days * 86400 + Int.ofNat hour * 3600 + Int.ofNat minute * 60 + Int.ofNat second
  pure { year, month, day, hour, minute, second, unixSeconds }

private def readDecimal (bytes : ByteArray) (start count : Nat) (field : String) :
    Except String Nat := do
  if start + count > bytes.size then
    throw s!"truncated X.509 time {field}"
  let mut value := 0
  for offset in [start:start + count] do
    let octet := bytes.get! offset
    if octet < 0x30 || octet > 0x39 then
      throw s!"X.509 time {field} contains a non-decimal byte"
    value := value * 10 + (octet.toNat - 0x30)
  pure value

private def parseFields (bytes : ByteArray) (yearDigits : Nat) :
    Except String Timestamp := do
  let expectedSize := yearDigits + 11
  if bytes.size != expectedSize then
    throw s!"X.509 time must contain exactly {expectedSize} bytes"
  if bytes.get! (bytes.size - 1) != 0x5a then
    throw "X.509 time must use uppercase Z (UTC)"
  let encodedYear ← readDecimal bytes 0 yearDigits "year"
  let year :=
    if yearDigits == 2 then
      if encodedYear ≥ 50 then 1900 + encodedYear else 2000 + encodedYear
    else
      encodedYear
  let month ← readDecimal bytes yearDigits 2 "month"
  let day ← readDecimal bytes (yearDigits + 2) 2 "day"
  let hour ← readDecimal bytes (yearDigits + 4) 2 "hour"
  let minute ← readDecimal bytes (yearDigits + 6) 2 "minute"
  let second ← readDecimal bytes (yearDigits + 8) 2 "second"
  ofComponents year month day hour minute second

/-- Parse an RFC 5280 `Time` choice (`Validity.notBefore` / `notAfter`).
UTCTime uses the mandated 1950/2050 pivot; both forms require seconds and
uppercase `Z`, and reject offsets and fractional seconds. GeneralizedTime is
accepted only for years from 2050 on: RFC 5280 §4.1.2.5 requires dates through
2049 to be encoded as UTCTime, so each validity calendar date (1950–9999) has
a unique accepted tag choice. -/
def parse (value : DER.TLV) : Except String Timestamp := do
  if value.tag == DER.Tag.utcTime then
    parseFields value.contents 2
  else if value.tag == DER.Tag.generalizedTime then
    let timestamp ← parseFields value.contents 4
    if timestamp.year < 2050 then
      throw s!"X.509 time before 2050 must be UTCTime, not GeneralizedTime (RFC 5280 §4.1.2.5) at offset {value.offset}"
    pure timestamp
  else
    throw s!"validity value has an unexpected tag at offset {value.offset}"


/-- Go's receiving time grammar permits minute-precision UTCTime and numeric
zones, but rejects leap seconds and fractional representations by roundtrip. -/
def parsePeer (value : DER.TLV) : Except String Timestamp := do
  let utc := value.tag == DER.Tag.utcTime
  unless utc || value.tag == DER.Tag.generalizedTime do throw "x509: unsupported time format"
  let bytes := value.contents
  let digits := if utc then 2 else 4
  let zoneSize := if !bytes.isEmpty && bytes.get! (bytes.size-1) == 90 then 1 else 5
  unless bytes.size ≥ zoneSize do throw "x509: malformed certificate time"
  let bodySize := bytes.size-zoneSize
  unless bodySize == digits+10 || (utc && bodySize == digits+8) do
    throw "x509: malformed certificate time"
  let year ← readDecimal bytes 0 digits "year"
  let year := if utc then (if year ≥ 50 then 1900+year else 2000+year) else year
  let month ← readDecimal bytes digits 2 "month"
  let day ← readDecimal bytes (digits+2) 2 "day"
  let hour ← readDecimal bytes (digits+4) 2 "hour"
  let minute ← readDecimal bytes (digits+6) 2 "minute"
  let second ← if bodySize == digits+10 then readDecimal bytes (digits+8) 2 "second" else pure 0
  if second > 59 then throw "x509: malformed certificate time"
  let offsetSeconds ← if zoneSize == 1 then pure (0 : Int) else do
    let sign := bytes.get! bodySize
    unless sign == 43 || sign == 45 do throw "x509: malformed certificate time zone"
    let hour ← readDecimal bytes (bodySize+1) 2 "zone hour"
    let minute ← readDecimal bytes (bodySize+3) 2 "zone minute"
    unless hour ≤ 24 && minute ≤ 59 && hour+minute > 0 do
      throw "x509: malformed certificate time zone"
    pure (Int.ofNat (hour*3600+minute*60) * if sign == 43 then 1 else -1)
  let stamp ← ofComponents year month day hour minute second
  return {stamp with unixSeconds := stamp.unixSeconds-offsetSeconds, offsetSeconds}

end Time
end X509
end TLS13
