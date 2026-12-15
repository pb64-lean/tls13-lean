import TLS13.X509.PeerNames
import HaclStar.Hex

open TLS13.X509

private def check (accepted : Bool) (message : String) : IO Unit :=
  unless accepted do throw (IO.userError message)

private def hex (text : String) : IO ByteArray :=
  match HaclStar.Hex.decode? text with
  | some bytes => pure bytes
  | none => throw (IO.userError "invalid frozen hexadecimal field")

private def fields (parsed : PeerURI.Parsed) : Array String :=
  let user := parsed.user
  #[HaclStar.Hex.encode (PeerURI.render parsed), HaclStar.Hex.encode parsed.scheme,
    HaclStar.Hex.encode parsed.opaquePart,
    match user with | none => "none" | some value => if value.password.isSome then "password" else "user",
    HaclStar.Hex.encode (user.map (·.username) |>.getD .empty),
    HaclStar.Hex.encode (user.bind (·.password) |>.getD .empty),
    HaclStar.Hex.encode parsed.host, HaclStar.Hex.encode parsed.path,
    HaclStar.Hex.encode parsed.rawPath, HaclStar.Hex.encode parsed.rawQuery,
    HaclStar.Hex.encode parsed.fragment, HaclStar.Hex.encode parsed.rawFragment,
    toString parsed.forceQuery, toString parsed.omitHost]

private def vectors (file : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let mut count := 0
  for line in lines do
    if line.isEmpty || line.startsWith "#" then continue
    let row := (line.splitOn "\t").toArray
    check (row.size ≥ 3) "truncated frozen URI vector"
    let bytes ← hex row[0]!
    let context := s!"vector {count}: {PeerQuote.goQuote bytes}"
    match PeerURI.parse bytes with
    | .error error =>
      check (row[1]! == "err") s!"{context}: unexpectedly rejected: {PeerNames.decodeUTF8Replacing error.message}"
      check (error.message == (← hex row[2]!)) s!"{context}: error bytes differ: {PeerNames.decodeUTF8Replacing error.message}"
    | .ok parsed =>
      check (row[1]! == "ok") s!"{context}: unexpectedly accepted"
      check (row.size == 16) s!"{context}: invalid successful vector width"
      let actual := fields parsed
      for i in [:actual.size] do
        check (actual[i]! == row[i+2]!) s!"{context}: field {i} differs; expected {row[i+2]!}, got {actual[i]!}"
    count := count+1
  check (count == 2946) s!"frozen URI vector count changed: {count}"
  IO.println s!"PeerURI: {count} pinned parse/render field and error vectors passed"

private def matching : IO Unit := do
  match PeerURI.parse "http://][".toUTF8 with
  | .error error =>
    check (error.message == "parse \"http://][\": invalid port \"[\" after host".toUTF8)
      "reversed brackets must fail port validation before hostname slicing"
  | .ok _ => throw (IO.userError "reversed brackets unexpectedly accepted")
  let cases : Array (String × String) := #[
    ("https://[fe80::1%25en%5Dextra]:443/x", "address [fe80::1%en]extra]:443: missing port in address"),
    ("https://[fe80::1%25en%5Bextra]:443/x", "address [fe80::1%en[extra]:443: unexpected '[' in address")]
  for (uri,expected) in cases do
    match PeerNames.matchURI uri ".example.test" with
    | .error actual => check (actual == expected) s!"URI host/port mismatch: {actual}"
    | .ok _ => throw (IO.userError "URI host/port unexpectedly matched")
  check ((PeerNames.matchURI "https://%FF.test/x" "" (strictURI := false)).toOption == some true)
    "empty constraint lost raw-byte host acceptance"
  check (!(PeerNames.matchURI "https://%FF.test/x" "").isOk) "strict host must be ASCII"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: peer_uri_test VECTORS")
  vectors file
  matching
