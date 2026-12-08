import TLS13.X509.PeerIP

/- Adapted Go 1.24.8 net/netip/netip_test.go:TestParseAddr and
net/ip_test.go:TestSplitHostPort. Copyright The Go Authors; BSD-3-Clause.
See GO-LICENSE. These vectors test parser bytes/errors, not socket behavior. -/
open TLS13.X509 PeerIP

private def check (value : Bool) (message : String) : IO Unit :=
  unless value do throw (IO.userError message)

private def bytes (values : List Nat) : ByteArray := ⟨(values.map UInt8.ofNat).toArray⟩
private def words (values : List Nat) : ByteArray :=
  bytes (values.flatMap fun value => [value/256,value%256])

private def same (actual expected : Except ByteArray (ByteArray × ByteArray)) : Bool :=
  match actual,expected with
  | .ok actual,.ok expected => actual == expected
  | .error actual,.error expected => actual == expected
  | _,_ => false

private def expectAddress (input expected zone : ByteArray) (mapped : Bool := false) : IO Unit := do
  match parseAddr input with
  | .error failure => throw (IO.userError ("address rejected: " ++ PeerQuote.goQuote failure))
  | .ok address =>
    check (address.bytes == expected && address.zone == zone && address.is4In6 == mapped &&
      address.is4 == (expected.size == 4)) ("address result changed for " ++ PeerQuote.goQuote input)

private def validAddresses : IO Unit := do
  expectAddress "0.0.0.0".toUTF8 (bytes [0,0,0,0]) .empty
  expectAddress "192.168.140.255".toUTF8 (bytes [192,168,140,255]) .empty
  for (input,expected,zone,mapped) in [
      ("::",[0,0,0,0,0,0,0,0],"",false),
      ("::1",[0,0,0,0,0,0,0,1],"",false),
      ("fd7a:115c:a1e0:ab12:4843:cd96:626b:430b",[0xfd7a,0x115c,0xa1e0,0xab12,0x4843,0xcd96,0x626b,0x430b],"",false),
      ("fd7a:115c::626b:430b",[0xfd7a,0x115c,0,0,0,0,0x626b,0x430b],"",false),
      ("fd7a:115c:a1e0:ab12:4843:cd96::",[0xfd7a,0x115c,0xa1e0,0xab12,0x4843,0xcd96,0,0],"",false),
      ("fd7a:115c:a1e0:ab12:4843:cd96:626b::",[0xfd7a,0x115c,0xa1e0,0xab12,0x4843,0xcd96,0x626b,0],"",false),
      ("fd7a:115c:a1e0::4843:cd96:626b:430b",[0xfd7a,0x115c,0xa1e0,0,0x4843,0xcd96,0x626b,0x430b],"",false),
      ("::ffff:192.168.140.255",[0,0,0,0,0,0xffff,0xc0a8,0x8cff],"",true),
      ("fd7a:115c:a1e0:ab12:4843:cd96:626b:430b%eth0",[0xfd7a,0x115c,0xa1e0,0xab12,0x4843,0xcd96,0x626b,0x430b],"eth0",false),
      ("1:2::ffff:192.168.140.255%eth1",[1,2,0,0,0,0xffff,0xc0a8,0x8cff],"eth1",false),
      ("::ffff:192.168.140.255%eth1",[0,0,0,0,0,0xffff,0xc0a8,0x8cff],"eth1",true),
      ("FD9E:1A04:F01D::1",[0xfd9e,0x1a04,0xf01d,0,0,0,0,1],"",false)] do
    expectAddress input.toUTF8 (words expected) zone.toUTF8 mapped
  let zone := bytes [0,255,37,34]
  expectAddress ("fe80::1%".toUTF8 ++ zone) (words [0xfe80,0,0,0,0,0,0,1]) zone
  expectAddress "::%a%b".toUTF8 (words [0,0,0,0,0,0,0,0]) "a%b".toUTF8

private def invalidAddresses : IO Unit := do
  for input in ["", "bad", "1234", "1.2.3.4%eth0", ".1.2.3", "1.2.3.", "1..2.3", "1.2.3.4.5",
      "0300.0250.0214.0377", "0xc0.0xa8.0x8c.0xff", "192.168.12345", "127.0.1", "192.1234567", "127.1",
      "192.168.300.1", "192.168.0.1.5.6", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8:9", "1:2:3:4::5:6:7:8",
      "fe801::1", "fe80:tail:scal:e::", "fe80::1%", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:192.168.140.255",
      "ffff::ffff:ffff:ffff:ffff:ffff:ffff:192.168.140.255", "::ffff:192.168.140.bad", "fe80::1::1", "fe80:1?:1",
      "fe80:", "0:0:0:0:0:ffff:0:00000", "0:0:0:0:00000:ffff:127.1.2.3"] do
    check (!(parseAddr input.toUTF8).isOk) s!"invalid IP accepted: {input}"
  for (input,cause,atBytes) in [
      ("010.000.015.001","IPv4 field has octet with leading zero",""),
      ("000001.00000002.00000003.000000004","IPv4 field has octet with leading zero",""),
      ("::ffff:1.2.03.4","IPv4 field has octet with leading zero",""),
      ("::ffff:1.2.3.z","unexpected character","z"),
      ("","unable to parse IP",""), ("1234","unable to parse IP",""),
      ("%eth0:bad","missing IPv6 address",""),
      ("bad.:::x","unexpected character","bad.:::x"),
      ("1.2.3.","IPv4 field must have at least one digit","."),
      ("1.2.3.4.5","IPv4 address too long",""),
      ("192.168.300.1","IPv4 field has value >255",""),
      ("127.1","IPv4 address too short",""),
      ("fe80::1%","zone must be a non-empty string",""),
      ("fe801::1","each group must have 4 or less digits","fe801::1"),
      ("fe80:tail:scal:e::","each colon-separated field must have at least one digit","tail:scal:e::"),
      ("ffff:ffff:ffff:ffff:ffff:ffff:ffff:192.168.140.255","embedded IPv4 address must replace the final 2 fields of the address","192.168.140.255"),
      ("ffff::ffff:ffff:ffff:ffff:ffff:ffff:192.168.140.255","too many hex fields to fit an embedded IPv4 at the end of the address","192.168.140.255"),
      ("fe80:1?:1","unexpected character, want colon","?:1"),
      ("fe80:","colon must be followed by more characters",":"),
      ("fe80::1::1","multiple :: in address",":1"),
      ("1:2:3:4:5:6:7:8:9","trailing garbage after address","9"),
      ("1:2:3:4:5:6:7","address string too short",""),
      ("1:2:3:4::5:6:7:8","the :: must expand to at least one field of zeros","")] do
    let expected := "ParseAddr(" ++ PeerQuote.goQuote input.toUTF8 ++ "): " ++ cause ++
      if atBytes.isEmpty then "" else " (at " ++ PeerQuote.goQuote atBytes.toUTF8 ++ ")"
    match parseAddr input.toUTF8 with
    | .ok _ => throw (IO.userError s!"invalid address accepted: {input}")
    | .error failure => check (failure == expected.toUTF8) ("exact ParseAddr error: " ++ PeerQuote.goQuote failure)
  let invalid := "1.2.3.".toUTF8 ++ bytes [255]
  match parseAddr invalid with
  | .ok _ => throw (IO.userError "non-UTF8 IPv4 accepted")
  | .error failure =>
    check (failure == "ParseAddr(\"1.2.3.\\xff\"): unexpected character (at \"\\xff\")".toUTF8)
      "raw invalid-IP diagnostic normalized bytes"

private def hostPorts : IO Unit := do
  for (input,host,port) in [
      ("localhost:http","localhost","http"),("localhost:80","localhost","80"),
      ("localhost%lo0:http","localhost%lo0","http"),("localhost%lo0:80","localhost%lo0","80"),
      ("[localhost%lo0]:http","localhost%lo0","http"),("[localhost%lo0]:80","localhost%lo0","80"),
      ("127.0.0.1:http","127.0.0.1","http"),("127.0.0.1:80","127.0.0.1","80"),
      ("[::1]:http","::1","http"),("[::1]:80","::1","80"),
      ("[::1%lo0]:http","::1%lo0","http"),("[::1%lo0]:80","::1%lo0","80"),
      (":http","","http"),(":80","","80"),("golang.org:","golang.org",""),
      ("127.0.0.1:","127.0.0.1",""),("[::1]:","::1",""),("golang.org:https%foo","golang.org","https%foo")] do
    check (same (splitHostPort input.toUTF8) (.ok (host.toUTF8,port.toUTF8))) s!"SplitHostPort accepted vector {input}"
  for (input,cause) in [
      ("golang.org","missing port in address"),("127.0.0.1","missing port in address"),
      ("[::1]","missing port in address"),("[fe80::1%lo0]","missing port in address"),
      ("[localhost%lo0]","missing port in address"),("localhost%lo0","missing port in address"),
      ("::1","too many colons in address"),("fe80::1%lo0","too many colons in address"),
      ("fe80::1%lo0:80","too many colons in address"),("[foo:bar]","missing port in address"),
      ("[foo:bar]baz","missing port in address"),("[foo]bar:baz","missing port in address"),
      ("[foo]:[bar]:baz","too many colons in address"),("[foo]:[bar]baz","unexpected '[' in address"),
      ("foo[bar]:baz","unexpected '[' in address"),("foo]bar:baz","unexpected ']' in address"),
      ("[x:y","missing ']' in address"),("[x]","missing port in address"),("","missing port in address")] do
    let expected := if input.isEmpty then cause else "address " ++ input ++ ": " ++ cause
    check (same (splitHostPort input.toUTF8) (.error expected.toUTF8)) s!"SplitHostPort exact error for {input}"
  let host := bytes [255,97]
  let port := bytes [254]
  check (same (splitHostPort (host ++ ":".toUTF8 ++ port)) (.ok (host,port))) "raw host/port normalized"
  let malformed := host ++ "[:80".toUTF8
  check (same (splitHostPort malformed) (.error ("address ".toUTF8 ++ malformed ++ ": unexpected '[' in address".toUTF8)))
    "AddrError raw unquoted address normalized"

def main : IO Unit := do
  validAddresses
  invalidAddresses
  hostPorts
  IO.println "Peer IP and host/port source vectors passed"
