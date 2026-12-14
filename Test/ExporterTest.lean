import HaclStar.Hex
import TLS13.KeySchedule
import Tls.Client

/-!
RFC 8446 §7.5 exporter checks.

- `TLS13.KeySchedule.exporterFor` against `SSL_export_keying_material` output
  from OpenSSL with no context, given the `EXPORTER_SECRET` from its key log,
  for SHA-256 and SHA-384 suites.
- `Tls.Client.exportKeyingMaterial` refuses a connection that is not
  established.

Arguments: the SHA-256 fixture, then the SHA-384 fixture.
-/

open HaclStar

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError label)

private def fill (count : Nat) (octet : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count octet)

/-- Each row: `EXPORTER_SECRET label length expected`, all hex but the label. -/
private def opensslVectors (path : String) (hash : TLS13.KeySchedule.Hash) : IO Nat := do
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter fun line =>
    let line := line.trimAscii.toString
    !line.isEmpty && !line.startsWith "#"
  for line in rows, i in [0:rows.length] do
    let fields := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let [secret, label, length, expected] := fields
      | throw (IO.userError s!"{path} row {i}: expected 4 fields")
    let some length := length.toNat? | throw (IO.userError s!"{path} row {i}: length")
    let got := TLS13.KeySchedule.exporterFor hash (Hex.decode! secret) label
      (hash.digest ByteArray.empty) (hash.digest ByteArray.empty) length
    check s!"exporter {i} ({label}, {length}): got {Hex.encode got}, want {expected}"
      (Hex.encode got == expected)
  return rows.length

private def notConnected : IO Unit := do
  match Tls.Client.start {
      clientRandom := fill 32 0x51
      x25519Private := fill 32 0x52 } with
  | .error error => throw (IO.userError s!"start: {error.render}")
  | .ok output =>
    check "exporter before the handshake completed"
      (match Tls.Client.exportKeyingMaterial output.state "label" 32 with
        | .error (.notConnected _) => true
        | _ => false)

def main (args : List String) : IO Unit := do
  let [sha256Fixture, sha384Fixture] := args
    | throw (IO.userError "usage: exporter_test SHA256_FIXTURE SHA384_FIXTURE")
  let n ← opensslVectors sha256Fixture .sha256
  let n384 ← opensslVectors sha384Fixture .sha384
  notConnected
  IO.println s!"exporter: {n} SHA-256 and {n384} SHA-384 OpenSSL vectors passed"
