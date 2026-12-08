module

public import TLS13.X509.PeerIP
public import TLS13.X509.PeerQuote

set_option backward.do.legacy true
public section
/- Adapted from Go 1.24.8 net/url/url.go. Copyright The Go Authors;
BSD-3-Clause; see GO-LICENSE. This is the URL.Parse/URL.String subset used by
crypto/x509, with byte strings retained until the public diagnostic boundary. -/
namespace TLS13.X509.PeerURI

def index? (bytes : ByteArray) (byte : UInt8) : Option Nat := Id.run do
  for i in [:bytes.size] do
    if bytes.get! i == byte then return some i
  return none

def lastIndex? (bytes : ByteArray) (byte : UInt8) : Option Nat := Id.run do
  let mut result := none
  for i in [:bytes.size] do
    if bytes.get! i == byte then result := some i
  return result

def starts (bytes beginning : ByteArray) : Bool :=
  beginning.size ≤ bytes.size && bytes.extract 0 beginning.size == beginning

def ends (bytes : ByteArray) (byte : UInt8) : Bool :=
  !bytes.isEmpty && bytes.get! (bytes.size-1) == byte

private def cut (bytes : ByteArray) (byte : UInt8) : ByteArray × ByteArray × Bool :=
  match index? bytes byte with
  | none => (bytes,.empty,false)
  | some i => (bytes.extract 0 i,bytes.extract (i+1) bytes.size,true)

private def alpha (byte : UInt8) : Bool := (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122)
private def digit (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57
private def alphaNum (byte : UInt8) : Bool := alpha byte || digit byte
private def has (chars : String) (byte : UInt8) : Bool := chars.toUTF8.data.contains byte
private def hex? (byte : UInt8) : Option Nat :=
  if digit byte then some (byte.toNat-48)
  else if 65 ≤ byte && byte ≤ 70 then some (byte.toNat-55)
  else if 97 ≤ byte && byte ≤ 102 then some (byte.toNat-87)
  else none

inductive Encoding where
  | path | host | zone | user | fragment
  deriving BEq, Inhabited

def shouldEscape (byte : UInt8) (mode : Encoding) : Bool :=
  if alphaNum byte then false
  else if (mode == .host || mode == .zone) && has "!$&'()*+,;=:[]<>\"" byte then false
  else if has "-_.~" byte then false
  else if has "$&+,/:;=?@" byte then
    match mode with
    | .path => byte == 63
    | .user => has "@/?:" byte
    | .fragment => false
    | _ => true
  else if mode == .fragment && has "!()*" byte then false
  else true

/-- Percent decoding validates before publishing any result. No UTF-8
interpretation is applied to the decoded host, userinfo, path or fragment. -/
def unescape (bytes : ByteArray) (mode : Encoding) : Except ByteArray ByteArray := do
  let mut output := ByteArray.empty
  let mut index := 0
  for _ in [:bytes.size] do
    if index ≥ bytes.size then break
    let byte := bytes.get! index
    if byte == 37 then
      let invalid := ("invalid URL escape " ++ PeerQuote.goQuote (bytes.extract index (index+3))).toUTF8
      unless index+2 < bytes.size do throw invalid
      let some high := hex? (bytes.get! (index+1)) | throw invalid
      let some low := hex? (bytes.get! (index+2)) | throw invalid
      let decoded := UInt8.ofNat (high*16+low)
      if mode == .host && decoded < 128 && decoded != 37 then throw invalid
      if mode == .zone && decoded != 37 && decoded != 32 && shouldEscape decoded .host then throw invalid
      output := output.push decoded
      index := index+3
    else
      if (mode == .host || mode == .zone) && byte < 128 && shouldEscape byte mode then
        throw ("invalid character " ++ PeerQuote.goQuote (ByteArray.mk #[byte]) ++ " in host name").toUTF8
      output := output.push byte
      index := index+1
  return output

def escape (bytes : ByteArray) (mode : Encoding) : ByteArray := Id.run do
  let alphabet := "0123456789ABCDEF".toUTF8
  let mut output := ByteArray.empty
  for byte in bytes do
    if shouldEscape byte mode then
      output := output.push 37 |>.push (alphabet.get! (byte.toNat/16)) |>.push (alphabet.get! (byte.toNat%16))
    else output := output.push byte
  return output

def validEncoded (bytes : ByteArray) (mode : Encoding) : Bool :=
  bytes.data.all fun byte => has "!$&'()*+,;=:@[]%" byte || !shouldEscape byte mode

structure UserInfo where
  username : ByteArray
  password : Option ByteArray := none
  deriving BEq, Inhabited

structure Parsed where
  scheme : ByteArray := .empty
  opaquePart : ByteArray := .empty
  user : Option UserInfo := none
  host : ByteArray := .empty
  path : ByteArray := .empty
  rawPath : ByteArray := .empty
  rawQuery : ByteArray := .empty
  fragment : ByteArray := .empty
  rawFragment : ByteArray := .empty
  forceQuery : Bool := false
  omitHost : Bool := false
  deriving BEq, Inhabited

structure ParseError where
  input : ByteArray
  detail : ByteArray
  deriving BEq, Inhabited

def ParseError.message (error : ParseError) : ByteArray :=
  ("parse " ++ PeerQuote.goQuote error.input ++ ": ").toUTF8 ++ error.detail

private def optionalPort (bytes : ByteArray) : Bool :=
  bytes.isEmpty || (bytes.get! 0 == 58 && (bytes.extract 1 bytes.size).data.all digit)

def parseHost (host : ByteArray) : Except ByteArray ByteArray := do
  if let some openIndex := lastIndex? host 91 then
    let some closeIndex := lastIndex? host 93 | throw "missing ']' in host".toUTF8
    let port := host.extract (closeIndex+1) host.size
    unless optionalPort port do throw ("invalid port " ++ PeerQuote.goQuote port ++ " after host").toUTF8
    let port ← unescape port .host
    let hostname := host.extract (openIndex+1) closeIndex
    let mut zoneIndex : Option Nat := none
    for i in [:hostname.size] do
      if hostname.extract i (i+3) == "%25".toUTF8 then
        zoneIndex := some i
        break
    let decoded ← match zoneIndex with
      | none => unescape hostname .host
      | some index => do
        let host ← unescape (hostname.extract 0 index) .host
        let zone ← unescape (hostname.extract index hostname.size) .zone
        pure (host ++ zone)
    let address ← (PeerIP.parseAddr decoded).mapError (fun error => "invalid host: ".toUTF8 ++ error)
    if address.is4 || address.is4In6 then throw "invalid IPv6 host".toUTF8
    return "[".toUTF8 ++ decoded ++ "]".toUTF8 ++ port
  else
    if let some index := lastIndex? host 58 then
      let port := host.extract index host.size
      unless optionalPort port do throw ("invalid port " ++ PeerQuote.goQuote port ++ " after host").toUTF8
    unescape host .host

def parseAuthority (authority : ByteArray) : Except ByteArray (Option UserInfo × ByteArray) := do
  let userIndex := lastIndex? authority 64
  let host ← parseHost (match userIndex with
    | none => authority
    | some index => authority.extract (index+1) authority.size)
  let some index := userIndex | return (none,host)
  let user := authority.extract 0 index
  unless user.data.all (fun byte => alphaNum byte || has "-._:~!$&'()*+,;=%@" byte) do
    throw "net/url: invalid userinfo".toUTF8
  let (username,password,hasPassword) := cut user 58
  let username ← unescape username .user
  let password ← if hasPassword then do pure (some (← unescape password .user)) else pure none
  return (some {username,password},host)

private def getScheme (bytes : ByteArray) : Except ByteArray (ByteArray × ByteArray) := do
  for i in [:bytes.size] do
    let byte := bytes.get! i
    if alpha byte then continue
    else if digit byte || has "+-." byte then
      if i == 0 then return (.empty,bytes)
    else if byte == 58 then
      if i == 0 then throw "missing protocol scheme".toUTF8
      let scheme := ByteArray.mk ((bytes.extract 0 i).data.map fun byte =>
        if 65 ≤ byte && byte ≤ 90 then byte+32 else byte)
      return (scheme,bytes.extract (i+1) bytes.size)
    else return (.empty,bytes)
  return (.empty,bytes)

/-- The fragment-free parser checks controls, scheme, authority (host before
userinfo), then path. Opaque paths and raw queries are not percent-decoded. -/
def parseMain (bytes : ByteArray) : Except ByteArray Parsed := do
  unless bytes.data.all (fun byte => byte ≥ 32 && byte != 127) do
    throw "net/url: invalid control character in URL".toUTF8
  if bytes == "*".toUTF8 then return {path := bytes}
  let (scheme,rest) ← getScheme bytes
  let (rest,query,hasQuery) := cut rest 63
  let mut parsed : Parsed := {scheme, rawQuery := query, forceQuery := hasQuery && query.isEmpty}
  if !starts rest "/".toUTF8 then
    if !scheme.isEmpty then return {parsed with opaquePart := rest}
    if (cut rest 47).1.data.contains 58 then
      throw "first path segment in URL cannot contain colon".toUTF8
  let mut rest := rest
  if (!scheme.isEmpty || !starts rest "///".toUTF8) && starts rest "//".toUTF8 then
    let authority := rest.extract 2 rest.size
    let index := (index? authority 47).getD authority.size
    rest := authority.extract index authority.size
    let (user,host) ← parseAuthority (authority.extract 0 index)
    parsed := {parsed with user,host}
  else if !scheme.isEmpty && starts rest "/".toUTF8 then
    parsed := {parsed with omitHost := true}
  let path ← unescape rest .path
  return {parsed with path, rawPath := if rest == escape path .path then .empty else rest}

/-- Go URL.Parse retains the fragment-free input in a main-parser error and
the complete input in a fragment error. The same parsed fields feed rendering
and certificate name-constraint matching. -/
def splitFragment (bytes : ByteArray) : ByteArray × ByteArray :=
  let (main,fragment,_) := cut bytes 35
  (main,fragment)

def parse (bytes : ByteArray) : Except ParseError Parsed := do
  let (main,fragment) := splitFragment bytes
  let parsed ← (parseMain main).mapError (fun detail => {input := main,detail})
  if fragment.isEmpty then return parsed
  let decoded ← (unescape fragment .fragment).mapError (fun detail => {input := bytes,detail})
  return {parsed with
    fragment := decoded
    rawFragment := if fragment == escape decoded .fragment then .empty else fragment}

def escapedPart (decoded raw : ByteArray) (mode : Encoding) : ByteArray :=
  if !raw.isEmpty && validEncoded raw mode && (unescape raw mode).toOption == some decoded then raw
  else if mode == .path && decoded == "*".toUTF8 then decoded
  else escape decoded mode

def render (parsed : Parsed) : ByteArray := Id.run do
  let mut output := ByteArray.empty
  if !parsed.scheme.isEmpty then output := parsed.scheme.push 58
  if !parsed.opaquePart.isEmpty then output := output ++ parsed.opaquePart
  else
    if !parsed.scheme.isEmpty || !parsed.host.isEmpty || parsed.user.isSome then
      unless parsed.omitHost && parsed.host.isEmpty && parsed.user.isNone do
        if !parsed.host.isEmpty || !parsed.path.isEmpty || parsed.user.isSome then output := output ++ "//".toUTF8
        if let some user := parsed.user then
          output := output ++ escape user.username .user
          if let some password := user.password then output := output.push 58 ++ escape password .user
          output := output.push 64
        output := output ++ escape parsed.host .host
    let path := escapedPart parsed.path parsed.rawPath .path
    if !path.isEmpty && !starts path "/".toUTF8 && !parsed.host.isEmpty then output := output.push 47
    if output.isEmpty && (cut path 47).1.data.contains 58 then output := "./".toUTF8
    output := output ++ path
  if parsed.forceQuery || !parsed.rawQuery.isEmpty then output := output.push 63 ++ parsed.rawQuery
  if !parsed.fragment.isEmpty then output := output.push 35 ++ escapedPart parsed.fragment parsed.rawFragment .fragment
  return output

/-- A main-parser rejection cannot be replaced by a malformed fragment's
error. The diagnostic retains the fragment-free input actually parsed. -/
theorem parse_main_failure {bytes detail : ByteArray}
    (failed : parseMain (splitFragment bytes).1 = .error detail) :
    parse bytes = .error {input := (splitFragment bytes).1,detail} := by
  simp [parse,failed,Except.mapError,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure]

/-- A fragment decoding failure is observed only after successful main
parsing, and its error context retains the complete original byte string. -/
theorem parse_fragment_failure {bytes detail : ByteArray} {base : Parsed}
    (main : parseMain (splitFragment bytes).1 = .ok base)
    (nonempty : (splitFragment bytes).2.isEmpty = false)
    (failed : unescape (splitFragment bytes).2 .fragment = .error detail) :
    parse bytes = .error {input := bytes,detail} := by
  simp [parse,main,nonempty,failed,Except.mapError,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure]

/-- Public parse success retains the exact main parser's decoded host bytes;
fragment processing cannot substitute a normalized or re-parsed host. -/
theorem parse_host_source {bytes : ByteArray} {parsed : Parsed}
    (accepted : parse bytes = .ok parsed) :
    ∃ base, parseMain (splitFragment bytes).1 = .ok base ∧ parsed.host = base.host := by
  cases main : parseMain (splitFragment bytes).1 with
  | error detail => simp [parse_main_failure main] at accepted
  | ok base =>
    refine ⟨base,rfl,?_⟩
    by_cases empty : (splitFragment bytes).2.isEmpty = true
    · simpa [parse,main,empty,Except.mapError,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure,Except.toOption] using (congrArg (fun result => result.toOption.map (·.host)) accepted).symm
    · cases fragment : unescape (splitFragment bytes).2 .fragment with
      | error detail => simp [parse,main,empty,fragment,Except.mapError,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure] at accepted
      | ok decoded =>
        simpa [parse,main,empty,fragment,Except.mapError,Bind.bind,Except.bind,Functor.map,Except.map,Pure.pure,Except.pure,Except.toOption] using (congrArg (fun result => result.toOption.map (·.host)) accepted).symm

/-- Raw spellings survive only through the same successful byte decoder and
the encoded-character gate used by the production renderer. -/
theorem escapedPart_checked {decoded raw : ByteArray} {mode : Encoding}
    (nonempty : raw.isEmpty = false) (encoded : validEncoded raw mode = true)
    (decodedFromRaw : unescape raw mode = .ok decoded) :
    escapedPart decoded raw mode = raw := by
  have same : ((some decoded : Option ByteArray) == some decoded) = true := by
    change (decoded.data == decoded.data) = true
    exact beq_self_eq_true decoded.data
  simp [escapedPart,nonempty,encoded,decodedFromRaw,Except.toOption,same]

end TLS13.X509.PeerURI
