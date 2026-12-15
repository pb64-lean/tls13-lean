module
public import Tls.Handshake
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Handshake

private theorem parsed_body_keyShares {msg : Message} {hello : ClientHello}
    {random legacySessionId : ByteArray} {cipherSuites : List UInt16}
    {extensions : List Extension} {keyData : ByteArray}
    {groupIds : Array UInt16} {shares : Array ClientKeyShare}
    (hty : msg.msgType = clientHelloType)
    (hbody : msg.body = clientHelloBody random legacySessionId cipherSuites extensions)
    (hR : random.size = 32) (hsid : legacySessionId.size < 2 ^ 8)
    (hsid32 : legacySessionId.size ≤ 32)
    (hcs : (uint16ListBytes cipherSuites).size < 2 ^ 16)
    (hcsne : cipherSuites ≠ [])
    (hE : (extensionsBytes extensions).size < 2 ^ 16)
    (hesz : ∀ e ∈ extensions, e.data.size < 2 ^ 16)
    (hedist : extensions.Pairwise
      (fun a b => (a.extensionType == b.extensionType) = false))
    (hKSmem : { extensionType := keyShareExtension, data := keyData } ∈ extensions)
    (hKSparse : parseClientKeyShare keyData = .ok (groupIds, shares))
    (parsed : parseClientHello msg = .ok hello) : hello.keyShares = shares := by
  have s2 : (appendUInt16 ByteArray.empty legacyTls12Version).size = 2 := rfl
  have s1 : ∀ b : UInt8, (ByteArray.empty.push b).size = 1 := fun _ => rfl
  have se : ∀ n : Nat, (appendUInt16 ByteArray.empty (UInt16.ofNat n)).size = 2 :=
    fun _ => rfl
  have r1 : Reader.readUInt16 (Reader.mk msg.body 0) =
      .ok (legacyTls12Version, Reader.mk msg.body (0 + 2)) :=
    readUInt16_at' (W := msg.body) (off := 0) (P := ByteArray.empty)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc, ByteArray.empty_append]; rfl) rfl
  have r2 : Reader.take (Reader.mk msg.body (0 + 2)) 32 =
      .ok (random, Reader.mk msg.body (0 + 2 + 32)) :=
    take_at' (W := msg.body) (off := 0 + 2) (n := 32)
      (P := appendUInt16 ByteArray.empty legacyTls12Version) (X := random)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc]; rfl) rfl hR
  have r3 : Reader.readVector8 (Reader.mk msg.body (0 + 2 + 32)) =
      .ok (legacySessionId,
        Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionId.size)) :=
    readVector8_at' (W := msg.body) (off := 0 + 2 + 32)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random)
      (X := legacySessionId)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, s2, hR]) hsid
  have r4 : Reader.readVector16
      (Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionId.size)) =
      .ok (uint16ListBytes cipherSuites, Reader.mk msg.body
        (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
          (uint16ListBytes cipherSuites).size)) :=
    readVector16_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionId.size)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionId.size) ++
          legacySessionId))
      (X := uint16ListBytes cipherSuites)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, s2, hR, s1]; omega) hcs
  have r5 : Reader.readVector8 (Reader.mk msg.body
      (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
        (uint16ListBytes cipherSuites).size)) =
      .ok (ByteArray.empty.push 0, Reader.mk msg.body
        (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
          (uint16ListBytes cipherSuites).size + 1 + 1)) :=
    readVector8_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionId.size + 2 +
        (uint16ListBytes cipherSuites).size)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionId.size) ++
          legacySessionId) ++
        (appendUInt16 ByteArray.empty
            (UInt16.ofNat (uint16ListBytes cipherSuites).size) ++
          uint16ListBytes cipherSuites))
      (X := ByteArray.empty.push 0)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        s2, hR, s1, se]; omega) (by decide)
  have r6 : Reader.readVector16 (Reader.mk msg.body
      (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
        (uint16ListBytes cipherSuites).size + 1 + 1)) =
      .ok (extensionsBytes extensions, Reader.mk msg.body
        (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
          (uint16ListBytes cipherSuites).size + 1 + 1 + 2 +
          (extensionsBytes extensions).size)) :=
    readVector16_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionId.size + 2 +
        (uint16ListBytes cipherSuites).size + 1 + 1)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionId.size) ++
          legacySessionId) ++
        (appendUInt16 ByteArray.empty
            (UInt16.ofNat (uint16ListBytes cipherSuites).size) ++
          uint16ListBytes cipherSuites) ++
        (ByteArray.empty.push 1 ++ ByteArray.empty.push 0))
      (X := extensionsBytes extensions) (S := ByteArray.empty)
      (by rw [hbody]; unfold clientHelloBody
          simp only [ByteArray.append_assoc, ByteArray.append_empty])
      (by simp only [ByteArray.size_append, s2, hR, s1, se]; omega) hE
  have hbsize : msg.body.size = 0 + 2 + 32 + 1 + legacySessionId.size + 2 +
      (uint16ListBytes cipherSuites).size + 1 + 1 + 2 +
      (extensionsBytes extensions).size := by
    rw [hbody]
    unfold clientHelloBody
    simp only [ByteArray.size_append, s2, hR, s1, se]
    omega
  have hAtEnd : ¬((Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionId.size + 2 +
      (uint16ListBytes cipherSuites).size + 1 + 1)).atEnd = true) := by
    show ¬(0 + 2 + 32 + 1 + legacySessionId.size + 2 +
      (uint16ListBytes cipherSuites).size + 1 + 1 == msg.body.size) = true
    rw [beq_iff_eq, hbsize]
    omega
  have hend : 0 + 2 + 32 + 1 + legacySessionId.size + 2 +
      (uint16ListBytes cipherSuites).size + 1 + 1 + 2 +
      (extensionsBytes extensions).size = msg.body.size := hbsize.symm
  have hcsEmpty : ¬(cipherSuites.toArray.isEmpty = true) := by
    cases cipherSuites with
    | nil => exact absurd rfl hcsne
    | cons a t => simp
  have hKS : findExtension? extensions.toArray keyShareExtension =
      some { extensionType := keyShareExtension, data := keyData } :=
    findExtension?_of_mem hedist hKSmem
  unfold parseClientHello at parsed
  rw [hty, if_pos (show (clientHelloType == clientHelloType) = true from rfl)] at parsed
  simp only [r1] at parsed
  simp only [r2, r3] at parsed
  rw [if_pos hsid32] at parsed
  simp only [r4, parseUInt16List_uint16ListBytes cipherSuites] at parsed
  rw [if_neg hcsEmpty] at parsed
  simp only [r5] at parsed
  rw [if_pos (show ((ByteArray.empty.push 0).size == 1 &&
    (ByteArray.empty.push 0).get! 0 == 0) = true from rfl)] at parsed
  unfold parseClientExtensionBlock at parsed
  rw [if_neg hAtEnd] at parsed
  simp only [r6, requireEnd_eval (context := "ClientHello") hend,
    parseExtensions_extensionsBytes extensions hesz hedist,
    parseOptionalExtension_some hKS, hKSparse] at parsed
  repeat' first | split at parsed | cases parsed
  rfl

private def optionalExtensions (tag : UInt16) (data : Option ByteArray) : List Extension :=
  data.toList.map fun bytes => ⟨tag, bytes⟩

private theorem optionalExtensions_spec {tag : UInt16} {bytes : ByteArray}
    (h : bytes = ByteArray.empty ∨ ∃ data,
      data.size < 2 ^ 16 ∧ bytes = extensionBytes ⟨tag, data⟩) :
    ∃ data : Option ByteArray,
      (∀ d ∈ data, d.size < 2 ^ 16) ∧
      bytes = extensionsBytes (optionalExtensions tag data) := by
  obtain h | ⟨data, size, h⟩ := h
  · exact ⟨none, by simp, h⟩
  · refine ⟨some data, by simpa using size, ?_⟩
    simpa [optionalExtensions, extensionsBytes] using h

private theorem serverNameExtensionBytes_spec {name : Option String} {bytes : ByteArray}
    (encoded : serverNameExtensionBytes name = .ok bytes) :
    ∃ data : Option ByteArray,
      (∀ d ∈ data, d.size < 2 ^ 16) ∧
      bytes = extensionsBytes (optionalExtensions serverNameExtension data) := by
  apply optionalExtensions_spec
  cases name with
  | none => exact Or.inl (Except.ok.inj encoded).symm
  | some name =>
    unfold serverNameExtensionBytes serverNameClientExtension at encoded
    obtain ⟨_, encoded⟩ | ⟨_, encoded⟩ := ite_ok_cases encoded
    · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
      cases impossible
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    obtain ⟨_, encoded⟩ | ⟨_, encoded⟩ := ite_ok_cases encoded
    · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
      cases impossible
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    exact Or.inr ⟨_, encodeExtension_eq encoded⟩

private theorem alpnExtensionBytes_spec {protocols : Array String} {bytes : ByteArray}
    (encoded : alpnExtensionBytes protocols = .ok bytes) :
    ∃ data : Option ByteArray,
      (∀ d ∈ data, d.size < 2 ^ 16) ∧
      bytes = extensionsBytes (optionalExtensions alpnExtension data) := by
  apply optionalExtensions_spec
  unfold alpnExtensionBytes at encoded
  split at encoded
  · exact Or.inl (pure_eq_ok encoded).symm
  · unfold alpnClientExtension at encoded
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
    exact Or.inr ⟨_, encodeExtension_eq encoded⟩

private theorem cookieExtensionBytes_spec {cookie : Option ByteArray} {bytes : ByteArray}
    (encoded : cookieExtensionBytes cookie = .ok bytes) :
    ∃ data : Option ByteArray,
      (∀ d ∈ data, d.size < 2 ^ 16) ∧
      bytes = extensionsBytes (optionalExtensions cookieExtension data) := by
  apply optionalExtensions_spec
  cases cookie with
  | none => exact Or.inl (Except.ok.inj encoded).symm
  | some data =>
    unfold cookieExtensionBytes at encoded
    exact Or.inr ⟨_, encodeExtension_eq encoded⟩

private def offeredKeyShares (cfg : ClientHelloConfig) : List (UInt16 × ByteArray) :=
  cfg.keyShares

private theorem keyShareClientExtension_spec {cfg : ClientHelloConfig} {bytes : ByteArray}
    (encoded : keyShareClientExtension cfg = .ok bytes) :
    (clientKeyShareExtension (offeredKeyShares cfg)).data.size < 2 ^ 16 ∧
    bytes = extensionBytes (clientKeyShareExtension (offeredKeyShares cfg)) := by
  unfold keyShareClientExtension at encoded
  obtain ⟨vector, hvector, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, hbytes⟩ := encodeVector16_ok hvector
  have result := encodeExtension_eq encoded
  rw [hbytes] at result
  exact result

set_option maxHeartbeats 1600000 in
private theorem offeredKeyShares_parse (cfg : ClientHelloConfig)
    (hx : cfg.x25519PublicKey.size = 32)
    (hp : ∀ key, cfg.p256PublicKey = some key → key.size = 65)
    (hp384 : ∀ key, cfg.p384PublicKey = some key → key.size = 97)
    (hp521 : ∀ key, cfg.p521PublicKey = some key → key.size = 133)
    (hhybrid : ∀ key, cfg.hybridPublicKey = some key → key.size = 1216) :
    parseClientKeyShare (clientKeyShareExtension (offeredKeyShares cfg)).data =
      .ok (((offeredKeyShares cfg).map Prod.fst).toArray,
        knownKeyShares (offeredKeyShares cfg)) := by
  apply parseClientKeyShare_body
  all_goals
    cases hxs : cfg.x25519KeyShare <;>
    cases h256 : cfg.p256PublicKey <;> cases h384 : cfg.p384PublicKey <;>
      cases h521 : cfg.p521PublicKey <;> cases hhybrid : cfg.hybridPublicKey <;>
      simp_all [offeredKeyShares, ClientHelloConfig.keyShares, keyShareEntriesBytes,
        keyShareEntryBytes, appendUInt16, ByteArray.isEmpty, or_imp,
        x25519Group, secp256r1Group, secp384r1Group, secp521r1Group, x25519mlkem768Group]
  all_goals
    repeat' first | intro x | constructor
  all_goals
    subst_vars
    simp_all

private theorem checkLargerPublicKey_width {size : Nat} {key : Option ByteArray} {unit : Unit}
    (checked : checkLargerPublicKey size key = .ok unit) :
    ∀ bytes, key = some bytes → bytes.size = size := by
  intro bytes selected
  simp only [selected, checkLargerPublicKey] at checked
  split at checked
  · rename_i valid
    exact eq_of_beq (Bool.and_eq_true_iff.mp valid).1
  · cases checked

private theorem encodeClientHello_body {cfg : ClientHelloConfig} {msg : Message}
    (encoded : encodeClientHello cfg = .ok msg) :
    cfg.random.size = 32 ∧ cfg.x25519PublicKey.size = 32 ∧
    (∀ key, cfg.p256PublicKey = some key → key.size = 65) ∧
    (∀ key, cfg.p384PublicKey = some key → key.size = 97) ∧
    (∀ key, cfg.p521PublicKey = some key → key.size = 133) ∧
    (∀ key, cfg.hybridPublicKey = some key → key.size = 1216) ∧
    cfg.legacySessionId.size ≤ 32 ∧ msg.msgType = clientHelloType ∧
    (uint16ListBytes (cfg.cipherSuites.toList.map CipherSuite.code)).size < 2^16 ∧
    cfg.cipherSuites.toList.map CipherSuite.code ≠ [] ∧
    ∃ extensions : List Extension,
      msg.body = clientHelloBody cfg.random cfg.legacySessionId
        (cfg.cipherSuites.toList.map CipherSuite.code) extensions ∧
      (extensionsBytes extensions).size < 2 ^ 16 ∧
      (∀ e ∈ extensions, e.data.size < 2 ^ 16) ∧
      extensions.Pairwise (fun a b => (a.extensionType == b.extensionType) = false) ∧
      clientKeyShareExtension (offeredKeyShares cfg) ∈ extensions := by
  unfold encodeClientHello at encoded
  obtain ⟨hr, encoded⟩ | ⟨_, encoded⟩ := ite_ok_cases encoded
  rotate_left
  · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
    cases impossible
  obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
  obtain ⟨hx, encoded⟩ | ⟨_, encoded⟩ := ite_ok_cases encoded
  rotate_left
  · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
    cases impossible
  obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, hp, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, hp384, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, hp521, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, hhybrid, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, encoded⟩ | ⟨hsid, encoded⟩ := ite_ok_cases encoded
  · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
    cases impossible
  obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
  obtain ⟨_, encoded⟩ | ⟨hciphersNonempty, encoded⟩ := ite_ok_cases encoded
  · obtain ⟨_, impossible, _⟩ := bind_ok_ex encoded
    cases impossible
  obtain ⟨_, _, encoded⟩ := bind_ok_ex encoded
  obtain ⟨versions, hver, encoded⟩ := bind_ok_ex encoded
  obtain ⟨groups, hgroups, encoded⟩ := bind_ok_ex encoded
  obtain ⟨algorithms, halgorithms, encoded⟩ := bind_ok_ex encoded
  obtain ⟨keys, hkeys, encoded⟩ := bind_ok_ex encoded
  obtain ⟨names, hnames, encoded⟩ := bind_ok_ex encoded
  obtain ⟨alpn, halpn, encoded⟩ := bind_ok_ex encoded
  obtain ⟨cookie, hcookie, encoded⟩ := bind_ok_ex encoded
  obtain ⟨sid, hsidbytes, encoded⟩ := bind_ok_ex encoded
  obtain ⟨ciphers, hciphers, encoded⟩ := bind_ok_ex encoded
  obtain ⟨compression, hcompression, encoded⟩ := bind_ok_ex encoded
  obtain ⟨extBytes, hextBytes, encoded⟩ := bind_ok_ex encoded
  have hr' : cfg.random.size = 32 := by simpa using hr
  have hx' : cfg.x25519PublicKey.size = 32 := by simpa using hx
  have hp' : ∀ key, cfg.p256PublicKey = some key → key.size = 65 := by
    intro key heq
    simp only [heq, checkP256PublicKey] at hp
    split at hp
    · rename_i check
      exact eq_of_beq (Bool.and_eq_true_iff.mp check).1
    · cases hp
  obtain ⟨_, hframe⟩ := frame_spec encoded
  obtain ⟨_, hsidbytes⟩ := encodeVector8_ok hsidbytes
  obtain ⟨hciphersSize, hciphers⟩ := encodeVector16_ok hciphers
  obtain ⟨_, hcompression⟩ := encodeVector8_ok hcompression
  obtain ⟨hextSize, hextBytes⟩ := encodeVector16_ok hextBytes
  unfold supportedVersionsClientExtension at hver
  obtain ⟨versionData, _, hver⟩ := bind_ok_ex hver
  obtain ⟨hverSize, hver⟩ := encodeExtension_eq hver
  unfold supportedGroupsClientExtension at hgroups
  obtain ⟨groupData, _, hgroups⟩ := bind_ok_ex hgroups
  obtain ⟨hgroupSize, hgroups⟩ := encodeExtension_eq hgroups
  unfold signatureAlgorithmsClientExtension at halgorithms
  obtain ⟨algorithmData, _, halgorithms⟩ := bind_ok_ex halgorithms
  obtain ⟨halgorithmSize, halgorithms⟩ := encodeExtension_eq halgorithms
  obtain ⟨hkeySize, hkeys⟩ := keyShareClientExtension_spec hkeys
  obtain ⟨nameData, hnameSize, hnames⟩ := serverNameExtensionBytes_spec hnames
  obtain ⟨alpnData, halpnSize, halpn⟩ := alpnExtensionBytes_spec halpn
  obtain ⟨cookieData, hcookieSize, hcookie⟩ := cookieExtensionBytes_spec hcookie
  let extensions : List Extension :=
    [⟨supportedVersionsExtension, versionData⟩,
      ⟨supportedGroupsExtension, groupData⟩,
      ⟨signatureAlgorithmsExtension, algorithmData⟩,
      clientKeyShareExtension (offeredKeyShares cfg)] ++
    optionalExtensions serverNameExtension nameData ++
    optionalExtensions alpnExtension alpnData ++
    optionalExtensions cookieExtension cookieData
  have wire : versions ++ groups ++ algorithms ++ keys ++ names ++ alpn ++ cookie =
      extensionsBytes extensions := by
    rw [hver, hgroups, halgorithms, hkeys, hnames, halpn, hcookie]
    cases nameData <;> cases alpnData <;> cases cookieData <;>
      simp [extensions, optionalExtensions, extensionsBytes, ByteArray.append_assoc]
  have cipherNonempty : cfg.cipherSuites.toList.map CipherSuite.code ≠ [] := by
    simpa [Array.isEmpty] using hciphersNonempty
  refine ⟨hr', hx', hp', checkLargerPublicKey_width hp384,
    checkLargerPublicKey_width hp521, ?_, by omega, by rw [hframe], hciphersSize, cipherNonempty,
    extensions, ?_, ?_, ?_, ?_, ?_⟩
  · intro key selected
    simp only [selected, checkHybridPublicKey] at hhybrid
    split at hhybrid
    · exact eq_of_beq (by assumption)
    · cases hhybrid
  · rw [hframe]
    dsimp only
    rw [hsidbytes, hciphers, hcompression, hextBytes, wire]
    simp [clientHelloBody, uint16ListBytes]
  · rw [← wire]
    exact hextSize
  · intro e member
    simp only [extensions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain (((rfl | rfl | rfl | rfl) | member) | member) | member := member
    · exact hverSize
    · exact hgroupSize
    · exact halgorithmSize
    · exact hkeySize
    · obtain ⟨data, hdata, rfl⟩ := List.mem_map.mp member
      exact hnameSize data (by simpa using hdata)
    · obtain ⟨data, hdata, rfl⟩ := List.mem_map.mp member
      exact halpnSize data (by simpa using hdata)
    · obtain ⟨data, hdata, rfl⟩ := List.mem_map.mp member
      exact hcookieSize data (by simpa using hdata)
  · cases nameData <;> cases alpnData <;> cases cookieData <;>
      simp [extensions, optionalExtensions, clientKeyShareExtension,
        supportedVersionsExtension, supportedGroupsExtension, signatureAlgorithmsExtension,
        keyShareExtension, serverNameExtension, alpnExtension, cookieExtension]
  · simp [extensions]

/-- Parsing a generated ClientHello preserves every supplied public share,
including optional larger NIST groups, in the exact emission order. -/
theorem encodeClientHello_parse_keyShares {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) :
    hello.keyShares = knownKeyShares cfg.keyShares := by
  obtain ⟨hr, hx, hp, hp384, hp521, hhybrid, hsid, hty, hcsSize, hcsNonempty, extensions,
    hbody, hsize, hsizes, hdistinct, hmem⟩ := encodeClientHello_body encoded
  exact parsed_body_keyShares hty hbody hr (by omega) hsid
    hcsSize hcsNonempty hsize hsizes hdistinct hmem
    (offeredKeyShares_parse cfg hx hp hp384 hp521 hhybrid) parsed

/-- Each group lookup in the emitted first flight returns the public value
derived for that same configured ephemeral. -/
theorem encodeClientHello_parse_share {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) (group : NamedGroup) :
    ((hello.keyShares.find? (fun share => share.group == group)).map (·.keyExchange)) =
      match group with
      | .x25519 => if cfg.x25519KeyShare then some cfg.x25519PublicKey else none
      | .secp256r1 => cfg.p256PublicKey
      | .secp384r1 => cfg.p384PublicKey
      | .secp521r1 => cfg.p521PublicKey
      | .x25519mlkem768 => cfg.hybridPublicKey := by
  have groupEq (a b : NamedGroup) : (a == b) = decide (a = b) := by
    cases a <;> cases b <;> rfl
  rw [encodeClientHello_parse_keyShares encoded parsed]
  cases group <;> cases hxs : cfg.x25519KeyShare <;> cases h256 : cfg.p256PublicKey <;>
    cases h384 : cfg.p384PublicKey <;> cases h521 : cfg.p521PublicKey <;> cases hhybrid : cfg.hybridPublicKey <;>
    simp [ClientHelloConfig.keyShares, hxs, h256, h384, h521, hhybrid, knownKeyShares,
      knownKeySharesLoop, pushKnownKeyShare, NamedGroup.ofUInt16?,
      x25519Group, secp256r1Group, secp384r1Group, secp521r1Group, x25519mlkem768Group, groupEq]

end Tls.Handshake
