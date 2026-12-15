module
public import Tls.Handshake
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Handshake

private theorem parsed_body_offers {msg : Message} {hello : ClientHello}
    {random legacySessionId : ByteArray} {cipherSuites : List UInt16}
    {extensions : List Extension} {keyData : ByteArray}
    {groupIds : Array UInt16} {shares : Array ClientKeyShare} {cookie : Option ByteArray}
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
    (hCookie : parseOptionalExtension extensions.toArray cookieExtension none parseCookie = .ok cookie)
    (parsed : parseClientHello msg = .ok hello) :
    hello.keyShares = shares ∧ hello.cookie = cookie := by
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
  replace parsed := detailed_of_parseClientHello parsed
  unfold parseClientHelloDetailed at parsed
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
    parseOptionalExtension_some hKS, hKSparse, hCookie] at parsed
  repeat' first | split at parsed | cases parsed
  exact ⟨rfl, rfl⟩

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
      bytes = extensionsBytes (optionalExtensions cookieExtension data) ∧
      (match data with
      | none => cookie = none
      | some d => parseCookie d = .ok cookie) := by
  cases cookie with
  | none => exact ⟨none, (Except.ok.inj encoded).symm, rfl⟩
  | some cookie =>
    simp only [cookieExtensionBytes, pure_bind] at encoded
    split at encoded
    · cases encoded
    · rename_i nonempty
      obtain ⟨data, hvector, encoded⟩ := bind_ok_ex encoded
      obtain ⟨size, rfl⟩ := encodeVector16_ok hvector
      obtain ⟨_, body⟩ := encodeExtension_eq encoded
      refine ⟨some _, ?_, parseCookie_eq size (Bool.eq_false_iff.mpr nonempty)⟩
      simpa [optionalExtensions, extensionsBytes] using body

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

private theorem keyShareEntriesBytes_size_le {xs ys : List (UInt16 × ByteArray)}
    (sub : xs.Sublist ys) :
    (keyShareEntriesBytes xs).size ≤ (keyShareEntriesBytes ys).size := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [keyShareEntriesBytes, ByteArray.size_append]
    omega
  | cons_cons _ _ ih =>
    rw [keyShareEntriesBytes, keyShareEntriesBytes, ByteArray.size_append, ByteArray.size_append]
    omega

private theorem offeredKeyShares_parse (cfg : ClientHelloConfig)
    (hx : cfg.x25519PublicKey.size = 32)
    (hp : ∀ key, cfg.p256PublicKey = some key → key.size = 65)
    (hp384 : ∀ key, cfg.p384PublicKey = some key → key.size = 97)
    (hp521 : ∀ key, cfg.p521PublicKey = some key → key.size = 133)
    (hhybrid : ∀ key, cfg.hybridPublicKey = some key → key.size = 1216) :
    parseClientKeyShare (clientKeyShareExtension (offeredKeyShares cfg)).data =
      .ok (((offeredKeyShares cfg).map Prod.fst).toArray,
        knownKeyShares (offeredKeyShares cfg)) := by
  have sub : (offeredKeyShares cfg).Sublist cfg.allKeyShares := List.filter_sublist
  suffices valid :
      (keyShareEntriesBytes cfg.allKeyShares).size < 2 ^ 16 ∧
      (∀ e ∈ cfg.allKeyShares, e.2.size < 2 ^ 16) ∧
      (∀ e ∈ cfg.allKeyShares, e.2.isEmpty = false) ∧
      cfg.allKeyShares.Pairwise (fun a b => (a.1 == b.1) = false) from
    parseClientKeyShare_body
      (Nat.lt_of_le_of_lt (keyShareEntriesBytes_size_le sub) valid.1)
      (fun e member => valid.2.1 e (sub.subset member))
      (fun e member => valid.2.2.1 e (sub.subset member))
      (List.Pairwise.sublist sub valid.2.2.2)
  clear sub
  cases h256 : cfg.p256PublicKey <;> cases h384 : cfg.p384PublicKey <;>
    cases h521 : cfg.p521PublicKey <;> cases hhybrid : cfg.hybridPublicKey <;>
    simp_all [ClientHelloConfig.allKeyShares, ClientHelloConfig.configuredShares,
      NamedGroup.toUInt16, keyShareEntriesBytes,
      keyShareEntryBytes, appendUInt16, ByteArray.isEmpty, or_imp,
      x25519Group, secp256r1Group, secp384r1Group, secp521r1Group, x25519mlkem768Group]
  all_goals
    repeat' first | intro x | constructor
  all_goals
    subst_vars
    simp_all

private theorem checkLargerPublicKey_width {size : Nat} {key : Option ByteArray} {result : Unit}
    (checked : checkLargerPublicKey size key = .ok result) :
    ∀ bytes, key = some bytes → bytes.size = size := by
  intro bytes selected
  simp only [selected, checkLargerPublicKey] at checked
  split at checked
  · rename_i valid
    exact eq_of_beq (Bool.and_eq_true_iff.mp valid).1
  · cases checked

private theorem supportedGroupsClientExtension_spec {cfg : ClientHelloConfig}
    {bytes : ByteArray} (encoded : supportedGroupsClientExtension cfg = .ok bytes) :
    ∃ data, bytes = extensionBytes ⟨supportedGroupsExtension, data⟩ := by
  unfold supportedGroupsClientExtension at encoded
  simp only [pure_bind] at encoded
  split at encoded
  · cases encoded
  split at encoded
  · split at encoded
    · obtain ⟨data, _, encoded⟩ := bind_ok_ex encoded
      exact ⟨data, (encodeExtension_eq encoded).2⟩
    · cases encoded
  · obtain ⟨data, _, encoded⟩ := bind_ok_ex encoded
    exact ⟨data, (encodeExtension_eq encoded).2⟩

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
      clientKeyShareExtension (offeredKeyShares cfg) ∈ extensions ∧
      parseOptionalExtension extensions.toArray cookieExtension none parseCookie =
        .ok cfg.cookie := by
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
  obtain ⟨_, hver⟩ := encodeExtension_eq hver
  obtain ⟨groupData, hgroups⟩ := supportedGroupsClientExtension_spec hgroups
  unfold signatureAlgorithmsClientExtension at halgorithms
  obtain ⟨algorithmData, _, halgorithms⟩ := bind_ok_ex halgorithms
  obtain ⟨_, halgorithms⟩ := encodeExtension_eq halgorithms
  obtain ⟨_, hkeys⟩ := keyShareClientExtension_spec hkeys
  obtain ⟨nameData, _, hnames⟩ := serverNameExtensionBytes_spec hnames
  obtain ⟨alpnData, _, halpn⟩ := alpnExtensionBytes_spec halpn
  obtain ⟨cookieData, hcookie, echoed⟩ := cookieExtensionBytes_spec hcookie
  let extensions : List Extension :=
    [⟨supportedVersionsExtension, versionData⟩,
      ⟨supportedGroupsExtension, groupData⟩,
      ⟨signatureAlgorithmsExtension, algorithmData⟩,
      clientKeyShareExtension (offeredKeyShares cfg)] ++
    optionalExtensions serverNameExtension nameData ++
    optionalExtensions alpnExtension alpnData ++
    optionalExtensions cookieExtension cookieData ++ cfg.pskOffer.extensions
  have wire : versions ++ groups ++ algorithms ++ keys ++ names ++ alpn ++ cookie ++
      extensionsBytes cfg.pskOffer.extensions =
      extensionsBytes extensions := by
    rw [hver, hgroups, halgorithms, hkeys, hnames, halpn, hcookie]
    cases nameData <;> cases alpnData <;> cases cookieData <;>
      simp [extensions, optionalExtensions, extensionsBytes, ByteArray.append_assoc]
  have cipherNonempty : cfg.cipherSuites.toList.map CipherSuite.code ≠ [] := by
    simpa [Array.isEmpty] using hciphersNonempty
  refine ⟨hr', hx', hp', checkLargerPublicKey_width hp384,
    checkLargerPublicKey_width hp521, ?_, by omega, by rw [hframe], hciphersSize, cipherNonempty,
    extensions, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key selected
    simp only [selected, checkHybridPublicKey] at hhybrid
    split at hhybrid
    · exact eq_of_beq (by assumption)
    · cases hhybrid
  · rw [hframe]
    dsimp only
    rw [hsidbytes, hciphers, hcompression, hextBytes, wire]
    simp [clientHelloBody]
  · rw [← wire]
    exact hextSize
  · apply extension_sizes
    rw [← wire]
    exact hextSize
  · dsimp only [extensions]
    cases nameData <;> cases alpnData <;> cases cookieData <;> cases cfg.pskOffer <;>
      simp [PskOffer.extensions, optionalExtensions, clientKeyShareExtension,
        supportedVersionsExtension, supportedGroupsExtension, signatureAlgorithmsExtension,
        keyShareExtension, serverNameExtension, alpnExtension, cookieExtension, pskKeyExchangeModesExtension, preSharedKeyExtension]
  · simp [extensions]
  · dsimp only [extensions]
    cases cookieData with
    | none =>
      change cfg.cookie = none at echoed
      rw [echoed]
      cases nameData <;> cases alpnData <;> cases cfg.pskOffer <;> rfl
    | some data => cases nameData <;> cases alpnData <;> cases cfg.pskOffer <;> exact echoed

private theorem encodeClientHello_parse_offers {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) :
    hello.keyShares = knownKeyShares cfg.keyShares ∧ hello.cookie = cfg.cookie := by
  obtain ⟨hr, hx, hp, hp384, hp521, hhybrid, hsid, hty, hcsSize, hcsNonempty, extensions,
    hbody, hsize, hsizes, hdistinct, hmem, hCookie⟩ := encodeClientHello_body encoded
  exact parsed_body_offers hty hbody hr (by omega) hsid
    hcsSize hcsNonempty hsize hsizes hdistinct hmem
    (offeredKeyShares_parse cfg hx hp hp384 hp521 hhybrid) hCookie parsed

/-- Parsing a generated ClientHello preserves every offered public share,
including optional larger NIST groups, in the exact emission order. -/
theorem encodeClientHello_parse_keyShares {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) :
    hello.keyShares = knownKeyShares cfg.keyShares :=
  (encodeClientHello_parse_offers encoded parsed).1

/-- The echoed cookie survives ClientHello encoding and parsing byte for byte,
including when SNI and ALPN are present. An absent cookie stays absent. -/
theorem encodeClientHello_parse_cookie {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) : hello.cookie = cfg.cookie :=
  (encodeClientHello_parse_offers encoded parsed).2

private theorem namedGroup_code {id : UInt16} {group : NamedGroup}
    (h : NamedGroup.ofUInt16? id = some group) : id = group.toUInt16 := by
  unfold NamedGroup.ofUInt16? at h
  split at h <;> cases h <;> rfl

private theorem find_knownKeySharesLoop (group : NamedGroup) (shares : List (UInt16 × ByteArray))
    (out : Array ClientKeyShare) :
    (((knownKeySharesLoop shares out).find? (fun s => s.group == group)).map (·.keyExchange)) =
      ((out.find? (fun s => s.group == group)).map (·.keyExchange)).or
        ((shares.find? (fun e => e.1 == group.toUInt16)).map Prod.snd) := by
  have groupEq (a b : NamedGroup) : (a == b) = (a.toUInt16 == b.toUInt16) := by
    cases a <;> cases b <;> rfl
  induction shares generalizing out with
  | nil => simp [knownKeySharesLoop]
  | cons e tail ih =>
    rw [knownKeySharesLoop, ih]
    unfold pushKnownKeyShare
    cases groupId : NamedGroup.ofUInt16? e.1 with
    | none =>
      have ne : e.1 ≠ group.toUInt16 := by
        intro eq
        rw [eq, NamedGroup.ofUInt16?_toUInt16] at groupId
        cases groupId
      simp [ne]
    | some g =>
      simp only [Array.find?_push, Option.map_or, Option.or_assoc, List.find?_cons,
        namedGroup_code groupId, groupEq]
      cases g.toUInt16 == group.toUInt16 <;> simp

private theorem find_offeredKeyShares (cfg : ClientHelloConfig) (group : NamedGroup) :
    ((knownKeyShares cfg.keyShares).find? (fun s => s.group == group)).map (·.keyExchange) =
      if cfg.offersKeyShareId group.toUInt16 then
        (cfg.allKeyShares.find? (fun e => e.1 == group.toUInt16)).map Prod.snd
      else none := by
  unfold knownKeyShares ClientHelloConfig.keyShares
  rw [find_knownKeySharesLoop, List.find?_filter]
  by_cases offered : cfg.offersKeyShareId group.toUInt16 = true
  · have eq : (fun e : UInt16 × ByteArray =>
        decide (cfg.offersKeyShareId e.1 = true ∧ (e.1 == group.toUInt16) = true)) =
        (fun e => e.1 == group.toUInt16) := by
      funext e
      by_cases equal : e.1 = group.toUInt16 <;> simp [equal, offered]
    rw [eq, ite_eq_left offered]
    rfl
  · rw [ite_eq_right offered, List.find?_eq_none.mpr]
    · rfl
    · intro e _
      simp only [decide_eq_true_eq, beq_iff_eq]
      rintro ⟨included, eq⟩
      exact offered (eq ▸ included)

/-- A group lookup returns the exact public value for a selected configured
ephemeral, and no share for a deferred group. This covers both ClientHellos. -/
theorem encodeClientHello_parse_share {cfg : ClientHelloConfig}
    {msg : Message} {hello : ClientHello}
    (encoded : encodeClientHello cfg = .ok msg)
    (parsed : parseClientHello msg = .ok hello) (group : NamedGroup) :
    ((hello.keyShares.find? (fun share => share.group == group)).map (·.keyExchange)) =
      if cfg.offersKeyShareId group.toUInt16 then
        match group with
        | .x25519 => some cfg.x25519PublicKey
        | .secp256r1 => cfg.p256PublicKey
        | .secp384r1 => cfg.p384PublicKey
        | .secp521r1 => cfg.p521PublicKey
        | .x25519mlkem768 => cfg.hybridPublicKey
      else none := by
  rw [encodeClientHello_parse_keyShares encoded parsed, find_offeredKeyShares]
  split
  case isFalse => rfl
  cases group <;> cases h256 : cfg.p256PublicKey <;>
    cases h384 : cfg.p384PublicKey <;> cases h521 : cfg.p521PublicKey <;>
    cases hhybrid : cfg.hybridPublicKey <;>
    simp [ClientHelloConfig.allKeyShares, ClientHelloConfig.configuredShares,
      h256, h384, h521, hhybrid, NamedGroup.toUInt16,
      x25519Group, secp256r1Group, secp384r1Group, secp521r1Group, x25519mlkem768Group]

end Tls.Handshake
