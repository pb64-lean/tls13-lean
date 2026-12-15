module

public import Tls.Handshake
import all Tls.Handshake

set_option backward.do.legacy true

public section

namespace Tls.Handshake

private theorem parseServerKeyShare_checked {g : NamedGroup} {k : ByteArray}
    (hsz : k.size < 2 ^ 16) :
    parseServerKeyShare (appendUInt16 ByteArray.empty g.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat k.size) ++ k)) =
      (match checkKeyShareSize g k with
      | .error error => .error (.malformed error)
      | .ok () => .ok (g, k)) := by
  unfold parseServerKeyShare
  simp only [readUInt16_at' (W := appendUInt16 ByteArray.empty g.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat k.size) ++ k))
      (off := 0) (v := g.toUInt16) (P := ByteArray.empty)
      (S := appendUInt16 ByteArray.empty (UInt16.ofNat k.size) ++ k)
      (by rw [ByteArray.empty_append]) rfl,
    NamedGroup.ofUInt16?_toUInt16,
    readVector16_at' (W := appendUInt16 ByteArray.empty g.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat k.size) ++ k))
      (off := 0 + 2) (P := appendUInt16 ByteArray.empty g.toUInt16)
      (X := k) (S := ByteArray.empty) (by rw [ByteArray.append_empty]) rfl hsz,
    requireEnd_eval (b := appendUInt16 ByteArray.empty g.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat k.size) ++ k))
      (off := 0 + 2 + 2 + k.size) (context := "ServerHello key_share")
      (by rw [ByteArray.size_append, ByteArray.size_append,
        show (appendUInt16 ByteArray.empty g.toUInt16).size = 2 from rfl,
        show (appendUInt16 ByteArray.empty (UInt16.ofNat k.size)).size = 2
          from rfl]; omega)]
  rfl

/-- An accepted ServerHello contains precisely the group and public share
written by its encoder. Successful parsing supplies all validation checks. -/
private theorem encodeServerHello_parsed_details {random legacySessionIdEcho : ByteArray}
    {group : NamedGroup} {keyExchange : ByteArray} {cipherSuite : UInt16}
    {msg : Message} {hello : ServerHello}
    (h : encodeServerHello random legacySessionIdEcho group keyExchange cipherSuite = .ok msg)
    (parsed : parseServerHello msg = .ok hello) :
    hello.selectedGroup = group ∧ hello.keyExchange = keyExchange ∧
      hello.cipherSuite = cipherSuite ∧
      hello.extensions.any (·.extensionType == preSharedKeyExtension) = false := by
  unfold encodeServerHello at h
  obtain ⟨hc32, h⟩ | ⟨hc32, h⟩ := ite_ok_cases h
  case inr => obtain ⟨_, hu, _⟩ := bind_ok_ex h
              cases hu
  obtain ⟨hc, h⟩ | ⟨hc, h⟩ := ite_ok_cases h
  · obtain ⟨_, hu, _⟩ := bind_ok_ex h
    cases hu
  obtain ⟨_, _, h⟩ := bind_ok_ex h
  obtain ⟨SV, hSV, h⟩ := bind_ok_ex h
  obtain ⟨KX, hKX, h⟩ := bind_ok_ex h
  obtain ⟨hKXsz, rfl⟩ := encodeVector16_ok hKX
  obtain ⟨KS, hKS, h⟩ := bind_ok_ex h
  obtain ⟨SIDV, hSIDV, h⟩ := bind_ok_ex h
  obtain ⟨EXTV, hEXTV, h⟩ := bind_ok_ex h
  obtain ⟨hSVsz, hSVeq⟩ := encodeExtension_eq hSV
  obtain ⟨hKSsz, hKSeq⟩ := encodeExtension_eq hKS
  obtain ⟨hSIDsz, hSIDeq⟩ := encodeVector8_ok hSIDV
  obtain ⟨hEXTsz, hEXTeq⟩ := encodeVector16_ok hEXTV
  obtain ⟨hlt, hmsg⟩ := frame_spec h
  have hR : random.size = 32 := by simpa using hc32
  have hty : msg.msgType = serverHelloType := by rw [hmsg]
  have hexts : extensionsBytes
      [{ extensionType := supportedVersionsExtension,
         data := appendUInt16 ByteArray.empty tls13Version },
       { extensionType := keyShareExtension,
         data := appendUInt16 ByteArray.empty group.toUInt16 ++
           (appendUInt16 ByteArray.empty (UInt16.ofNat keyExchange.size) ++
             keyExchange) }] = SV ++ KS := by
    show extensionBytes _ ++ (extensionBytes _ ++ extensionsBytes []) = _
    rw [← hSVeq, ← hKSeq,
      show extensionsBytes ([] : List Extension) = ByteArray.empty from rfl,
      ByteArray.append_empty]
  have hbody : msg.body =
      appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
          (ByteArray.empty.push (UInt8.ofNat legacySessionIdEcho.size) ++
            legacySessionIdEcho) ++
          appendUInt16 ByteArray.empty cipherSuite ++ ByteArray.empty.push 0 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat (SV ++ KS).size) ++
          (SV ++ KS)) := by
    rw [hmsg]
    show _ ++ _ ++ SIDV ++ _ ++ _ ++ EXTV = _
    rw [hSIDeq, hEXTeq]
  have s2 : (appendUInt16 ByteArray.empty legacyTls12Version).size = 2 := rfl
  have s1 : (ByteArray.empty.push (UInt8.ofNat legacySessionIdEcho.size)).size = 1 :=
    rfl
  have sc : (appendUInt16 ByteArray.empty cipherSuite).size = 2 := rfl
  have sz : (ByteArray.empty.push (0 : UInt8)).size = 1 := rfl
  have se : ∀ n : Nat, (appendUInt16 ByteArray.empty (UInt16.ofNat n)).size = 2 :=
    fun _ => rfl
  have r1 : Reader.readUInt16 (Reader.mk msg.body 0) =
      .ok (legacyTls12Version, Reader.mk msg.body (0 + 2)) :=
    readUInt16_at' (W := msg.body) (off := 0) (P := ByteArray.empty)
      (by rw [hbody]; simp only [ByteArray.append_assoc, ByteArray.empty_append]; rfl)
      rfl
  have r2 : Reader.take (Reader.mk msg.body (0 + 2)) 32 =
      .ok (random, Reader.mk msg.body (0 + 2 + 32)) :=
    take_at' (W := msg.body) (off := 0 + 2) (n := 32)
      (P := appendUInt16 ByteArray.empty legacyTls12Version) (X := random)
      (by rw [hbody]; simp only [ByteArray.append_assoc]; rfl) rfl hR
  have r3 : Reader.readVector8 (Reader.mk msg.body (0 + 2 + 32)) =
      .ok (legacySessionIdEcho,
        Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size)) :=
    readVector8_at' (W := msg.body) (off := 0 + 2 + 32)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random)
      (X := legacySessionIdEcho)
      (by rw [hbody]; simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, s2, hR]) hSIDsz
  have r4 : Reader.readUInt16
      (Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size)) =
      .ok (cipherSuite,
        Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2)) :=
    readUInt16_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionIdEcho.size)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionIdEcho.size) ++
          legacySessionIdEcho))
      (by rw [hbody]; simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, s2, hR, s1]; omega)
  have r5 : Reader.readUInt8
      (Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2)) =
      .ok (0,
        Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2 + 1)) :=
    readUInt8_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionIdEcho.size) ++
          legacySessionIdEcho) ++ appendUInt16 ByteArray.empty cipherSuite)
      (by rw [hbody]; simp only [ByteArray.append_assoc]; rfl)
      (by rw [ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, ByteArray.size_append, s2, hR, s1, sc]; omega)
  have r6 : Reader.readVector16
      (Reader.mk msg.body (0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2 + 1)) =
      .ok (SV ++ KS, Reader.mk msg.body
        (0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2 + 1 + 2 +
          (SV ++ KS).size)) :=
    readVector16_at' (W := msg.body)
      (off := 0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2 + 1)
      (P := appendUInt16 ByteArray.empty legacyTls12Version ++ random ++
        (ByteArray.empty.push (UInt8.ofNat legacySessionIdEcho.size) ++
          legacySessionIdEcho) ++ appendUInt16 ByteArray.empty cipherSuite ++
        ByteArray.empty.push 0)
      (X := SV ++ KS) (S := ByteArray.empty)
      (by rw [hbody]; simp only [ByteArray.append_assoc, ByteArray.append_empty])
      (by rw [ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        s2, hR, s1, sc, sz]; omega) hEXTsz
  have hend : 0 + 2 + 32 + 1 + legacySessionIdEcho.size + 2 + 1 + 2 +
      (SV ++ KS).size = msg.body.size := by
    rw [hbody]
    simp only [ByteArray.size_append, s2, hR, s1, sc, sz, se]
    omega
  have hesz : ∀ e ∈ [Extension.mk supportedVersionsExtension
        (appendUInt16 ByteArray.empty tls13Version),
      Extension.mk keyShareExtension (appendUInt16 ByteArray.empty group.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat keyExchange.size) ++
          keyExchange))],
      e.data.size < 2 ^ 16 := by
    intro e he
    cases he with
    | head => exact (show (2 : Nat) < 2 ^ 16 by decide)
    | tail _ he => cases he with
      | head => exact hKSsz
      | tail _ he => cases he
  have hedist : List.Pairwise
      (fun a b => (a.extensionType == b.extensionType) = false)
      [Extension.mk supportedVersionsExtension
          (appendUInt16 ByteArray.empty tls13Version),
        Extension.mk keyShareExtension
          (appendUInt16 ByteArray.empty group.toUInt16 ++
            (appendUInt16 ByteArray.empty (UInt16.ofNat keyExchange.size) ++
              keyExchange))] := by
    refine List.Pairwise.cons ?_ (List.pairwise_singleton ..)
    intro b hb
    cases hb with
    | head => rfl
    | tail _ hb => cases hb
  unfold parseServerHello parseServerHelloDetailed at parsed
  rw [hty, if_pos (show (serverHelloType == serverHelloType) = true from rfl)] at parsed
  simp only [r1] at parsed
  rw [if_pos (beq_self_eq_true legacyTls12Version)] at parsed
  simp only [r2] at parsed
  have hrand : (random == helloRetryRequestRandom) = false := by
    cases result : (random == helloRetryRequestRandom)
    · rfl
    · simp only [result, ↓reduceIte] at parsed
      cases parsed
  rw [if_neg (by rw [hrand]; exact Bool.false_ne_true)] at parsed
  simp only [r3] at parsed
  rw [if_neg hc] at parsed
  simp only [r4, r5] at parsed
  rw [if_pos (show ((0 : UInt8) == 0) = true from rfl)] at parsed
  simp only [r6, requireEnd_eval (context := "ServerHello") hend] at parsed
  rw [← hexts] at parsed
  simp only [parseExtensions_extensionsBytes _ hesz hedist,
    show serverKeyShareData
      [Extension.mk supportedVersionsExtension
          (appendUInt16 ByteArray.empty tls13Version),
        Extension.mk keyShareExtension
          (appendUInt16 ByteArray.empty group.toUInt16 ++
            (appendUInt16 ByteArray.empty (UInt16.ofNat keyExchange.size) ++
              keyExchange))].toArray =
      .ok (appendUInt16 ByteArray.empty group.toUInt16 ++
        (appendUInt16 ByteArray.empty (UInt16.ofNat keyExchange.size) ++
          keyExchange)) from rfl,
    parseServerKeyShare_checked hKXsz] at parsed
  cases checked : checkKeyShareSize group keyExchange with
  | error error => simp only [checked] at parsed; cases parsed
  | ok checkedValue =>
    cases checkedValue
    simp only [checked] at parsed
    cases parsed
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp [preSharedKeyExtension, supportedVersionsExtension, keyShareExtension]

theorem encodeServerHello_parsed_fields {random legacySessionIdEcho : ByteArray}
    {group : NamedGroup} {keyExchange : ByteArray} {cipherSuite : UInt16}
    {msg : Message} {hello : ServerHello}
    (h : encodeServerHello random legacySessionIdEcho group keyExchange cipherSuite = .ok msg)
    (parsed : parseServerHello msg = .ok hello) :
    hello.selectedGroup = group ∧ hello.keyExchange = keyExchange ∧
      hello.cipherSuite = cipherSuite :=
  let fields := encodeServerHello_parsed_details h parsed
  ⟨fields.1, fields.2.1, fields.2.2.1⟩

/-- A certificate-bearing server flight cannot signal selection of a PSK. -/
theorem encodeServerHello_parsed_noPSK {random legacySessionIdEcho : ByteArray}
    {group : NamedGroup} {keyExchange : ByteArray} {cipherSuite : UInt16}
    {msg : Message} {hello : ServerHello}
    (h : encodeServerHello random legacySessionIdEcho group keyExchange cipherSuite = .ok msg)
    (parsed : parseServerHello msg = .ok hello) :
    hello.extensions.any (·.extensionType == preSharedKeyExtension) = false :=
  (encodeServerHello_parsed_details h parsed).2.2.2

theorem encodeServerHello_parsed_keyShare {random legacySessionIdEcho : ByteArray}
    {group : NamedGroup} {keyExchange : ByteArray} {cipherSuite : UInt16}
    {msg : Message} {hello : ServerHello}
    (h : encodeServerHello random legacySessionIdEcho group keyExchange cipherSuite = .ok msg)
    (parsed : parseServerHello msg = .ok hello) :
    hello.selectedGroup = group ∧ hello.keyExchange = keyExchange :=
  let fields := encodeServerHello_parsed_fields h parsed
  ⟨fields.1, fields.2.1⟩

theorem encodeServerHello_parsed_suite {random legacySessionIdEcho : ByteArray}
    {group : NamedGroup} {keyExchange : ByteArray} {cipherSuite : UInt16}
    {msg : Message} {hello : ServerHello}
    (h : encodeServerHello random legacySessionIdEcho group keyExchange cipherSuite = .ok msg)
    (parsed : parseServerHello msg = .ok hello) : hello.cipherSuite = cipherSuite :=
  (encodeServerHello_parsed_fields h parsed).2.2

/-- Every accepted retry asks for at least one change, even if the peer
used an extension order different from our encoder's. -/
theorem parseHelloRetryRequest_changes {msg : Message} {hrr : HelloRetryRequest}
    (parsed : parseHelloRetryRequest msg = .ok hrr) :
    (hrr.selectedGroup.isSome || hrr.cookie.isSome) = true := by
  unfold parseHelloRetryRequest Except.mapError parseHelloRetryRequestDetailed at parsed
  repeat' first | split at parsed | cases parsed
  rename_i detailed
  repeat' first | split at detailed | cases detailed
  rename_i extensions
  unfold parseHrrExtensions at extensions
  have reject (e : HelloRetryRequestError) : (throw e : Except HelloRetryRequestError Unit) = .error e := rfl
  simp only [reject, Bind.bind, Except.bind] at extensions
  repeat' first | split at extensions | cases extensions
  assumption

end Tls.Handshake
