module

public import Tls.Record.Authentication
public import Tls.Client.Laws
public import Tls.Server.Laws
import all Tls.Client
import all Tls.Client.Laws
import all Tls.Server
import all Tls.Server.Laws

set_option backward.do.legacy true

public section

namespace Tls.Authentication.Sending

/-- Consecutive successful seals use the state returned by the previous call. -/
inductive SealChain : Option Record.TrafficKeys → Option Record.TrafficKeys →
    List Record.SealSource → Prop where
  | empty (keys : Option Record.TrafficKeys) : SealChain keys keys []
  | next (source : Record.SealSource) {final : Option Record.TrafficKeys}
      {rest : List Record.SealSource} (following : SealChain (some source.next) final rest) :
      SealChain (some source.keys) final (source :: rest)

/-- The exact application fragments selected by the executable chunking loop. -/
inductive ApplicationChunks (plaintext : ByteArray) : Nat → List Record.SealSource → Prop where
  | done {offset : Nat} (finished : plaintext.size ≤ offset) : ApplicationChunks plaintext offset []
  | next {offset : Nat} (source : Record.SealSource) {rest : List Record.SealSource}
      (remaining : offset < plaintext.size)
      (contentType : source.contentType = .applicationData)
      (padding : source.paddingLength = 0)
      (fragment : source.fragment =
        plaintext.extract offset (min plaintext.size (offset + Record.maxPlaintextLength)))
      (following : ApplicationChunks plaintext
        (min plaintext.size (offset + Record.maxPlaintextLength)) rest) :
      ApplicationChunks plaintext offset (source :: rest)

noncomputable def wireBytes (sources : List Record.SealSource) : ByteArray :=
  Client.concatByteArrays (sources.map Record.SealSource.wire).toArray

structure ApplicationWrite (plaintext : ByteArray)
    (before after : Option Record.TrafficKeys) (wire : ByteArray) where
  sources : List Record.SealSource
  chain : SealChain before after sources
  chunks : ApplicationChunks plaintext 0 sources
  serialized : wire = wireBytes sources

private theorem client_chunks {keys next : Record.TrafficKeys}
    {plaintext : ByteArray} {offset : Nat} {records result : Array ByteArray}
    (called : Client.sealChunks keys plaintext offset records = .ok (next, result)) :
    ∃ sources : List Record.SealSource,
      SealChain (some keys) (some next) sources ∧ ApplicationChunks plaintext offset sources ∧
      result.toList = records.toList ++ sources.map Record.SealSource.wire := by
  unfold Client.sealChunks at called
  split at called
  · rename_i finished
    cases called
    exact ⟨[], .empty _, .done finished, by simp⟩
  · rename_i remaining
    simp only [] at called
    split at called
    · cases called
    · rename_i nextKeys wire sealed
      obtain ⟨rest, chain, chunks, recordsEq⟩ := client_chunks called
      let source : Record.SealSource :=
        ⟨keys, nextKeys, .applicationData,
          plaintext.extract offset (min plaintext.size (offset + Record.maxPlaintextLength)),
          0, wire, Client.liftRecord_ok sealed⟩
      refine ⟨source :: rest, .next source chain,
        .next source (by omega) rfl rfl rfl chunks, ?_⟩
      simpa only [Array.toList_push, List.map_cons, List.append_assoc,
        List.singleton_append] using recordsEq
  termination_by plaintext.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

theorem client_application {state : Client.State} {plaintext : ByteArray} {out : Client.Output}
    (called : Client.sealApplication state plaintext = .ok out) :
    Nonempty (ApplicationWrite plaintext state.writeKeys? out.state.writeKeys? out.wireBytes) := by
  unfold Client.sealApplication at called
  obtain ⟨_, called⟩ := Client.if_throw_ok called
  simp only [pure_bind] at called
  split at called
  · split at called
    · cases called
    · split at called
      · rename_i empty
        cases called
        refine ⟨⟨[], .empty _, .done ?_, rfl⟩⟩
        simpa [ByteArray.isEmpty] using empty
      · obtain ⟨keys, selected, called⟩ := Client.except_bind_ok_inv called
        obtain ⟨⟨next, records⟩, chunked, called⟩ := Client.except_bind_ok_inv called
        cases called
        obtain ⟨sources, chain, chunks, recordsEq⟩ := client_chunks chunked
        have recordArray : records = (sources.map Record.SealSource.wire).toArray := by
          apply Array.toList_inj.mp
          simpa using recordsEq
        exact ⟨⟨sources, (Client.requireWriteKeys_ok selected) ▸ chain, chunks,
          by simp only [wireBytes, recordArray]⟩⟩
  · cases called

private theorem server_chunks {keys next : Record.TrafficKeys}
    {plaintext : ByteArray} {offset : Nat} {records result : Array ByteArray}
    (called : Server.sealChunks keys plaintext offset records = .ok (next, result)) :
    ∃ sources : List Record.SealSource,
      SealChain (some keys) (some next) sources ∧ ApplicationChunks plaintext offset sources ∧
      result.toList = records.toList ++ sources.map Record.SealSource.wire := by
  unfold Server.sealChunks at called
  split at called
  · rename_i finished
    cases called
    exact ⟨[], .empty _, .done finished, by simp⟩
  · rename_i remaining
    simp only [] at called
    split at called
    · cases called
    · rename_i nextKeys wire sealed
      obtain ⟨rest, chain, chunks, recordsEq⟩ := server_chunks called
      let source : Record.SealSource :=
        ⟨keys, nextKeys, .applicationData,
          plaintext.extract offset (min plaintext.size (offset + Record.maxPlaintextLength)),
          0, wire, Server.liftRecord_ok sealed⟩
      refine ⟨source :: rest, .next source chain,
        .next source (by omega) rfl rfl rfl chunks, ?_⟩
      simpa only [Array.toList_push, List.map_cons, List.append_assoc,
        List.singleton_append] using recordsEq
  termination_by plaintext.size - offset
  decreasing_by
    have : 0 < Record.maxPlaintextLength := by decide
    omega

theorem server_application {state : Server.State} {plaintext : ByteArray} {out : Server.Output}
    (called : Server.sealApplication state plaintext = .ok out) :
    Nonempty (ApplicationWrite plaintext state.writeKeys? out.state.writeKeys? out.wireBytes) := by
  unfold Server.sealApplication at called
  simp only [pure_bind] at called
  split at called
  · split at called
    · cases called
    · split at called
      · rename_i empty
        cases called
        refine ⟨⟨[], .empty _, .done ?_, rfl⟩⟩
        simpa [ByteArray.isEmpty] using empty
      · obtain ⟨keys, selected, called⟩ := Server.except_bind_ok_inv called
        obtain ⟨⟨next, records⟩, chunked, called⟩ := Server.except_bind_ok_inv called
        cases called
        obtain ⟨sources, chain, chunks, recordsEq⟩ := server_chunks chunked
        have recordArray : records = (sources.map Record.SealSource.wire).toArray := by
          apply Array.toList_inj.mp
          simpa using recordsEq
        exact ⟨⟨sources, (Server.requireWriteKeys_ok selected) ▸ chain, chunks,
          by rw [recordArray]; rfl⟩⟩
  · cases called

def ApplicationWrite.registrations {plaintext wire : ByteArray}
    {before after : Option Record.TrafficKeys} (write : ApplicationWrite plaintext before after wire)
    (sender session : Nat) (role : Role) (epoch : Nat) : List Record.RegisteredSeal :=
  write.sources.map fun source => ⟨sender, session, role, epoch, source⟩

theorem ApplicationWrite.origins {plaintext wire : ByteArray}
    {before after : Option Record.TrafficKeys} (write : ApplicationWrite plaintext before after wire)
    (sender session : Nat) (role : Role) (epoch : Nat) :
    Record.SealOrigins (write.registrations sender session role epoch)
      ((write.registrations sender session role epoch).map Record.RegisteredSeal.encryption) :=
  Record.seal_origins _

end Tls.Authentication.Sending
