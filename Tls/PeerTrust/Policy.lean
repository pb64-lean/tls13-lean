module

public import TLS13.X509.Chain

set_option backward.do.legacy true
public section

namespace Tls.PeerTrust.Policy
open TLS13.X509

/-- Both receiving and strict validation consume the parsed extension data. -/
def decode (certificate : Certificate) : Except String PeerPolicies.CertificateData :=
  .ok (Chain.policyInput certificate)

def valid (chain : Array Certificate) : Except String Bool :=
  match chain.mapM decode with
  | .error message => .error message
  | .ok inputs => .ok (PeerPolicies.valid inputs)

theorem valid_source {chain : Array Certificate} (accepted : valid chain = .ok true) :
    ∃ inputs, chain.mapM decode = .ok inputs ∧ PeerPolicies.valid inputs = true := by
  unfold valid at accepted
  cases decoded : chain.mapM decode <;> simp [decoded] at accepted
  exact ⟨_,rfl,accepted⟩

end Tls.PeerTrust.Policy
