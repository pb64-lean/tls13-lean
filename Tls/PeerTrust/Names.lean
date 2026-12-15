module

public import TLS13.X509.NameConstraints

public section

namespace Tls.PeerTrust.Names

open TLS13.X509

export TLS13.X509.NameConstraints (ipString checkOne)

/-- Retain Go's empty host constraint and URI authority parsing behavior. -/
def check (issuer : Certificate) (path : Array Certificate) : Except String Unit :=
  NameConstraints.check issuer path (allowEmptyHostConstraints := true) (strictURI := false)

end Tls.PeerTrust.Names
