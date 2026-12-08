module

set_option backward.do.legacy true

public section

namespace Tls.Authentication

inductive Role where
  | client
  | server
  deriving DecidableEq

end Tls.Authentication
