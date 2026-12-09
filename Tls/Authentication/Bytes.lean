module

public import Tls.Client
public import Tls.Server
import all Tls.Client
import all Tls.Server

public section

namespace Tls.Authentication

theorem client_constantTimeEq_iff (left right : ByteArray) :
    Client.constantTimeEq left right = true ↔ left = right :=
  HaclStar.ConstantTime.bytesEqual_iff left right

theorem server_constantTimeEq_iff (left right : ByteArray) :
    Server.constantTimeEq left right = true ↔ left = right :=
  HaclStar.ConstantTime.bytesEqual_iff left right

end Tls.Authentication
