module

public import Std.Internal.UV.TCP

public section

namespace HaclStar.TCP

/-- Capture an exclusively owned, connected TCP socket for immediate
bidirectional shutdown. Finish all pending operations before calling this.
The shim synchronizes with the event loop before capturing the descriptor.
The action retains the socket, leaving descriptor and request cleanup to
libuv. Use normal TCP shutdown for graceful half-close. -/
@[extern "tls13_tcp_abort_action"]
opaque abortAction (socket : Std.Internal.UV.TCP.Socket) : IO (IO Unit)

end HaclStar.TCP
