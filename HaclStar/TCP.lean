module

public import Std.Internal.UV.TCP

public section

namespace HaclStar.TCP

/-- Capture an idle, exclusively owned, connected socket for later abort.
The action retains the socket and uses descriptor shutdown on stable Lean
4.35.0 or native TCP close on supported Lean 4.37+ builds. Other builds
raise an IO error at capture. Use TCP shutdown for graceful half-close. -/
@[extern "tls13_tcp_abort_action"]
opaque abortAction (socket : Std.Internal.UV.TCP.Socket) : IO (IO Unit)

end HaclStar.TCP
