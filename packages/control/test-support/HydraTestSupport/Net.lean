module

public import Std.Async
public import Std.Net

/-! Loopback TCP listener and ephemeral port helpers for standalone Hydra Lean tests. -/

public section

namespace Hydra.TestSupport

open Std.Async Std.Net

/-- Bind an IPv4 loopback TCP listener on an ephemeral port and pass both the socket
and assigned port to `action`, closing the listener on exit. -/
def withLoopbackListener {α : Type} (backlog : UInt32 := 16)
    (action : TCP.Socket.Server → UInt16 → IO α) : IO α := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen backlog
    let .v4 endpoint ← listener.getSockName
      | throw (IO.userError "expected an IPv4 loopback fixture socket")
    action listener endpoint.port
  finally
    listener.close

/-- Probe and return an unused ephemeral IPv4 loopback TCP port. -/
def freeLoopbackPort : IO UInt16 :=
  withLoopbackListener 1 fun _ port => pure port

end Hydra.TestSupport
