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

/-- Serve a finite loopback fixture concurrently. Clients must disconnect on
all exits, handlers must terminate on disconnect, and listener close must
succeed. Keep one handle per connection until cleanup. An accept failure
observed after requesting shutdown is indistinguishable from listener close. -/
def withLoopbackPeers (handle : TCP.Socket.Client → Async Unit) (run : UInt16 → IO Unit) : IO Unit :=
  withLoopbackListener 8 fun listener port => do
    let stopped ← IO.mkRef false
    let peers ← IO.mkRef (#[] : Array (AsyncTask Unit))
    let first ← listener.accept.toIO
    let acceptor ← IO.asTask (prio := .dedicated) do
      let mut pending := first
      repeat
        let client ← match ← IO.wait pending.run with
          | .ok c => pure c
          | .error cause => if ← stopped.get then return else throw cause
        let task ← (do try handle client finally client.close : Async Unit).asTask (prio := .dedicated)
        peers.modify (·.push task)
        pending ← listener.accept.toIO
    let caller ← (run port).toBaseIO
    stopped.set true
    listener.close
    -- A successful accept can race closure. Join the only producer of the
    -- list before reading it, then join every handler even after a failure.
    let accepted ← IO.wait acceptor
    let mut errors := #[]
    for result in #[caller, accepted] do
      if let .error e := result then errors := errors.push e
    for peer in ← peers.get do
      if let .error e ← IO.wait peer.run then errors := errors.push e
    match errors with
    | #[] => pure ()
    | #[e] => throw e
    | _ => throw (IO.userError (String.intercalate "; " (errors.toList.map toString)))

end Hydra.TestSupport
