module

public import HydraWorkerRpc.Grpc.Joint
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraStore.Retention

/-! One activated local worker for exact static named demands. The issuer
has already won the grant. No command allocates work or accepts a result
document from the caller. -/

public section

namespace Hydra.Agent.Grpc.Joint

open NixExecutionBoundary

open Store
open Hydra.Protocol.WorkerControl.Joint (Route)

def operation := NamedDemand.operation

def policy (destination directory : String) : Policy where
  valid := NamedDemand.valid
  retained := NamedDemand.retained destination directory

structure Installed where
  session : NamedDemand.Session
  registry : Retention.Registry
  route : Route
  inspect : IO (String × Option String)
  descriptors : Array String

def Installed.verify (w : Installed) : IO Unit := do
  unless ReservationScope.valid w.route.history && ReservationScope.valid w.route.scope &&
      w.session.origin == ("hydra_reserved_evidenced", w.route.history) &&
      w.session.directory.name == w.route.boundary &&
      (← w.inspect) == (w.route.history, some w.route.scope) do
    throw (IO.userError "joint worker authority changed")

private def Installed.advance (w : Installed) (q : Request) : IO Reply := do
  let h := q.handle
  let worker := w.session.worker
  unless (← w.session.ledger.dispatch h.key) = some h.dispatch do return .refused
  let .bound ← worker.bind h | return .refused
  let some observed ← worker.observe h | return .refused
  if observed.phase = .pending then
    let .started ← worker.start h | return .refused
    return .waiting
  let some result := observed.reply | return .waiting
  let .ok _ := result | return .refused
  let some terminal ← w.session.retained h | return .refused
  return .ready terminal.reference

def Installed.commit (w : Installed) (q : Request) (expected : ByteArray) : IO Reply := do
  let h := q.handle
  let some original ← w.session.retained h | return .refused
  unless expected = original.reference do return .refused
  let .bound ← w.session.worker.bind h | return .refused
  let some terminal ← w.session.complete h expected | return .refused
  return .accepted terminal.reference

/-- Once any provisional root is absent, only an already active binding
can justify continuing. A partial handoff may remove remaining links under
that same binding. Settlement cannot install any roots. -/
private def Installed.handoff (w : Installed) (q : Request) (expected : ByteArray)
    (settle : Bool) : IO Reply := do
  let h := q.handle
  let session := w.session
  let some terminal ← session.committed h | return .refused
  unless expected = terminal.reference do return .refused
  let some attachment := String.fromUTF8? expected | return .refused
  let key := operation q
  let id := session.directory.identity (NamedDemand.binding h)
  let directory := session.target.config.directory
  let client := session.target.client
  let registry := w.registry
  let present := fun (row : NamedDemand.Row) =>
    OutputRoot.present directory id row.name row.path client
  let live ← if !settle && (← terminal.rows.allM present) then do
      let capture ← PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, id.occurrence, registry.storeDir⟩ terminal.roots
      registry.ensure key capture (some attachment)
    else do
      let some reference ← registry.lookupReference key | return .refused
      let .retained live ← registry.observeReference reference id.occurrence | return .refused
      pure live
  let answer ← IO.mkRef (.refused : Reply)
  registry.withAttached key live terminal.roots attachment do
    w.verify
    if settle then
      if ← terminal.rows.anyM present then return
      let .bound ← session.worker.bind h | return
      let some phase ← session.worker.confirmQuiescence h | return
      unless phase = .quiescent ∨ phase = .settled do return
      answer.set (.settlement expected (← session.worker.settle h))
    else
      for row in terminal.rows do
        OutputRoot.release directory id row.name row.path client
      answer.set (.retained expected live.handle.reference)
  answer.get

/-- Interpret a command only for the installed route and complete allowed demand. -/
def Installed.perform (w : Installed) (q : Request) : IO Reply := do
  unless q.route = w.route ∧ q.handle.dispatch.claimant = w.route.claimant ∧
      q.handle.dispatch.descriptor ∈ w.descriptors do return .refused
  w.verify
  match q.command with
  | .advance => w.advance q
  | .commit expected => w.commit q expected
  | .read =>
    let some original ← w.session.committed q.handle | return .refused
    return .historical original.reference
  | .retain expected => w.handoff q expected false
  | .settle expected => w.handoff q expected true

end Hydra.Agent.Grpc.Joint
