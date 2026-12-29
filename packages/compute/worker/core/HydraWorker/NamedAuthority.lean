module

public import HydraWorker.Control
public import HydraWorkerRecovery.WorkerInstance
public import HydraWorkerRecovery.Recovery.Core
import HydraWorker.ReservationScope.Core

/-! The reservation and launch operations needed by a direct worker. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)

/-- One worker's configured audience. Authentication and a single protected
history are deployment premises. -/
public structure Route where
  /-- Permanent ledger identity. -/
  history : String
  /-- Retained reservation scope. -/
  scope : String
  /-- The only claimant admitted by this worker endpoint. -/
  claimant : UInt64
  deriving DecidableEq, Repr

/-- The worker selects a claim form when it opens the journal. Neither
refusal nor a missing reply triggers a retry under another identity. -/
public inductive ClaimSource where
  /-- Ordinary direct workers outside the warm pool. -/
  | direct
  /-- A worker carrying its own lifetime identifier. -/
  | bound (worker : WorkerInstance)
  deriving DecidableEq, Repr

/-- Keep the original dispatch through retirement and capacity release. -/
public inductive Command where
  /-- Check the configured history, reservation scope and claimant. -/
  | verify
  /-- Read the direct launch permission for the original dispatch. -/
  | permission (handle : DispatchHandle)
  /-- Ask whether this dispatch is current and still holds capacity. -/
  | current (handle : DispatchHandle)
  /-- Attempt to consume this dispatch's single launch permission. -/
  | claim (handle : DispatchHandle) (source : ClaimSource)
  /-- Fence fresh claims and classify any earlier claim. -/
  | retire (handle : DispatchHandle)
  /-- Propose a terminal decision for this exact claimed dispatch. -/
  | resolve (handle : DispatchHandle) (decision : Outcome)
  /-- Settle the exact hold after quiescence or an unused retirement. -/
  | release (handle : DispatchHandle)
  deriving DecidableEq

/-- A normal return has the observation selected by this command. Only a
fresh claim permits launch. Release reports whether this call removed the
hold. Ambiguity, including in settlement, remains an IO error. -/
@[expose, reducible] public def Response : Command → Type
  | .verify => Unit
  | .permission _ => Recovery.Permission
  | .current _ | .release _ => Bool
  | .claim .. => Recovery.Claim
  | .retire _ => Recovery.Retirement
  | .resolve .. => Authorized.ResolveResult

public instance (command : Command) : DecidableEq (Response command) := by
  cases command <;> infer_instance

/-- A transport must correlate the exact command on this route and may
never deliver a previous claim's success to a new invocation. -/
public abbrev Call := Route → (command : Command) → IO (Response command)

private def Route.verify (route : Route) (call : Call) : IO Unit := do
  unless ReservationScope.valid route.history && ReservationScope.valid route.scope do
    throw (IO.userError "invalid named authority route")
  call route .verify

/-- Recheck the pinned route before interpreting worker control messages. -/
public def Route.observe (route : Route) (call : Call) : IO (String × Option String) := do
  route.verify call
  return (route.history, some route.scope)

/-- Project the direct worker's launch journal. A lost claim response
confers no authority, even when the claim committed. -/
public def Route.journal (route : Route) (call : Call) (source : ClaimSource := .direct) :
    Recovery.Journal UInt64 UInt64 String where
  lineage := some ⟨"hydra_resource_reserved", route.history, route.verify call⟩
  read h := call route (.permission h)
  claim h := call route (.claim h source)
  retire h := call route (.retire h)

private def Command.handle? : Command → Option DispatchHandle
  | .verify => none
  | .permission h | .current h | .claim h _
  | .retire h | .resolve h _ | .release h => some h

-- A committed launch record permanently identifies this assignment. Check
-- it before projecting to operations with narrower keys. Managed claims
-- require separate execution evidence and do not use this service.
private def checkAttempt (journal : Recovery.Journal UInt64 UInt64 String)
    (h : DispatchHandle) (allowUnused : Bool) : IO Unit := do
  match ← journal.read h with
  | .claimed | .retiredClaimed => pure ()
  | .retiredUnused => unless allowUnused do throw (IO.userError "unused launch permission")
  | _ => throw (IO.userError "missing exact launch record")

/-- Interpret one authenticated direct worker's call. The configured store
and launch journal must share a single protected history, pin that identity
in each transaction and retain the route. The worker supplies outcome policy
and whole-attempt quiescence for a used permission. -/
public def serve (route : Route) (observe : IO (String × Option String))
    (ledger : ReservedStore) (direct : Recovery.DirectJournal) : Call :=
  let journal := direct.journal
  fun submitted command => do
    let pinned := fun (l : LedgerLineage) =>
      l.domain == "hydra_resource_reserved" && l.identity == route.history
    unless submitted == route && direct.scope == route.scope && ReservationScope.valid route.history &&
        ReservationScope.valid route.scope && ledger.lineage.any pinned &&
        journal.lineage.any pinned && (← observe) == (route.history, some route.scope) do
      throw (IO.userError "unexpected named authority route")
    if let some h := command.handle? then
      unless h.dispatch.claimant == route.claimant do
        throw (IO.userError "unexpected named authority claimant")
    match (dependent := true) command with
    | .verify => pure ()
    | .permission h => journal.read h
    | .current h => return decide ((← ledger.dispatch h.key) = some h.dispatch)
    | .claim h .direct => journal.claim h
    | .claim h (.bound i) => direct.claimAt i h
    | .retire h => journal.retire h
    | .resolve h decision =>
      checkAttempt journal h false
      ledger.resolve h.key h.dispatch.claimant h.dispatch.assignment decision
    | .release h =>
      checkAttempt journal h true
      ledger.release h.key h.dispatch.assignment

end Hydra.Agent.NamedAuthority
