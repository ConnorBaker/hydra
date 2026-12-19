module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraEvaluationApi.Remote.RecoveryPrefix
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm

/-! An explicit visit to a recorded assignment-one successor. The original
evaluator roster owns the held cursor. Only the new protected journal can
answer Start or supply the comparison. Neither allocation is settled here. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork

open ManagedWarm (Transfer)

/-- The original single-route roster continues to own the held page. -/
public abbrev Row (l : Transfer grouped) (i : Intent) (claimant : UInt64) :=
  HeldRound.Grant (.evaluation lastEvaluation #[(i.original.val, toString claimant)]) l.evaluator.config.pin

/-- Return the two observations separately. A matching prefix does not
identify the producers or authorize a new child registration. -/
public structure Comparison where
  /-- Immutable predecessor history and conditional grant. -/
  receipt : Receipt
  /-- Producer inside the charged successor descriptor. -/
  work : Descriptor
  /-- Exact answer from Start or its replay. -/
  admission : Profiles.Admission
  /-- New journal reports in original ordinal order and with equal raw lines. -/
  confirmed : Remote.RecoveryPrefix.Confirmed (Outcome := IetsJournal.TerminalOutcome)
    work.attempt work.source (fun row => row.2.toUTF8) receipt.retained.reports

/-- A deferred comparison can be retried on a later bounded turn.
A rejected observation is distinct from an open short prefix. -/
public inductive Visit where
  /-- The held row did not qualify or a dispatch check failed. Start may already have occurred. -/
  | skipped
  /-- A poll returned no further reports before the successor covered the retained prefix. -/
  | deferred
  /-- The prefix comparison failed on a read, an empty prefix, a mismatch or an early seal. -/
  | rejected (why : Remote.RecoveryPrefix.Error)
  /-- The successor reproduced the retained prefix and a final read confirmed the expected dispatch. -/
  | matched (result : Comparison)

/-- Full pending dispatch for the first conditional assignment. -/
public def expected (call : GrantCall) : GrantRecovery.Dispatch UInt64 UInt64 String :=
  ⟨call.operation, call.request.claimant, 1, call.request.descriptor⟩

/-- Restrict the dispatch read inside Begin to one charged successor.
The other store operations remain unchanged. -/
public def restricted (store : ResourceReservation.Store) (call : GrantCall) : ResourceReservation.Store :=
  {store with authority.dispatch := fun key => do
    if key ≠ call.key then return none
    let current ← store.authority.dispatch key
    if current = some (expected call) then return current else return none}

private def recover (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO (Option (Receipt × Descriptor)) := OptionT.run do
  guard (row.assignment == 1)
  let bound ← verified l
  let g ← Reconcile.originalGrant l i.trigger i.original route.claimant
  let (work, call) ← IO.ofExcept (candidate i g id)
  guard (row.call == call)
  let receipt := Receipt.mk g (← retainedPage l bound i g) call
  guard (← recorded l i receipt)
  let decoded ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  unless decoded = work do OptionT.lift <| throw (IO.userError "changed successor descriptor")
  return (receipt, work)

/-- Visit one held hint without touching the old journal. Begin verifies
the grant receipt again and requires a pending, charged dispatch. A Start
reply can be lost and the dispatch can change after that observation.
Recheck after polling before returning the matched observations. -/
public def visit (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO Visit := do
  let c := l.evaluator.config
  match ← NamedEvaluationMaterialization.Successor.visitM
      (Recovered := Receipt × Descriptor)
      (Confirmed := fun rec => Remote.RecoveryPrefix.Confirmed
        rec.2.attempt rec.2.source (fun row => row.2.toUTF8) rec.1.retained.reports) {
      recover := recover l i route row
      reopen := fun _ => ResourceReservedPostgres.reopen l.tx c.pool c.limits c.pin.identity
      begin := fun store rec => do
        match ← NamedCapacity.begin (restricted store rec.1.successor) (.bound route) rec.1.successor with
        | .ok reply => pure (some reply)
        | .error .notDispatched => pure none
        | .error _ => throw (IO.userError "unconfirmed successor Start")
      compare := fun rec =>
        Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8)
          (IetsJournal.reader route.reader.reader) rec.2.attempt rec.2.source rec.1.retained.reports i.frontier
      dispatched := fun store rec => do
        return decide ((← store.authority.dispatch rec.1.successor.key) = some (expected rec.1.successor))
      finish := fun rec admission confirmed => ⟨rec.1, rec.2, admission, confirmed⟩
    } with
  | .skipped => return .skipped
  | .deferred => return .deferred
  | .rejected reason => return .rejected reason
  | .matched result => return .matched result

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
