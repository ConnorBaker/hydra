module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraEvaluationApi.Remote.RecoveryPrefix
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! An explicit visit to a recorded assignment-one successor. The original
evaluator roster owns the held cursor. Only the new protected journal can
answer Start or supply the comparison. Neither allocation is settled here. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork
open ManagedWarm (Link)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The original single-route roster continues to own the held page. -/
public abbrev Row (l : Link) (i : Intent) (claimant : UInt64) :=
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

/-- The port used for Start can return only the exact charged dispatch
and only after observing that dispatch on the actual reopened store. -/
public theorem dispatched {store : ResourceReservation.Store} {call key d} {s t : Token}
    (seen : (restricted store call).authority.dispatch key s = .ok (some d) t) :
    key = call.key ∧ d = expected call ∧ store.authority.dispatch key s = .ok (some d) t := by
  simp only [restricted] at seen
  split at seen
  case isTrue => cases seen
  rename_i same
  obtain ⟨current, _, read, done⟩ := Hydra.EST.bind_ok.mp seen
  split at done
  case isFalse => cases done
  rename_i exactCall
  subst current
  cases done
  exact ⟨by simpa using same, rfl, read⟩

-- Never call reserve here. A held row is a hint and cannot authorize
-- allocating an absent transfer or consuming a different journal.
private def recover (l : Link) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO (Option (Receipt × Descriptor)) := do
  if row.assignment ≠ 1 then return none
  l.verify
  ScheduledObservation.verifyTransfer l
  let g ← Reconcile.originalGrant l i.trigger i.original route.claimant
  let (work, call) ← IO.ofExcept (candidate i g id)
  if row.call ≠ call then return none
  let receipt := Receipt.mk g (← retainedPage l i g) call
  unless ← recorded l i receipt do return none
  let decoded ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  unless decoded = work do throw (IO.userError "changed successor descriptor")
  return some (receipt, work)

/-- Visit one held hint without touching the old journal. Begin verifies
the grant receipt again and requires a pending, charged dispatch. A Start
reply can be lost and the dispatch can change after that observation.
Recheck after polling before returning the matched observations. -/
public def visit (l : Link) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO Visit := do
  let some (r, work) ← recover l i route row | return .skipped
  let c := l.evaluator.config
  let store ← ResourceReservedPostgres.reopen l.tx c.pool c.limits c.pin.identity
  let admission ← match ← NamedCapacity.begin (restricted store r.successor) (.bound route) r.successor with
    | .ok reply => pure reply
    | .error .notDispatched => return .skipped
    | .error _ => throw (IO.userError "unconfirmed successor Start")
  match ← Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8)
      (IetsJournal.reader route.reader.reader) work.attempt work.source r.retained.reports i.frontier with
  | .error reason => return .rejected reason
  | .ok none => return .deferred
  | .ok (some confirmed) =>
    unless (← store.authority.dispatch r.successor.key) = some (expected r.successor) do
      return .skipped
    return .matched ⟨r, work, admission, confirmed⟩

/-- The same held inventory includes the predecessor. It cannot reach
a journal or a reservation operation through this visitor. -/
public theorem skipped_assignment {l : Link} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} (other : row.assignment ≠ 1) (s : Token) :
    visit l i route row s = .ok .skipped s := by
  unfold visit
  refine Hydra.EST.bind_ok.mpr ⟨none, s, ?_, rfl⟩
  unfold recover
  rw [ite_eq_left other]
  rfl

/-- Point reads behind a successor visit. They neither allocate a
replacement nor use the historical receipt as a dispatch permission. -/
public def Recovered (l : Link) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (work : Descriptor) (s t : Token) : Prop :=
  ∃ a b d e,
    l.verify s = .ok () a ∧ ScheduledObservation.verifyTransfer l a = .ok () b ∧
    Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
    candidate i r.original id = .ok (work, r.successor) ∧
    retainedPage l i r.original d = .ok r.retained e ∧
    recorded l i r e = .ok true t ∧ NamedCapacity.interpret r.successor.request.descriptor = .ok work

private theorem recovered {l : Link} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {r work} {s t : Token}
    (ok : recover l i route row s = .ok (some (r, work)) t) :
    row.assignment = 1 ∧ row.call = r.successor ∧ Recovered l i route r work s t := by
  unfold recover at ok
  split at ok
  case isTrue => cases ok
  rename_i assignment
  obtain ⟨_, _, verified, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, policy, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, original, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨_, _⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨proposal, rfl⟩ := PostgresCursor.ofExcept_ok.mp proposed
  dsimp only at ok
  split at ok
  case isTrue => cases ok
  rename_i exactCall
  obtain ⟨_, _, retained, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨seen, _, receipt, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases seen
  · cases ok
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  split at ok
  case isFalse => cases ok
  rename_i same
  cases ok
  exact ⟨by simpa using assignment, by simpa using exactCall, _, _, _, _, verified, policy,
    original, proposal, retained, receipt, by rw [same] at parsed; exact parsed⟩

/-- A match follows one recorded transfer, a successful protected Begin,
the comparison on that journal and a final exact dispatch observation.
Even this last read cannot authorize a later registration. -/
public theorem matched {l : Link} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {row : Row l i route.claimant} {result} {s t : Token}
    (ok : visit l i route row s = .ok (.matched result) t) :
    let e := l.evaluator
    let c := e.config
    let r := result.receipt
    let work := result.work
    row.assignment = 1 ∧ row.call = r.successor ∧
    ∃ store a b d f, Recovered l i route r work s a ∧
      ResourceReservedPostgres.reopen (Early.ledger e.source e.writer c) c.pool c.limits c.pin.identity a =
        .ok store b ∧
      NamedCapacity.begin (restricted store r.successor) (.bound route) r.successor b =
        .ok (.ok result.admission) d ∧
      Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8) (IetsJournal.reader route.reader.reader)
        work.attempt work.source r.retained.reports i.frontier d = .ok (.ok (some result.confirmed)) f ∧
      store.authority.dispatch r.successor.key f = .ok (some (expected r.successor)) t := by
  unfold visit at ok
  obtain ⟨_ | ⟨r, work⟩, _, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  obtain ⟨assignment, same, checked⟩ := recovered found
  obtain ⟨store, _, opened, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨answer, _, began, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases answer with
  | error cause => cases cause <;> cases ok
  | ok admission =>
    obtain ⟨_, _, returned, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases returned
    obtain ⟨response, _, compared, ok⟩ := Hydra.EST.bind_ok.mp ok
    rcases response with _ | (_ | confirmed) <;> try cases ok
    obtain ⟨current, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    case isFalse => cases ok
    rename_i actual
    cases ok
    exact ⟨assignment, same, _, _, _, _, _, checked, opened, began, compared, by
      rw [actual] at seen; exact seen⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
