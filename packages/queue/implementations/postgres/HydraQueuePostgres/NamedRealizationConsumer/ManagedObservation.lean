module

public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraWorker.Control
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.Evidence
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Historical observation for one authenticated managed realization.
The reader has no worker, planner, Start, settlement or installation port. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control
open DurableQueue PostgresAdmission
open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Protected destination connections and original roster. The caller
supplies the selection and call previously authenticated at the producer. -/
public structure Reader where
  /-- Managed realization registry, independent of the evaluator. -/
  source : Tx
  /-- Original native reservation and completion history. -/
  ledger : Tx
  /-- Immutable source identifiers and native pool pin. -/
  config : Identity.Config

private def Reader.scope (r : Reader) := Identity.scope r.source r.ledger r.config .managedWarm

private def Reader.tx (r : Reader) := Identity.ledger r.ledger r.scope

private def Reader.registration (r : Reader) (call : Decision.Call) :=
  atKey (Identity.read r.source r.config) call

-- Admission locks the cursor across a mode check. Here the original
-- source-bound cursor and the immutable enrollment must already exist.
-- The guarded read cannot install, migrate or consume either one.
private def Reader.enrollment (r : Reader) (call : Decision.Call) : IO (Option Expected) := do
  Identity.observeEnrollment r.source r.ledger r.config .managedWarm call

/-- Expected assignment number for a call's `expected` predecessor stamp. -/
@[expose] public def expectedAssignment (call : Decision.Call) : Authorized.Assignment :=
  call.request.expected.elim 0 Nat.succ

/-- Original enrollment call (always stored with `expected = none`). -/
@[expose] public def originalCall (call : Decision.Call) : Decision.Call :=
  {call with request.expected := none}

/-- Return the unmodified authority observation after checking the exact
selection and enrollment. Reject another winner even for identical work.
No winner is an observation, never permission to make a comparison. -/
public def progress (r : Reader) (item : SelectedIntent) (call : Decision.Call) :
    IO Decision.View := do
  let orig := originalCall call
  let some original ← r.enrollment orig
    | throw (IO.userError "missing managed enrollment")
  unless original.entry = .realization item do throw (IO.userError "changed managed selection")
  unless ← PostgresEnrollment.check (r.registration orig) r.scope.binding r.config.limits
      (.realization item) original.id original.worker orig do
    throw (IO.userError "unconfirmed managed selection")
  let view ← Decision.read r.tx r.config.pin r.config.pool r.config.limits call .managedWarm
  unless view.winner = none ∨
      (view.winner.map (·.row.call) = some call ∧
       view.receipt = some (.recorded (.granted (expectedAssignment call)))) do
    throw (IO.userError "changed managed winner")
  return view

/-- A successful observation uses the exact retained selection and checked
placement, then reads the managed decision under that same roster. -/
public def Confirmed (r : Reader) (item : SelectedIntent) (call : Decision.Call)
    (s : Token) (view : Decision.View) (t : Token) : Prop :=
    let orig := originalCall call
    (∃ original u v, r.enrollment orig s = .ok (some original) u ∧
      original.entry = .realization item ∧
      PostgresEnrollment.check (r.registration orig) r.scope.binding r.config.limits
        (.realization item) original.id original.worker orig none u = .ok true v ∧
      Decision.read r.tx r.config.pin r.config.pool r.config.limits call .managedWarm v = .ok view t) ∧
    (view.winner = none ∨
      (view.winner.map (·.row.call) = some call ∧
       view.receipt = some (.recorded (.granted (expectedAssignment call)))))

/-- The progress reader confirms the original selection and comparison. -/
public theorem observed {r : Reader} {item call s view t}
    (ok : progress r item call s = .ok view t) :
    Confirmed r item call s view t := by
  unfold progress at ok
  obtain ⟨_ | original, _, recovered, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨_ | _, _, checked, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  obtain ⟨_, _, seen, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  cases ok
  exact ⟨⟨_, _, _, recovered, by assumption, checked, seen⟩, by assumption⟩

/-- Successful authority belongs to the exact first call. Its charge
reports the hold at the decision read, independently of logical success. -/
public theorem winner {r : Reader} {item call s view t assignment}
    (ok : progress r item call s = .ok view t)
    (success : view.entry = .terminal assignment .succeeded) :
    ∃ grant, view.winner = some grant ∧ grant.row.call = call ∧
      grant.row.assignment = assignment ∧ assignment = expectedAssignment call ∧
      view.charged = some grant.held := by
  obtain ⟨⟨_, _, _, _, _, _, read⟩, matched⟩ := observed ok
  have valid := Decision.read_consistent read
  rcases matched with absent | ⟨same, receipt⟩
  · simp [Decision.consistent, absent, success, Authorized.Entry.assignment] at valid
  obtain ⟨g, found, assigned, exact | previous⟩ := Decision.granted valid receipt
  · rw [success] at assigned
    have eq : assignment = g.row.assignment := Option.some.inj assigned
    exact ⟨g, found, exact.1, eq.symm, eq.trans exact.2.1.symm, exact.2.2⟩
  · rw [found] at same
    exact False.elim (previous.1 (congrArg (·.operation) (Option.some.inj same)))

/-- Reconstruct the full dispatch, including the caller's expected assignment. -/
public def dispatch (call : Decision.Call) (assignment : Authorized.Assignment) : DispatchHandle :=
  ⟨call.key, call.operation, call.request.claimant, assignment, call.request.descriptor⟩

private def receipt (r : Reader) (key : Key) :=
  Hydra.Completion.Postgres.Evidence.read table r.tx key

/-- Read a successful immutable outcome before its receipt, on the same
guarded history. The supplied decoder must bind the bytes to this dispatch.
A non-success or another assignment discloses no result. -/
public def readResult {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader)
    (item : SelectedIntent) (call : Decision.Call) (assignment : Authorized.Assignment) :
    IO (Option (Evidence (dispatch call assignment))) := do
  let view ← progress r item call
  unless view.entry = .terminal assignment .succeeded do return none
  let .terminal (.succeeded bytes) ← receipt r call.key
    | throw (IO.userError "missing managed terminal evidence")
  let some result := decode (dispatch call assignment) bytes
    | throw (IO.userError "invalid managed terminal evidence")
  return some result

/-- Every returned result came from the successful assignment and
the supplied decoder on the exact receipt read after that decision. -/
public def Recorded {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader) (item : SelectedIntent)
    (call : Decision.Call) (assignment : Authorized.Assignment)
    (s : Token) (result : Evidence (dispatch call assignment)) (t : Token) : Prop :=
    ∃ view u bytes, progress r item call s = .ok view u ∧
      view.entry = .terminal assignment .succeeded ∧
      receipt r call.key u = .ok (.terminal (.succeeded bytes)) t ∧
      decode (dispatch call assignment) bytes = some result

/-- A decoded receipt requires both ordered observations. -/
public theorem recorded {Evidence : DispatchHandle → Type}
    {decode : ∀ h, ByteArray → Option (Evidence h)} {r item call assignment s result t}
    (ok : readResult decode r item call assignment s = .ok (some result) t) :
    Recorded decode r item call assignment s result t := by
  unfold readResult at ok
  obtain ⟨_, _, seen, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  obtain ⟨_, _, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  rename_i bytes
  cases dec : decode (dispatch call assignment) bytes <;> simp only [dec] at ok
  case none => contradiction
  cases ok
  exact ⟨_, _, _, seen, by assumption, read, by assumption⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
