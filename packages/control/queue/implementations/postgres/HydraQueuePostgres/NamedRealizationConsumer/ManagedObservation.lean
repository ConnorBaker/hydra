module

public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraWorker.Control
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionPostgres.Evidence

/-! Historical observation for one authenticated managed realization.
The reader has no worker, planner, Start, settlement or installation port. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control

open DurableQueue PostgresAdmission

open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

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

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
