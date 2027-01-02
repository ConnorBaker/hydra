module

public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationConsumer
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraQueue.DurableQueue.RealizationEnrollment

/-! Point reads for dedicated invocation and realization namespaces. -/

namespace Hydra.Controller.DurableQueue.PostgresEnrollment

open Hydra.Completion Hydra.Evaluator
open RemoteEvaluationWork (GrantCall Descriptor)

/-- The expected registration, independently retained from the grant call.
A selected intent includes its parent attempt and exact evidence. -/
public inductive Entry where
  /-- The authorized jobset, original request and producer enrollment. -/
  | evaluation (scope request binding : ByteArray) (attempt : Journal.Attempt)
  /-- The selection in the dedicated realization registry. -/
  | realization (intent : RealizationHandoff.SelectedIntent)
  deriving DecidableEq

/-- Observe at most one row in the corresponding protected history. The
reader must check that history in the same transaction as the query. -/
public def lookup (read : String → IO String) (key : Key)
    (allocation : Option JobsetRunRegistry.Assignment := none) : IO (Option Entry) := do
  if isEvaluationRequest key.request then
    let some (scope, run) ← PostgresJobsetRunRegistry.byInvocationUsing read key.request allocation
      | return none
    unless run.attempt.invocation == key.request && run.attempt.number == key.generation do return none
    return some (.evaluation scope run.request run.binding run.attempt)
  return (← PostgresRealizationRegistration.byKeyUsing read key).map Entry.realization

/-- Expand the retained producer or check the selection's report citation
using the same named placement decoder as admission. -/
public def Entry.offers (limits : Array ResourceReservation.Limit) :
    Entry → IO (Array (LiveAdmission.Placement UInt64 UInt64 String))
  | .evaluation _ _ binding attempt => placements (.named limits) binding (some attempt)
  | .realization intent => placements (.named limits) intent.evidence (intent := some intent)

/-- Compare worker and placement on the very alternative carrying the grant. -/
public def matchesOffer (offers : Array (LiveAdmission.Placement UInt64 UInt64 String))
    (id worker : String) (call : GrantProposal.Call UInt64 UInt64 String) : Bool :=
  hasExactOffer (offers.filter fun p => p.id == id && p.worker == worker) call

/-- Explicit headless placements may encode arbitrary attempts. Accept
only a first evaluation for the allocated invocation and generation. -/
public def evaluationWork (call : GrantCall) : Except String Descriptor := do
  let work ← RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor
  unless 0 < call.key.request ∧ call.key.request ≤ lastEvaluation ∧
      call.key.generation = 0 ∧ call.request.expected = none ∧
      work.attempt.invocation = call.key.request ∧ work.attempt.number = call.key.generation do
    throw "expected the registered evaluation attempt"
  return work

private def compatible (expected : Entry) (call : GrantProposal.Call UInt64 UInt64 String) : Bool :=
  match expected with
  | .evaluation _ _ _ attempt =>
    match evaluationWork call with
    | .ok work => decide (work.attempt = attempt)
    | .error _ => false
  | .realization _ => true

/-- Check an independently retained entry and first grant, then recheck
the original registration and ledger authorization. The transaction reader
must guard the histories named by the binding. Both histories and the
authorization must stay fixed through any subsequent effect. This check
does not establish that the grant won or that a worker can start. -/
public def check (read : String → IO String) (binding : RegistrationBinding)
    (limits : Array ResourceReservation.Limit) (expected : Entry)
    (id worker : String) (call : GrantProposal.Call UInt64 UInt64 String)
    (allocation : Option JobsetRunRegistry.Assignment := none) : IO Bool := do
  unless compatible expected call do return false
  unless (← lookup read call.key allocation) = some expected do return false
  unless matchesOffer (← expected.offers limits) id worker call do return false
  binding.verify
  return true

end Hydra.Controller.DurableQueue.PostgresEnrollment
