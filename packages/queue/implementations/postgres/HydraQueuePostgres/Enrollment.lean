module

public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationConsumer
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import all HydraQueue.DurableQueue.RealizationEnrollment
import all HydraQueue.DurableQueue.EnrollmentPlacements
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Point reads for dedicated invocation and realization namespaces. -/

namespace Hydra.Controller.DurableQueue.PostgresEnrollment

open Hydra.Completion Hydra.Evaluator

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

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
    unless run.attempt.invocation == key.request && run.attempt.number == key.generation do
      return none
    return some (.evaluation scope run.request run.binding run.attempt)
  return (← PostgresRealizationRegistration.byKeyUsing read key).map Entry.realization

/-- Expand the retained producer or check the selection's report citation
using the same named placement decoder as admission. -/
public def Entry.offers (limits : Array ResourceReservation.Limit) : Entry → IO (Array Offer)
  | .evaluation _ _ binding attempt => placements (.named limits) binding (some attempt)
  | .realization intent => placements (.named limits) intent.evidence (intent := some intent)

/-- Compare worker and placement on the very alternative carrying the grant. -/
public def matchesOffer (offers : Array Offer) (id worker : String) (call : Call) : Bool :=
  hasExactOffer (offers.filter fun p => p.id == id && p.worker == worker) call

/-- Explicit headless placements may encode arbitrary attempts. Accept
only a first evaluation for the allocated invocation and generation. -/
public def evaluationWork (call : Call) : Except String RemoteEvaluationWork.Descriptor := do
  let work ← RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor
  unless 0 < call.key.request ∧ call.key.request ≤ lastEvaluation ∧
      call.key.generation = 0 ∧ call.request.expected = none ∧
      work.attempt.invocation = call.key.request ∧ work.attempt.number = call.key.generation do
    throw "expected the registered evaluation attempt"
  return work

/-- Successful interpretation fixes both components of the work attempt. -/
public theorem identified {call : Call} {work}
    (ok : evaluationWork call = .ok work) :
    RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor = .ok work ∧
    0 < call.key.request ∧ call.key.request ≤ lastEvaluation ∧
    call.key.generation = 0 ∧ call.request.expected = none ∧
    work.attempt.invocation = call.key.request ∧ work.attempt.number = call.key.generation := by
  unfold evaluationWork at ok
  cases parsed : RemoteEvaluationWork.NamedCapacity.interpret call.request.descriptor with
  | error _ => rw [parsed] at ok; contradiction
  | ok d =>
    rw [parsed] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    · cases ok; exact ⟨rfl, by assumption⟩
    · contradiction

private def compatible (expected : Entry) (call : Call) : Bool :=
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
    (id worker : String) (call : Call)
    (allocation : Option JobsetRunRegistry.Assignment := none) : IO Bool := do
  unless compatible expected call do return false
  unless (← lookup read call.key allocation) = some expected do return false
  unless matchesOffer (← expected.offers limits) id worker call do return false
  binding.verify
  return true

/-- Success requires the exact registration, one complete alternative
and both ordered rechecks. A different worker cannot supply the charges. -/
public theorem checked {read : String → IO String} {binding : RegistrationBinding}
    {limits : Array ResourceReservation.Limit} {expected : Entry}
    {id worker : String} {call : Call} {allocation : Option JobsetRunRegistry.Assignment}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : check read binding limits expected id worker call allocation s = .ok true t) :
    ∃ u offers v source w, lookup read call.key allocation s = .ok (some expected) u ∧
      expected.offers limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      binding.observe v = .ok source w ∧ binding.permitted source ∧
      binding.authorize w = .ok binding.expected t := by
  unfold check at ok
  split at ok
  case isFalse => cases ok
  obtain ⟨entry, u, found, rest⟩ := Hydra.EST.bind_ok.mp ok
  split at rest
  · subst entry
    obtain ⟨offers, v, decoded, rest⟩ := Hydra.EST.bind_ok.mp rest
    split at rest
    · rename_i same
      obtain ⟨⟨⟩, x, verified, done⟩ := Hydra.EST.bind_ok.mp rest
      cases done
      obtain ⟨source, w, observed, permitted, authorized⟩ := binding.verified verified
      simp only [matchesOffer, hasExactOffer, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Array.any_eq_true, beq_iff_eq] at same
      obtain ⟨initial, i, hi, ⟨op, who⟩, desc⟩ := same
      obtain ⟨member, accepted⟩ := Array.mem_filter.mp (Array.getElem_mem hi)
      simp only [Bool.and_eq_true, beq_iff_eq] at accepted
      exact ⟨u, offers, v, source, w, found, decoded, initial,
        ⟨_, member, accepted.1, accepted.2, op, who, desc⟩, observed, permitted, authorized⟩
    · cases rest
  · cases rest

/-- Follow the actual named realization check through its by-key read
and placement decoder. The same evidence supplies the accepted placement
and any independent producer comparison, before the ledger recheck. -/
public theorem checkedRealization {read binding limits intent id worker}
    {call : Call} {allocation} {s t}
    (ok : check read binding limits (.realization intent) id worker call allocation s = .ok true t) :
    ∃ u text json rows report,
      lookup read call.key allocation s = .ok (some (.realization intent)) u ∧
      String.fromUTF8? intent.evidence = some text ∧ Lean.Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok rows ∧
      RealizationEnrollment.citation json = .ok report ∧ RealizationEnrollment.Attributed json ∧
      call.request.expected = none ∧
      ∃ p ∈ RealizationEnrollment.filter intent report rows,
        p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor := by
  obtain ⟨u, offers, v, _, _, found, placed, fresh, ⟨p, member, name, who, op, claimant, exact⟩, _⟩ :=
    checked ok
  unfold Entry.offers placements at placed
  dsimp only at placed
  cases decoded : String.fromUTF8? intent.evidence <;> rw [decoded] at placed
  case' some text =>
    cases parsed : Lean.Json.parse text <;> simp only [parsed, Option.elim, bind, Except.bind] at placed
    case' ok json =>
      cases object : json.getObj? <;> simp only [object] at placed
      case' ok fields =>
        cases joint : (fields.contains "jointReport" ||
            (some intent).any (isJointSelection ·.origin.selection)) <;>
          simp only [joint, Bool.false_eq_true, ↓reduceIte] at placed
        case' true =>
          cases placed
          simp at member
        case' false =>
          cases choices : (Capacity.Mode.named limits).decodePlacements json <;>
            simp only [choices] at placed
          case' ok rows =>
            cases cited : RealizationEnrollment.citation json <;>
              simp only [cited, pure, Except.pure] at placed
            case' ok report =>
              cases placed
              exact ⟨u, text, json, rows, report, found, rfl, parsed, choices, cited,
                RealizationEnrollment.attributed cited, fresh, p, member, name, who, op, claimant, exact⟩
  all_goals
    obtain ⟨_, _, _, empty⟩ := Hydra.EST.bind_ok.mp placed
    cases empty
    simp at member

/-- A successful evaluation comparison binds the work to this registration
attempt even when the stored placement was supplied explicitly. -/
public theorem checkedEvaluation {read binding limits scope request producer attempt id worker}
    {call : Call} {allocation} {s t}
    (ok : check read binding limits (.evaluation scope request producer attempt) id worker call allocation s
      = .ok true t) :
    ∃ work, evaluationWork call = .ok work ∧ work.attempt = attempt := by
  unfold check at ok
  split at ok
  · rename_i valid
    simp only [compatible] at valid
    split at valid
    · exact ⟨_, by assumption, of_decide_eq_true valid⟩
    · contradiction
  · cases ok

end Hydra.Controller.DurableQueue.PostgresEnrollment
