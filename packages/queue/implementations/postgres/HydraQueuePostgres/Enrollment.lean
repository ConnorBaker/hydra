module

public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RequestRange
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import all HydraQueue.DurableQueue.RealizationEnrollment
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
public def lookup (read : String → IO String) (key : Key) : IO (Option Entry) := do
  if isEvaluationRequest key.request then
    let some (scope, run) ← PostgresJobsetRunRegistry.byInvocationUsing read key.request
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

/-- Check an independently retained entry and first grant, then recheck
the original registration and ledger authorization. The transaction reader
must guard the histories named by the binding. Both histories and the
authorization must stay fixed through any subsequent effect. This check
does not establish that the grant won or that a worker can start. -/
public def check (read : String → IO String) (binding : RegistrationBinding)
    (limits : Array ResourceReservation.Limit) (expected : Entry)
    (id worker : String) (call : Call) : IO Bool := do
  unless (← lookup read call.key) = some expected do return false
  unless matchesOffer (← expected.offers limits) id worker call do return false
  binding.verify
  return true

/-- Success requires the exact registration, one complete alternative
and both ordered rechecks. A different worker cannot supply the charges. -/
public theorem checked {read : String → IO String} {binding : RegistrationBinding}
    {limits : Array ResourceReservation.Limit} {expected : Entry}
    {id worker : String} {call : Call} {s t : ST.Internal.Void IO.RealWorld}
    (ok : check read binding limits expected id worker call s = .ok true t) :
    ∃ u offers v source w, lookup read call.key s = .ok (some expected) u ∧
      expected.offers limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = id ∧ p.worker = worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      binding.observe v = .ok source w ∧ binding.permitted source ∧
      binding.authorize w = .ok binding.expected t := by
  unfold check at ok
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

end Hydra.Controller.DurableQueue.PostgresEnrollment
