module

public import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueue.Planning.WorkerLocality.Roster

/-! Compare the pure selection and missing-path pricing inside a roster window
against the exhaustive reference and joint inventory for one accepted roster. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)

/-- Every accepted row is for this exact read and these ordered proposals. -/
public theorem accepted {q : Request} (r : Accepted q) :
    r.val.map Reply.item = q.items ∧ ∀ row ∈ r.val, row.scope = q.scope := by
  have h := r.property
  simp only [matchesRequest, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

variable {config : Config} {policy : Policy} {offers : Capture} {inc : PhaseAdvice.Incumbent offers.snapshot}
  {invocation cut : String} {q : Request}

/-- Preserve every captured coordinate including the resolved grant,
provisioned scope and the hard snapshot of these offers. -/
public theorem captured (made : request? config policy offers inc invocation cut = some q)
    (r : Accepted q) :
    q.scope = ⟨offers.snapshot, invocation, cut⟩ ∧
    ∀ row ∈ r.val, row.scope = q.scope ∧ ∃ t : Target offers policy,
      row.item = item t ∧ destination offers t.choice =
        (row.item.grant.request.claimant, row.item.root) := by
  obtain ⟨order, scope⟩ := accepted r
  simp only [request?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨_, _, _, _, batch, _, _, _, rfl⟩ := made
  refine ⟨rfl, ?_⟩
  intro row hr
  have mem := Array.mem_map_of_mem (f := Reply.item) hr
  rw [order] at mem
  obtain ⟨t, _, eq⟩ := Array.mem_map.mp mem
  refine ⟨scope row hr, t, eq.symm, ?_⟩
  rw [← eq, Grouped.destination_target, t.claimant]
  rfl

/-- The roster comparison passed its realization, offer and product guards. -/
public def preflight (s : Snapshot) (inc : Snapshot.Plan) (limit budget : Nat) : Prop :=
  (choices s inc limit budget).isSome

variable (rows : Accepted q)

/-- Run the two pure stages of the comparison on the accepted request's snapshot.
The surrounding window may still refuse the result. -/
public def selectPlan (inc : Snapshot.Plan) (limit budget : Nat) : Option Snapshot.Plan := do
  let groups ← choices q.scope.snapshot inc limit budget
  chooseWith rows groups inc fun s p => (s.validate p).isOk

-- Every combination inherits its request order from the incumbent and each full
-- alternative from the corresponding request. This does not require a valid plan.
private theorem exact_groups {s : Snapshot} {inc : Plan} {groups : Choices} {limit budget : Nat}
    (done : choices s inc limit budget = some groups) : ∀ xs ∈ groups.mapM id,
    xs.map Selection.requestId = inc.selected.toList.map Selection.requestId ∧
    ∀ x ∈ xs, ∃ r ∈ s.requests.toList,
      r.id = x.requestId ∧ r.kind = x.kind ∧ x.alternative ∈ r.alternatives.toList := by
  simp only [choices, requestLookup, Array.lookupByKey_eq, ← Array.foldlM_toList, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at done
  obtain ⟨_, _, ⟨n, p, acc⟩, ok, rfl⟩ := done
  generalize inc.selected.toList = ys at ok ⊢
  induction ys using List.reverseRecOn generalizing n p acc with
  | nil => cases ok; exact List.forall_mem_singleton.mpr ⟨rfl, by simp⟩
  | append_singleton ys y ih =>
    simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure] at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ok
    obtain ⟨⟨_, _, _⟩, prior, r, found, _, _, _, _, eq⟩ := ok
    cases eq
    simp only [List.reverse_cons, List.mapM_append, List.mapM_cons, List.mapM_nil, List.bind_eq_flatMap,
      List.pure_def, List.forall_mem_flatMap, List.forall_mem_singleton, List.forall_mem_map, id_eq]
    intro _ picked _ offered
    obtain ⟨ids, prefixOffers⟩ := ih _ _ _ prior _ picked
    have same : r.id = y.requestId := by simpa only [beq_iff_eq] using Array.find?_some found
    have source := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    rw [List.map_append, List.map_append, ids, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨by simp only [List.map_singleton, same], prefixOffers, r, source, rfl, rfl, offered⟩

-- A successful read alone does not check the snapshot. The validated incumbent supplies
-- its schema and distinct work; only the combinations from these groups inherit both.
private theorem selectPlan_eq_bounded {inc : Plan} {groups : Choices} {limit budget : Nat}
    (valid : q.scope.snapshot.validate inc = .ok ())
    (built : choices q.scope.snapshot inc limit budget = some groups) :
    selectPlan rows inc limit budget = chooseWith rows groups inc (fun s p => s.bounded p.selected) := by
  obtain ⟨schema, _, unique, _⟩ := (validate_iff_constraints ..).mp valid
  simp only [selectPlan, built, Option.bind_eq_bind, Option.bind_some]
  unfold chooseWith; dsimp only
  congr 1; funext cost; congr 1
  simp only [← forIn'_eq_forIn]
  apply List.forIn'_congr rfl rfl
  intro xs mem _
  obtain ⟨ids, offered⟩ := exact_groups built xs mem
  have isOk (x : Except String Unit) : x.isOk = true ↔ x = .ok () := by
    cases x <;> simp only [Except.isOk, Except.toBool, Bool.false_eq_true, reduceCtorEq]
  simp only [isOk, validate_iff_constraints, schema, ids, unique, eq_true offered, true_and]

end Hydra.Controller.Planning.WorkerLocality.Roster
