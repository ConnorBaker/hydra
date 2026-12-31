module

public import HydraPlanning.Planning
import all HydraPlanning.Planning
public import HydraFoundationProof.WP

/-! Relate a planner invocation to the exact local grant calls recovered
from the same capture. A planner need only supply an admissible plan. -/

namespace Hydra.Controller.Planning

open Hydra.Scheduler
open Hydra.GrantProposal (Call)
open Hydra.WP

variable {OperationId Claimant Descriptor PlannerError : Type}

private theorem inv_spec {offers : Offers OperationId Claimant Descriptor}
    {planner : Snapshot → IO (Except PlannerError Snapshot.Plan)}
    {refiner : Option (OfferedRefinement OperationId Claimant Descriptor)}
    {first t : World} {plan : Snapshot.Plan} {effect : Option PhaseAdvice.Effect}
    (invoked : invoke offers planner refiner first = .ok (.ok (plan, effect)) t) :
    ∃ incumbent u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧
      match refiner with
      | none => plan = incumbent
      | some compare =>
          ∃ advice t', compare offers incumbent u = .ok advice t' ∧
          advice.result.1 = plan := by
  simp only [invoke, ExceptT.bind_throw, pure_bind, ExceptT.run_bind_lift] at invoked
  obtain ⟨(_ | incumbent), _, planned, step⟩ := EIO.bind_ok invoked
  · cases (EIO.pure_ok step).1
  refine ⟨incumbent, _, planned, ?_⟩
  cases valid : offers.snapshot.validate incumbent <;> simp only [valid] at step
  · cases (EIO.pure_ok step).1
  cases refiner <;> simp only [ExceptT.bind_ok_iff, ExceptT.run_pure, EIO.pure_ok_iff,
    Except.ok.injEq] at step
  · exact ⟨rfl, (Prod.mk.inj step.1).1.symm⟩
  · obtain ⟨_, _, compared, answer, _⟩ := step
    exact ⟨rfl, _, _, ExceptT.lift_ok_iff.mp compared, congrArg Prod.fst answer⟩

/-- Each hard offer in reply order retained its original local call. -/
@[expose] public def Bound (offers : Offers OperationId Claimant Descriptor) (result : Snapshot.Plan)
    (calls : Array (Call OperationId Claimant Descriptor)) : Prop :=
  List.Forall₂ (fun choice call =>
    (offers.callFor choice.requestId choice.alternative.id).map Subtype.val = some call)
    result.selected.toList calls.toList

variable {planner : Snapshot → IO (Except PlannerError Snapshot.Plan)}
  {offers : Offers OperationId Claimant Descriptor} {result : Snapshot.Plan} {s : World}
  {id : String} {resources : Array Snapshot.Resource}
  {requests : Array (OfferedRequest OperationId Claimant Descriptor)}
  {watch : Option (Observer OperationId Claimant Descriptor PlannerError)}
  {refiner : Option (OfferedRefinement OperationId Claimant Descriptor)}
  {calls : Array (Call OperationId Claimant Descriptor)}

/-- Each returned generation is the one named by the selected work. -/
public theorem Bound.keys (bound : Bound offers result calls) :
    calls.map (fun call => requestId call.key) = result.selected.map Snapshot.Selection.requestId := by
  rw [← Array.toList_inj, Array.toList_map, Array.toList_map, eq_comm, ← List.forall₂_eq_eq_eq]
  refine List.rel_map (fun _ _ found => ?_) bound
  obtain ⟨captured, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact captured.property.symm

/-- Successful interpretation preserves the planner's ordered work. The
incumbent and final selection both fit the captured offers. A refinement
uses precisely that capture and incumbent. The local bindings need not be
recoverable from the public snapshot. -/
public theorem candidates_bound
    (ok : (candidates offers planner watch refiner s).val = .ok calls) :
    let first := if watch.isSome then (IO.monoMsNow s).state else s
    ∃ incumbent result u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧
      offers.snapshot.validate result = .ok () ∧ Bound offers result calls ∧
      result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      match refiner with
      | none => result = incumbent
      | some compare => ∃ advice t, compare offers incumbent u = .ok advice t ∧
          advice.result.1 = result := by
  intro first
  -- Keep the initial clock read. The observer runs after the calls have been bound.
  have interpreted : Array.map BoundSelection.call <$> (do
      let (plan, _) ← ((invoke offers planner refiner).toBaseIO first).val.mapError Error.plannerIO >>= id
      plan.selected.mapM (bindSelection offers)) = .ok calls := by
    cases watch <;> simp only [candidates, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ↓reduceIte, BaseIO.bind_eq, BaseIO.pure_eq, first] at ok ⊢ <;> exact ok
  simp only [Array.mapM_eq_mapM_toList, Except.map_ok_iff, ↓Except.mapError_bind_ok,
    Except.bind_ok_iff, Prod.exists, id_eq, exists_eq_right] at interpreted
  obtain ⟨_, ⟨plan, _, invoked, rows, bindings, rfl⟩, rfl⟩ := interpreted
  have bound : Bound offers plan (rows.toArray.map BoundSelection.call) := by
    unfold Bound
    rw [Array.toList_map, List.toList_toArray, List.forall₂_map_right_iff]
    refine List.Forall₂.imp (fun _ _ found => ?_) (List.mapM_eq_ok_iff_forall₂.mp bindings)
    unfold bindSelection at found
    split at found <;> cases found
    next eq => rw [eq]; rfl
  obtain ⟨_, _, solved, valid, refined⟩ := inv_spec (EIO.toBaseIO_ok invoked rfl)
  cases refiner
  · cases refined
    exact ⟨_, _, _, solved, valid, valid, bound, rfl, rfl⟩
  · obtain ⟨advice, _, compared, rfl⟩ := refined
    have h := advice.result_refines valid
    exact ⟨_, _, _, solved, valid, h.2, bound, h.1, advice, _, compared, rfl⟩

set_option experimental.vcgen true in
/-- Each call came from the original requests of this capture, not just a matching snapshot. -/
public theorem candidates_mem {call : Call OperationId Claimant Descriptor}
    (captured : Offers.capture id resources requests = .ok offers)
    (ok : (candidates offers planner watch refiner s).val = .ok calls) (mem : call ∈ calls) :
    ∃ work ∈ requests, ∃ offer ∈ work.alternatives, offer.call = call := by
  let inv (b : Bindings OperationId Claimant Descriptor) :=
    ∀ k, (b.get? k).map Subtype.val = some call →
      ∃ work ∈ requests, ∃ offer ∈ work.alternatives, offer.call = call
  suffices inv offers.bindings by
    obtain ⟨_, _, _, _, _, _, bound, _⟩ := candidates_bound ok
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp (Array.mem_toList_iff.mpr mem)
    obtain ⟨len, step⟩ := List.forall₂_iff_get.mp bound
    exact this (_, _) (step i (len.symm ▸ hi) hi)
  apply of_except_ok captured
  simp only [Offers.capture, Std.DHashMap.containsThenInsert_fst, Std.DHashMap.containsThenInsert_snd]
  vcgen invariants
    · fun _ _ => inv
    · fun _ _ => inv
  case vc1 =>
    intro k
    rw [Std.DHashMap.get?_empty]
    exact nofun
  case vc2 done => exact done ▸ ‹inv _›
  case vc3 ih _ =>
    intro k found
    rw [Std.DHashMap.get?_insert] at found
    split at found
    next eq =>
      cases eq_of_beq eq
      refine ⟨_, ?_, _, ?_, Option.some.inj found⟩ <;>
        rw [← Std.Internal.LawfulMemForInId.mem_toList_iff, List.mem_iff_append] <;>
        exact ⟨_, _, by assumption⟩
    · exact ih _ found

end Hydra.Controller.Planning
