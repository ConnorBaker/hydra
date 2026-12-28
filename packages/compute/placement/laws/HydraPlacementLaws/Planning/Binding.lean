module

public import HydraPlanning.Planning
import all HydraPlanning.Planning
public import HydraFoundationProof.WP

/-! Relate a planner invocation to the exact local grant calls recovered
from the same capture. A planner need only supply an admissible plan. -/

namespace Hydra.Controller.Planning

open Hydra.Scheduler
open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP
open scoped Hydra.WP

local notation "Token" => World

variable {OperationId Claimant Descriptor PlannerError : Type}
  {planner : Snapshot → IO (Except PlannerError Snapshot.Plan)}
  {offers : Offers OperationId Claimant Descriptor} {result : Snapshot.Plan} {s : Token}

section
set_option experimental.vcgen true

private theorem inv_spec {PlannerError : Type}
    {offers : Offers OperationId Claimant Descriptor}
    {planner : Snapshot → IO (Except PlannerError Snapshot.Plan)}
    {refiner : Option (OfferedRefinement OperationId Claimant Descriptor)}
    {first t : Token} {plan : Snapshot.Plan} {effect : Option PhaseAdvice.Effect}
    (invoked : invoke offers planner refiner first = .ok (.ok (plan, effect)) t) :
    ∃ incumbent u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧
      match refiner with
      | none => plan = incumbent
      | some compare =>
          ∃ advice t', compare offers incumbent u = .ok advice t' ∧
          advice.result.1 = plan := by
  apply Triple.of_ExceptT_ok invoked
  unfold invoke
  vcgen
  all_goals
    subst_vars
    refine ⟨_, _, ExceptT.lift_ok_iff.mp ‹(ExceptT.lift (planner offers.snapshot)).run _ = _›, ?_, ?_⟩
    · cases hv : offers.snapshot.validate _ with
      | ok => rfl
      | error e => exact absurd hv (‹∀ reason : String, _ = Except.error reason → False› e)
  · exact (congrArg Prod.fst ‹(_, none) = (plan, effect)›).symm
  · exact ⟨_, _, ‹_ = EST.Out.ok _ _›, congrArg Prod.fst ‹_ = (plan, effect)›⟩

/-- Each hard offer in reply order retained its original local call. -/
@[expose] public def Bound (offers : Offers OperationId Claimant Descriptor) (result : Snapshot.Plan)
    (calls : Array (Call OperationId Claimant Descriptor)) : Prop :=
  List.Forall₂ (fun choice call =>
    (offers.callFor choice.requestId choice.alternative.id).map Subtype.val = some call)
    result.selected.toList calls.toList

/-- Each returned generation is the one named by the selected work. -/
public theorem Bound.keys {calls : Array (Call OperationId Claimant Descriptor)}
    (bound : Bound offers result calls) :
    calls.map (fun call => requestId call.key) = result.selected.map Snapshot.Selection.requestId := by
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_map]
  unfold Bound at bound
  generalize result.selected.toList = selections, calls.toList = batch at *
  induction bound with
  | nil => rfl
  | @cons choice call _ _ found _ ih =>
    obtain ⟨captured, _, rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [List.map_cons, captured.property, ih]

/-- Successful interpretation preserves the planner's ordered work. The
incumbent and final selection both fit the captured offers. A refinement
uses precisely that capture and incumbent. The local bindings need not be
recoverable from the public snapshot. -/
public theorem candidates_bound {watch : Option (Observer OperationId Claimant Descriptor PlannerError)}
    {refiner : Option (OfferedRefinement OperationId Claimant Descriptor)}
    {calls : Array (Call OperationId Claimant Descriptor)}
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
  cases hcand : candidates offers planner watch refiner s with
  | mk res outState =>
    rw [hcand] at ok
    dsimp only at ok
    subst res
    have hstep : ∃ reply t,
        invoke offers planner refiner first = .ok reply t ∧
        (reply.bind fun (plan, _) => plan.selected.mapM (bindSelection offers)).map (·.map BoundSelection.call) = .ok calls := by
      apply Triple.of_BaseIO hcand
      unfold candidates
      clear ok
      vcgen
      all_goals subst_vars
      all_goals
        try
          dsimp only [reply, interpreted, Bind.bind, Except.bind, Except.mapError, Except.map] at *
          cases ‹_ = Except.ok calls›
      all_goals
        dsimp only [first]
        split <;> first
          | contradiction
          | ((try rw [‹IO.monoMsNow _ = _›]);
             exact ⟨_, _, ‹invoke offers planner refiner _ = EST.Out.ok _ _›,
               by simpa [Except.mapError, Except.bind, Bind.bind, Except.map] using ‹_ = Except.ok calls›⟩)
    obtain ⟨reply, t, invoked, got⟩ := hstep
    obtain (_ | ⟨plan, effect⟩) := reply <;> simp only [Except.bind, Except.map] at got
    · contradiction
    obtain ⟨incumbent, u, solved, valid, refined⟩ := inv_spec invoked
    cases mapped : plan.selected.toList.mapM (bindSelection (PlannerError := PlannerError) offers) with
    | error => simp [Array.mapM_eq_mapM_toList, mapped] at got
    | ok rows =>
      simp only [Array.mapM_eq_mapM_toList, mapped] at got
      cases got
      have bound : Bound offers plan (rows.toArray.map BoundSelection.call) := by
        unfold Bound
        rw [Array.toList_map, List.toList_toArray, List.forall₂_map_right_iff]
        refine List.Forall₂.imp (fun sel item found => ?_) (List.mapM_eq_ok_iff_forall₂.mp mapped)
        unfold bindSelection at found
        split at found <;> cases found; simp_all
      cases refiner with
      | none =>
        simp only at refined
        subst plan
        exact ⟨_, _, _, solved, valid, valid, bound, rfl, rfl⟩
      | some compare =>
        obtain ⟨advice, t', compared, rfl⟩ := refined
        have h := advice.result_refines valid
        exact ⟨_, _, _, solved, valid, h.2, bound, h.1, advice, _, compared, rfl⟩

end

end Hydra.Controller.Planning
