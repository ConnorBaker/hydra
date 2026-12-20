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

local notation "Token" => World

variable {OperationId Claimant Descriptor PlannerError : Type}
  {planner : Snapshot → IO (Except PlannerError Snapshot.Plan)}
  {offers : Offers OperationId Claimant Descriptor} {result : Snapshot.Plan} {s : Token}

private def bindSelection {PlannerError : Type}
    (offers : Offers OperationId Claimant Descriptor) (choice : Snapshot.Selection) :
    Except (Error PlannerError) (BoundSelection OperationId Claimant Descriptor) :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => .error (.missingBinding choice.requestId choice.alternative.id)
  | some call => .ok ⟨choice, call.val, call.property⟩

private def recover {PlannerError : Type} (offers : Offers OperationId Claimant Descriptor)
    (reply : Except IO.Error (Except (Error PlannerError) (Snapshot.Plan × Option PhaseAdvice.Effect))) :
    Except (Error PlannerError) (Array (Call OperationId Claimant Descriptor)) :=
  let interpreted : Except (Error PlannerError) (Array (BoundSelection OperationId Claimant Descriptor)) := do
    let (plan, _) ← (reply.mapError Error.plannerIO).bind id
    (offers.snapshot.validate plan).mapError .invalidPlan
    plan.selected.mapM (bindSelection offers)
  interpreted.map (·.map BoundSelection.call)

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
      match refiner with
      | none => plan = incumbent
      | some compare => offers.snapshot.validate incumbent = .ok () ∧
          ∃ advice t', compare offers incumbent u = .ok advice t' ∧
          advice.result.1 = plan := by
  unfold invoke at invoked
  obtain ⟨ans, u, hreq, hrest⟩ := Hydra.WP.ExceptT.bind_ok invoked
  have hplan := Hydra.WP.ExceptT.lift_ok_iff.mp hreq
  cases ans with
  | error cause =>
    obtain ⟨_, _, hthrow, _⟩ := Hydra.WP.ExceptT.bind_ok hrest
    change (pure (Except.error _) : IO _) u = _ at hthrow
    cases (EIO.pure_ok hthrow).1
  | ok val =>
    obtain ⟨incumbent, u1, hval, hrest⟩ := Hydra.WP.ExceptT.bind_ok hrest
    obtain ⟨hinc, rfl⟩ := EIO.pure_ok hval
    cases hinc
    cases refiner with
    | none =>
      obtain ⟨hpair, rfl⟩ := EIO.pure_ok hrest
      cases hpair
      exact ⟨_, u, hplan, rfl⟩
    | some compare =>
      dsimp only at hrest
      cases hcheck : offers.snapshot.validate _ with
      | error reason =>
        rw [hcheck] at hrest
        obtain ⟨_, _, hthrow, _⟩ := Hydra.WP.ExceptT.bind_ok hrest
        change (pure (Except.error _) : IO _) u = _ at hthrow
        cases (EIO.pure_ok hthrow).1
      | ok _ =>
        rw [hcheck] at hrest
        dsimp only at hrest
        obtain ⟨advice, t', hcmp, hret⟩ := Hydra.WP.ExceptT.bind_ok hrest
        obtain ⟨hres, rfl⟩ := EIO.pure_ok hret
        have hcmp' := Hydra.WP.ExceptT.lift_ok_iff.mp hcmp
        exact ⟨_, u, hplan, hcheck, advice, t', hcmp', congrArg Prod.fst (Except.ok.inj hres)⟩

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

private theorem recovered {PlannerError : Type} {effect : Option PhaseAdvice.Effect}
    {calls : Array (Call OperationId Claimant Descriptor)}
    (ok : recover (PlannerError := PlannerError) offers (.ok (.ok (result, effect))) = .ok calls) :
    offers.snapshot.validate result = .ok () ∧ Bound offers result calls := by
  unfold recover at ok
  cases valid : offers.snapshot.validate result with
  | error => simp [valid, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
  | ok =>
    refine ⟨rfl, ?_⟩
    cases bound : result.selected.mapM (bindSelection (PlannerError := PlannerError) offers) with
    | error => simp [valid, bound, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
    | ok rows =>
      simp [valid, bound, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
      subst calls
      rw [Array.mapM_eq_mapM_toList] at bound
      cases mapped : result.selected.toList.mapM (bindSelection (PlannerError := PlannerError) offers) <;>
        rw [mapped] at bound <;> cases bound
      unfold Bound
      rw [Array.toList_map, List.toList_toArray, List.forall₂_map_right_iff]
      refine List.Forall₂.imp ?_ (List.mapM_eq_ok_iff_forall₂.mp mapped)
      intro sel item found
      unfold bindSelection at found
      split at found
      · cases found
      · rename_i target got
        cases found
        simp [got]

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
        recover offers (.ok reply) = .ok calls := by
      apply Triple.of_BaseIO hcand
      unfold candidates
      cases watch with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        vcgen
        · exact ⟨_, _, by assumption, by assumption⟩
        · simp_all [Except.mapError, Except.bind, Bind.bind, Except.map]
      | some observer =>
        simp only [Option.isSome_some, ↓reduceIte]
        vcgen
        · cases hm : IO.monoMsNow s with
          | mk _ u =>
            dsimp only [first]
            rw [hm]
            dsimp only
            simp_all only [ST.Out.mk.injEq]
            exact ⟨_, _, by assumption, by assumption⟩
        · simp_all [Except.mapError, Except.bind, Bind.bind, Except.map]
    obtain ⟨reply, t, invoked, got⟩ := hstep
    cases reply with
    | error =>
      exfalso
      simp [recover, Except.mapError, Except.bind, Bind.bind, Except.map] at got
    | ok pair =>
      obtain ⟨plan, effect⟩ := pair
      obtain ⟨checked, bound⟩ := recovered (PlannerError := PlannerError)
        (result := plan) (effect := effect) got
      obtain ⟨incumbent, u, solved, hrel⟩ := inv_spec invoked
      cases refiner with
      | none =>
        simp only at hrel
        subst hrel
        exact ⟨_, _, _, solved, checked, checked, bound, rfl, rfl⟩
      | some compare =>
        obtain ⟨valid, advice, t', compared, samePlan⟩ := hrel
        refine ⟨_, _, _, solved, valid, checked, bound, ?_, advice, _, compared, samePlan⟩
        rw [← samePlan]
        exact (advice.result_refines valid).1

end

/-- A recovered batch uses each public request generation at most once.
Its ordered IDs may omit and reorder requests from the capture. -/
public theorem candidates_subperm {watch : Option (Observer OperationId Claimant Descriptor PlannerError)}
    {refiner : Option (OfferedRefinement OperationId Claimant Descriptor)}
    {calls : Array (Call OperationId Claimant Descriptor)}
    (ok : (candidates offers planner watch refiner s).val = .ok calls) :
    let ids := calls.toList.map fun call => requestId call.key
    ids.Nodup ∧ ids.Subperm (offers.snapshot.requests.toList.map Snapshot.Request.id) := by
  obtain ⟨_, plan, _, _, _, checked, bound, _⟩ := candidates_bound ok
  obtain ⟨_, unique, offered⟩ := offers.snapshot.validate_selections plan checked
  have keys := congrArg Array.toList bound.keys
  rw [Array.toList_map, Array.toList_map] at keys
  dsimp only
  rw [keys]
  refine ⟨unique, List.subperm_of_subset unique ?_⟩
  intro id present
  obtain ⟨choice, selected, rfl⟩ := List.mem_map.mp present
  obtain ⟨request, listed, same, _⟩ := offered choice selected
  exact List.mem_map.mpr ⟨request, listed, same⟩

/-- Compare successful candidate batches on the same public snapshot.
If one covers every request by count, a smaller batch omits the generation
of a concrete call in the full batch. Tied full batches may choose different
alternatives and use different private bindings. -/
public theorem compare_full_candidates
    {other : Offers OperationId Claimant Descriptor}
    {alternative : Snapshot → IO (Except PlannerError Snapshot.Plan)}
    {watch watch' : Option (Observer OperationId Claimant Descriptor PlannerError)}
    {refiner refiner' : Option (OfferedRefinement OperationId Claimant Descriptor)}
    {calls full : Array (Call OperationId Claimant Descriptor)} {t : Token}
    (same : offers.snapshot = other.snapshot)
    (first : (candidates offers planner watch refiner s).val = .ok calls)
    (second : (candidates other alternative watch' refiner' t).val = .ok full)
    (all : full.size = other.snapshot.requests.size) :
    let ids := calls.toList.map fun call => requestId call.key
    let complete := full.toList.map fun call => requestId call.key
    ids.Subperm complete ∧
    (calls.size = full.size → ids.Perm complete) ∧
    (calls.size < full.size → ∃ call ∈ full.toList,
      requestId call.key ∉ ids ∧ requestId call.key ∈ offers.snapshot.requests.toList.map Snapshot.Request.id) := by
  intro ids complete
  obtain ⟨_, subset⟩ := candidates_subperm first
  obtain ⟨unique, covers⟩ := candidates_subperm second
  rw [same] at subset ⊢
  have perm := covers.perm_of_length_le (by simp [all])
  have included : ids.Subperm complete := subset.trans perm.symm.subperm
  refine ⟨included, fun equal => included.perm_of_length_le (by simp [ids, complete, equal]), ?_⟩
  intro fewer
  by_contra missing
  have sub : complete ⊆ ids := by
    intro id found
    have offered := covers.subset found
    obtain ⟨call, member, rfl⟩ := List.mem_map.mp found
    by_contra absent
    exact missing ⟨call, member, absent, offered⟩
  exact Nat.not_le_of_lt fewer (by simpa [ids, complete] using unique.length_le_of_subset sub)

end Hydra.Controller.Planning
