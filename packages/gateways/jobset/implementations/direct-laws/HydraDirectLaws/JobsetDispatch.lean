module

public import HydraDirect.JobsetDispatch
public import HydraPlacement.Snapshot
import all Init.System.ST
import all HydraDirect.JobsetDispatch

/-! The local pool observes only a machine, deferral or error, not a plan. -/

namespace Hydra.Controller.JobsetDispatch.Offers
open Hydra.Scheduler Snapshot

-- No schema diagnostic inspects charge values, only their width.
private theorem sameCheck (o : Offers) (cost : Fin o.resources.size → Vector Nat o.resources.size) :
    (o.encode cost).check = o.snapshot.check := by
  cases req : o.request.trimAscii.isEmpty <;> cases over : o.resources.find? (fun r => r.limit < r.held) <;>
    simp only [check, checkIndex, requireNames, snapshot, encode, List.foldlM_toArray, List.foldlM_nil,
      List.foldlM_cons, List.forIn_toArray, List.forIn_nil, List.forIn_cons, req, over, Array.size_map,
      Array.foldlM_map (w := rfl), Array.forIn_map, Vector.size_toArray, Std.HashMap.containsThenInsertIfNew_fst,
      Std.HashMap.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte, bind_pure, pure_bind, bind_assoc]
  all_goals split <;> simp only [map_bind, map_pure]

private theorem verified (s : Snapshot) :
    (do let p ← s.plan; s.validate p; return p.selected[0]?.map (·.alternative.machine)) =
      (fun p => p.selected[0]?.map (·.alternative.machine)) <$> s.planFast := by
  rw [← plan_eq_fast]
  cases h : s.plan with
  | error _ => rfl
  | ok p =>
    change (s.validate p >>= _) = _
    rw [s.plan_valid p h]
    rfl

/-- For every ordered offer array, including malformed observations, local choice
agrees exactly with planning and validating the full single-request snapshot. -/
public theorem firstFit_eq (o : Offers) : o.firstFit = (do
    let p ← o.snapshot.plan
    o.snapshot.validate p
    return p.selected[0]?.map (·.alternative.machine)) := by
  simp only [verified, firstFit, sameCheck, planFast]
  cases ok : o.snapshot.check with
  | error _ => rfl
  | ok _ =>
    let s := o.snapshot
    let loads : Loads s := Vector.ofFn fun i => s.resources[i].held
    have fits (i : Fin o.resources.size) : s.canPlace loads ⟨o.request, .realization,
          ⟨o.resources[i].name, o.resources[i].name, ((Vector.replicate o.resources.size 0).set i.val 1).toArray⟩⟩ =
        decide (o.resources[i].held < o.resources[i].limit) := by
      simp only [canPlace, loads, charge, limit, s, snapshot, encode, decide_eq_decide,
        Vector.getElem?_toArray, Vector.getElem?_eq_getElem (Fin.isLt _), Vector.getElem_ofFn,
        Vector.getElem_set, Vector.getElem_replicate, Option.getD_some, Fin.getElem_fin]
      constructor
      · intro h; simpa only [ite_true, Nat.lt_iff_add_one_le] using h i
      · intro h j
        split
        · next e => exact Fin.ext e ▸ h
        · exact s.checked_baseline ok j
    dsimp only [s, snapshot, encode] at fits
    change _ = _ <$> (Except.ok ⟨s.id, (s.requests.foldl (place s) (loads, #[])).2⟩ : Except String Plan)
    simp only [s, snapshot, encode, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil,
      place, pick, Array.find?_map, Function.comp_def, fits]
    cases o.eligible.find? (fun i => o.resources[i].held < o.resources[i].limit) <;> rfl

/-- The pool can substitute its local decision for consulting the built-in planner.
This equates the two pre-charge calls, not their concurrent reservation outcomes. -/
public theorem choose_eq (o : Offers) :
    o.choose none = o.choose (some (pure ∘ Snapshot.planFast)) := by
  rw [choose, choose, firstFit_eq, plan_eq_fast, validate_eq_fast]
  rfl

end Hydra.Controller.JobsetDispatch.Offers
