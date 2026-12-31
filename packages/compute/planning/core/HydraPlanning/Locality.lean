module

public import HydraPlanning.PhaseAdvice

/-! Compare transfer estimates for the same ordered work. The caller owns
the observations and decides how to attribute shared inputs to offers.
The additive estimate does not measure the bytes actually transferred. -/

namespace Hydra.Scheduler.Locality

open PhaseAdvice

/-- Expected transfer bytes for the exact offered work and destination.
Unknown differs from a known zero. -/
public abbrev Estimate := Snapshot.Selection → Option Nat

/-- Sum the supplied estimates only when every selection has one. -/
public def total (estimate : Estimate) (plan : Snapshot.Plan) : Option Nat :=
  plan.selected.foldlM (fun count selected => do return count + (← estimate selected)) 0

/-- Ask the same planner for a complete placement costing strictly less.
Projection also requires estimates on the alternatives the incumbent skipped.
A collision with an existing resource name invalidates the comparison. -/
public def forecast (estimate : Estimate) (incumbent : Snapshot.Plan) : Option Forecast := do
  let some (bytes + 1) := total estimate incumbent | none
  return {
    snapshotId := incumbent.snapshotId
    dimensions := #[⟨"transferBytes", bytes, 0⟩]
    charge := fun request offer => do
      return #[← estimate ⟨request.id, request.kind, offer⟩] }

/-- Check the reported costs on the restored original offers. Keep the
underlying effect when a comparison failed or did not change anything. -/
public def prefer {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Estimate) (candidate : Advice snapshot incumbent) : Advice snapshot incumbent :=
  let (plan, effect) := candidate.result
  if effect = some .changed then
    match total estimate incumbent, total estimate plan with
    | some before, some after => if after < before then candidate else .unavailable
    | _, _ => .unavailable
  else candidate

/-- A strict-price veto can only remove a change, never introduce one. -/
public theorem prefer_changed {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    {estimate : Estimate} {candidate : Advice snapshot incumbent}
    (changed : (prefer estimate candidate).result.1 ≠ incumbent) :
    candidate.result.1 ≠ incumbent := by
  unfold prefer at changed
  dsimp only at changed
  split at changed
  · exact candidate.changed_iff.mp ‹_›
  · exact changed

/-- The returned plan keeps the original work in order and passes the
original hard check. Every changed placement strictly lowers the summed
estimate on those offers, even when the planner is untrusted. -/
public theorem prefer_spec {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Estimate) (candidate : Advice snapshot incumbent)
    (valid : snapshot.validate incumbent = .ok ()) :
    let result := (prefer estimate candidate).result.1
    result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
    snapshot.validate result = .ok () ∧
    (result ≠ incumbent → ∃ before after,
      total estimate incumbent = some before ∧ total estimate result = some after ∧ after < before) := by
  have hard := (prefer estimate candidate).result_refines valid
  refine ⟨hard.1, hard.2, ?_⟩
  unfold prefer
  dsimp only
  split
  · split
    · split
      · exact fun _ => ⟨_, _, by assumption, by assumption, by assumption⟩
      · simp [Advice.unavailable_plan]
    · simp [Advice.unavailable_plan]
  · rename_i unchanged
    exact fun changed => False.elim (unchanged (candidate.changed_iff.mpr changed))

end Hydra.Scheduler.Locality
