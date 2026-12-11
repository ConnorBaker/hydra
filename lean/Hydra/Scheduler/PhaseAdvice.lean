module

public import Hydra.Scheduler.Snapshot

/-! A forecast may choose between placements for the work that the ordinary
planner would select. Forecast capacity belongs to this comparison. The
returned plan carries the original offers and is checked against the original
capacity. A reservation authority still adjudicates current requests. -/

namespace Hydra.Scheduler.PhaseAdvice

/-- A proposed comparison on one aligned time grid. The caller names its
machine, metric, and time dimensions distinctly from the hard resources,
and supplies predicted held load and offer charges in the same coordinates.
A missing charge vector means an unavailable comparison for that offer. -/
public structure Forecast where
  snapshotId : String
  dimensions : Array Snapshot.Resource
  charge : Snapshot.Request → Snapshot.Alternative → Option (Array Nat)

private def work (plan : Snapshot.Plan) : Array String :=
  plan.selected.map Snapshot.Selection.requestId

private def addForecast (forecast : Forecast) (request : Snapshot.Request) :
    Option Snapshot.Request := do
  let alternatives ← request.alternatives.mapM fun offer => do
    let estimated ← forecast.charge request offer
    if estimated.size != forecast.dimensions.size then none
    else some { offer with charges := offer.charges ++ estimated }
  return { request with alternatives }

private def originalOffer (snapshot : Snapshot) (selection : Snapshot.Selection) :
    Option Snapshot.Selection := do
  let request ← snapshot.requests.find? (·.id == selection.requestId)
  let offer ← request.alternatives.find? fun alternative =>
    alternative.id == selection.alternative.id && alternative.machine == selection.alternative.machine
  return ⟨request.id, request.kind, offer⟩

private def compare (snapshot : Snapshot) (baseline : Snapshot.Plan) (forecast : Forecast) :
    Option Snapshot.Plan := do
  guard (forecast.snapshotId == snapshot.id)
  let selected := work baseline
  let requests ← (snapshot.requests.filter fun request => selected.contains request.id)
    |>.mapM (addForecast forecast)
  let comparison : Snapshot :=
    { snapshot with resources := snapshot.resources ++ forecast.dimensions, requests }
  let proposed ← comparison.plan.toOption
  let selections ← proposed.selected.mapM (originalOffer snapshot)
  return ⟨snapshot.id, selections⟩

/-- Preserve the ordinary planner's ordered choice of work. When the supplied
forecast yields a fitting placement for all that work, check its original
offers against hard capacity. Otherwise use the ordinary plan. -/
public def plan (snapshot : Snapshot) (forecast : Forecast) : Except String Snapshot.Plan := do
  let baseline ← snapshot.plan
  let some advice := compare snapshot baseline forecast | return baseline
  if work advice != work baseline then return baseline
  match snapshot.validate advice with
  | .ok () => return advice
  | .error _ => return baseline

/-- Successful advice preserves the incumbent's ordered work identities and
passes the same hard validation as an ordinary plan. This reasoning uses no
assumption about the accuracy of the forecast. -/
public theorem plan_refines (snapshot : Snapshot) (forecast : Forecast)
    (incumbent result : Snapshot.Plan)
    (original : snapshot.plan = .ok incumbent) (planned : plan snapshot forecast = .ok result) :
    result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate result = .ok () := by
  have fallback := Snapshot.plan_valid snapshot incumbent original
  unfold plan at planned
  rw [original] at planned
  simp only [Bind.bind, Except.bind] at planned
  cases compared : compare snapshot incumbent forecast with
  | none =>
    simp [compared, Pure.pure, Except.pure] at planned
    subst result
    exact ⟨rfl, fallback⟩
  | some advice =>
    simp only [compared] at planned
    by_cases same : work advice = work incumbent
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at planned
      cases check : snapshot.validate advice with
      | error _ =>
        simp [check, Pure.pure, Except.pure] at planned
        subst result
        exact ⟨rfl, fallback⟩
      | ok ok =>
        cases ok
        simp [check, Pure.pure, Except.pure] at planned
        subst result
        exact ⟨same, check⟩
    · simp [same, Pure.pure, Except.pure] at planned
      subst result
      exact ⟨rfl, fallback⟩

end Hydra.Scheduler.PhaseAdvice
