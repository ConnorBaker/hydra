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

private def project (snapshot : Snapshot) (incumbent : Snapshot.Plan) (forecast : Forecast) :
    Option Snapshot := do
  guard (forecast.snapshotId == snapshot.id)
  guard (!incumbent.selected.isEmpty && !forecast.dimensions.isEmpty)
  -- An external planner may select work in a different order from the input.
  let requests ← incumbent.selected.mapM fun selection => do
    let request ← snapshot.requests.find? (·.id == selection.requestId)
    addForecast forecast request
  let projection : Snapshot :=
    ⟨snapshot.id ++ "/forecast", snapshot.resources ++ forecast.dimensions, requests⟩
  -- Check the projected schema before sending it to a planner.
  let () ← (projection.validate ⟨projection.id, #[]⟩).toOption
  return projection

/-- An independently validated incumbent and an optional comparison for
exactly its selected work. -/
public structure Comparison where
  private mk ::
  /-- The original hard-capacity observation. -/
  snapshot : Snapshot
  /-- The caller's chosen plan, including the order of work. -/
  incumbent : Snapshot.Plan
  /-- The optional second input to the caller's planner. -/
  projection : Option Snapshot
  /-- Even if the second planner call fails, the incumbent is admissible. -/
  valid : snapshot.validate incumbent = .ok ()
  private projected : ∃ forecast, projection = project snapshot incumbent forecast

/-- Validate any planner's original result. If comparison is unavailable,
the caller can skip the second call and pass `none` to `finish`. -/
public def prepare (snapshot : Snapshot) (incumbent : Snapshot.Plan) (forecast : Forecast) :
    Except String Comparison :=
  match h : snapshot.validate incumbent with
  | .error reason => .error reason
  | .ok () => .ok ⟨snapshot, incumbent, project snapshot incumbent forecast, h, ⟨forecast, rfl⟩⟩

private def restore (comparison : Comparison) (reply : Option Snapshot.Plan) :
    Option Snapshot.Plan := do
  let projection ← comparison.projection
  let proposed ← reply
  -- Validate before restoring hard charges so malformed offers are not repaired.
  let () ← (projection.validate proposed).toOption
  let selections ← proposed.selected.mapM (originalOffer comparison.snapshot)
  return ⟨comparison.snapshot.id, selections⟩

/-- Interpret a second planner reply solely as placement advice. Missing,
invalid or partial replies leave the original incumbent unchanged. -/
public def finish (comparison : Comparison) (reply : Option Snapshot.Plan) : Snapshot.Plan :=
  match restore comparison reply with
  | none => comparison.incumbent
  | some advice =>
    if work advice = work comparison.incumbent then
      match comparison.snapshot.validate advice with
      | .ok () => advice
      | .error _ => comparison.incumbent
    else comparison.incumbent

/-- Any reply preserves the original ordered work and passes hard validation.
No correctness or availability assumption is made about the second planner. -/
public theorem finish_refines (comparison : Comparison) (reply : Option Snapshot.Plan) :
    (finish comparison reply).selected.map Snapshot.Selection.requestId =
        comparison.incumbent.selected.map Snapshot.Selection.requestId ∧
      comparison.snapshot.validate (finish comparison reply) = .ok () := by
  have fallback : work comparison.incumbent = work comparison.incumbent ∧
      comparison.snapshot.validate comparison.incumbent = .ok () := ⟨rfl, comparison.valid⟩
  unfold finish
  split
  · exact fallback
  split
  · rename_i same
    split
    · exact ⟨same, by assumption⟩
    · exact fallback
  · exact fallback

/-- Losing the comparison reply leaves the exact original placement intact. -/
public theorem finish_none (comparison : Comparison) :
    finish comparison none = comparison.incumbent := by
  cases projected : comparison.projection <;> simp [finish, restore, projected]

/-- An unavailable forecast cannot change the plan even if the caller
supplies an unsolicited reply. -/
public theorem finish_unavailable (comparison : Comparison) (reply : Option Snapshot.Plan)
    (unavailable : comparison.projection = none) :
    finish comparison reply = comparison.incumbent := by
  simp [finish, restore, unavailable]

/-- If the projected validator rejects the answer, restoring the hard charges
cannot turn it into accepted advice. -/
public theorem finish_rejected (comparison : Comparison) (projection : Snapshot)
    (reply : Snapshot.Plan) (reason : String)
    (projected : comparison.projection = some projection)
    (rejected : projection.validate reply = .error reason) :
    finish comparison (some reply) = comparison.incumbent := by
  simp [finish, restore, projected, rejected, Except.toOption]

/-- The comparison contract in terms of the input observation and the
planner's actual first answer. The second answer may come from any source. -/
public theorem prepare_finish_refines (snapshot : Snapshot) (incumbent : Snapshot.Plan)
    (forecast : Forecast) (comparison : Comparison) (reply : Option Snapshot.Plan)
    (prepared : prepare snapshot incumbent forecast = .ok comparison) :
    (finish comparison reply).selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate (finish comparison reply) = .ok () := by
  unfold prepare at prepared
  split at prepared
  · contradiction
  cases prepared
  exact finish_refines _ reply

/-- Run the ordinary first-fit planner on the original observation and,
when available, on the forecast comparison. -/
public def plan (snapshot : Snapshot) (forecast : Forecast) : Except String Snapshot.Plan := do
  let incumbent ← snapshot.plan
  let comparison ← prepare snapshot incumbent forecast
  return finish comparison (comparison.projection.bind fun projected => projected.plan.toOption)

/-- Successful advice preserves the incumbent's ordered work identities and
passes the same hard validation as an ordinary plan. This reasoning uses no
assumption about the accuracy of the forecast. -/
public theorem plan_refines (snapshot : Snapshot) (forecast : Forecast)
    (incumbent result : Snapshot.Plan)
    (original : snapshot.plan = .ok incumbent) (planned : plan snapshot forecast = .ok result) :
    result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate result = .ok () := by
  unfold plan at planned
  rw [original] at planned
  simp only [Bind.bind, Except.bind] at planned
  cases prepared : prepare snapshot incumbent forecast with
  | error reason => simp [prepared] at planned
  | ok comparison =>
    simp [prepared, Pure.pure, Except.pure] at planned
    subst result
    exact prepare_finish_refines snapshot incumbent forecast comparison _ prepared

end Hydra.Scheduler.PhaseAdvice
