module

public import HydraPlacement.Snapshot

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

private def originalOffer (requests : Array.KeyLookup String Snapshot.Request) (selection : Snapshot.Selection) :
    Option Snapshot.Selection := do
  let request ← requests.get selection.requestId
  let offer ← request.alternatives.find? fun alternative =>
    alternative.id == selection.alternative.id && alternative.machine == selection.alternative.machine
  return ⟨request.id, request.kind, offer⟩

private def project (snapshot : Snapshot) (incumbent : Snapshot.Plan) (forecast : Forecast) :
    Option Snapshot := do
  guard (forecast.snapshotId == snapshot.id)
  guard (!incumbent.selected.isEmpty && !forecast.dimensions.isEmpty)
  -- An external planner may select work in a different order from the input.
  let requests := snapshot.requestLookup incumbent.selected.size
  let requests ← incumbent.selected.mapM fun selection => do
    let request ← requests.get selection.requestId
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

/-- The effect of a comparison on one proposed batch, before reservation. -/
public inductive Effect where
  /-- No usable comparison was available. This includes a proposed move that failed a required
  strict cost improvement, even with complete readings. -/
  | unavailable
  /-- A second plan failed a check or did not preserve the ordered work. -/
  | declined
  /-- The accepted plan restored exactly the original hard offers. -/
  | preserved
  /-- At least one selected offer changed, possibly on the same machine. -/
  | changed
  deriving DecidableEq, BEq, Repr

/-- An alternative arrangement of the same ordered requests using exact
offers within the observed hard capacity. This supplies no authority to grant. -/
public abbrev Proposal (snapshot : Snapshot) (incumbent : Snapshot.Plan) :=
  { plan : Snapshot.Plan // plan.selected.map Snapshot.Selection.requestId =
      incumbent.selected.map Snapshot.Selection.requestId ∧ snapshot.validate plan = .ok () }

/-- Check the complete plan against the original capture. -/
public def checkProposal (snapshot : Snapshot) (incumbent plan : Snapshot.Plan) :
    Option (Proposal snapshot incumbent) :=
  if same : work plan = work incumbent then
    match valid : snapshot.validate plan with
    | .ok () => some ⟨plan, same, valid⟩
    | .error _ => none
  else none

/-- The checked proposal retains exactly the input plan. -/
public theorem checkProposal_eq (snapshot : Snapshot) (incumbent plan : Snapshot.Plan) :
    (checkProposal snapshot incumbent plan).map Subtype.val =
      if plan.selected.map Snapshot.Selection.requestId =
          incumbent.selected.map Snapshot.Selection.requestId ∧
          snapshot.validate plan = .ok () then some plan else none := by
  unfold checkProposal work
  split
  · split <;> simp_all
  · simp_all

private def restore (comparison : Comparison) (projection : Snapshot) (proposed : Snapshot.Plan) :
    Option (Proposal comparison.snapshot comparison.incumbent) := do
  -- Validate before restoring hard charges so malformed offers are not repaired.
  let () ← (projection.validate proposed).toOption
  let selections ← proposed.selected.mapM (originalOffer (comparison.snapshot.requestLookup proposed.selected.size))
  checkProposal comparison.snapshot comparison.incumbent ⟨comparison.snapshot.id, selections⟩

private def judge {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (checked : Option (Proposal snapshot incumbent)) : Snapshot.Plan × Effect :=
  match checked with
  | none => (incumbent, .declined)
  | some advice => (advice.val, if advice.val = incumbent then .preserved else .changed)

/-- Compare complete hard offers only after validation and restoration. A
missing input and a rejected plan both leave the incumbent intact. -/
public def finishObserved (comparison : Comparison) (reply : Option Snapshot.Plan) :
    Snapshot.Plan × Effect :=
  match comparison.projection, reply with
  | some projection, some proposed =>
    judge (restore comparison projection proposed)
  | _, _ => (comparison.incumbent, .unavailable)

/-- Interpret a second planner reply solely as placement advice. Missing,
invalid or partial replies leave the original incumbent unchanged. -/
public def finish (comparison : Comparison) (reply : Option Snapshot.Plan) : Snapshot.Plan :=
  (finishObserved comparison reply).1

/-- A reported change means exactly that the final proposed plan differs from
the incumbent. It does not establish that a placement was granted. -/
public theorem finishObserved_changed_iff (comparison : Comparison) (reply : Option Snapshot.Plan) :
    (finishObserved comparison reply).2 = .changed ↔
      (finishObserved comparison reply).1 ≠ comparison.incumbent := by
  unfold finishObserved judge
  split
  · split
    · simp
    · split <;> simp_all
  · simp

/-- Any reply preserves the original ordered work and passes hard validation.
No correctness or availability assumption is made about the second planner. -/
public theorem finish_refines (comparison : Comparison) (reply : Option Snapshot.Plan) :
    (finish comparison reply).selected.map Snapshot.Selection.requestId =
        comparison.incumbent.selected.map Snapshot.Selection.requestId ∧
      comparison.snapshot.validate (finish comparison reply) = .ok () := by
  have fallback : work comparison.incumbent = work comparison.incumbent ∧
      comparison.snapshot.validate comparison.incumbent = .ok () := ⟨rfl, comparison.valid⟩
  unfold finish finishObserved judge
  split
  · split
    · exact fallback
    · rename_i advice _
      exact advice.property
  · exact fallback

/-- Losing the comparison reply leaves the exact original placement intact. -/
public theorem finish_none (comparison : Comparison) :
    finish comparison none = comparison.incumbent := by
  simp [finish, finishObserved]

/-- An unavailable forecast cannot change the plan even if the caller
supplies an unsolicited reply. -/
public theorem finish_unavailable (comparison : Comparison) (reply : Option Snapshot.Plan)
    (unavailable : comparison.projection = none) :
    finish comparison reply = comparison.incumbent := by
  simp [finish, finishObserved, unavailable]

/-- With no forecast dimensions a checked incumbent has no comparison
snapshot. Even an unsolicited reply leaves the exact first answer intact. -/
public theorem prepare_empty_dimensions (snapshot : Snapshot) (incumbent : Snapshot.Plan)
    (forecast : Forecast) (valid : snapshot.validate incumbent = .ok ())
    (empty : forecast.dimensions = #[]) :
    ∃ comparison, prepare snapshot incumbent forecast = .ok comparison ∧
      comparison.projection = none ∧
      ∀ reply, finishObserved comparison reply = (incumbent, .unavailable) := by
  have unavailable : project snapshot incumbent forecast = none := by
    simp [project, empty, guard]
  refine ⟨⟨snapshot, incumbent, none, valid, ⟨forecast, unavailable.symm⟩⟩, ?_, rfl, fun _ => rfl⟩
  unfold prepare
  split
  · simp_all
  simp [unavailable]

/-- If the projected validator rejects the answer, restoring the hard charges
cannot turn it into accepted advice. -/
public theorem finish_rejected (comparison : Comparison) (projection : Snapshot)
    (reply : Snapshot.Plan) (reason : String)
    (projected : comparison.projection = some projection)
    (rejected : projection.validate reply = .error reason) :
    finish comparison (some reply) = comparison.incumbent := by
  simp [finish, finishObserved, restore, judge, projected, rejected, Except.toOption]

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

/-- Check direct proposals against the original hard offers. A forecast comparison
must also establish preparation for this exact snapshot and incumbent. -/
public inductive Advice (snapshot : Snapshot) (incumbent : Snapshot.Plan) where
  /-- No comparison was configured. -/
  | disabled
  /-- No usable comparison was available. -/
  | unavailable
  /-- Compare a proposed plan without forecasting additional dimensions. -/
  | direct (plan : Snapshot.Plan)
  /-- The caller attempted to compare placements for the selected work. -/
  | compared (comparison : Comparison)
      (prepared : ∃ forecast, prepare snapshot incumbent forecast = .ok comparison)
      (reply : Option Snapshot.Plan)

/-- Interpret one comparison for reporting and planning together. An empty
batch or disabled comparison has no comparison effect to report. -/
public def Advice.result {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (advice : Advice snapshot incumbent) : Snapshot.Plan × Option Effect :=
  if incumbent.selected.isEmpty then (incumbent, none) else
  match advice with
  | .disabled => (incumbent, none)
  | .unavailable => (incumbent, some .unavailable)
  | .direct proposed =>
    let (plan, effect) := judge (checkProposal snapshot incumbent proposed)
    (plan, some effect)
  | .compared comparison _ reply =>
    let (plan, effect) := finishObserved comparison reply
    (plan, some effect)

/-- A nonempty batch accepts precisely a feasible proposal for the same
ordered work. The effect compares placements before any submission. -/
public theorem Advice.direct_result {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (proposed : Snapshot.Plan) (nonempty : incumbent.selected.isEmpty = false) :
    (Advice.direct proposed : Advice snapshot incumbent).result =
      if proposed.selected.map Snapshot.Selection.requestId =
          incumbent.selected.map Snapshot.Selection.requestId ∧
          snapshot.validate proposed = .ok () then
        (proposed, some (if proposed = incumbent then .preserved else .changed))
      else (incumbent, some .declined) := by
  have claim := checkProposal_eq snapshot incumbent proposed
  cases h : checkProposal snapshot incumbent proposed <;>
    rw [h] at claim <;> split at claim <;> simp_all [result, judge]

/-- Unavailable advice keeps the original placement, even for an empty batch. -/
public theorem Advice.unavailable_plan {snapshot : Snapshot} {incumbent : Snapshot.Plan} :
    (Advice.unavailable : Advice snapshot incumbent).result.1 = incumbent := by
  unfold result
  split <;> rfl

/-- Every refinement of a checked incumbent preserves its ordered work
and passes validation on the input snapshot. -/
public theorem Advice.result_refines {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (advice : Advice snapshot incumbent) (valid : snapshot.validate incumbent = .ok ()) :
    advice.result.1.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate advice.result.1 = .ok () := by
  unfold result
  split
  · exact ⟨rfl, valid⟩
  cases advice with
  | disabled | unavailable => exact ⟨rfl, valid⟩
  | direct proposed =>
    cases h : checkProposal snapshot incumbent proposed with
    | none => simpa [h, judge] using valid
    | some checked => simpa [h, judge] using checked.property
  | compared comparison prepared reply =>
    obtain ⟨forecast, checked⟩ := prepared
    exact prepare_finish_refines snapshot incumbent forecast comparison reply checked

/-- Only an empty incumbent or disabled comparison omits the batch effect. -/
public theorem Advice.omitted_iff {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (advice : Advice snapshot incumbent) :
    advice.result.2 = none ↔ incumbent.selected.isEmpty = true ∨ advice = .disabled := by
  cases advice <;> unfold result <;> split <;> simp_all

/-- A different proposal occurs exactly when the comparison reports a change.
When Advice.result omits the effect, its proposed plan is the incumbent. -/
public theorem Advice.changed_iff {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (advice : Advice snapshot incumbent) :
    advice.result.2 = some .changed ↔ advice.result.1 ≠ incumbent := by
  unfold result
  split
  · simp
  cases advice with
  | disabled | unavailable => simp
  | direct proposed =>
    cases h : checkProposal snapshot incumbent proposed with
    | none => simp [h, judge]
    | some checked => by_cases eq : checked.val = incumbent <;> simp [h, judge, eq]
  | compared comparison prepared reply =>
    obtain ⟨forecast, checked⟩ := prepared
    have same : comparison.incumbent = incumbent := by
      unfold prepare at checked
      split at checked
      · contradiction
      cases checked
      rfl
    simpa only [Option.some.injEq, same] using finishObserved_changed_iff comparison reply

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
