module

public import HydraPlacement.Snapshot

/-! A forecast may choose between placements for the work that the ordinary
planner would select. Forecast capacity belongs to this comparison. The
returned plan carries the original offers and fits the original capacity.
A reservation authority still adjudicates current requests. -/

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

/-- A first answer checked against this exact hard observation. -/
public abbrev Incumbent (snapshot : Snapshot) :=
  { plan : Snapshot.Plan // snapshot.validate plan = .ok () }

private abbrev projectIncumbent {snapshot : Snapshot} (incumbent : Incumbent snapshot)
    (forecast : Forecast) : Comparison :=
  ⟨snapshot, incumbent, project snapshot incumbent forecast, incumbent.property, ⟨forecast, rfl⟩⟩

/-- Validate any planner's original result. If comparison is unavailable,
the caller can skip the second call and pass `none` to `finish`. -/
public def prepare (snapshot : Snapshot) (incumbent : Snapshot.Plan) (forecast : Forecast) :
    Except String Comparison :=
  match h : snapshot.validate incumbent with
  | .error reason => .error reason
  | .ok () => .ok (projectIncumbent ⟨incumbent, h⟩ forecast)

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

-- A member of a successfully mapped array comes from an actual input row.
private theorem origin {α β : Type} {xs : Array α} {ys : Array β} {f : α → Option β}
    (ok : xs.mapM f = some ys) {b : β} (mem : b ∈ ys.toList) :
    ∃ a ∈ xs.toList, f a = some b := by
  have eq := Array.toList_mapM (f := f) (xs := xs)
  rw [ok] at eq
  obtain ⟨len, relate⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp eq.symm)
  obtain ⟨⟨i, h⟩, rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨_, List.get_mem .., relate i (len.symm ▸ h) h⟩

private def hardPlan (s : Snapshot) (p : Snapshot.Plan) : Snapshot.Plan :=
  ⟨s.id, p.selected.map fun x =>
    { x with alternative.charges := x.alternative.charges.take s.resources.size }⟩

-- Even a reordered subset is feasible on the hard dimensions. Its order is
-- a separate condition of advice, not a premise of the capacity argument.
private theorem hard_valid {c : Comparison} {p : Snapshot} {reply : Snapshot.Plan}
    (sent : c.projection = some p) (ok : p.validate reply = .ok ()) :
    c.snapshot.validate (hardPlan c.snapshot reply) = .ok () := by
  obtain ⟨_, built⟩ := c.projected
  have projected := built.symm.trans sent
  simp only [project, Snapshot.requestLookup, Array.lookupByKey_eq, bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at projected
  obtain ⟨_, _, _, _, _, mapped, _, _, rfl⟩ := projected
  have checked := ((Snapshot.validate_iff_constraints ..).mp c.valid).1
  obtain ⟨_, unique, offered⟩ := Snapshot.validate_selections _ _ ok
  rw [Snapshot.validate_iff_constraints, Snapshot.bounded_iff]
  simp only [hardPlan, Array.toList_map, List.map_map, List.forall_mem_map, Function.comp_def, true_and]
  refine ⟨checked, unique, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hr, id, kind, ha⟩ := offered x hx
    obtain ⟨_, _, row⟩ := origin mapped hr
    obtain ⟨r, found, expanded⟩ := Option.bind_eq_some_iff.mp row
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    simp only [addForecast, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at expanded
    obtain ⟨_, charges, rfl⟩ := expanded
    obtain ⟨a, member, estimate⟩ := origin charges ha
    obtain ⟨_, _, applied⟩ := Option.bind_eq_some_iff.mp estimate
    split at applied; · cases applied
    refine ⟨r, mem, id, kind, ?_⟩
    have width := (c.snapshot.checked_alternatives checked r mem).2 a member
    simpa only [← Option.some.inj applied, ← width, Array.take_eq_extract,
      Array.extract_append_left, Array.extract_size] using member
  · intro i
    have keep (xs : Array Nat) : (xs.take c.snapshot.resources.size)[i.val]? = xs[i.val]? := by
      rw [← Array.getElem?_toList, Array.take_eq_extract, Array.toList_extract]
      simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.getElem?_take_of_lt i.isLt,
        Array.getElem?_toList]
    have bound := Snapshot.validate_capacity _ _ ok
      ⟨i.val, by rw [Array.size_append]; exact Nat.lt_add_right _ i.isLt⟩
    simpa only [Snapshot.charge, Array.getElem_append_left i.isLt, keep] using bound

-- Compare ordered work without constructing either array of request IDs.
private def sameWork (p q : Snapshot.Plan) : Decidable (work p = work q) :=
  decidable_of_iff (p.selected.isEqv q.selected fun a b => a.requestId == b.requestId) (by
    simp only [work, Array.isEqv_iff_rel, Array.ext_iff, Array.size_map, Array.getElem_map, beq_iff_eq]
    exact ⟨fun ⟨h, e⟩ => ⟨h, fun i hi _ => e i hi⟩, fun ⟨h, e⟩ => ⟨h, fun i hi => e i hi (h ▸ hi)⟩⟩)

private def restore (c : Comparison) (projection : Snapshot) (sent : c.projection = some projection)
    (reply : Snapshot.Plan) : Option (Proposal c.snapshot c.incumbent) :=
  -- Validate the entire answer before forgetting any charge.
  match valid : projection.validate reply with
  | .error _ => none
  | .ok () =>
    letI := sameWork reply c.incumbent
    if same : work reply = work c.incumbent then
      some ⟨hardPlan c.snapshot reply,
        by simpa only [hardPlan, work, Array.map_map, Function.comp_def] using same,
        hard_valid sent valid⟩
    else none

/-- The resolved placement decision. Only a change carries a plan: it is a
checked proposal on this exact snapshot, in the incumbent's work order.
Neither a projection nor a second planner reply is needed to read it. -/
public inductive Advice (snapshot : Snapshot) (incumbent : Snapshot.Plan) where
  | disabled
  | unavailable
  | declined
  | preserved (valid : snapshot.validate incumbent = .ok ())
  | changed (plan : Proposal snapshot incumbent) (different : plan.val ≠ incumbent)

variable {snapshot : Snapshot} {incumbent : Snapshot.Plan}

private def judge (checked : Option (Proposal snapshot incumbent)) : Advice snapshot incumbent :=
  match checked with
  | none => .declined
  | some plan =>
    if same : plan.val = incumbent then .preserved (same ▸ plan.property.2)
    else .changed plan same

private def Advice.observed : Advice snapshot incumbent → Snapshot.Plan × Option Effect
  | .disabled => (incumbent, none)
  | .unavailable => (incumbent, some .unavailable)
  | .declined => (incumbent, some .declined)
  | .preserved _ => (incumbent, some .preserved)
  | .changed plan _ => (plan.val, some .changed)

private theorem Advice.observed_refines (advice : Advice snapshot incumbent)
    (valid : snapshot.validate incumbent = .ok ()) :
    work advice.observed.1 = work incumbent ∧ snapshot.validate advice.observed.1 = .ok () := by
  cases advice with
  | changed plan _ => exact plan.property
  | _ => exact ⟨rfl, valid⟩

private theorem Advice.observed_changed (advice : Advice snapshot incumbent) :
    advice.observed.2 = some .changed ↔ advice.observed.1 ≠ incumbent := by
  cases advice with
  | changed _ different => exact iff_of_true rfl different
  | _ => simp only [observed, Option.some.injEq, reduceCtorEq, ne_eq, not_true_eq_false]

private def resolve (comparison : Comparison) (reply : Option Snapshot.Plan) :
    Advice comparison.snapshot comparison.incumbent :=
  match comparison.projection.attach, reply with
  | some ⟨projection, sent⟩, some proposed => judge (restore comparison projection sent proposed)
  | _, _ => .unavailable

/-- Compare complete hard offers only after validation and restoration. A
missing input and a rejected plan both leave the incumbent intact. -/
public def finishObserved (comparison : Comparison) (reply : Option Snapshot.Plan) :
    Snapshot.Plan × Effect :=
  let (plan, effect) := (resolve comparison reply).observed
  (plan, effect.getD .unavailable)

/-- Interpret a second planner reply solely as placement advice. Missing,
invalid or partial replies leave the original incumbent unchanged. -/
public def finish (comparison : Comparison) (reply : Option Snapshot.Plan) : Snapshot.Plan :=
  (finishObserved comparison reply).1

/-- Complete comparison outcome for any planner. Missing input or reply is
unavailability, not rejection. With both present, an invalid reply or a
change of ordered work is declined. Otherwise compare the exact hard offers,
not the forecast charges or just the chosen machines. -/
public theorem finishObserved_eq (c : Comparison) (reply : Option Snapshot.Plan) :
    finishObserved c reply =
      match c.projection, reply with
      | some p, some plan =>
        if p.validate plan = .ok () ∧ plan.selected.map Snapshot.Selection.requestId =
            c.incumbent.selected.map Snapshot.Selection.requestId then
          let hard : Snapshot.Plan := ⟨c.snapshot.id, plan.selected.map fun x =>
            { x with alternative.charges := x.alternative.charges.take c.snapshot.resources.size }⟩
          (hard, if hard = c.incumbent then .preserved else .changed)
        else (c.incumbent, .declined)
      | _, _ => (c.incumbent, .unavailable) := by
  cases sent : c.projection with
  | none => simp only [finishObserved, resolve, Option.attach_eq_none_iff.mpr sent]; rfl
  | some p =>
    simp only [finishObserved, resolve, Option.attach_eq_some _ ⟨p, sent⟩]
    cases reply with
    | none => rfl
    | some plan =>
      simp only [restore]
      split <;> rename_i valid
      · simp only [valid, reduceCtorEq, false_and, ↓reduceIte]; rfl
      · split <;> rename_i ordered <;> unfold work at ordered
        · simp only [valid, ordered, true_and, ↓reduceIte, judge, hardPlan]
          split <;> rename_i same <;> simp only [same, ↓reduceDIte, Advice.observed, Option.getD]
        · simp only [ordered, and_false, ↓reduceIte]; rfl

/-- A reported change means exactly that the final proposed plan differs from
the incumbent. It does not establish that a placement was granted. -/
public theorem finishObserved_changed_iff (comparison : Comparison) (reply : Option Snapshot.Plan) :
    (finishObserved comparison reply).2 = .changed ↔
      (finishObserved comparison reply).1 ≠ comparison.incumbent := by
  unfold finishObserved
  dsimp only
  rw [← Advice.observed_changed]
  cases (resolve comparison reply).observed.2 <;> simp only [Option.getD, Option.some.injEq, reduceCtorEq]

/-- Any reply preserves the original ordered work and passes hard validation.
No correctness or availability assumption is made about the second planner. -/
public theorem finish_refines (comparison : Comparison) (reply : Option Snapshot.Plan) :
    (finish comparison reply).selected.map Snapshot.Selection.requestId =
        comparison.incumbent.selected.map Snapshot.Selection.requestId ∧
      comparison.snapshot.validate (finish comparison reply) = .ok () :=
  (resolve comparison reply).observed_refines comparison.valid

/-- Losing the comparison reply leaves the exact original placement intact. -/
public theorem finish_none (comparison : Comparison) :
    finish comparison none = comparison.incumbent := by
  rw [finish, finishObserved_eq]
  cases comparison.projection <;> rfl

/-- An unavailable forecast cannot change the plan even if the caller
supplies an unsolicited reply. -/
public theorem finish_unavailable (comparison : Comparison) (reply : Option Snapshot.Plan)
    (unavailable : comparison.projection = none) :
    finish comparison reply = comparison.incumbent := by
  simp only [finish, finishObserved_eq, unavailable]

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
  simp only [finish, finishObserved_eq, projected, rejected, reduceCtorEq, false_and, ↓reduceIte]

/-- The hard prefix of any valid answer is feasible. The comparison returns
exactly that placement if and only if ordered work is preserved; otherwise it
declines even a feasible subset or permutation. -/
public theorem finishObserved_valid {c : Comparison} {p : Snapshot} {reply : Snapshot.Plan}
    (sent : c.projection = some p) (valid : p.validate reply = .ok ()) :
    let hard : Snapshot.Plan := ⟨c.snapshot.id, reply.selected.map fun x =>
      { x with alternative.charges := x.alternative.charges.take c.snapshot.resources.size }⟩
    c.snapshot.validate hard = .ok () ∧ finishObserved c (some reply) =
      if reply.selected.map Snapshot.Selection.requestId =
          c.incumbent.selected.map Snapshot.Selection.requestId then
        (hard, if hard = c.incumbent then .preserved else .changed)
      else (c.incumbent, .declined) := by
  refine ⟨hard_valid sent valid, ?_⟩
  simp only [finishObserved_eq, sent, valid, true_and]

private theorem prepared_inputs {comparison : Comparison}
    (prepared : ∃ forecast, prepare snapshot incumbent forecast = .ok comparison) :
    comparison.snapshot = snapshot ∧ comparison.incumbent = incumbent := by
  obtain ⟨_, h⟩ := prepared
  unfold prepare at h; split at h <;> cases h; exact ⟨rfl, rfl⟩

/-- The comparison contract in terms of the input observation and the
planner's actual first answer. The second answer may come from any source. -/
public theorem prepare_finish_refines (snapshot : Snapshot) (incumbent : Snapshot.Plan)
    (forecast : Forecast) (comparison : Comparison) (reply : Option Snapshot.Plan)
    (prepared : prepare snapshot incumbent forecast = .ok comparison) :
    (finish comparison reply).selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate (finish comparison reply) = .ok () := by
  obtain ⟨rfl, rfl⟩ := prepared_inputs ⟨_, prepared⟩
  exact finish_refines _ reply

/-- Empty batches and disabled comparisons have no effect to report. -/
public def Advice.result (advice : Advice snapshot incumbent) : Snapshot.Plan × Option Effect :=
  if incumbent.selected.isEmpty then (incumbent, none) else advice.observed

/-- Check a proposed plan without forecasting additional dimensions. -/
public def Advice.direct (plan : Snapshot.Plan) : Advice snapshot incumbent :=
  if incumbent.selected.isEmpty then .disabled else judge (checkProposal snapshot incumbent plan)

/-- Resolve the reply once. Preparation identifies both indices of the
checked proposal, not just the public snapshot ID. -/
public def Advice.compared (comparison : Comparison)
    (prepared : ∃ forecast, prepare snapshot incumbent forecast = .ok comparison)
    (reply : Option Snapshot.Plan) : Advice snapshot incumbent :=
  let same := prepared_inputs prepared
  same.1 ▸ same.2 ▸ resolve comparison reply

/-- On every reply, the checked decision reports exactly the one comparison
on its prepared observation. Empty work suppresses even unavailability. -/
public theorem Advice.compared_result (comparison : Comparison)
    (prepared : ∃ forecast, prepare snapshot incumbent forecast = .ok comparison)
    (reply : Option Snapshot.Plan) :
    (Advice.compared comparison prepared reply).result =
      if incumbent.selected.isEmpty then (incumbent, none)
      else (finishObserved comparison reply).map id some := by
  obtain ⟨rfl, rfl⟩ := prepared_inputs prepared
  change (resolve _ reply).result = _
  unfold finishObserved resolve
  split
  · unfold judge; split; · rfl
    split <;> rfl
  · rfl

/-- A change requires the actual projected reply to have passed validation. -/
public theorem Advice.compared_changed {comparison : Comparison} {projected : Snapshot}
    {reply : Except ε Snapshot.Plan} {forecast : Forecast}
    (prepared : prepare snapshot incumbent forecast = .ok comparison)
    (sent : comparison.projection = some projected)
    (changed : (Advice.compared comparison ⟨_, prepared⟩ reply.toOption).result.1 ≠ incumbent) :
    ∃ plan, reply = .ok plan ∧ projected.validate plan = .ok () ∧
      (Advice.compared comparison ⟨_, prepared⟩ reply.toOption).result.1 = finish comparison (some plan) := by
  rw [compared_result] at changed ⊢
  split at changed <;> rename_i empty
  · exact absurd rfl changed
  rw [ite_eq_right empty]
  have same := (prepared_inputs ⟨_, prepared⟩).2
  cases reply with
  | error => exact absurd ((finish_none _).trans same) changed
  | ok plan =>
    cases valid : projected.validate plan with
    | ok => exact ⟨plan, rfl, valid, rfl⟩
    | error message => exact absurd ((finish_rejected _ _ _ message sent valid).trans same) changed

/-- A nonempty batch accepts precisely a feasible proposal for the same
ordered work. The effect compares placements before any submission. -/
public theorem Advice.direct_result
    (proposed : Snapshot.Plan) (nonempty : incumbent.selected.isEmpty = false) :
    (Advice.direct proposed : Advice snapshot incumbent).result =
      if proposed.selected.map Snapshot.Selection.requestId =
          incumbent.selected.map Snapshot.Selection.requestId ∧
          snapshot.validate proposed = .ok () then
        (proposed, some (if proposed = incumbent then .preserved else .changed))
      else (incumbent, some .declined) := by
  simp only [direct, result, nonempty, Bool.false_eq_true, ↓reduceIte]
  have claim := checkProposal_eq snapshot incumbent proposed
  cases h : checkProposal snapshot incumbent proposed <;> rw [h] at claim <;>
    split <;> rename_i accepted <;> simp only [accepted, ↓reduceIte] at claim <;> try contradiction
  · rfl
  · cases Option.some.inj claim
    unfold judge; dsimp only; split <;> rename_i same <;> simp only [same, observed]

/-- Unavailable advice keeps the original placement, even for an empty batch. -/
public theorem Advice.unavailable_plan :
    (Advice.unavailable : Advice snapshot incumbent).result.1 = incumbent := by
  unfold result
  split <;> rfl

/-- Every refinement of a checked incumbent preserves its ordered work
and passes validation on the input snapshot. -/
public theorem Advice.result_refines
    (advice : Advice snapshot incumbent) (valid : snapshot.validate incumbent = .ok ()) :
    advice.result.1.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
      snapshot.validate advice.result.1 = .ok () := by
  unfold result
  split
  · exact ⟨rfl, valid⟩
  · exact advice.observed_refines valid

/-- Only an empty incumbent or disabled comparison omits the batch effect. -/
public theorem Advice.omitted_iff
    (advice : Advice snapshot incumbent) :
    advice.result.2 = none ↔ incumbent.selected.isEmpty = true ∨ advice = .disabled := by
  unfold result
  split
  · exact iff_of_true rfl (.inl ‹_›)
  · cases advice <;> simp_all only [observed, reduceCtorEq, false_or]

/-- A different proposal occurs exactly when the comparison reports a change.
When Advice.result omits the effect, its proposed plan is the incumbent. -/
public theorem Advice.changed_iff
    (advice : Advice snapshot incumbent) :
    advice.result.2 = some .changed ↔ advice.result.1 ≠ incumbent := by
  unfold result
  split
  · simp only [reduceCtorEq, ne_eq, not_true_eq_false]
  · exact advice.observed_changed

/-- Only the projection remains optional once the hard plan is checked. -/
public def Incumbent.prepare {snapshot : Snapshot} (incumbent : Incumbent snapshot) (forecast : Forecast) :
    { c // PhaseAdvice.prepare snapshot incumbent forecast = .ok c } :=
  ⟨projectIncumbent incumbent forecast, by
    unfold PhaseAdvice.prepare; split
    · rename_i rejected; cases incumbent.property.symm.trans rejected
    · rfl⟩

/-- First fit supplies its own evidence; do not replay the validation. -/
@[inline] public def firstFit (snapshot : Snapshot) : Except String (Incumbent snapshot) :=
  match ok : snapshot.plan with
  | .error reason => .error reason
  | .ok plan => .ok ⟨plan, snapshot.plan_valid plan ok⟩

/-- Run the ordinary first-fit planner on the original observation and,
when available, on the forecast comparison. -/
public def plan (snapshot : Snapshot) (forecast : Forecast) : Except String Snapshot.Plan := do
  let incumbent ← firstFit snapshot
  let comparison := (incumbent.prepare forecast).val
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
  unfold plan firstFit at planned
  split at planned
  · contradiction
  next _ ok =>
    cases Except.ok.inj (ok.symm.trans original)
    cases planned
    exact finish_refines (projectIncumbent ⟨incumbent, snapshot.plan_valid _ original⟩ forecast) _

end Hydra.Scheduler.PhaseAdvice
