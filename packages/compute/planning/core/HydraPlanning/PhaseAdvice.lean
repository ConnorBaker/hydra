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

-- Build two aligned arrays without copying the incumbent's spare capacity.
@[inline] private def splitMapM {α β γ : Type} (xs : Array α) (f : α → Option (β × γ)) :
    Option (Array β × Array γ) :=
  xs.foldlM (fun (l, r) x => do
    let (a, b) ← f x
    return (l.push a, r.push b)) (Array.emptyWithCapacity xs.size, Array.emptyWithCapacity xs.size)

private theorem splitMapM_eq {α β γ : Type} (xs : Array α) (f : α → Option (β × γ)) :
    splitMapM xs f = (xs.mapM f).map fun pairs => (pairs.map Prod.fst, pairs.map Prod.snd) := by
  simp only [splitMapM, Array.emptyWithCapacity_eq, Array.mapM_eq_foldlM]
  rw [← Array.toArray_toList (xs := xs)]
  induction xs.toList using List.reverseRecOn with
  | nil =>
    rw [Array.foldlM_empty, Array.foldlM_empty]
    simp only [Option.pure_def, Option.map_some, Array.map_empty]
  | append_singleton xs x ih =>
    rw [← List.push_toArray, Array.foldlM_push, Array.foldlM_push, ih]
    simp only [← Array.mapM_eq_foldlM]
    cases xs.toArray.mapM f <;> cases f x <;>
      simp only [bind, Functor.map, Option.bind, Option.map, Option.pure_def, Array.map_push]

-- Preserve the selected source requests in incumbent order. Keep no lookup
-- table alive over the planner call.
private def project (snapshot : Snapshot) (incumbent : Snapshot.Plan) (forecast : Forecast) :
    Option (Array Snapshot.Request × Snapshot) := do
  guard (forecast.snapshotId == snapshot.id)
  guard (!incumbent.selected.isEmpty && !forecast.dimensions.isEmpty)
  let table := snapshot.requestLookup incumbent.selected.size
  let (source, requests) ← splitMapM incumbent.selected fun x => do
    let source ← table.get x.requestId
    return (source, ← addForecast forecast source)
  let projection : Snapshot :=
    ⟨snapshot.id ++ "/forecast", snapshot.resources ++ forecast.dimensions, requests⟩
  let () ← projection.check.toOption
  return (source, projection)

/-- An independently validated incumbent and an optional comparison for
exactly its selected work. -/
public structure Comparison where
  private mk ::
  /-- The original hard-capacity observation. -/
  snapshot : Snapshot
  /-- The caller's chosen plan, including the order of work. -/
  incumbent : Snapshot.Plan
  private inputs : Option (Array Snapshot.Request × Snapshot)
  /-- Even if the second planner call fails, the incumbent is admissible. -/
  valid : snapshot.validate incumbent = .ok ()
  private projected : ∃ forecast, inputs = project snapshot incumbent forecast

/-- The second input to the caller's planner if the projection succeeded. -/
public def Comparison.projection (c : Comparison) : Option Snapshot := c.inputs.map Prod.snd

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

-- Keep the input membership with the pointwise result. The outer traversal
-- relates selections to request pairs; the inner one relates whole offers.
private theorem map_rows {α β : Type} {xs : Array α} {ys : Array β} {f : α → Option β}
    (ok : xs.mapM f = some ys) :
    List.Forall₂ (fun y x => x ∈ xs.toList ∧ f x = some y) ys.toList xs.toList := by
  apply List.Forall₂.flip
  refine (List.forall₂_and_left ..).mpr ⟨fun _ h => h, List.mapM_eq_some_iff_forall₂.mp ?_⟩
  rw [← Array.toList_mapM, ok]; rfl

-- Specification only. The answer is read from the aligned original offers.
private noncomputable def hardPlan (s : Snapshot) (p : Snapshot.Plan) : Snapshot.Plan :=
  ⟨s.id, p.selected.map fun x =>
    { x with alternative.charges := x.alternative.charges.take s.resources.size }⟩

-- Both order and hard feasibility come from the same checked projection.
-- Feasibility applies even to a reordered subset, independently of order.
private theorem checkedInputs {c : Comparison} {p : Snapshot} {source : Array Snapshot.Request}
    (sent : c.inputs = some (source, p)) :
    p.check = .ok () ∧ p.requests.map Snapshot.Request.id = work c.incumbent ∧
    source.map Snapshot.Request.id = work c.incumbent ∧ source.toList ⊆ c.snapshot.requests.toList ∧
    ∀ {reply}, p.validate reply = .ok () → c.snapshot.validate (hardPlan c.snapshot reply) = .ok () := by
  obtain ⟨_, built⟩ := c.projected
  have projected := built.symm.trans sent
  simp only [project, splitMapM_eq, Snapshot.requestLookup, Array.lookupByKey_eq, bind, Option.map_eq_some_iff,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at projected
  obtain ⟨_, _, _, _, _, ⟨rows, mapped, rfl⟩, _, good, rfl, rfl⟩ := projected
  have checked := ((Snapshot.validate_iff_constraints ..).mp c.valid).1
  -- Truncation recovers each source row's full ordered list of offers.
  obtain ⟨offers, order⟩ : (∀ row ∈ rows.toList, row.1 ∈ c.snapshot.requests.toList ∧
      row.1.id = row.2.id ∧ row.1.kind = row.2.kind ∧ row.2.alternatives.toList.map (fun a =>
        { a with charges := a.charges.take c.snapshot.resources.size }) = row.1.alternatives.toList) ∧
      (rows.map Prod.snd).map Snapshot.Request.id = work c.incumbent := by
    simp only [work, ← Array.toList_inj, Array.toList_map, ← List.forall₂_eq_eq_eq (α := String),
      List.forall₂_map_left_iff, List.forall₂_map_right_iff, ← List.forall₂_and_left]
    refine (map_rows mapped).imp fun _ _ hit => ?_
    simp only [addForecast, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
    obtain ⟨_, r, found, _, ⟨_, charges, rfl⟩, rfl⟩ := hit
    have mem := Array.mem_def.mp (Array.mem_of_find?_eq_some found)
    refine ⟨⟨mem, rfl, rfl, ?_⟩, by simpa using Array.find?_some found⟩
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    refine (map_rows charges).imp fun _ a row => ?_
    obtain ⟨_, _, applied⟩ := Option.bind_eq_some_iff.mp row.2
    split at applied; · cases applied
    cases Option.some.inj applied
    have width := (c.snapshot.checked_alternatives checked r mem).2 a row.1
    simp only [← width, Array.take_eq_extract, Array.extract_append_left, Array.extract_size]
  refine ⟨?_, order, ?_, ?_, ?_⟩
  · cases h : Snapshot.check _ with
    | error => rw [h] at good; cases good
    | ok => rfl
  · rw [← order, Array.map_map, Array.map_map]
    exact Array.map_congr_left fun y hy => (offers y (Array.mem_def.mp hy)).2.1
  · rw [Array.toList_map]
    exact List.forall_mem_map.mpr fun y hy => (offers y hy).1
  -- Transfer the validated reply, not the incumbent, to the hard prefix.
  intro reply ok
  obtain ⟨_, unique, offered⟩ := Snapshot.validate_selections _ _ ok
  rw [Snapshot.validate_iff_constraints, Snapshot.bounded_iff]
  simp only [hardPlan, Array.toList_map, List.map_map, List.forall_mem_map, Function.comp_def, true_and]
  refine ⟨checked, unique, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hr, id, kind, ha⟩ := offered x hx
    rw [Array.toList_map] at hr
    obtain ⟨y, member, rfl⟩ := List.mem_map.mp hr
    obtain ⟨mem, same, role, charges⟩ := offers y member
    refine ⟨_, mem, same.trans id, role.trans kind, ?_⟩
    rw [← charges]
    exact List.mem_map_of_mem ha
  · intro i
    have keep (xs : Array Nat) : (xs.take c.snapshot.resources.size)[i.val]? = xs[i.val]? := by
      rw [← Array.getElem?_toList, Array.take_eq_extract, Array.toList_extract]
      simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.getElem?_take_of_lt i.isLt,
        Array.getElem?_toList]
    have bound := Snapshot.validate_capacity _ _ ok
      ⟨i.val, by rw [Array.size_append]; exact Nat.lt_add_right _ i.isLt⟩
    simpa only [Snapshot.charge, Array.getElem_append_left i.isLt, keep] using bound

-- A valid answer determines one original alternative per request. The
-- pair of identifiers is sufficient *only* after full validation.
private theorem findUnique {α : Type} {xs : Array α} {key : α → String}
    (unique : (xs.toList.map key).Nodup) {x : α} (member : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  cases found : xs.find? (fun y => key y == key x) with
  | none => exact (Array.find?_eq_none.mp found x member (beq_self_eq_true _)).elim
  | some y => exact congrArg some (List.inj_on_of_nodup_map unique
      (Array.mem_def.mp (Array.mem_of_find?_eq_some found)) (Array.mem_def.mp member)
      (by simpa using Array.find?_some found))

/-- A dispatched projection is already checked and in the incumbent's order,
not necessarily in the order of the hard snapshot. -/
public theorem Comparison.projection_checked {c : Comparison} {p : Snapshot}
    (sent : c.projection = some p) :
    p.check = .ok () ∧ p.requests.map Snapshot.Request.id = c.incumbent.selected.map Snapshot.Selection.requestId := by
  obtain ⟨⟨_, _⟩, built, rfl⟩ := Option.map_eq_some_iff.mp sent
  have ⟨valid, ids, _⟩ := checkedInputs built
  exact ⟨valid, ids⟩

-- The source is an ordered restriction, not necessarily a prefix. An offer
-- named by a selection must belong to the request at the same position.
private theorem aligned {s : Snapshot} {p : Snapshot.Plan} {rs : Array Snapshot.Request}
    (valid : s.validate p = .ok ()) (included : rs.toList ⊆ s.requests.toList)
    (order : work p = rs.map Snapshot.Request.id) :
    ∃ h : rs.size = p.selected.size, ∀ i : Fin rs.size,
      let x := p.selected[i.val]'(h ▸ i.isLt)
      let r := rs[i.val]
      r.id = x.requestId ∧ r.kind = x.kind ∧ x.alternative ∈ r.alternatives := by
  obtain ⟨schema, _, _, offers, _⟩ := (Snapshot.validate_iff_constraints ..).mp valid
  simp only [work, Array.ext_iff, Array.size_map, Array.getElem_map] at order
  refine ⟨order.1.symm, fun i => ?_⟩
  have lt : i.val < p.selected.size := order.1.symm ▸ i.isLt
  obtain ⟨r, mem, key, kind, offer⟩ := offers _ (Array.getElem_mem_toList lt)
  have same := List.inj_on_of_nodup_map (s.checked_requests schema) mem
    (included (Array.getElem_mem_toList i.isLt)) (key.trans (order.2 i lt i.isLt))
  subst r
  exact ⟨key, kind, Array.mem_def.mpr offer⟩

-- Once validated, recover by local alternative ID. No hard-charge buffer
-- need be copied or produced for an answer without a source row.
private def recover (s : Snapshot) (reply : Snapshot.Plan) (rs : Array Snapshot.Request)
    (valid : s.validate (hardPlan s reply) = .ok ()) (included : rs.toList ⊆ s.requests.toList)
    (order : work reply = rs.map Snapshot.Request.id) : {p // p = hardPlan s reply} :=
  have rows := aligned valid included (by simpa only [work, hardPlan, Array.map_map, Function.comp_def] using order)
  have size : rs.size = reply.selected.size := by simpa [work] using congrArg Array.size order.symm
  let offer := fun i : Fin rs.size =>
    let x := reply.selected[i.val]'(size ▸ i.isLt)
    rs[i.val].alternatives.find? (·.id == x.alternative.id)
  have source (i : Fin rs.size) : offer i = some ((hardPlan s reply).selected[i.val]'(rows.choose ▸ i.isLt)).alternative := by
    have unique := (s.checked_alternatives ((Snapshot.validate_iff_constraints ..).mp valid).1 _
      (included (Array.getElem_mem_toList i.isLt))).1
    simpa only [hardPlan, Array.getElem_map] using findUnique unique (rows.choose_spec i).2.2
  let selections := Array.ofFn fun i : Fin rs.size =>
    (⟨rs[i.val].id, rs[i.val].kind, (offer i).get (Option.isSome_of_eq_some (source i))⟩ : Snapshot.Selection)
  ⟨⟨s.id, selections⟩, by
    refine congrArg (Snapshot.Plan.mk s.id) (Array.ext (by simpa [selections] using size) ?_)
    intro i hi hj
    have pos : i < rs.size := by simpa [selections] using hi
    have row := rows.choose_spec ⟨i, pos⟩
    simp only [selections, Array.getElem_ofFn, Option.get_of_eq_some _ (source _), row.1, row.2.1]; rfl⟩

-- A complete reply to a checked snapshot: compare the *whole* alternative,
-- including the forecast suffix. No general lookup table or second schema.
private def ordered (s : Snapshot) (p : Snapshot.Plan) : Bool :=
  p.snapshotId == s.id && (if h : s.requests.size = p.selected.size then
    decide (∀ i : Fin s.requests.size,
      let x := p.selected[i.val]'(h ▸ i.isLt)
      let r := s.requests[i.val]
      r.id = x.requestId ∧ r.kind = x.kind ∧ x.alternative ∈ r.alternatives)
    else false) && s.bounded p.selected

private theorem ordered_iff {s : Snapshot} (checked : s.check = .ok ()) (p : Snapshot.Plan) :
    ordered s p ↔ s.validate p = .ok () ∧ work p = s.requests.map Snapshot.Request.id := by
  simp only [ordered, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨id, rows⟩, capacity⟩
    split at rows <;> [rename_i h; contradiction]
    simp only [decide_eq_true_eq] at rows
    have same : p.selected.map Snapshot.Selection.requestId = s.requests.map Snapshot.Request.id := by
      simp only [Array.ext_iff, Array.size_map, Array.getElem_map]
      exact ⟨h.symm, fun i _ hi => (rows ⟨i, hi⟩).1.symm⟩
    refine ⟨(Snapshot.validate_iff_constraints ..).mpr ⟨checked, id, ?_, ?_, capacity⟩, same⟩
    · rw [← Array.toList_map, same, Array.toList_map]
      exact s.checked_requests checked
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_def.mpr hx)
      have lt : i < s.requests.size := h.symm ▸ hi
      have row := rows ⟨i, lt⟩
      exact ⟨_, Array.getElem_mem_toList lt, row.1, row.2.1, Array.mem_def.mp row.2.2⟩
  · rintro ⟨valid, same⟩
    obtain ⟨_, id, _, _, capacity⟩ := (Snapshot.validate_iff_constraints ..).mp valid
    refine ⟨⟨id, ?_⟩, capacity⟩
    obtain ⟨size, exactRows⟩ := aligned valid (List.Subset.refl _) same
    rw [dite_eq_left size, decide_eq_true_eq]
    exact exactRows

private def restore (c : Comparison) (source : Array Snapshot.Request) (projection : Snapshot)
    (built : c.inputs = some (source, projection)) (reply : Snapshot.Plan) :
    Option (Proposal c.snapshot c.incumbent) :=
  if checked : ordered projection reply then
    have ⟨valid, ids, aligned, sub, hardValid⟩ := checkedInputs built
    have ⟨ok, same⟩ := (ordered_iff valid reply).mp checked
    have hard := hardValid ok
    have work_eq := same.trans ids
    let a := recover c.snapshot reply source hard sub (work_eq.trans aligned.symm)
    some ⟨a.val, a.property.symm ▸
      ⟨by simpa only [hardPlan, work, Array.map_map, Function.comp_def] using work_eq, hard⟩⟩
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

-- Direct and forecast decisions observe only the checked proposal's value.
private theorem observed_judge (checked : Option (Proposal snapshot incumbent)) :
    (judge checked).observed = (checked.map Subtype.val).elim (incumbent, some .declined)
      (fun plan => (plan, some (if plan = incumbent then .preserved else .changed))) := by
  cases checked with
  | none => rfl
  | some p =>
    simp only [judge, Option.map_some, Option.elim]
    split <;> rename_i eq <;> simp only [eq, Advice.observed]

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
  match comparison.inputs.attach, reply with
  | some ⟨(rs, p), built⟩, some proposed => judge (restore comparison rs p built proposed)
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
  cases built : c.inputs with
  | none => simp only [finishObserved, resolve, Comparison.projection, Option.attach_eq_none_iff.mpr built, built]; rfl
  | some input =>
    obtain ⟨rs, p⟩ := input
    have sent : c.projection = some p := by simp [Comparison.projection, built]
    simp only [finishObserved, resolve, sent, Option.attach_eq_some _ ⟨(rs, p), built⟩]
    cases reply with
    | none => rfl
    | some plan =>
      obtain ⟨valid, ids⟩ := Comparison.projection_checked sent
      simp only [observed_judge, restore, Option.map_dite, Subtype.property (recover ..),
        dite_eq_ite, ordered_iff valid, ids, work, hardPlan, apply_ite Option.elim]
      split <;> rfl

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
  obtain ⟨⟨_, _⟩, built, rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨_, _, _, _, hardValid⟩ := checkedInputs built
  refine ⟨hardValid valid, ?_⟩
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
  · unfold result
    rw [observed_judge]
    cases Option.map Subtype.val _ <;> rfl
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
  simp only [direct, result, nonempty, Bool.false_eq_true, ↓reduceIte, observed_judge, checkProposal_eq,
    apply_ite Option.elim]
  split <;> rfl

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
