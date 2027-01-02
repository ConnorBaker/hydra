module

public import HydraPlacementApi.Snapshot.Basic
public import HydraPlacement.Placement
public import HydraFoundation.Distinct
import all HydraPlacement.Placement
import HydraCompletionApi.Capacity
import HydraCompletionApi.Reservation
import Std.Data.HashMap.Lemmas

/-! Reservation semantics and correspondence for snapshot planning and validation. -/

namespace Hydra.Scheduler.Snapshot

private abbrev Proposal := Reservation.Proposal Allocation Selection

private def initial : Reservation.State Allocation Unit :=
  ⟨{none}, ()⟩

private def offered (_ : Reservation.State Allocation Unit) (_ : Proposal) : Prop :=
  True

private instance : DecidableRel offered := fun _ _ => isTrue trivial

private def proposal (selection : Selection) : Proposal :=
  ⟨selection, [some selection]⟩

private def workItem (request : Request) : Placement.WorkItem String Allocation Selection :=
  ⟨request.id, request.alternatives.toList.map fun alternative =>
    proposal ⟨request.id, request.kind, alternative⟩⟩

private def items (snapshot : Snapshot) : List (Placement.WorkItem String Allocation Selection) :=
  snapshot.requests.toList.map workItem

private def simulate (snapshot : Snapshot) : Placement.Plan String Allocation Selection Unit :=
  Placement.plan (limit snapshot) (charge snapshot) offered offered initial (items snapshot)

private def interpret (snapshot : Snapshot) : Plan :=
  ⟨snapshot.id, (simulate snapshot).choices.toArray.map (·.2.claim)⟩

/-- Check the supplied snapshot, then select the first fitting alternative for
each request in its given order. Requests for which no offer fits are omitted.
An empty dimension list imposes no capacity constraints. -/
public def plan (snapshot : Snapshot) : Except String Plan := do
  check snapshot
  return interpret snapshot

private def choices (plan : Plan) : List (String × Proposal) :=
  plan.selected.toList.map fun selected => (selected.requestId, proposal selected)

/-- Check a proposed result against the same supplied snapshot. The validator
checks each complete offer, at most one choice per request, and cumulative
load throughout the order of the selected batch. -/
public def validate (snapshot : Snapshot) (result : Plan) : Except String Unit := do
  check snapshot
  if result.snapshotId != snapshot.id then
    throw s!"plan snapshot {repr result.snapshotId} differs from {repr snapshot.id}"
  if (Placement.validate (limit snapshot) (charge snapshot) offered offered initial
      (items snapshot) (choices result)).isNone then
    throw "plan must select exact offered alternatives at most once per request and fit the resource limits"

-- Relate each complete reservation choice to the request and alternative that supplied it.
private theorem offered_iff {s : Snapshot} {c : String × Proposal} :
    (∃ item ∈ items s, item.work = c.1 ∧ c.2 ∈ item.alternatives) ↔
      ∃ r ∈ s.requests.toList, ∃ a ∈ r.alternatives.toList,
        (r.id, proposal ⟨r.id, r.kind, a⟩) = c := by
  constructor
  · rintro ⟨item, member, key, supplied⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, ha, picked⟩ := List.mem_map.mp supplied
    exact ⟨r, hr, a, ha, Prod.ext key picked⟩
  · rintro ⟨r, hr, a, ha, rfl⟩
    exact ⟨workItem r, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

private theorem choices_interpret (snapshot : Snapshot)
    (valid : Placement.Valid (limit snapshot) (charge snapshot) offered offered
      (items snapshot) initial (simulate snapshot)) :
    choices (interpret snapshot) = (simulate snapshot).choices := by
  simp only [choices, interpret, Array.toList_map, List.map_map]
  refine (List.map_congr_left (g := _root_.id) ?_).trans (List.map_id _)
  intro choice member
  obtain ⟨_, _, _, _, rfl⟩ := offered_iff.mp (valid.offered choice member)
  rfl

/-- The finite representation is well formed, the reply names the observation,
and the selected offers have a valid replay in the reservation model. -/
public def Valid (snapshot : Snapshot) (result : Plan) : Prop :=
    check snapshot = .ok () ∧ result.snapshotId = snapshot.id ∧
    ∃ final, Placement.Valid (limit snapshot) (charge snapshot) offered offered
      (items snapshot) initial ⟨choices result, final⟩

/-- The executable snapshot check accepts exactly the replies interpreted by
the snapshot's placement contract. -/
public theorem validate_iff (snapshot : Snapshot) (result : Plan) :
    validate snapshot result = .ok () ↔ Valid snapshot result := by
  simp only [validate, Valid, ← Placement.validate_iff, ← Option.isSome_iff_exists]
  cases check snapshot <;> simp only [Bind.bind, Except.bind, reduceCtorEq, false_and, true_and]
  simp only [ite_eq_iff, throw, Pure.pure, Except.pure, reduceCtorEq, and_false, and_true,
    false_or, bne_iff_ne, ne_eq, not_not, Bool.not_eq_true, Option.isNone_eq_false_iff]

/-- Replaying no selections with the snapshot's own identity adds no constraints.
On malformed input, the exact schema error is preserved. -/
public theorem validate_empty (s : Snapshot) : s.validate ⟨s.id, #[]⟩ = s.check := by
  cases schema : s.check with
  | error _ => rw [validate, schema]; rfl
  | ok _ => exact (validate_iff ..).mpr ⟨schema, rfl, _, .nil _, List.nodup_nil, fun _ h => nomatch h⟩

/-- Every successful plan passes the same exact, cumulative placement check
available to other plan producers. -/
public theorem plan_valid (snapshot : Snapshot) (result : Plan)
    (planned : plan snapshot = .ok result) :
    validate snapshot result = .ok () := by
  rw [plan, bind_pure_comp, Except.map_eq_ok] at planned
  obtain ⟨⟨⟩, schema, rfl⟩ := planned
  have valid := Placement.plan_valid (limit snapshot) (charge snapshot) offered offered initial (items snapshot)
  refine (validate_iff snapshot _).mpr ⟨schema, rfl, (simulate snapshot).simulated, ?_⟩
  rw [choices_interpret snapshot valid]
  exact valid

/-- A valid placement for a subset of the original requests can be lifted to
the original snapshot. Each retained request includes all its original offers,
and the resource vector and held load are shared. The new reply correlation
uses the original snapshot identity. -/
public theorem validate_of_restriction (snapshot : Snapshot) (requests : Array Request)
    (id : String) (result : Plan)
    (original : validate snapshot ⟨snapshot.id, #[]⟩ = .ok ())
    (included : requests.toList ⊆ snapshot.requests.toList)
    (accepted : validate { snapshot with id, requests } result = .ok ()) :
    validate snapshot { result with snapshotId := snapshot.id } = .ok () := by
  rw [validate_empty] at original
  obtain ⟨_, _, final, valid⟩ := (validate_iff { snapshot with id, requests } result).mp accepted
  refine (validate_iff _ _).mpr ⟨original, rfl, final, valid.feasible, valid.unique, ?_⟩
  intro choice selected
  obtain ⟨r, hr, a, ha, rfl⟩ := offered_iff.mp (valid.offered choice selected)
  exact offered_iff.mpr ⟨r, included hr, a, ha, rfl⟩

/-- Validation preserves snapshot correlation and identifies at most one
exact offered alternative, with its original kind, for each selected work. -/
public theorem validate_selections (snapshot : Snapshot) (result : Plan)
    (accepted : validate snapshot result = .ok ()) :
    result.snapshotId = snapshot.id ∧
      (result.selected.toList.map Selection.requestId).Nodup ∧
      ∀ selection ∈ result.selected.toList, ∃ request ∈ snapshot.requests.toList,
        request.id = selection.requestId ∧ request.kind = selection.kind ∧
          selection.alternative ∈ request.alternatives.toList := by
  obtain ⟨_, identity, _, valid⟩ := (validate_iff snapshot result).mp accepted
  refine ⟨identity, ?_, ?_⟩
  · simpa [choices, List.map_map, Function.comp_def] using valid.unique
  · intro selection member
    obtain ⟨request, present, alternative, altPresent, same⟩ := offered_iff.mp
      (valid.offered _ (List.mem_map.mpr ⟨selection, member, rfl⟩))
    have exactSelection : (⟨request.id, request.kind, alternative⟩ : Selection) = selection :=
      congrArg (fun c => c.2.claim) same
    subst selection
    exact ⟨request, present, rfl, rfl, altPresent⟩

private theorem feasible_load (snapshot : Snapshot) (dimension : Fin snapshot.resources.size)
    (selections : List Selection) {start finish : Reservation.State Allocation Unit}
    (replayed : Placement.Feasible (limit snapshot) (charge snapshot) offered offered start
      (selections.map fun selected => (selected.requestId, proposal selected)) finish) :
    Capacity.load (charge snapshot ()) finish.held dimension =
      Capacity.load (charge snapshot ()) start.held dimension +
        (selections.map fun selected => charge snapshot () (some selected) dimension).sum := by
  induction selections generalizing start finish with
  | nil =>
    cases replayed
    simp
  | cons selection rest ih =>
    cases replayed with
    | cons permitted continued =>
      rw [ih continued, Capacity.load_union (charge snapshot ()) permitted.2.1]
      simp [Capacity.load, proposal, Nat.add_assoc]

-- A single induction covers both exact request lookup (value = id) and
-- alternative uniqueness (value = fun _ => ()).
private theorem requireNames_spec {α β : Type} {kind : String} {rows : Array α} {key : α → String}
    {value : α → β} {m : Std.HashMap String β} (ok : requireNames kind rows key value = .ok m) :
    (rows.toList.map key).Nodup ∧ ∀ k y, m[k]? = some y ↔
      ∃ x ∈ rows.toList, key x = k ∧ value x = y := by
  simp only [requireNames, ← Array.foldlM_toList, Std.HashMap.containsThenInsertIfNew_fst,
    Std.HashMap.containsThenInsertIfNew_snd, Std.HashMap.contains_iff_mem] at ok
  generalize rows.toList = xs at *
  induction xs using List.reverseRecOn generalizing m with
  | nil => cases ok; simp
  | append_singleton xs x ih =>
    simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure] at ok
    simp only [Bind.bind, Except.bind] at ok
    split at ok; · cases ok
    obtain ⟨nd, get⟩ := ih ‹_›
    split at ok; · cases ok
    split at ok; · cases ok
    rename_i fresh
    have absent : key x ∉ xs.map key := by
      rw [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists] at fresh
      rw [List.mem_map]
      rintro ⟨y, hy, same⟩
      exact fresh ⟨_, (get _ _).mpr ⟨y, hy, same, rfl⟩⟩
    cases ok
    rw [List.map_append, List.map_singleton, ← List.concat_eq_append, List.nodup_concat]
    refine ⟨⟨absent, nd⟩, fun k y => ?_⟩
    simp only [Std.HashMap.getElem?_insertIfNew, beq_iff_eq, List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left]
    rw [List.mem_map] at absent
    split
    · rw [Option.some.injEq]; grind only
    · rw [get]; grind only

-- Neither schema loop can stop early on success.
private theorem checked_rows {α : Type} {rows : Array α} {P : α → Prop}
    {body : α → PUnit → Except String (ForInStep PUnit)}
    (ok : forIn rows PUnit.unit body = .ok PUnit.unit)
    (step : ∀ x out, body x PUnit.unit = .ok out → out = .yield PUnit.unit ∧ P x) :
    ∀ x ∈ rows.toList, P x := by
  rw [← Array.forIn_toList] at ok
  generalize rows.toList = xs at ok ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, Except.bind] at ok
    split at ok; · cases ok
    obtain ⟨rfl, px⟩ := step x _ ‹_›
    exact List.forall_mem_cons.mpr ⟨px, ih ok⟩

private theorem checkedIndex {s : Snapshot} {requests : Std.HashMap String Request}
    (ok : s.checkIndex = .ok requests) : (s.requests.toList.map Request.id).Nodup ∧
    (∀ k r, requests[k]? = some r ↔ r ∈ s.requests.toList ∧ r.id = k) ∧
    (∀ i : Fin s.resources.size, s.resources[i.val].held ≤ s.resources[i.val].limit) ∧
    ∀ r ∈ s.requests.toList, (r.alternatives.toList.map Alternative.id).Nodup ∧
      ∀ a ∈ r.alternatives.toList, a.charges.size = s.resources.size := by
  simp only [checkIndex, Bind.bind, Except.bind] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i table checked
  obtain ⟨unique, get⟩ := requireNames_spec checked
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i _ rows
  cases ok
  refine ⟨unique, by simpa only [id_eq, ← and_assoc, exists_eq_right] using get,
    fun i => ?_, checked_rows rows ?_⟩
  · have le : s.resources.find? (fun r => r.limit < r.held) = none := by
      rwa [Option.eq_none_iff_forall_not_mem]
    simpa using Array.find?_eq_none.mp le _ (Array.getElem_mem i.isLt)
  intro r out row
  split at row; · cases row
  rename_i _ names
  split at row; · cases row
  rename_i _ offers
  cases row
  refine ⟨rfl, (requireNames_spec names).1, checked_rows offers ?_⟩
  intro a out offer
  split at offer; · cases offer
  split at offer; · cases offer
  cases offer
  rename_i width
  exact ⟨rfl, by simpa only [ne_eq, bne_iff_ne, not_not] using width⟩

/-- The schema rejects repeated work identities before planning or replay. -/
public theorem checked_requests (s : Snapshot) (checked : check s = .ok ()) :
    (s.requests.toList.map Request.id).Nodup := by
  obtain ⟨_, ok, _⟩ := Except.map_eq_ok.mp checked
  exact (checkedIndex ok).1

/-- Even resources unused by every offer have their outstanding load checked. -/
public theorem checked_baseline (snapshot : Snapshot) (checked : check snapshot = .ok ()) :
    ∀ dimension : Fin snapshot.resources.size, (snapshot.resources[dimension.val]).held ≤
      (snapshot.resources[dimension.val]).limit := by
  obtain ⟨_, ok, _⟩ := Except.map_eq_ok.mp checked
  exact (checkedIndex ok).2.2.1

/-- Within each checked request the offer identifiers are unique, and each
charge vector has exactly the declared width, including explicit zeros. -/
public theorem checked_alternatives (s : Snapshot) (checked : s.check = .ok ()) :
    ∀ r ∈ s.requests.toList, (r.alternatives.toList.map Alternative.id).Nodup ∧
      ∀ a ∈ r.alternatives.toList, a.charges.size = s.resources.size := by
  obtain ⟨_, ok, _⟩ := Except.map_eq_ok.mp checked
  exact (checkedIndex ok).2.2.2

/-- The validator bounds the held load plus the selected charges on every
declared dimension. Natural-number sums retain every selected charge. A
missing coordinate would incur a charge greater than the dimension's limit. -/
public theorem validate_capacity (snapshot : Snapshot) (result : Plan)
    (accepted : validate snapshot result = .ok ())
    (dimension : Fin snapshot.resources.size) :
    let resource := snapshot.resources[dimension.val]
    resource.held + (result.selected.toList.map fun selection =>
      selection.alternative.charges[dimension.val]?.getD (resource.limit + 1)).sum ≤
        resource.limit := by
  obtain ⟨schema, _, final, valid⟩ := (validate_iff snapshot result).mp accepted
  have initiallyWithin : Capacity.withinCapacity (limit snapshot ()) (charge snapshot ())
      initial.held := by
    intro index
    simpa [Capacity.load, initial, limit, charge] using checked_baseline snapshot schema index
  have within := Placement.Feasible.withinCapacity (limit snapshot) (charge snapshot)
    offered offered valid.feasible initiallyWithin dimension
  have finalContext : final.context = () := Subsingleton.elim _ _
  rw [finalContext, feasible_load snapshot dimension result.selected.toList valid.feasible] at within
  simpa [Capacity.load, initial, limit, charge] using within

private theorem proposal_disjoint {x : Selection} {held : Finset Allocation} (fresh : some x ∉ held) :
    Disjoint held (proposal x).allocations.toFinset := by
  simp [proposal, Finset.disjoint_singleton_right, fresh]

private theorem feasible_of_sum (s : Snapshot) (xs : List Selection)
    (held : Finset Allocation)
    (uniq : xs.Nodup)
    (fresh : ∀ x ∈ xs, some x ∉ held)
    (bound : ∀ i, Capacity.load (charge s ()) held i +
        (xs.map fun x => charge s () (some x) i).sum ≤ limit s () i) :
    ∃ final, Placement.Feasible (limit s) (charge s) offered offered
      (⟨held, ()⟩ : Reservation.State Allocation Unit)
      (xs.map fun x => (x.requestId, proposal x)) final := by
  induction xs generalizing held with
  | nil => exact ⟨_, .nil _⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at uniq
    rw [List.forall_mem_cons] at fresh
    have apart := proposal_disjoint fresh.1
    have remaining : ∀ i, Capacity.load (charge s ()) (held ∪ (proposal x).allocations.toFinset) i +
        (xs.map fun y => charge s () (some y) i).sum ≤ limit s () i := by
      intro i
      rw [Capacity.load_union (charge s ()) apart]
      simpa [Capacity.load, proposal, Nat.add_assoc] using bound i
    have safe : ∀ y ∈ xs, some y ∉ held ∪ (proposal x).allocations.toFinset := by
      intro y hy
      have diff : y ≠ x := fun h => uniq.1 (h ▸ hy)
      simpa [proposal, diff] using fresh.2 y hy
    obtain ⟨final, trace⟩ := ih _ uniq.2 safe remaining
    refine ⟨final, .cons ?_ trace⟩
    exact ⟨by simp [proposal], apart, trivial, trivial, fun i => Nat.le_trans (Nat.le_add_right _ _) (remaining i)⟩

/-- Checking totals in the reply array computes exactly the original sums. -/
public theorem bounded_iff (s : Snapshot) (xs : Array Selection) : s.bounded xs = true ↔
    ∀ i : Fin s.resources.size, s.resources[i.val].held +
      (xs.toList.map fun x => charge s () (some x) i).sum ≤ s.resources[i.val].limit := by
  simp only [bounded, decide_eq_true_eq, List.sum_eq_foldl_nat, List.foldl_map, Array.foldl_toList]

/-- A checkable description of validation without the reservation trace
or a particular request index. Nonnegative totals suffice for every prefix. -/
public theorem validate_iff_constraints (s : Snapshot) (p : Plan) : validate s p = .ok () ↔
    s.check = .ok () ∧ p.snapshotId = s.id ∧
    (p.selected.toList.map Selection.requestId).Nodup ∧
    (∀ x ∈ p.selected.toList, ∃ r ∈ s.requests.toList,
      r.id = x.requestId ∧ r.kind = x.kind ∧ x.alternative ∈ r.alternatives.toList) ∧
    s.bounded p.selected = true := by
  rw [bounded_iff]
  constructor
  · intro accepted
    obtain ⟨correlated, unique, selections⟩ := validate_selections s p accepted
    exact ⟨((validate_iff s p).mp accepted).1, correlated, unique, selections, validate_capacity s p accepted⟩
  · rintro ⟨schema, correlated, nodup, offeredAll, capacity⟩
    obtain ⟨final, trace⟩ := feasible_of_sum s p.selected.toList {none}
      (nodup.of_map Selection.requestId) (by simp)
      (fun i => by simpa [Capacity.load, charge, limit] using capacity i)
    refine (validate_iff ..).mpr ⟨schema, correlated, final, trace, ?_, ?_⟩
    · simpa [choices, List.map_map, Function.comp_def] using nodup
    · rw [choices, List.forall_mem_map]
      intro x hx
      obtain ⟨r, hr, hid, hk, ha⟩ := offeredAll x hx
      exact offered_iff.mpr ⟨r, hr, _, ha, by simp [hid, hk]⟩

private theorem fitsChecked_eq (s : Snapshot) (p : Plan) {requests : Std.HashMap String Request}
    (schema : s.checkIndex = .ok requests) : fitsChecked s p schema =
      (Placement.validate (limit s) (charge s) offered offered initial (items s) (choices p)).isSome := by
  have checked : s.check = .ok () := by rw [check, schema]; rfl
  apply Bool.eq_iff_iff.mpr
  simpa only [fitsChecked, Bool.and_eq_true, Array.allDistinctBy_eq_true_iff_nodup,
    Array.all_eq_true_iff_forall_mem, Option.any_eq_true, (checkedIndex schema).2.1, beq_iff_eq,
    Array.contains_iff_mem, Array.mem_def, and_assoc, Option.isSome_iff_exists, Placement.validate_iff,
    Valid, checked, true_and, choices] using
    (validate_iff_constraints s { p with snapshotId := s.id }).symm.trans (validate_iff ..)

/-- Compiled calls can replace reservation replay by the indexed check.
The two functions agree on every result, including errors. -/
@[csimp] public theorem validate_eq_fast : @validate = @validateFast := by
  funext s p
  unfold validateFast
  split
  · rename_i schema; rw [validate, check, schema]; rfl
  · rename_i schema
    simp only [validate, check, schema, fitsChecked_eq s p schema, ← Option.not_isSome]
    cases Placement.validate (limit s) (charge s) offered offered initial (items s) (choices p) <;> rfl

private abbrev Held := Finset Allocation

private def Totals (s : Snapshot) (loads : Loads s) (held : Held) : Prop :=
  ∀ i : Fin s.resources.size, loads[i.val] = Capacity.load (charge s ()) held i

private def extend (held : Held) (x : Selection) : Held :=
  held ∪ (proposal x).allocations.toFinset

private theorem add_exact {s : Snapshot} {loads : Loads s} {held : Held} {x : Selection}
    (totals : Totals s loads held) (fresh : some x ∉ held) :
    Totals s (addLoad s loads x) (extend held x) := by
  intro i
  rw [extend, Capacity.load_union (charge s ()) (proposal_disjoint fresh)]
  simp [addLoad, totals i, Capacity.load, proposal]

private theorem canPlace_iff {s : Snapshot} {loads : Loads s} {held : Held} {x : Selection}
    (totals : Totals s loads held) (fresh : some x ∉ held) :
    canPlace s loads x = true ↔
      (Reservation.State.reserve (limit s) (charge s) offered offered
        ⟨held, ()⟩ (proposal x)).1 = true := by
  rw [Reservation.State.reserve_succeeds_iff]
  simp only [Reservation.State.admissible, proposal_disjoint fresh, offered, true_and, canPlace,
    decide_eq_true_eq, show (proposal x).allocations.Nodup from List.nodup_singleton _]
  apply forall_congr'
  intro i
  have total := add_exact totals fresh i
  unfold extend at total
  rw [← total]
  simp [addLoad]

private theorem pick_exact {s : Snapshot} {loads : Loads s} {held : Held}
    (totals : Totals s loads held) (r : Request)
    (fresh : ∀ a, some (Selection.mk r.id r.kind a) ∉ held) :
    Placement.firstAlternative (limit s) (charge s) offered offered ⟨held, ()⟩
        (workItem r).alternatives =
      (pick s loads r).map fun a =>
        let x : Selection := ⟨r.id, r.kind, a⟩
        (proposal x, ⟨extend held x, ()⟩) := by
  rw [Placement.firstAlternative, workItem, pick, List.findSome?_map, ← Array.find?_toList,
    List.find?_eq_findSome?_guard, List.map_findSome?]
  congr 1
  funext a
  simp only [Function.comp_apply, Option.guard, canPlace_iff totals (fresh a)]
  split
  · rename_i accepted
    rw [Reservation.State.reserve_state_of_success _ _ _ _ _ _ accepted]; rfl
  · rfl

-- No remaining request has been selected or allocated by the simulation.
-- A successful choice preserves this because the request IDs are unique.
private theorem scan_exact (s : Snapshot) (rs : List Request)
    (loads : Loads s) (out : Array Selection) (held : Held) (selected : Finset String)
    (totals : Totals s loads held) (unique : (rs.map Request.id).Nodup)
    (fresh : ∀ r ∈ rs, r.id ∉ selected ∧ ∀ a, some (Selection.mk r.id r.kind a) ∉ held) :
    (rs.foldl (place s) (loads, out)).2.toList =
      out.toList ++ (Placement.planFrom (limit s) (charge s) offered offered
        ⟨held, ()⟩ selected (rs.map workItem)).choices.map (·.2.claim) := by
  induction rs generalizing loads out held selected with
  | nil => simp [Placement.planFrom]
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.forall_mem_cons] at fresh
    rw [List.foldl_cons, place, List.map_cons, Placement.planFrom, show (workItem r).work = r.id from rfl,
      ite_eq_right fresh.1.1, pick_exact totals r fresh.1.2]
    cases pick s loads r with
    | none => exact ih _ _ _ _ totals unique.2 fresh.2
    | some a =>
      let x := Selection.mk r.id r.kind a
      have rest := ih _ (out.push x) _ (insert r.id selected)
        (add_exact totals (fresh.1.2 a)) unique.2 (by
          intro y hy
          have other : y.id ≠ r.id := fun e => unique.1 (List.mem_map.mpr ⟨_, hy, e⟩)
          simpa [extend, proposal, other] using fresh.2 y hy)
      simpa [x, proposal] using rest

private theorem scan_interpret (s : Snapshot) (schema : check s = .ok ()) :
    (s.requests.foldl (place s) (Vector.ofFn fun i => s.resources[i.val].held, #[])).2 =
      (interpret s).selected := by
  apply Array.toList_inj.mp
  have totals : Totals s (Vector.ofFn fun i => s.resources[i.val].held) initial.held := by
    intro i
    simp [initial, Capacity.load, charge]
  have exactScan := scan_exact s s.requests.toList _ #[] initial.held ∅ totals
    (checked_requests s schema) (by simp [initial])
  simpa [interpret, simulate, Placement.plan, items, initial] using exactScan

/-- Compiled snapshot planning preserves the full reference result, including
schema errors, skipped requests and the first fitting choice at every tie. -/
@[csimp] public theorem plan_eq_fast : @plan = @planFast := by
  funext s
  unfold plan planFast
  cases schema : check s with
  | error _ => rfl
  | ok u => cases u; simp only [scan_interpret s schema]; rfl

end Hydra.Scheduler.Snapshot
