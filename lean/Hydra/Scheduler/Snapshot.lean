module

public import Hydra.Scheduler.Placement
import all Hydra.Scheduler.Placement
import all Hydra.Denotation.Capacity
import all Hydra.Denotation.Reservation
import Std.Data.HashSet.Lemmas

/-! Plan both evaluation and realization requests from one supplied observation.
The caller supplies ordered eligible alternatives and the load still charged
to each declared resource. The snapshot identity correlates the reply with
that observation. Its coherence and the continued eligibility of the work
belong to the caller. A plan must be rechecked by the reservation authority
before dispatch. -/

namespace Hydra.Scheduler
namespace Snapshot

/-- One dimension of the shared resource accounting in this snapshot. -/
public structure Resource where
  /-- The identifier of this resource dimension in the snapshot. -/
  name : String
  /-- The maximum aggregate charge on this resource. -/
  limit : Nat
  /-- All load counted by the policy, including unsettled superseded work. -/
  held : Nat
  deriving DecidableEq, Repr

/-- Evaluation and realization use the same placement rule. -/
public inductive Kind where
  | evaluation
  | realization
  deriving DecidableEq, Repr

/-- An eligible option offered by the caller for one request. -/
public structure Alternative where
  /-- This alternative's identity within its request. -/
  id : String
  /-- The machine named by the offered placement. -/
  machine : String
  /-- The charges in the snapshot's resource order, including explicit zeroes. -/
  charges : Array Nat
  deriving DecidableEq, Repr

/-- An identified request and its ordered eligible alternatives. -/
public structure Request where
  /-- The logical work identity within this snapshot. -/
  id : String
  /-- The kind of work to place. -/
  kind : Kind
  /-- The caller's ranked, compatible placements for this work. -/
  alternatives : Array Alternative
  deriving DecidableEq, Repr

end Snapshot

/-- The caller's finite observation and candidate order. -/
public structure Snapshot where
  /-- An opaque correlation identity supplied by the caller. -/
  id : String
  /-- Resource dimensions in charge-vector order. -/
  resources : Array Snapshot.Resource
  /-- Offered requests in the order chosen by the caller. -/
  requests : Array Snapshot.Request
  deriving DecidableEq, Repr

namespace Snapshot

/-- A selection preserves the complete offer and its request attribution. -/
public structure Selection where
  /-- The offered request receiving this placement. -/
  requestId : String
  /-- The offered kind of the selected request. -/
  kind : Kind
  /-- The exact alternative selected from that request. -/
  alternative : Alternative
  deriving DecidableEq, Repr

/-- The ordered selections made against the named observation. -/
public structure Plan where
  /-- The correlation identity of the input snapshot. -/
  snapshotId : String
  /-- The selections in the order checked against accumulated capacity. -/
  selected : Array Selection
  deriving DecidableEq, Repr

private def requireNames (kind : String) (values : Array String) : Except String Unit := do
  let mut seen : Std.HashSet String := ∅
  for value in values do
    if value.trimAscii.isEmpty then throw s!"{kind} has a blank identifier"
    let (present, next) := seen.containsThenInsert value
    if present then throw s!"duplicate {kind} identifier {repr value}"
    seen := next

private def check (snapshot : Snapshot) : Except String Unit := do
  if snapshot.id.trimAscii.isEmpty then throw "snapshot identifier is blank"
  requireNames "resource" (snapshot.resources.map (·.name))
  requireNames "request" (snapshot.requests.map (·.id))
  for resource in snapshot.resources do
    if resource.limit < resource.held then
      throw s!"resource {repr resource.name} already holds {resource.held}, above limit {resource.limit}"
  for request in snapshot.requests do
    requireNames s!"alternative for request {repr request.id}" (request.alternatives.map (·.id))
    for alternative in request.alternatives do
      let label := s!"alternative {repr alternative.id} for request {repr request.id}"
      if alternative.machine.trimAscii.isEmpty then throw s!"{label} has a blank machine"
      if alternative.charges.size != snapshot.resources.size then
        throw s!"{label} supplies {alternative.charges.size} charges for {snapshot.resources.size} resources"

-- One initial allocation represents the observed baseline vector.
private abbrev Allocation := Option Selection
private abbrev Proposal := Reservation.Proposal Allocation Selection

private def initial : Reservation.State Allocation Unit :=
  ⟨{none}, ()⟩

private def limit (snapshot : Snapshot) (_ : Unit) (dimension : Fin snapshot.resources.size) : Nat :=
  snapshot.resources[dimension.val].limit

private def charge (snapshot : Snapshot) (_ : Unit) (allocation : Allocation)
    (dimension : Fin snapshot.resources.size) : Nat :=
  let resource := snapshot.resources[dimension.val]
  match allocation with
  | none => resource.held
  | some selection => selection.alternative.charges[dimension.val]?.getD (resource.limit + 1)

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

private theorem choices_interpret (snapshot : Snapshot)
    (valid : Placement.Valid (limit snapshot) (charge snapshot) offered offered
      (items snapshot) initial (simulate snapshot)) :
    choices (interpret snapshot) = (simulate snapshot).choices := by
  unfold choices interpret
  simp only [Array.toList_map, List.map_map]
  calc
    _ = (simulate snapshot).choices.map _root_.id := by
      apply List.map_congr_left
      intro choice member
      obtain ⟨item, supplied, name, included⟩ := valid.offered choice member
      obtain ⟨request, _, rfl⟩ := List.mem_map.mp supplied
      obtain ⟨alternative, _, exactOffer⟩ := List.mem_map.mp included
      rcases choice with ⟨key, chosen⟩
      change request.id = key at name
      subst key
      change _ = chosen at exactOffer
      subst chosen
      rfl
    _ = _ := List.map_id _

/-- Every successful plan passes the same exact, cumulative placement check
available to other plan producers. -/
public theorem plan_valid (snapshot : Snapshot) (result : Plan)
    (planned : plan snapshot = .ok result) :
    validate snapshot result = .ok () := by
  cases schema : check snapshot with
  | error message => simp [plan, schema] at planned
  | ok response =>
    cases response
    have same : interpret snapshot = result := by simpa [plan, schema] using planned
    subst result
    have valid : Placement.Valid (limit snapshot) (charge snapshot) offered offered
        (items snapshot) initial (simulate snapshot) :=
      Placement.plan_valid (limit snapshot) (charge snapshot) offered offered initial (items snapshot)
    have accepted := (Placement.validate_iff (limit snapshot) (charge snapshot) offered offered
      initial (simulate snapshot).simulated (items snapshot) (simulate snapshot).choices).mpr valid
    have replay : Placement.validate (limit snapshot) (charge snapshot) offered offered initial
        (items snapshot) (choices (interpret snapshot)) = some (simulate snapshot).simulated := by
      rwa [choices_interpret snapshot valid]
    have correlation : (interpret snapshot).snapshotId = snapshot.id := rfl
    simp [validate, schema, correlation, replay]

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
  constructor
  · intro accepted
    cases schema : check snapshot with
    | error message => simp [validate, schema, Bind.bind, Except.bind] at accepted
    | ok response =>
      cases response
      by_cases identity : result.snapshotId = snapshot.id
      · cases replay : Placement.validate (limit snapshot) (charge snapshot) offered offered initial
            (items snapshot) (choices result) with
        | none => simp [validate, schema, identity, replay, Bind.bind, Except.bind, throw] at accepted
        | some final =>
          exact ⟨schema, identity, final, (Placement.validate_iff (limit snapshot) (charge snapshot)
            offered offered initial final (items snapshot) (choices result)).mp replay⟩
      · simp [validate, schema, identity, Bind.bind, Except.bind, throw] at accepted
  · rintro ⟨schema, identity, final, valid⟩
    have replay := (Placement.validate_iff (limit snapshot) (charge snapshot) offered offered initial
      final (items snapshot) (choices result)).mpr valid
    simp [validate, schema, identity, replay]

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
  obtain ⟨schema, _, _⟩ := (validate_iff snapshot _).mp original
  obtain ⟨_, _, final, valid⟩ := (validate_iff { snapshot with id, requests } result).mp accepted
  have lifted : Placement.Valid (limit snapshot) (charge snapshot) offered offered
      (items snapshot) initial ⟨choices result, final⟩ := by
    refine ⟨valid.feasible, valid.unique, ?_⟩
    intro choice selected
    obtain ⟨item, listed, key, supplied⟩ := valid.offered choice selected
    obtain ⟨request, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨workItem request, List.mem_map.mpr ⟨request, included member, rfl⟩, key, supplied⟩
  have replay := (Placement.validate_iff (limit snapshot) (charge snapshot) offered offered initial
    final (items snapshot) (choices result)).mpr lifted
  have sameChoices : choices { result with snapshotId := snapshot.id } = choices result := rfl
  simp [validate, schema, sameChoices, replay]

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
    have picked : (selection.requestId, proposal selection) ∈ choices result :=
      List.mem_map.mpr ⟨selection, member, rfl⟩
    obtain ⟨item, listed, _, supplied⟩ := valid.offered _ picked
    obtain ⟨request, present, rfl⟩ := List.mem_map.mp listed
    obtain ⟨alternative, altPresent, same⟩ := List.mem_map.mp supplied
    have exactSelection : (⟨request.id, request.kind, alternative⟩ : Selection) = selection :=
      congrArg Reservation.Proposal.claim same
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
      have disjoint : Disjoint start.held (proposal selection).allocations.toFinset := by
        unfold Reservation.State.admissible at permitted
        exact permitted.2.1
      rw [ih continued, Capacity.load_union (charge snapshot ()) disjoint]
      simp [Capacity.load, proposal, Nat.add_assoc]

private theorem limits_of_resource_check (resources : List Resource) (message : Resource → String)
    (checked : (forIn resources () (fun resource _ => do
      if resource.limit < resource.held then throw (message resource)
      return .yield ()) : Except String Unit) = .ok ()) :
    ∀ resource ∈ resources, resource.held ≤ resource.limit := by
  induction resources with
  | nil => simp
  | cons head tail ih =>
    by_cases over : head.limit < head.held
    · simp [List.forIn_cons, over, Bind.bind, Except.bind, throw] at checked
    · intro resource member
      rcases List.mem_cons.mp member with rfl | contained
      · exact Nat.le_of_not_gt over
      · apply ih _ resource contained
        simpa [List.forIn_cons, over, Bind.bind, Except.bind, Pure.pure, Except.pure] using checked

private theorem checked_baseline (snapshot : Snapshot) (checked : check snapshot = .ok ()) :
    ∀ dimension : Fin snapshot.resources.size, (snapshot.resources[dimension.val]).held ≤
      (snapshot.resources[dimension.val]).limit := by
  by_cases blank : snapshot.id.trimAscii.isEmpty
  · simp [check, blank, Bind.bind, Except.bind, throw] at checked
  · cases namedResources : requireNames "resource" (snapshot.resources.map (·.name)) with
    | error message => simp [check, blank, namedResources, Bind.bind, Except.bind] at checked
    | ok resourcesAccepted =>
      cases namedRequests : requireNames "request" (snapshot.requests.map (·.id)) with
      | error message =>
        simp [check, blank, namedResources, namedRequests, Bind.bind, Except.bind] at checked
      | ok requestsAccepted =>
        simp only [check, ite_eq_right blank, namedResources, namedRequests] at checked
        rw [← Array.forIn_toList (xs := snapshot.resources)] at checked
        generalize replay : (forIn snapshot.resources.toList () (fun (resource : Resource) _ => do
          if resource.limit < resource.held then
            throw s!"resource {repr resource.name} already holds {resource.held}, above limit {resource.limit}"
          return .yield ()) : Except String Unit) = baseline at checked
        cases checkResult : baseline with
        | error message => simp [checkResult, Bind.bind, Except.bind] at checked
        | ok baselineAccepted =>
          cases baselineAccepted
          intro dimension
          exact limits_of_resource_check snapshot.resources.toList _ (replay.trans checkResult)
            _ (Array.getElem_mem_toList dimension.isLt)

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

-- Exact equality includes kind, machine and charges. The two identifiers
-- select a bucket, and a hash collision cannot certify membership.
private instance : Hashable Selection := ⟨fun s => hash (s.requestId, s.alternative.id)⟩

private def unique : List String → Std.HashSet String → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && unique xs (seen.insert x)

private def offers (s : Snapshot) : Std.HashSet Selection :=
  Std.HashSet.ofList (s.requests.toList.flatMap fun r =>
    r.alternatives.toList.map fun a => ⟨r.id, r.kind, a⟩)

private def bounded (s : Snapshot) (xs : List Selection) : Bool :=
  (List.finRange s.resources.size).all fun i =>
    decide (s.resources[i.val].held +
      (xs.map fun x => charge s () (some x) i).sum ≤ s.resources[i.val].limit)

private def fits (s : Snapshot) (p : Plan) : Bool :=
  let xs := p.selected.toList
  unique (xs.map Selection.requestId) ∅ &&
    (xs.isEmpty || xs.all (offers s).contains) && bounded s xs

/-- Validate with an index of exact offers and one total per resource.
Every selected charge is nonnegative, so bounding the entire list also
bounds every prefix in the supplied order. -/
public def validateFast (s : Snapshot) (p : Plan) : Except String Unit := do
  check s
  if p.snapshotId != s.id then
    throw s!"plan snapshot {repr p.snapshotId} differs from {repr s.id}"
  unless fits s p do
    throw "plan must select exact offered alternatives at most once per request and fit the resource limits"

private theorem unique_iff (xs : List String) (seen : Std.HashSet String) :
    unique xs seen = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [unique]
  | cons y ys ih =>
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true', ih, List.nodup_cons,
      List.forall_mem_cons, Std.HashSet.mem_insert, beq_iff_eq]
    have disj : seen.contains y = false ↔ y ∉ seen := by
      rw [← Std.HashSet.contains_iff_mem, Bool.eq_false_iff]
    rw [disj]
    constructor
    · rintro ⟨hy, hn, h⟩
      exact ⟨⟨fun m => h y m (.inl rfl), hn⟩, hy, fun x m g => h x m (.inr g)⟩
    · rintro ⟨⟨fresh, hn⟩, hy, h⟩
      exact ⟨hy, hn, fun x m h' => h'.elim (fun eq => fresh (eq.symm ▸ m)) (h x m)⟩

private theorem offers_iff (s : Snapshot) (x : Selection) :
    (offers s).contains x = true ↔ ∃ r ∈ s.requests.toList,
      r.id = x.requestId ∧ r.kind = x.kind ∧ x.alternative ∈ r.alternatives.toList := by
  rw [Std.HashSet.contains_iff_mem, offers, Std.HashSet.mem_ofList, List.contains_iff_mem]
  constructor
  · intro m
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp m
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨r, hr, rfl, rfl, ha⟩
  · rintro ⟨r, hr, eq₁, eq₂, ha⟩
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, ha, by simp [eq₁, eq₂]⟩⟩

private theorem feasible_of_sum (s : Snapshot) (xs : List Selection)
    (held : Finset Allocation)
    (uniq : (xs.map Selection.requestId).Nodup)
    (fresh : ∀ x ∈ xs, some x ∉ held)
    (bound : ∀ i, Capacity.load (charge s ()) held i +
        (xs.map fun x => charge s () (some x) i).sum ≤ limit s () i) :
    ∃ final, Placement.Feasible (limit s) (charge s) offered offered
      (⟨held, ()⟩ : Reservation.State Allocation Unit)
      (xs.map fun x => (x.requestId, proposal x)) final := by
  induction xs generalizing held with
  | nil => exact ⟨_, .nil _⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at uniq
    have apart : Disjoint held (proposal x).allocations.toFinset := by
      simp [proposal, Finset.disjoint_singleton_right, fresh x (by simp)]
    have remaining : ∀ i, Capacity.load (charge s ()) (held ∪ (proposal x).allocations.toFinset) i +
        (xs.map fun y => charge s () (some y) i).sum ≤ limit s () i := by
      intro i
      rw [Capacity.load_union (charge s ()) apart]
      simpa [Capacity.load, proposal, Nat.add_assoc] using bound i
    have safe : ∀ y ∈ xs, some y ∉ held ∪ (proposal x).allocations.toFinset := by
      intro y hy
      have diff : y ≠ x := by
        rintro rfl
        exact uniq.1 (List.mem_map.mpr ⟨_, hy, rfl⟩)
      simp [proposal, diff, fresh y (List.mem_cons_of_mem _ hy)]
    obtain ⟨final, trace⟩ := ih _ uniq.2 safe remaining
    refine ⟨final, .cons ?_ trace⟩
    exact ⟨by simp [proposal], apart, trivial, trivial, fun i => Nat.le_trans (Nat.le_add_right _ _) (remaining i)⟩

private theorem fits_iff (s : Snapshot) (p : Plan) (schema : check s = .ok ())
    (identity : p.snapshotId = s.id) : fits s p = true ↔ validate s p = .ok () := by
  have offeredList : ∀ xs : List Selection, (xs.isEmpty || xs.all (offers s).contains) = true ↔
      ∀ x ∈ xs, ∃ r ∈ s.requests.toList, r.id = x.requestId ∧ r.kind = x.kind ∧
        x.alternative ∈ r.alternatives.toList := by
    intro xs
    cases xs <;> simp [offers_iff, List.all_eq_true, -Std.HashSet.contains_iff_mem]
  simp only [fits, Bool.and_eq_true, unique_iff, offeredList, bounded, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨nodup, _⟩, offeredAll⟩, capacity⟩
    obtain ⟨final, trace⟩ := feasible_of_sum s p.selected.toList {none} nodup
      (by simp) (fun i => by simpa [Capacity.load, charge, limit] using capacity i (List.mem_finRange i))
    refine (validate_iff s p).mpr ⟨schema, identity, final, trace, ?_, ?_⟩
    · simpa [choices, List.map_map, Function.comp_def] using nodup
    · intro choice picked
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp picked
      obtain ⟨r, hr, hid, hk, ha⟩ := offeredAll x hx
      exact ⟨workItem r, List.mem_map.mpr ⟨r, hr, rfl⟩, hid,
        List.mem_map.mpr ⟨_, ha, by simp [hid, hk]⟩⟩
  · intro ok
    obtain ⟨_, n, o⟩ := validate_selections s p ok
    exact ⟨⟨⟨n, by simp⟩, o⟩, fun i _ => validate_capacity s p ok i⟩

/-- Compiled calls can replace reservation replay by the indexed check.
The two functions agree on every result, including errors. -/
@[csimp] public theorem validate_eq_fast : @validate = @validateFast := by
  funext s p
  cases schema : check s with
  | error e => simp [validate, validateFast, schema, Bind.bind, Except.bind]
  | ok u =>
    cases u
    by_cases identity : p.snapshotId = s.id
    · have cond := fits_iff s p schema identity
      cases replay : Placement.validate (limit s) (charge s) offered offered initial
          (items s) (choices p) with
      | none =>
        have bad : fits s p = false := Bool.eq_false_iff.mpr (by
          intro fit
          have ok := cond.mp fit
          simp [validate, schema, identity, replay, Bind.bind, Except.bind, throw] at ok)
        simp [validate, validateFast, bad, schema, identity, replay]
      | some final =>
        have good := cond.mpr (by simp [validate, schema, identity, replay])
        simp [validate, validateFast, good, schema, identity, replay]
    · simp [validate, validateFast, schema, identity, Bind.bind, Except.bind, throw]; rfl

-- Plan from the same ordered offers as Placement.planFrom. Retain the
-- dimension totals after each success instead of summing all prior charges
-- for every candidate. A rejected offer leaves both indices untouched.
private abbrev Loads (s : Snapshot) := Vector Nat s.resources.size

private def addLoad (s : Snapshot) (loads : Loads s) (x : Selection) : Loads s :=
  Vector.ofFn fun i => loads[i.val] + charge s () (some x) i

private def canPlace (s : Snapshot) (loads : Loads s) (x : Selection) : Bool :=
  decide (∀ i : Fin s.resources.size, loads[i.val] + charge s () (some x) i ≤ limit s () i)

private def pick (s : Snapshot) (loads : Loads s) (r : Request) : Option Alternative :=
  r.alternatives.toList.find? fun a => canPlace s loads ⟨r.id, r.kind, a⟩

private def scan (s : Snapshot) (loads : Loads s) (seen : Std.HashSet String)
    (out : Array Selection) : List Request → Array Selection
  | [] => out
  | r :: rs =>
    if r.id ∈ seen then scan s loads seen out rs
    else
      match pick s loads r with
      | none => scan s loads seen out rs
      | some a =>
        let x : Selection := ⟨r.id, r.kind, a⟩
        scan s (addLoad s loads x) (seen.insert r.id) (out.push x) rs

/-- Greedy planner with a running total per resource and an index of selected
request identifiers. Both requests and alternatives retain the caller's order. -/
public def planFast (s : Snapshot) : Except String Plan := do
  check s
  let loads : Loads s := Vector.ofFn fun i => s.resources[i.val].held
  return ⟨s.id, scan s loads ∅ #[] s.requests.toList⟩

private abbrev Held := Finset Allocation

private def Totals (s : Snapshot) (loads : Loads s) (held : Held) : Prop :=
  ∀ i : Fin s.resources.size, loads[i.val] = Capacity.load (charge s ()) held i

private def extend (held : Held) (x : Selection) : Held :=
  held ∪ (proposal x).allocations.toFinset

private theorem add_exact {s : Snapshot} {loads : Loads s} {held : Held} {x : Selection}
    (totals : Totals s loads held) (fresh : some x ∉ held) :
    Totals s (addLoad s loads x) (extend held x) := by
  have apart : Disjoint held (proposal x).allocations.toFinset := by
    simp [proposal, Finset.disjoint_singleton_right, fresh]
  intro i
  rw [extend, Capacity.load_union (charge s ()) apart]
  simp [addLoad, totals i, Capacity.load, proposal]

private theorem canPlace_iff {s : Snapshot} {loads : Loads s} {held : Held} {x : Selection}
    (totals : Totals s loads held) (fresh : some x ∉ held) :
    canPlace s loads x = true ↔
      (Reservation.State.reserve (limit s) (charge s) offered offered
        ⟨held, ()⟩ (proposal x)).1 = true := by
  rw [Reservation.State.reserve_succeeds_iff]
  have apart : Disjoint held (proposal x).allocations.toFinset := by
    simp [proposal, Finset.disjoint_singleton_right, fresh]
  simp only [Reservation.State.admissible, apart, offered, true_and, canPlace, decide_eq_true_eq]
  have singleton : (proposal x).allocations.Nodup := by simp [proposal]
  simp only [singleton, true_and]
  apply forall_congr'
  intro i
  rw [← show (addLoad s loads x)[i.val] =
    Capacity.load (charge s ()) (held ∪ (proposal x).allocations.toFinset) i from add_exact totals fresh i]
  simp [addLoad]

private theorem pick_exact {s : Snapshot} {loads : Loads s} {held : Held}
    (totals : Totals s loads held) (r : Request)
    (fresh : ∀ a, some (Selection.mk r.id r.kind a) ∉ held) :
    Placement.firstAlternative (limit s) (charge s) offered offered ⟨held, ()⟩
        (workItem r).alternatives =
      (pick s loads r).map fun a =>
        let x : Selection := ⟨r.id, r.kind, a⟩
        (proposal x, ⟨extend held x, ()⟩) := by
  simp only [Placement.firstAlternative, workItem, pick]
  induction r.alternatives.toList with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.findSome?_cons, List.find?_cons]
    by_cases fits : canPlace s loads ⟨r.id, r.kind, a⟩ = true
    · have permitted := (canPlace_iff totals (fresh a)).mp fits
      simp only [fits, permitted, ite_true, Option.map_some]
      rw [Reservation.State.reserve_state_of_success _ _ _ _ _ _ permitted]
      rfl
    · have denied := mt (canPlace_iff totals (fresh a)).mpr fits
      simpa [fits, denied] using ih

-- Totals mirror the simulated reservation state. The index tracks selected
-- work, so an unselected request also has no allocation in the held set.
private theorem scan_exact (s : Snapshot) (rs : List Request)
    (loads : Loads s) (seen : Std.HashSet String) (out : Array Selection)
    (held : Held) (selected : Finset String)
    (totals : Totals s loads held)
    (names : ∀ key, key ∈ seen ↔ key ∈ selected)
    (covered : ∀ x, some x ∈ held → x.requestId ∈ selected) :
    (scan s loads seen out rs).toList =
      out.toList ++ (Placement.planFrom (limit s) (charge s) offered offered
        ⟨held, ()⟩ selected (rs.map workItem)).choices.map (·.2.claim) := by
  induction rs generalizing loads seen out held selected with
  | nil => simp [scan, Placement.planFrom]
  | cons r rs ih =>
    rw [scan, List.map_cons, Placement.planFrom]
    have key : (workItem r).work = r.id := rfl
    simp only [key, names]
    split
    · exact ih _ _ _ _ _ totals names covered
    · rename_i missed
      have fresh : ∀ a, some (Selection.mk r.id r.kind a) ∉ held :=
        fun _ member => missed (covered _ member)
      rw [pick_exact totals r fresh]
      cases h : pick s loads r with
      | none => exact ih _ _ _ _ _ totals names covered
      | some a =>
        let x := Selection.mk r.id r.kind a
        have more : ∀ k, k ∈ seen.insert r.id ↔ k ∈ insert r.id selected := by
          intro k
          rw [Std.HashSet.mem_insert, beq_iff_eq, names, Finset.mem_insert, eq_comm]
        have still : ∀ y, some y ∈ extend held x → y.requestId ∈ insert r.id selected := by
          intro y member
          simp only [extend, proposal, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, Option.some.injEq] at member
          rcases member with old | rfl
          · exact Finset.mem_insert_of_mem (covered y old)
          · exact Finset.mem_insert_self _ _
        have rest := ih _ _ (out.push x) _ _ (add_exact totals (fresh a)) more still
        simpa [x, proposal] using rest

private theorem scan_interpret (s : Snapshot) :
    scan s (Vector.ofFn fun i => s.resources[i.val].held) ∅ #[] s.requests.toList =
      (interpret s).selected := by
  apply Array.toList_inj.mp
  have totals : Totals s (Vector.ofFn fun i => s.resources[i.val].held) initial.held := by
    intro i
    simp [initial, Capacity.load, charge]
  have exactScan := scan_exact s s.requests.toList _ ∅ #[] initial.held ∅ totals
    (by simp) (by simp [initial])
  simpa [interpret, simulate, Placement.plan, items, initial] using exactScan

/-- Compiled snapshot planning preserves the full reference result, including
schema errors, skipped requests and the first fitting choice at every tie. -/
@[csimp] public theorem plan_eq_fast : @plan = @planFast := by
  funext s
  simp only [plan, planFast, scan_interpret]
  rfl

end Snapshot
end Hydra.Scheduler
