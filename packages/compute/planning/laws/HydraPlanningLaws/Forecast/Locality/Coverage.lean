module

public import HydraPlanning.Locality
public import HydraPlanning.Locality.Grouped
public import HydraPlacement.Snapshot
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
import all HydraPlanning.Locality
import all HydraPlanning.PhaseAdvice
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sections
import Mathlib.Algebra.BigOperators.Group.List.Basic
meta import HydraPlanning.Locality
meta import Mathlib.Data.List.MinMax
meta import Mathlib.Data.List.Sections

/-! Forecast locality coverage, grouped cost reduction, and exhaustive minimum
reference laws. -/

namespace Hydra.Scheduler.Locality

section Coverage

open PhaseAdvice

private theorem mapped {α β : Type} {xs : Array α} {ys : Array β}
    {f : α → Option β} {x : α} (ok : xs.mapM f = some ys) (member : x ∈ xs) :
    ∃ y, f x = some y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  obtain ⟨_, got, _⟩ := Option.map_eq_some_iff.mp ok
  exact List.exists_mapM_eq_some_iff.mp ⟨_, got⟩ x (by simpa using member)

variable {estimate : Estimate} {snapshot : Snapshot} {incumbent : Snapshot.Plan}
  {grid : Forecast} {comparison : Comparison} {projection : Snapshot}

/-- A comparison snapshot requires estimates on every alternative of
every request looked up for the incumbent, including unused alternatives. -/
public theorem coverage
    (built : forecast estimate incumbent = some grid)
    (prepared : prepare snapshot incumbent grid = .ok comparison)
    (projected : comparison.projection = some projection)
    {chosen : Snapshot.Selection} (selected : chosen ∈ incumbent.selected) :
    ∃ request, snapshot.requests.find? (·.id == chosen.requestId) = some request ∧
      ∀ offer ∈ request.alternatives,
        ∃ bytes, estimate ⟨request.id, request.kind, offer⟩ = some bytes := by
  unfold prepare at prepared; split at prepared; · cases prepared
  cases prepared
  simp only [project, bind, Option.bind_eq_some_iff] at projected
  obtain ⟨_, _, _, _, _, mappedRequests, _⟩ := projected
  obtain ⟨_, row⟩ := mapped mappedRequests selected
  obtain ⟨request, found, expanded⟩ := Option.bind_eq_some_iff.mp row
  refine ⟨request, found, fun offer offered => ?_⟩
  obtain ⟨_, values, _⟩ := Option.bind_eq_some_iff.mp expanded
  obtain ⟨_, charge⟩ := mapped values offered
  unfold forecast at built; split at built <;> cases built
  simp only [bind, Option.bind_eq_some_iff] at charge
  obtain ⟨_, ⟨bytes, hit, _⟩, _⟩ := charge
  exact ⟨bytes, hit⟩

/-- A reported total is a sum in plan order, with no missing entry. -/
public theorem total_sum {amount : Nat} (ok : total estimate incumbent = some amount) :
    ∃ costs, incumbent.selected.toList.mapM estimate = some costs ∧ amount = costs.sum := by
  suffices ∀ (rows : List Snapshot.Selection) (acc : Nat),
      rows.foldlM (fun count selected => do return count + (← estimate selected)) acc =
        some amount →
      ∃ costs, rows.mapM estimate = some costs ∧ amount = acc + costs.sum by
    unfold total at ok; rw [← Array.foldlM_toList] at ok
    simpa only [Nat.zero_add] using this incumbent.selected.toList 0 ok
  intro rows; induction rows with
  | nil => intro acc eq; cases eq; exact ⟨[], rfl, by simp⟩
  | cons head tail ih =>
    intro acc eq
    cases found : estimate head with
    | none => simp [List.foldlM_cons, found] at eq
    | some cost =>
      simp [List.foldlM_cons, found] at eq
      obtain ⟨costs, exactCosts, sum⟩ := ih (acc + cost) eq
      exact ⟨cost :: costs, by simp [List.mapM_cons, found, exactCosts], by simp [sum, Nat.add_assoc]⟩

end Coverage

namespace Grouped

section Cost

/-- One stable interpretation of the worker observations. -/
public structure Inventory where
  /-- Missing reference closure by receiving store and derivation. -/
  missing : UInt64 → String → Finset String
  /-- Uncompressed NAR size by path. -/
  size : String → Nat

/-- Tag each missing path with its receiving store before taking the union. -/
@[expose] public def Inventory.paths (i : Inventory) (roots : Finset (UInt64 × String)) :=
  roots.biUnion fun x => (i.missing x.1 x.2).image (Prod.mk x.1)

/-- Sum over distinct missing registrations in the whole placement. -/
@[expose] public def Inventory.cost (i : Inventory) (dest : Snapshot.Selection → UInt64 × String)
    (plan : Snapshot.Plan) : Nat :=
  ∑ x ∈ i.paths (plan.selected.toList.map dest).toFinset, i.size x.2

/-- The derivations of a group tagged with their receiving store. -/
@[expose] public def group (id : UInt64) (r : Reading) :=
  (r.scores.map fun a => (id, a.1)).toFinset

/-- Restore full plan membership by adding the omitted common groups. -/
@[expose] public def roots (side : Change → Reading) (common : Finset (UInt64 × String)) :
    List Change → Finset (UInt64 × String)
  | [] => common
  | c :: cs => group c.store (side c) ∪ roots side common cs

/-- A worker's total counts a complete duplicate-free list of paths missing
from the closures of precisely these derivations at this store. -/
@[expose] public def Inventory.reports (i : Inventory) (store : UInt64) (r : Reading) : Prop :=
  ∃ paths : List String, paths.Nodup ∧ r.total = (paths.map i.size).sum ∧
    ∀ path, path ∈ paths ↔ ∃ a ∈ r.scores, path ∈ i.missing store a.1

/-- The omitted common roots and the supplied groups cover exactly the
plan's derivations at their destinations. Every reading has the specified
meaning. The caller must justify this interpretation of the observations. -/
@[expose] public def Inventory.accounts (i : Inventory) (dest : Snapshot.Selection → UInt64 × String)
    (side : Change → Reading) (common : Finset (UInt64 × String))
    (cs : List Change) (plan : Snapshot.Plan) : Prop :=
  (plan.selected.toList.map dest).toFinset = roots side common cs ∧
    ∀ c ∈ cs, i.reports c.store (side c)

private theorem mem_paths {i : Inventory} {rs : Finset (UInt64 × String)} {x : UInt64 × String} :
    x ∈ i.paths rs ↔ ∃ p, (x.1, p) ∈ rs ∧ x.2 ∈ i.missing x.1 p := by
  obtain ⟨_, _⟩ := x; simp [Inventory.paths, Finset.mem_biUnion, Finset.mem_image]

private theorem one {i : Inventory} {store : UInt64} {r : Reading} (h : i.reports store r) :
    (∑ x ∈ i.paths (group store r), i.size x.2) = r.total := by
  obtain ⟨paths, nd, eq, mem⟩ := h
  have same : i.paths (group store r) = paths.toFinset.image (Prod.mk store) := by
    ext ⟨k, _⟩
    by_cases e : k = store <;> simp [mem_paths, group, List.mem_map, mem, e, Ne.symm]
  rw [same, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), List.sum_toFinset _ nd, eq]

private theorem absent {side : Change → Reading} {store : UInt64}
    {common : Finset (UInt64 × String)} {cs : List Change}
    (apart : ∀ x ∈ common, x.1 ≠ store) (miss : store ∉ cs.map Change.store) :
    ∀ x ∈ roots side common cs, x.1 ≠ store := by
  induction cs with
  | nil => exact apart
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact Ne.symm miss.1
    · exact ih miss.2 x hx

private theorem decompose (i : Inventory) (side : Change → Reading)
    (common : Finset (UInt64 × String)) (cs : List Change)
    (unique : (cs.map Change.store).Nodup)
    (apart : ∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store)
    (reports : ∀ c ∈ cs, i.reports c.store (side c)) :
    (∑ x ∈ i.paths (roots side common cs), i.size x.2) =
      (cs.map fun c => (side c).total).sum + ∑ x ∈ i.paths common, i.size x.2 := by
  induction cs with
  | nil => simp [roots]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at unique apart reports
    have dis : Disjoint (i.paths (group c.store (side c))) (i.paths (roots side common cs)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, h1, _⟩ := mem_paths.mp h1; obtain ⟨_, h2, _⟩ := mem_paths.mp h2
      obtain ⟨_, _, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact absent apart.1 unique.1 _ h2 (Prod.mk.inj eq).1.symm
    have split : i.paths (group c.store (side c) ∪ roots side common cs) =
        i.paths (group c.store (side c)) ∪ i.paths (roots side common cs) := Finset.union_biUnion
    rw [roots, split, Finset.sum_union dis,
      one reports.1, ih unique.2 apart.2 reports.2, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Passing the check strictly reduces missing bytes counted once per store
and path, including the common groups omitted from the comparison. -/
public theorem improves_cost {i : Inventory} {dest : Snapshot.Selection → UInt64 × String}
    {incumbent candidate : Snapshot.Plan} {common : Finset (UInt64 × String)} {cs : List Change}
    (ok : improves cs = true)
    (apart : ∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store)
    (old : i.accounts dest Change.before common cs incumbent)
    (new : i.accounts dest Change.after common cs candidate) :
    i.cost dest candidate < i.cost dest incumbent := by
  obtain ⟨unique, _, less⟩ := improves_spec ok
  unfold Inventory.cost
  rw [old.1, new.1, decompose i _ common cs unique apart old.2,
    decompose i _ common cs unique apart new.2]
  exact Nat.add_lt_add_right less _

end Cost

section GroupedCoverage

private theorem mem_roots {side : Change → Reading} {common : Finset (UInt64 × String)}
    {cs : List Change} {store : UInt64} {path : String} :
    (store, path) ∈ roots side common cs ↔
      (store, path) ∈ common ∨
      ∃ c ∈ cs, c.store = store ∧ path ∈ (side c).scores.map Prod.fst := by
  induction cs with
  | nil => simp [roots]
  | cons c cs ih => simp [roots, ih, group, List.mem_map, and_comm, or_left_comm]

private theorem restore {cs : List Change} {side : Change → Reading}
    {plan : List (UInt64 × String)} {common : Finset (UInt64 × String)}
    (same : ∀ store path, (store, path) ∈ common ↔
      (store, path) ∈ plan ∧ store ∉ cs.map Change.store)
    (exactKeys : ∀ c ∈ cs, ∀ p, p ∈ (side c).scores.map Prod.fst ↔ (c.store, p) ∈ plan) :
    plan.toFinset = roots side common cs := by
  ext ⟨store, path⟩; rw [List.mem_toFinset, mem_roots, same]
  constructor
  · intro h
    by_cases seen : store ∈ cs.map Change.store
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp seen
      exact .inr ⟨c, hc, rfl, (exactKeys c hc path).mpr h⟩
    · exact .inl ⟨h, seen⟩
  · rintro (⟨h, _⟩ | ⟨c, hc, rfl, h⟩); exacts [h, (exactKeys c hc path).mp h]

/-- If every omitted receiving store has unchanged roots and each supplied
group lists exactly its store's derivations, the two plans share one set
of omitted roots at stores disjoint from all the supplied groups. -/
public theorem coverage {incumbent proposed : Snapshot.Plan}
    {dest : Snapshot.Selection → UInt64 × String} {cs : List Change}
    (groups :
      (∀ store : UInt64, (∀ path : String, (store, path) ∈ incumbent.selected.toList.map dest ↔
        (store, path) ∈ proposed.selected.toList.map dest) ∨ ∃ c ∈ cs, c.store = store) ∧
      (∀ c ∈ cs,
        (∀ path : String, path ∈ c.before.scores.map Prod.fst ↔
          (c.store, path) ∈ incumbent.selected.toList.map dest) ∧
        (∀ path : String, path ∈ c.after.scores.map Prod.fst ↔
          (c.store, path) ∈ proposed.selected.toList.map dest))) :
    ∃ common : Finset (UInt64 × String),
      (∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store) ∧
      (incumbent.selected.toList.map dest).toFinset = roots Change.before common cs ∧
      (proposed.selected.toList.map dest).toFinset = roots Change.after common cs := by
  refine ⟨(incumbent.selected.toList.map dest).toFinset.filter (fun x => x.1 ∉ cs.map Change.store),
    fun c hc x hx eq => (Finset.mem_filter.mp hx).2 (List.mem_map.mpr ⟨c, hc, eq.symm⟩),
    restore (by simp) (fun c hc => (groups.2 c hc).1),
    restore (fun store path => ?_) (fun c hc => (groups.2 c hc).2)⟩
  rw [Finset.mem_filter, List.mem_toFinset]
  rcases groups.1 store with same | different
  · rw [same path]
  · simp [List.mem_map.mpr different]

end GroupedCoverage

section Minimum

open Snapshot

/-- A fixed view of missing paths by receiving store. A measurement
covers one root and all sizes needed to price it. The caller binds the
view to the snapshot and the actual store incarnations. -/
public structure Observation where
  /-- Identity of the hard observation being priced. -/
  snapshotId : String
  /-- Missing reference closures and uncompressed NAR sizes. -/
  inventory : Inventory
  /-- Receiving store and derivation root of an offered selection. -/
  destination : Selection → UInt64 × String
  /-- Whether the corresponding store and root were actually measured. -/
  measured : UInt64 → String → Bool

/-- A known empty set of missing paths costs zero. Reject unknown roots,
blank addresses and zero lengths on reported missing paths. -/
public def Observation.covers (o : Observation) (plan : Plan) : Bool :=
  plan.selected.all fun selection =>
    let (store, root) := o.destination selection
    !root.trimAscii.isEmpty && o.measured store root &&
      decide (∀ p ∈ o.inventory.missing store root,
        p.trimAscii.isEmpty = false ∧ o.inventory.size p > 0)

/-- The selected plan carries the snapshot ID. Count all assignments
before hard validation and report the exact joint cost of the winner. -/
public structure Minimum where
  /-- Hard-validated selection with the original snapshot ID. -/
  plan : Plan
  /-- Number of complete assignments before hard validation. -/
  assignments : Nat
  /-- Sum over distinct missing store and path pairs. -/
  bytes : Nat

/-- Enumeration limits and missing evidence are independent of feasibility. -/
public inductive Refusal where
  /-- The supplied inventory names a different snapshot. -/
  | wrongSnapshot
  /-- The original observation fails validation even for empty work. -/
  | invalidSnapshot
  /-- More alternative combinations than the caller permits. -/
  | overBudget (assignments : Nat)
  /-- No validated plan selects exactly this ordered work. -/
  | noFeasible
  /-- At least one feasible plan lacks a usable measurement. -/
  | unmeasured
  deriving DecidableEq, Repr

private def choices (s : Snapshot) (key : String) : List Selection :=
  s.requests.toList.flatMap fun r =>
    if r.id = key then r.alternatives.toList.map (fun a => ⟨r.id, r.kind, a⟩) else []

/-- Exact number of combinations for the requested work, including one
empty combination for an empty request list. -/
public def assignments (s : Snapshot) (work : List String) : Nat :=
  ((work.map (choices s)).map List.length).prod

/-- All complete assignments before hard validation. Use minimum to bound enumeration. -/
public def plans (s : Snapshot) (work : List String) : List Plan :=
  (work.map (choices s)).sections.map fun xs => ⟨s.id, xs.toArray⟩

private theorem count {α : Type} (xss : List (List α)) :
    xss.sections.length = (xss.map List.length).prod := by
  induction xss with
  | nil => rfl
  | cons _ _ ih => simp [List.sections, List.length_flatMap, List.map_const', ih, Nat.mul_comm]

/-- The preflight product is exactly the number of assignments that would be enumerated. -/
public theorem plans_length (s : Snapshot) (work : List String) :
    (plans s work).length = assignments s work := by
  unfold plans assignments; rw [List.length_map, count]

/-- Exactly this work, in order, checked against the original hard snapshot. -/
@[expose] public def Eligible (s : Snapshot) (work : List String) (p : Plan) : Prop :=
  p.selected.toList.map Selection.requestId = work ∧ s.validate p = .ok ()

private def feasible (s : Snapshot) (work : List String) : List Plan :=
  -- A missing first key can otherwise hide an arbitrarily large suffix.
  if assignments s work = 0 then [] else
    (plans s work).filter fun p => p.selected.toList.map Selection.requestId == work &&
      (s.validate p).isOk

private theorem mem_feasible (s : Snapshot) (work : List String) (p : Plan) :
    p ∈ feasible s work ↔ Eligible s work p := by
  have enumerate : feasible s work = (plans s work).filter (fun p =>
      p.selected.toList.map Selection.requestId == work && (s.validate p).isOk) := by
    unfold feasible; split
    · rename_i zero; rw [List.length_eq_zero_iff.mp ((plans_length s work).trans zero)]; rfl
    · rfl
  simp only [enumerate, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Eligible]
  have valid : (s.validate p).isOk = true ↔ s.validate p = .ok () := by
    cases s.validate p <;> simp [Except.isOk, Except.toBool]
  rw [valid]; refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨same, _, offered⟩ := s.validate_selections p h.2
  refine List.mem_map.mpr ⟨p.selected.toList, ?_, by simp [← same]⟩
  rw [List.mem_sections, ← h.1, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  intro x hx; obtain ⟨r, member, key, kind, alt⟩ := offered x hx
  exact List.mem_flatMap.mpr ⟨r, member, by simp only [key, ↓reduceIte]; exact List.mem_map.mpr ⟨x.alternative, alt, by simp [kind]⟩⟩

/-- Enumerate only after checking the product budget. Require complete
measurements on every feasible candidate. Among tied minimizers return
the first in section order. This makes no reservation or store query. -/
public def minimum (s : Snapshot) (work : List String) (o : Observation) (budget : Nat) :
    Except Refusal Minimum :=
  if o.snapshotId ≠ s.id then .error .wrongSnapshot
  else if !(s.validate ⟨s.id, #[]⟩).isOk then .error .invalidSnapshot
  else if budget < assignments s work then .error (.overBudget (assignments s work))
  else
    let candidates := feasible s work
    if !candidates.all o.covers then .error .unmeasured
    else
      let cost := o.inventory.cost o.destination
      match candidates.argmin cost with
      | none => .error .noFeasible
      | some p => .ok ⟨p, assignments s work, cost p⟩

variable {s : Snapshot} {work : List String} {o : Observation} {budget : Nat}

/-- Exact feasibility and objective over every plan for the ordered work.
Every eligible candidate has a known price, including those not selected. -/
public theorem minimum_ok {answer : Minimum} (ok : minimum s work o budget = .ok answer) :
    o.snapshotId = s.id ∧ answer.plan.snapshotId = s.id ∧
    answer.assignments = (plans s work).length ∧ answer.assignments ≤ budget ∧
    Eligible s work answer.plan ∧ answer.bytes = o.inventory.cost o.destination answer.plan ∧
    ∀ p, Eligible s work p →
      o.covers p = true ∧ answer.bytes ≤ o.inventory.cost o.destination p := by
  simp only [minimum] at ok
  split at ok
  · contradiction
  rename_i same
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i limit
  split at ok
  · contradiction
  rename_i complete
  split at ok
  · contradiction
  rename_i best winner
  cases ok
  have valid := (mem_feasible ..).mp (List.argmin_mem winner)
  simp at complete
  refine ⟨not_not.mp same, (s.validate_selections _ valid.2).1,
    (plans_length ..).symm, Nat.le_of_not_gt limit, valid, rfl, fun p eligible => ?_⟩
  have mem := (mem_feasible ..).mpr eligible
  exact ⟨complete p mem, List.le_of_mem_argmin mem winner⟩

/-- After the snapshot and budget gates, infeasibility means exactly that
the original hard validator admits no plan for these ordered requests. -/
public theorem noFeasible_iff (same : o.snapshotId = s.id)
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ()) (within : assignments s work ≤ budget) :
    minimum s work o budget = .error .noFeasible ↔ ¬ ∃ p, Eligible s work p := by
  have empty : (feasible s work = []) ↔ ¬ ∃ p, Eligible s work p := by
    simp [← mem_feasible, List.eq_nil_iff_forall_not_mem]
  rw [← empty]
  simp only [minimum, same, ne_eq, not_true_eq_false, valid, Nat.not_lt.mpr within,
    Except.isOk, Except.toBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases feasible s work with
  | nil => simp
  | cons x xs =>
    have somePlan : (x :: xs).argmin (o.inventory.cost o.destination) ≠ none := by
      simp [List.argmin_eq_none]
    split <;> simp; split <;> simp_all

/-- With a matching well-formed snapshot and enough combination budget,
the search succeeds exactly for feasible work with complete measurements. -/
public theorem minimum_exists_iff (same : o.snapshotId = s.id)
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ()) (within : assignments s work ≤ budget) :
    (∃ answer, minimum s work o budget = .ok answer) ↔
      (∃ p, Eligible s work p) ∧ ∀ p, Eligible s work p → o.covers p = true := by
  constructor
  · rintro ⟨answer, ok⟩; obtain ⟨_, _, _, _, eligible, _, all⟩ := minimum_ok ok
    exact ⟨⟨answer.plan, eligible⟩, fun p h => (all p h).1⟩
  rintro ⟨⟨p, eligible⟩, covers⟩
  have complete : (feasible s work).all o.covers = true :=
    List.all_eq_true.mpr fun q h => covers q ((mem_feasible ..).mp h)
  have present := (mem_feasible ..).mpr eligible
  simp only [minimum, same, ne_eq, not_true_eq_false, valid, Nat.not_lt.mpr within,
    Except.isOk, Except.toBool, Bool.not_true, Bool.false_eq_true, complete, ↓reduceIte]
  split
  · rename_i empty; rw [List.argmin_eq_none.mp empty] at present; contradiction
  · exact ⟨_, rfl⟩

namespace Example

private def alternative (machine : String) : Alternative :=
  ⟨machine, machine, if machine == "A" then #[1, 0, 1] else #[0, 1, 1]⟩

private def snapshot (limit : Nat) : Snapshot :=
  let offers := #[alternative "A", alternative "B"]
  ⟨"jobs", #[⟨"A", 2, 0⟩, ⟨"B", 2, 0⟩, ⟨"shared", limit, 1⟩],
    #[⟨"x", .realization, offers⟩, ⟨"y", .realization, offers⟩]⟩

-- A shares one eight-byte input. B lacks a distinct five-byte input per root.
private def observed : Observation :=
  { snapshotId := "jobs"
    destination := fun x => (if x.alternative.machine == "A" then 1 else 2, x.requestId)
    measured := fun _ _ => true
    inventory := {
      missing := fun site root => {root, if site == 1 then "common" else root ++ "-input"}
      size := fun path => if path == "common" then 8 else if path.endsWith "-input" then 5 else 1 } }

private def ordered := ["x", "y"]
private def scores := (plans (snapshot 3) ordered).map fun p =>
  let scalar := Locality.total (fun x => some (if x.alternative.machine == "A" then 9 else 6)) p
  (scalar, observed.inventory.cost observed.destination p)

#guard scores == [(some 18, 10), (some 15, 15), (some 15, 15), (some 12, 12)]

private def run (o := observed) (limit := 3) (budget := 4) :=
  minimum (snapshot limit) ordered o budget

#guard (run observed).toOption.map (fun r =>
  (r.plan.snapshotId, r.assignments, r.bytes, r.plan.selected.map (·.alternative.machine))) ==
    some ("jobs", 4, 10, #["A", "A"])

private def refusal (result : Except Refusal Minimum) :=
  match result with | .ok _ => none | .error reason => some reason

#guard refusal (run (budget := 3)) == some (.overBudget 4)
#guard refusal (run (limit := 2)) == some .noFeasible
#guard refusal (run { observed with snapshotId := "stale" }) == some .wrongSnapshot
#guard refusal (run { observed with measured := fun site _ => site == 1 }) == some .unmeasured
#guard refusal (run { observed with inventory := { observed.inventory with size := fun _ => 0 } }) ==
  some .unmeasured

end Example

end Minimum

end Grouped

end Hydra.Scheduler.Locality
