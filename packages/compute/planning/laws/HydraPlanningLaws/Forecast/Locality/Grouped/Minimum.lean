module

public import HydraPlanningLaws.Forecast.Locality.Grouped.Cost
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sections
import Mathlib.Algebra.BigOperators.Group.List.Basic
import HydraPlanning.Locality
meta import HydraPlanning.Locality
meta import HydraPlanningLaws.Forecast.Locality.Grouped.Cost
meta import Mathlib.Data.List.MinMax
meta import Mathlib.Data.List.Sections

/-! An exhaustive reference for small locality comparisons. The caller
supplies one inventory and the ordered work to place. The live worker
protocol reports totals and does not provide this inventory. -/

namespace Hydra.Scheduler.Locality.Grouped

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
  | cons xs rest ih =>
    simp [List.sections, List.length_flatMap, List.map_const', ih, Nat.mul_comm]

/-- The preflight product is exactly the number of assignments that would be enumerated. -/
public theorem plans_length (s : Snapshot) (work : List String) :
    (plans s work).length = assignments s work := by
  unfold plans assignments
  rw [List.length_map, count]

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
    unfold feasible
    split
    · rename_i zero
      rw [List.length_eq_zero_iff.mp ((plans_length s work).trans zero)]
      rfl
    · rfl
  simp only [enumerate, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Eligible]
  have valid : (s.validate p).isOk = true ↔ s.validate p = .ok () := by
    cases s.validate p <;> simp [Except.isOk, Except.toBool]
  rw [valid]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨same, _, offered⟩ := s.validate_selections p h.2
  refine List.mem_map.mpr ⟨p.selected.toList, ?_, by simp [← same]⟩
  rw [List.mem_sections, ← h.1, List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  intro x hx
  obtain ⟨r, member, key, kind, alt⟩ := offered x hx
  refine List.mem_flatMap.mpr ⟨r, member, ?_⟩
  simp only [key, ↓reduceIte]
  exact List.mem_map.mpr ⟨x.alternative, alt, by simp [kind]⟩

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
    (plans_length ..).symm, Nat.le_of_not_gt limit, valid, rfl, ?_⟩
  intro p eligible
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
    split <;> simp
    split <;> simp_all

/-- With a matching well-formed snapshot and enough combination budget,
the search succeeds exactly for feasible work with complete measurements. -/
public theorem minimum_exists_iff (same : o.snapshotId = s.id)
    (valid : s.validate ⟨s.id, #[]⟩ = .ok ()) (within : assignments s work ≤ budget) :
    (∃ answer, minimum s work o budget = .ok answer) ↔
      (∃ p, Eligible s work p) ∧ ∀ p, Eligible s work p → o.covers p = true := by
  constructor
  · rintro ⟨answer, ok⟩
    obtain ⟨_, _, _, _, eligible, _, all⟩ := minimum_ok ok
    exact ⟨⟨answer.plan, eligible⟩, fun p h => (all p h).1⟩
  rintro ⟨⟨p, eligible⟩, covers⟩
  have complete : (feasible s work).all o.covers = true :=
    List.all_eq_true.mpr fun q h => covers q ((mem_feasible ..).mp h)
  have present := (mem_feasible ..).mpr eligible
  simp only [minimum, same, ne_eq, not_true_eq_false, valid, Nat.not_lt.mpr within,
    Except.isOk, Except.toBool, Bool.not_true, Bool.false_eq_true, complete, ↓reduceIte]
  split
  · rename_i empty
    rw [List.argmin_eq_none.mp empty] at present
    contradiction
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
  match result with
  | .ok _ => none
  | .error reason => some reason

#guard refusal (run (budget := 3)) == some (.overBudget 4)
#guard refusal (run (limit := 2)) == some .noFeasible
#guard refusal (run { observed with snapshotId := "stale" }) == some .wrongSnapshot
#guard refusal (run { observed with measured := fun site _ => site == 1 }) == some .unmeasured
#guard refusal (run { observed with inventory := { observed.inventory with size := fun _ => 0 } }) ==
  some .unmeasured

end Example

end Hydra.Scheduler.Locality.Grouped
