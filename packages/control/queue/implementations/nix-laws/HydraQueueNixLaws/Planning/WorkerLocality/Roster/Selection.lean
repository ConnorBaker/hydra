module

public import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
public import HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sections
public import HydraQueueNixLaws.Planning.WorkerLocality

/-! Compare the pure selection inside a roster window with the exhaustive
reference for the same ordered incumbent work. The comparison assumes
agreement on covered prices. Provider, clock and pin checks are separate. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Locality.Grouped

-- The product orders can differ, so compare membership only.
private theorem mem_assignments_iff {α : Type} (groups : List (List α)) (xs : List α) :
    xs ∈ (groups.mapM id : List (List α)) ↔ xs ∈ groups.sections := by
  rw [List.mem_sections]
  induction groups generalizing xs with
  | nil => cases xs <;> simp
  | cons g gs ih =>
    rw [List.mapM_cons]
    change xs ∈ g.flatMap (fun a => (gs.mapM id : List (List α)).flatMap fun ys => [a :: ys]) ↔ _
    cases xs <;> simp [List.mem_flatMap, ih]

private abbrev Batch := List Snapshot.Selection
private abbrev PricedPlan := Snapshot.Plan × Nat

private def proposed (s : Snapshot) (xs : Batch) : Snapshot.Plan := ⟨s.id, xs.toArray⟩

variable {q : Request} (rows : Accepted q)

private def step (xs : Batch) (state : PricedPlan) : Option (ForInStep PricedPlan) := do
  let p := proposed q.scope.snapshot xs
  if (q.scope.snapshot.validate p).isOk then
    let n ← price rows p
    if n < state.2 then return .yield (p, n)
    else return .yield state
  else return .yield state

private def sweep (xs : List Batch) (state : PricedPlan) : Option PricedPlan :=
  forIn xs state (step rows)

-- Keep the loop connected to the executable, including the strict tie rule.
private theorem choose_eq (groups : Choices) (inc : Snapshot.Plan) :
    choose rows groups inc = (do
      let n ← price rows inc
      let result ← sweep rows (groups.mapM id) (inc, n)
      return result.1) := rfl

private theorem sweep_cons (x : Batch) (xs : List Batch) (p : Snapshot.Plan) (n : Nat) :
    sweep rows (x :: xs) (p, n) =
      let candidate := proposed q.scope.snapshot x
      if (q.scope.snapshot.validate candidate).isOk then do
        let k ← price rows candidate
        if k < n then sweep rows xs (candidate, k) else sweep rows xs (p, n)
      else sweep rows xs (p, n) := by
  simp only [sweep, List.forIn_cons, step]
  split
  · cases price rows (proposed q.scope.snapshot x) <;> simp
    split <;> rfl
  · rfl

private def stream (s : Snapshot) (work : List String) : List Batch :=
  (work.map (Locality.Grouped.choices s)).mapM id

private theorem ordered (s : Snapshot) (work : List String) (xs : Batch)
    (mem : xs ∈ stream s work) : xs.map Snapshot.Selection.requestId = work := by
  rw [stream, mem_assignments_iff, List.mem_sections] at mem
  induction work generalizing xs with
  | nil => cases mem; rfl
  | cons w ws ih =>
    cases mem with
    | cons h t =>
      simp only [Locality.Grouped.choices, List.mem_flatMap] at h
      obtain ⟨r, _, found⟩ := h
      split at found
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp found
        simp [ih _ t, *]
      · contradiction

private theorem complete (s : Snapshot) (work : List String) (p : Snapshot.Plan)
    (ok : Eligible s work p) :
    ∃ xs ∈ stream s work, proposed s xs = p := by
  have mem := (mem_feasible s work p).mpr ok
  unfold feasible at mem
  split at mem
  · contradiction
  obtain ⟨xs, h, e⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact ⟨xs, (mem_assignments_iff ..).mpr h, e⟩

-- Start with a validated plan. Only another validated plan can displace it.
private theorem sweep_minimum (work : List String) (value : Snapshot.Plan → Nat)
    (prices : ∀ p, Eligible q.scope.snapshot work p → price rows p = some (value p))
    (xs : List Batch) (aligned : ∀ x ∈ xs, x.map Snapshot.Selection.requestId = work)
    (p : Snapshot.Plan) (start : Eligible q.scope.snapshot work p) :
    ∃ r, sweep rows xs (p, value p) = some (r, value r) ∧
      Eligible q.scope.snapshot work r ∧ value r ≤ value p ∧
      (value r = value p → r = p) ∧
      ∀ x ∈ xs, let c := proposed q.scope.snapshot x
                q.scope.snapshot.validate c = .ok () → value r ≤ value c := by
  induction xs generalizing p with
  | nil => exact ⟨p, by simp [sweep], start, le_rfl, fun _ => rfl, by simp⟩
  | cons x xs ih =>
    let c := proposed q.scope.snapshot x
    have tail := ih (fun y hy => aligned y (List.mem_cons_of_mem x hy))
    rw [sweep_cons]
    dsimp only
    rw [show proposed q.scope.snapshot x = c from rfl]
    cases valid : q.scope.snapshot.validate c with
    | error msg =>
      obtain ⟨r, eq, ok, le, tie, bound⟩ := tail p start
      refine ⟨r, ?_, ok, le, tie, ?_⟩
      · simpa [Except.isOk, Except.toBool] using eq
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · intro h; cases valid.symm.trans h
        · exact bound y mem
    | ok u =>
      have ok : Eligible q.scope.snapshot work c :=
        ⟨by simpa [c, proposed] using aligned x (List.mem_cons_self ..), valid⟩
      have present := prices c ok
      simp only [Except.isOk, Except.toBool, ↓reduceIte, present]
      by_cases h : value c < value p
      · obtain ⟨r, eq, good, le, _, bound⟩ := tail c ok
        refine ⟨r, by simpa [h] using eq, good, le.trans h.le, by omega, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact fun _ => le
        · exact bound y mem
      · obtain ⟨r, eq, good, le, tie, bound⟩ := tail p start
        refine ⟨r, by simpa [h] using eq, good, le, tie, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact fun _ => le.trans (Nat.le_of_not_lt h)
        · exact bound y mem

private theorem joint_minimum
    {work : List String} {inc : Snapshot.Plan} {o : Locality.Grouped.Observation}
    {budget : Nat} {answer : Minimum}
    (start : Eligible q.scope.snapshot work inc)
    (minimumFound : minimum q.scope.snapshot work o budget = .ok answer)
    (corresponds : ∀ p, Eligible q.scope.snapshot work p → o.covers p = true →
      price rows p = some (o.inventory.cost o.destination p)) :
    ∃ r, choose rows (work.map (Locality.Grouped.choices q.scope.snapshot)) inc = some r ∧
      Eligible q.scope.snapshot work r ∧ price rows r = some answer.bytes ∧
      (o.inventory.cost o.destination inc = answer.bytes → r = inc) := by
  obtain ⟨_, _, _, _, reference, objective, bound⟩ := minimum_ok minimumFound
  let value := o.inventory.cost o.destination
  have priced : ∀ p, Eligible q.scope.snapshot work p → price rows p = some (value p) :=
    fun p h => corresponds p h (bound p h).1
  obtain ⟨r, eq, ok, _, tie, optimal⟩ := sweep_minimum rows work value priced
    (stream q.scope.snapshot work) (ordered _ _) inc start
  obtain ⟨xs, mem, samePlan⟩ := complete _ _ _ reference
  have atMost := optimal xs mem
  rw [samePlan] at atMost
  have exactCost : value r = answer.bytes :=
    Nat.le_antisymm ((atMost reference.2).trans_eq objective.symm) (bound r ok).2
  refine ⟨r, ?_, ok, (priced r ok).trans (congrArg some exactCost),
    fun h => tie (exactCost.trans h.symm)⟩
  rw [choose_eq, priced inc start]
  change (do let result ← sweep rows (stream q.scope.snapshot work) (inc, value inc)
             pure result.1) = _
  rw [eq]
  rfl

private theorem missing_step (xs : List Batch) (x : Batch) (mem : x ∈ xs)
    (ok : q.scope.snapshot.validate (proposed q.scope.snapshot x) = .ok ())
    (missing : price rows (proposed q.scope.snapshot x) = none)
    (p : Snapshot.Plan) (n : Nat) : sweep rows xs (p, n) = none := by
  induction xs generalizing p n with
  | nil => contradiction
  | cons y ys ih =>
    rw [sweep_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · simp [ok, missing, Except.isOk, Except.toBool]
    · dsimp only
      split
      · cases price rows (proposed q.scope.snapshot y) <;> simp [ih later]
      · exact ih later _ _

private theorem missing_price {work : List String} {p : Snapshot.Plan}
    (eligible : Eligible q.scope.snapshot work p) (missing : price rows p = none)
    (inc : Snapshot.Plan) :
    choose rows (work.map (Locality.Grouped.choices q.scope.snapshot)) inc = none := by
  obtain ⟨xs, mem, rfl⟩ := complete _ _ _ eligible
  rw [choose_eq]
  cases price rows inc with
  | none => rfl
  | some n =>
    have fails := missing_step rows _ _ mem eligible.2 missing inc n
    change (do let result ← sweep rows (stream q.scope.snapshot work) (inc, n)
               pure result.1) = none
    rw [fails]
    rfl

private def alternatives (r : Snapshot.Request) : Batch :=
  r.alternatives.toList.map fun a => ⟨r.id, r.kind, a⟩

-- The runtime uses the first matching request. The reference flattens all matches.
private theorem unique_match (s : Snapshot)
    (unique : (s.requests.toList.map Snapshot.Request.id).Nodup)
    (key : String) (r : Snapshot.Request)
    (found : s.requests.find? (·.id == key) = some r) :
    alternatives r = Locality.Grouped.choices s key := by
  rw [← Array.find?_toList] at found
  unfold Locality.Grouped.choices
  generalize s.requests.toList = rs at *
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    have parts := List.nodup_cons.mp unique
    by_cases id : a.id = key
    · have empty : (rs.flatMap fun t =>
          if t.id = key then alternatives t else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t mem
        have ne : t.id ≠ key := fun e => parts.1 (List.mem_map.mpr ⟨t, mem, e.trans id.symm⟩)
        simp [ne]
      simp [id] at found
      subst r
      unfold alternatives at empty
      rw [List.flatMap_cons, ite_eq_left id, empty, List.append_nil]
      rfl
    · simp [id] at found
      rw [List.flatMap_cons, ite_eq_right id, List.nil_append]
      exact ih parts.2 found

private abbrev Acc := Nat × Nat × Choices
private def build (s : Snapshot) (maxOffers budget : Nat)
    (x : Snapshot.Selection) (acc : Acc) : Option (ForInStep Acc) := do
  guard (x.kind == .realization)
  let r ← s.requests.find? (·.id == x.requestId)
  let n := acc.1 + r.alternatives.size
  guard (n ≤ maxOffers)
  let k := acc.2.1 * r.alternatives.size
  guard (0 < k && k ≤ budget)
  return .yield (n, k, alternatives r :: acc.2.2)

-- Successful guards preserve the original request order after reversal.
private theorem built (s : Snapshot) (limit budget : Nat)
    (unique : (s.requests.toList.map Snapshot.Request.id).Nodup)
    (xs : Batch) (a b : Acc) (h : forIn xs a (build s limit budget) = some b) :
    b.2.2.reverse = a.2.2.reverse ++
      (xs.map Snapshot.Selection.requestId).map (Locality.Grouped.choices s) := by
  induction xs generalizing a with
  | nil => simp [List.forIn_nil] at h; simp [h]
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases e : s.requests.find? (·.id == x.requestId) with
    | none => simp [build, e, guard] at h
    | some r =>
      simp [build, e, guard] at h
      split_ifs at h <;> simp at h
      rw [ih _ h]
      simp [unique_match s unique _ r e]

private theorem groups_exact (s : Snapshot) (inc : Snapshot.Plan) (limit budget : Nat)
    (unique : (s.requests.toList.map Snapshot.Request.id).Nodup)
    (groups : Choices) (ready : choices s inc limit budget = some groups) :
    groups = (inc.selected.toList.map Snapshot.Selection.requestId).map
      (Locality.Grouped.choices s) := by
  change (do
    let a ← forIn inc.selected ((0, 1, []) : Acc) (build s limit budget)
    return a.2.2.reverse) = some groups at ready
  rw [← Array.forIn_toList] at ready
  cases h : forIn inc.selected.toList ((0, 1, []) : Acc) (build s limit budget) with
  | none => rw [h] at ready; contradiction
  | some out =>
    rw [h] at ready
    have eq : out.2.2.reverse = groups := Option.some.inj ready
    exact eq.symm.trans (built s limit budget unique _ _ _ h)

/-- The roster comparison passed its realization, offer and product guards. -/
public def preflight (s : Snapshot) (inc : Snapshot.Plan) (limit budget : Nat) : Prop :=
  (choices s inc limit budget).isSome

/-- The runtime price of one plan from the supplied rows, including lookup failure. -/
public def planCost (p : Snapshot.Plan) : Option Nat := price rows p

/-- Run the two pure stages of the comparison on the accepted request's snapshot.
The surrounding window may still refuse the result. -/
public def selectPlan (inc : Snapshot.Plan) (limit budget : Nat) : Option Snapshot.Plan := do
  let groups ← choices q.scope.snapshot inc limit budget
  choose rows groups inc

/-- When the reference succeeds on the same ordered work and the two calculations
agree on every covered eligible plan, selection attains the same minimum cost.
The incumbent survives a tie. Other tied minimizers can differ in enumeration order. -/
public theorem selection_minimum
    {inc : Snapshot.Plan} {o : Locality.Grouped.Observation}
    {limit budget : Nat} {answer : Minimum}
    (unique : (q.scope.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (initial : q.scope.snapshot.validate inc = .ok ())
    (ready : preflight q.scope.snapshot inc limit budget)
    (minimumFound : minimum q.scope.snapshot
      (inc.selected.toList.map Snapshot.Selection.requestId) o budget = .ok answer)
    (corresponds : ∀ p, Eligible q.scope.snapshot
        (inc.selected.toList.map Snapshot.Selection.requestId) p → o.covers p = true →
      planCost rows p = some (o.inventory.cost o.destination p)) :
    ∃ r, selectPlan rows inc limit budget = some r ∧
      Eligible q.scope.snapshot (inc.selected.toList.map Snapshot.Selection.requestId) r ∧
      planCost rows r = some answer.bytes ∧ o.inventory.cost o.destination r = answer.bytes ∧
      (o.inventory.cost o.destination inc = answer.bytes → r = inc) := by
  obtain ⟨groups, built⟩ := Option.isSome_iff_exists.mp ready
  rw [groups_exact _ _ _ _ unique _ built] at built
  obtain ⟨r, chosen, ok, cost, tie⟩ :=
    joint_minimum rows ⟨rfl, initial⟩ minimumFound corresponds
  obtain ⟨_, _, _, _, _, _, bound⟩ := minimum_ok minimumFound
  have same := corresponds r ok (bound r ok).1
  refine ⟨r, ?_, ok, cost, Option.some.inj (same.symm.trans cost), tie⟩
  unfold selectPlan
  rw [built]
  exact chosen

/-- Missing any eligible price prevents a result, even after an improvement. -/
public theorem selection_unavailable
    {inc p : Snapshot.Plan} {limit budget : Nat}
    (unique : (q.scope.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (eligible : Eligible q.scope.snapshot (inc.selected.toList.map Snapshot.Selection.requestId) p)
    (missing : planCost rows p = none) : selectPlan rows inc limit budget = none := by
  unfold selectPlan
  cases built : choices q.scope.snapshot inc limit budget with
  | none => rfl
  | some groups =>
    rw [groups_exact _ _ _ _ unique _ built]
    exact missing_price rows eligible missing inc

end Hydra.Controller.Planning.WorkerLocality.Roster
