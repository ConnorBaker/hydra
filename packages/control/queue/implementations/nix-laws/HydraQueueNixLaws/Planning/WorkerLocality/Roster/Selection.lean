module

public import HydraQueueNix.Planning.WorkerLocality.Roster
public import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
public import HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
public import HydraQueueNixLaws.Planning.WorkerLocality
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import all HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueue.Planning.WorkerLocality.Roster
import all HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sections
import Std.Data.HashSet.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Compare the pure selection and missing-path pricing inside a roster window
against the exhaustive reference and joint inventory for one accepted roster. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)

/-- Every accepted row is for this exact read and these ordered proposals. -/
public theorem accepted {q : Request} (r : Accepted q) :
    r.val.map Reply.item = q.items ∧ ∀ row ∈ r.val, row.scope = q.scope := by
  have h := r.property
  simp only [matchesRequest, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

section CaptureObservation

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request}

/-- Preserve every captured coordinate including the resolved grant,
provisioned scope and the hard snapshot of these offers. -/
public theorem captured (made : request? config policy offers inc invocation cut = some q)
    (r : Accepted q) :
    q.scope = ⟨offers.snapshot, invocation, cut⟩ ∧
    ∀ row ∈ r.val, row.scope = q.scope ∧ ∃ t : Target offers policy,
      row.item = item t ∧ destination offers t.choice =
        (row.item.grant.request.claimant, row.item.root) := by
  obtain ⟨order, scope⟩ := accepted r
  simp [request?, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, batch, _, _, rfl⟩ := made
  refine ⟨rfl, ?_⟩
  intro row hr
  have mem : row.item ∈ batch.map item := by
    rw [← show r.val.map Reply.item = batch.map item from order]
    exact Array.mem_map.mpr ⟨row, hr, rfl⟩
  obtain ⟨t, _, eq⟩ := Array.mem_map.mp mem
  refine ⟨scope row hr, t, eq.symm, ?_⟩
  rw [← eq, Grouped.destination_target, t.claimant]
  rfl

/-- The provider's physical premise. Each reply reports the complete
missing set at one common observation and its exact NAR lengths. -/
public def Agrees (r : Accepted q) (i : Inventory) : Prop :=
  ∀ row ∈ r.val,
    (row.missing.toList.map Prod.fst).toFinset =
      i.missing row.item.grant.request.claimant row.item.root ∧
    ∀ pair ∈ row.missing, pair.2 = i.size pair.1

private def paths (r : Accepted q) (k : UInt64) (root : String) : Option (Finset String) :=
  (r.val.find? fun row =>
    row.item.grant.request.claimant == k && row.item.root == root).map fun row =>
      (row.missing.toList.map Prod.fst).toFinset

private def size (r : Accepted q) (p : String) : Option Nat :=
  ((r.val.flatMap Reply.missing).find? (·.1 == p)).map Prod.snd

/-- Lower the checked rows to the bounded reference. Only a measured
empty missing set can supply a zero-cost root. -/
public def observation (offers : Capture) (r : Accepted q) : Locality.Grouped.Observation where
  snapshotId := q.scope.snapshot.id
  destination := destination offers
  inventory := ⟨fun k root => (paths r k root).getD ∅, fun p => (size r p).getD 0⟩
  measured k root := (paths r k root).isSome

variable {r : Accepted q} {i : Inventory}

private theorem paths_eq (h : Agrees r i) {k root ps} (hp : paths r k root = some ps) :
    ps = i.missing k root := by
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp hp
  have eq := Array.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  rw [← eq.1, ← eq.2]
  exact (h row (Array.mem_of_find?_eq_some found)).1

private theorem size_eq (h : Agrees r i) {p n} (e : size r p = some n) :
    n = i.size p := by
  obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨row, hr, hm⟩ := Array.mem_flatMap.mp (Array.mem_of_find?_eq_some found)
  have selected := Array.find?_some found
  have eq : pair.1 = p := beq_iff_eq.mp selected
  rw [← eq]
  exact (h row hr).2 pair hm

private theorem cost (h : Agrees r i) {p : Plan}
    (hc : (observation offers r).covers p = true) :
    (observation offers r).inventory.cost (destination offers) p =
      i.cost (destination offers) p := by
  simp only [Locality.Grouped.Observation.covers, observation, Array.all_eq_true_iff_forall_mem,
    Bool.and_eq_true] at hc
  have root (x : UInt64 × String)
      (hx : x ∈ (p.selected.toList.map (destination offers)).toFinset) :
      (observation offers r).inventory.missing x.1 x.2 = i.missing x.1 x.2 ∧
      ∀ a ∈ i.missing x.1 x.2, (observation offers r).inventory.size a = i.size a := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hh := hc s (by simpa using hs)
    obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp hh.1.2
    have eq := paths_eq h hp
    constructor
    · simp [observation, hp, eq]
    · intro a ha
      have pos := ((of_decide_eq_true hh.2) a (by simpa [hp, eq] using ha)).2
      cases e : size r a with
      | none => simp [e] at pos
      | some n => simpa [observation, e] using size_eq h e
  apply Finset.sum_congr
  · apply Finset.biUnion_congr rfl
    intro x hx
    rw [(root x hx).1]
  · intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (root t ht).2 a ha

end CaptureObservation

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
    rw [sweep_cons]; dsimp only
    rw [show proposed q.scope.snapshot x = c from rfl]
    cases valid : q.scope.snapshot.validate c with
    | error msg =>
      obtain ⟨r, eq, ok, le, tie, bound⟩ := tail p start
      refine ⟨r, by simpa [Except.isOk, Except.toBool] using eq, ok, le, tie, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | mem
      · intro h; cases valid.symm.trans h
      · exact bound y mem
    | ok u =>
      have ok : Eligible q.scope.snapshot work c :=
        ⟨by simpa [c, proposed] using aligned x (List.mem_cons_self ..), valid⟩
      simp only [Except.isOk, Except.toBool, ↓reduceIte, prices c ok]
      by_cases h : value c < value p
      · obtain ⟨r, eq, good, le, _, bound⟩ := tail c ok
        refine ⟨r, by simpa [h] using eq, good, le.trans h.le, by omega, fun y hy hvy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | mem; exacts [le, bound y mem hvy]
      · obtain ⟨r, eq, good, le, tie, bound⟩ := tail p start
        refine ⟨r, by simpa [h] using eq, good, le, tie, fun y hy hvy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | mem; exacts [le.trans (Nat.le_of_not_lt h), bound y mem hvy]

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
  | nil => simp_all
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases e : s.requests.find? (·.id == x.requestId) <;> simp [build, e, guard] at h
    split_ifs at h <;> simp at h
    rw [ih _ h]; simp [unique_match s unique _ _ e]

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
    exact (Option.some.inj ready).symm.trans (built s limit budget unique _ _ _ h)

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
    (eligible : Eligible q.scope.snapshot (inc.selected.toList.map Selection.requestId) p)
    (missing : planCost rows p = none) : selectPlan rows inc limit budget = none := by
  unfold selectPlan
  cases built : choices q.scope.snapshot inc limit budget with
  | none => rfl
  | some groups =>
    rw [groups_exact _ _ _ _ unique _ built]
    exact missing_price rows eligible missing inc

section Price

private abbrev Key := UInt64 × String
private abbrev Totals := Std.HashSet Key × Nat

private def Counts (i : Inventory) (s : Finset Key) (z : Totals) : Prop :=
  (∀ k, z.1.contains k = true ↔ k ∈ s) ∧ z.2 = ∑ k ∈ s, i.size k.2

private def add (store : UInt64) (entry : String × Nat) (z : Totals) :
    Option (ForInStep Totals) :=
  let k := (store, entry.1)
  if z.1.contains k then some (.yield z)
  else some (.yield (z.1.insert k, z.2 + entry.2))

-- Track the set and sum together, including duplicates within a row.
private theorem entries {i : Inventory} (store : UInt64) (xs : List (String × Nat))
    (sizes : ∀ pair ∈ xs, pair.2 = i.size pair.1) {s : Finset Key} {a b : Totals}
    (start : Counts i s a) (ok : forIn xs a (add store) = some b) :
    Counts i (s ∪ (xs.map Prod.fst).toFinset.image (Prod.mk store)) b := by
  induction xs generalizing a s with
  | nil => simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at ok; simpa [← ok] using start
  | cons x xs ih =>
    have len := sizes x (by simp)
    rw [List.forIn_cons] at ok
    simp only [List.map_cons, List.toFinset_cons, Finset.image_insert, Finset.union_insert,
      ← Finset.insert_union]
    by_cases seen : a.1.contains (store, x.1) = true <;> simp [add, seen] at ok
    · rw [Finset.insert_eq_of_mem ((start.1 _).mp seen)]
      exact ih (fun y hy => sizes y (List.mem_cons_of_mem x hy)) start ok
    · refine ih (fun y hy => sizes y (List.mem_cons_of_mem x hy)) ⟨fun k => ?_, ?_⟩ ok
      · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, start.1, Finset.mem_insert]
        rw [eq_comm]
      · rw [Finset.sum_insert (mt (start.1 _).mpr seen)]; simp [start.2, len, Nat.add_comm]

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request} {rows : Accepted q} {i : Inventory}

private def lookup (x : Selection) (row : Reply) : Bool :=
  requestId row.item.grant.key == x.requestId && row.item.alternative == x.alternative.id

-- Only the request and alternative IDs drive the captured call lookup.
private theorem matched
    (made : request? config policy offers inc invocation cut = some q)
    {x : Selection} {row : Reply} (found : rows.val.find? (lookup x) = some row) :
    destination offers x = (row.item.grant.request.claimant, row.item.root) := by
  obtain ⟨_, t, eq, dest⟩ := (captured made rows).2 row (Array.mem_of_find?_eq_some found)
  have key := Array.find?_some found
  simp only [lookup, Bool.and_eq_true, beq_iff_eq, eq, item, t.grant.property] at key
  rw [← dest]
  rcases x with ⟨req, kind, ⟨alt, machine, charges⟩⟩
  change t.choice.requestId = req ∧ t.choice.alternative.id = alt at key
  obtain ⟨rfl, rfl⟩ := key
  simp [destination, t.captured]

private def charge (rows : Accepted q) (x : Selection) (a : Totals) :
    Option (ForInStep Totals) := do
  let row ← rows.val.find? (lookup x)
  let out ← forIn row.missing a (add row.item.grant.request.claimant)
  return .yield out

private theorem price_eq (rows : Accepted q) (p : Plan) :
    planCost rows p = (do
      let out ← forIn p.selected ((∅, 0) : Totals) (charge rows)
      return out.2) := rfl

private theorem selections
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees rows i) (xs : List Selection) {s : Finset Key} {a b : Totals}
    (start : Counts i s a) (ok : forIn xs a (charge rows) = some b) :
    Counts i (s ∪ i.paths (xs.map (destination offers)).toFinset) b := by
  induction xs generalizing a s with
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at ok
    simpa [Inventory.paths, ← ok] using start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases found : rows.val.find? (lookup x) <;> simp [charge, found] at ok
    rename_i row
    cases inner : forIn row.missing a (add row.item.grant.request.claimant) <;> simp [inner] at ok
    rw [← Array.forIn_toList] at inner
    obtain ⟨set, sizes⟩ := h _ (Array.mem_of_find?_eq_some found)
    have step := entries _ _ (fun pair hp => sizes pair (by simpa using hp)) start inner
    rw [set] at step
    simp only [List.map_cons, List.toFinset_cons, Inventory.paths, Finset.biUnion_insert,
      matched made found, ← Finset.union_assoc]
    exact ih step ok

/-- Any returned price counts exactly the distinct receiver and path pairs
for the selected keys in this capture. This does not validate the plan. -/
public theorem planCost_eq
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees rows i) {p : Plan} {bytes : Nat}
    (ok : planCost rows p = some bytes) :
    bytes = i.cost (destination offers) p := by
  rw [price_eq, ← Array.forIn_toList] at ok
  cases done : forIn p.selected.toList ((∅,0) : Totals) (charge rows) with
  | none => rw [done] at ok; contradiction
  | some out =>
    rw [done] at ok
    have e : out.2 = bytes := Option.some.inj ok
    have start : Counts i ∅ ((∅,0) : Totals) := by simp [Counts]
    simpa [Inventory.cost, e] using (selections made h _ start done).2

private theorem resolved {x : Selection} {t : Target offers policy}
    (ok : resolve policy offers x = some t) : t.choice = x := by
  unfold resolve at ok; split at ok <;> try contradiction
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> simp_all
  cases ok; rfl

private abbrev Targets (offers : Capture) (policy : Policy) := Array (Target offers policy)
private abbrev WorkId := String × String × Option String × Option String
private abbrev Pending (offers : Capture) (policy : Policy) :=
  Targets offers policy × Option WorkId

private def includeOffer (key : String) (alt : Alternative) (a : Pending offers policy) :
    Option (ForInStep (Pending offers policy)) := do
  let t ← resolve policy offers ⟨key, .realization, alt⟩
  let e := t.selection.expected
  let work := (e.derivationPath, e.outputName, e.outputPath, e.storeDir)
  guard (a.2.all (· == work))
  return .yield (a.1.push t, some work)

private theorem included (key : String) (xs : List Alternative) (a b : Pending offers policy)
    (ok : forIn xs a (includeOffer key) = some b) :
    b.1.toList.map Target.choice = a.1.toList.map Target.choice ++
      xs.map fun alt => (⟨key, .realization, alt⟩ : Selection) := by
  induction xs generalizing a with
  | nil => simp_all
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases e : resolve policy offers ⟨key, .realization, x⟩ <;> simp [includeOffer, e, guard] at ok
    split_ifs at ok <;> simp at ok
    rw [ih _ ok]; simp [resolved e]

private def includeWork (limit : Nat) (x : Selection) (a : Targets offers policy) :
    Option (ForInStep (Targets offers policy)) := do
  guard (x.kind == .realization)
  let r ← offers.snapshot.requests.find? (·.id == x.requestId)
  guard (r.kind == .realization && a.size + r.alternatives.size ≤ limit)
  let b ← forIn r.alternatives (a, none) (includeOffer r.id)
  return .yield b.1

private theorem workIncluded (limit : Nat) (xs : List Selection) (a b : Targets offers policy)
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (ok : forIn xs a (includeWork limit) = some b) :
    b.toList.map Target.choice = a.toList.map Target.choice ++
      xs.flatMap fun x => Locality.Grouped.choices offers.snapshot x.requestId := by
  induction xs generalizing a with
  | nil => simp_all
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases found : offers.snapshot.requests.find? (·.id == x.requestId) with
    | none => simp [includeWork, found, guard] at ok
    | some r =>
      simp [includeWork, found, guard] at ok
      split_ifs at ok <;> simp at ok
      rename_i good
      cases inner : forIn r.alternatives (a, none) (includeOffer r.id) <;> simp [inner] at ok
      rw [← Array.forIn_toList] at inner
      rw [ih _ ok, included _ _ _ _ inner, List.flatMap_cons, ← unique_match _ unique _ _ found]
      simp [alternatives, good.1]

-- The two loops in targets preserve the complete ordered list of offers.
private theorem allTargets
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    {batch : Targets offers policy} (made : targets config policy offers inc = some batch) :
    batch.toList.map Target.choice = inc.selected.toList.flatMap
      fun x => Locality.Grouped.choices offers.snapshot x.requestId := by
  change (do
    guard (inc.selected.size ≤ config.maxOffers)
    let out ← forIn inc.selected (#[] : Targets offers policy) (includeWork config.maxOffers)
    guard (out.size > inc.selected.size)
    return out) = some batch at made
  simp [guard, ← Array.forIn_toList] at made
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at made
  obtain ⟨_, _, _, built, _, _, rfl⟩ := made
  simpa using workIncluded _ _ _ _ unique built

-- Use hard validation to connect each candidate selection to a resolved
-- proposal and accepted row, even when the candidate changes machines.
private theorem present
    (made : request? config policy offers inc invocation cut = some q)
    (rows : Accepted q)
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    {p : Plan} (eligible : Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p)
    {x : Selection} (hx : x ∈ p.selected.toList) :
    ∃ row, rows.val.find? (lookup x) = some row := by
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (eligible.1 ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
  obtain ⟨req, hr, id, kind, alt⟩ := (offers.snapshot.validate_selections _ eligible.2).2.2 x hx
  have listed : x ∈ inc.selected.toList.flatMap
      (fun y => Locality.Grouped.choices offers.snapshot y.requestId) := by
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    rw [same]; unfold Locality.Grouped.choices
    exact List.mem_flatMap.mpr ⟨req, hr, by rw [ite_eq_left id]; exact List.mem_map.mpr ⟨_, alt, by simp [id, kind]⟩⟩
  have order := (accepted rows).1
  simp [request?, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, batch, built, _, rfl⟩ := made
  rw [← allTargets unique built] at listed
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp listed
  have mem : item t ∈ rows.val.map Reply.item := by
    rw [order]; exact Array.mem_map.mpr ⟨t, by simpa using ht, rfl⟩
  obtain ⟨row, hrow, eq⟩ := Array.mem_map.mp mem
  cases found : rows.val.find? (lookup t.choice) with
  | some result => exact ⟨result, rfl⟩
  | none =>
    apply False.elim; apply Array.find?_eq_none.mp found row hrow
    simp [lookup, eq, item, t.grant.property]

private theorem loop {α : Type} (xs : List α)
    (f : α → Totals → Option (ForInStep Totals)) (a : Totals)
    (total : ∀ x ∈ xs, ∀ z, ∃ y, f x z = some (.yield y)) :
    ∃ b, forIn xs a f = some b := by
  induction xs generalizing a with
  | nil => exact ⟨a, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, step⟩ := total x (by simp) a
    obtain ⟨b, h⟩ := ih y fun t ht => total t (List.mem_cons_of_mem x ht)
    exact ⟨b, by simp [List.forIn_cons, step, h]⟩

/-- Every eligible selection of the incumbent work has a row. The real
price loop succeeds and charges precisely the distinct missing registrations
under the common inventory, without assuming any plan was selected. -/
public theorem eligible_price
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees rows i)
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    {p : Plan} (eligible : Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p) :
    planCost rows p = some (i.cost (destination offers) p) := by
  have total : ∀ x ∈ p.selected.toList, ∀ z, ∃ y, charge rows x z = some (.yield y) := by
    intro x hx z
    obtain ⟨row, found⟩ := present made rows unique eligible hx
    obtain ⟨y, ok⟩ := loop row.missing.toList (add row.item.grant.request.claimant) z
      (by
        intro e _ acc
        by_cases used : acc.1.contains (row.item.grant.request.claimant, e.1) = true <;>
          simp [add, used])
    rw [Array.forIn_toList] at ok
    exact ⟨y, by simp [charge, found, ok]⟩
  obtain ⟨out, done⟩ := loop _ _ (∅, 0) total
  have ok : planCost rows p = some out.2 := by
    rw [price_eq, ← Array.forIn_toList, done]
    rfl
  exact ok.trans (congrArg some (planCost_eq made h ok))

/-- For one accepted capture, a successful reference calculation and the
runtime preflight suffice for selection. Only row-level agreement with the
common inventory is assumed. The incumbent survives an equal-cost result. -/
public theorem captured_minimum {limit budget : Nat} {answer : Minimum}
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees rows i)
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (ready : preflight offers.snapshot inc limit budget)
    (reference : minimum offers.snapshot (inc.selected.toList.map Selection.requestId)
      (observation offers rows) budget = .ok answer) :
    ∃ p, selectPlan rows inc limit budget = some p ∧
      Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p ∧
      planCost rows p = some answer.bytes ∧ i.cost (destination offers) p = answer.bytes ∧
      (i.cost (destination offers) inc = answer.bytes → p = inc) := by
  have hard : q.scope.snapshot = offers.snapshot := congrArg Scope.snapshot (captured made rows).1
  have initial : offers.snapshot.validate inc = .ok () := by
    simp [request?, Option.bind_eq_some_iff] at made
    have ok := made.2.2.1
    cases check : offers.snapshot.validate inc <;> simp [check, Except.isOk, Except.toBool] at ok ⊢
  have ref := reference
  rw [← hard] at ref ready
  have agree : ∀ p, Eligible q.scope.snapshot (inc.selected.toList.map Selection.requestId) p →
      (observation offers rows).covers p = true →
      planCost rows p = some ((observation offers rows).inventory.cost (destination offers) p) := by
    intro p eligible covered
    rw [hard] at eligible
    rw [cost h covered]
    exact eligible_price made h unique eligible
  obtain ⟨p, selected, valid, bytes, _, tie⟩ := selection_minimum rows
    (by rwa [hard]) (by rwa [hard]) ready ref agree
  rw [hard] at valid
  refine ⟨p, selected, valid, bytes, (planCost_eq made h bytes).symm, ?_⟩
  intro equal
  apply tie
  obtain ⟨_, _, _, _, _, _, bound⟩ := minimum_ok reference
  have covered := (bound inc ⟨rfl, initial⟩).1
  exact (cost h covered).trans equal

end Price

end Hydra.Controller.Planning.WorkerLocality.Roster
