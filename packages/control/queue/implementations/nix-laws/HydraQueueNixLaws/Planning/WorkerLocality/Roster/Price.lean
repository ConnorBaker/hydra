module

public import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
public import HydraQueueNixLaws.Planning.WorkerLocality.Roster
import all HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
import all HydraQueueNixLaws.Planning.WorkerLocality.Roster
import all HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Cost
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality
import all HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import Std.Data.HashSet.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Relate the executable hash set of receiving stores and missing paths
to the joint inventory of one accepted roster. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)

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
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at ok
    simpa [← ok] using start
  | cons x xs ih =>
    have len := sizes x (by simp)
    rw [List.forIn_cons] at ok
    simp only [List.map_cons, List.toFinset_cons, Finset.image_insert,
      Finset.union_insert, ← Finset.insert_union]
    by_cases seen : a.1.contains (store, x.1) = true
    · simp [add, seen] at ok
      rw [Finset.insert_eq_of_mem ((start.1 _).mp seen)]
      exact ih (fun y hy => sizes y (List.mem_cons_of_mem x hy)) start ok
    · simp [add, seen] at ok
      refine ih (fun y hy => sizes y (List.mem_cons_of_mem x hy)) ?_ ok
      constructor
      · intro k
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, start.1,
          Finset.mem_insert]
        rw [eq_comm]
      · rw [Finset.sum_insert (mt (start.1 _).mpr seen)]
        simp [start.2, len, Nat.add_comm]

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
    cases found : rows.val.find? (lookup x) with
    | none => simp [charge, found] at ok
    | some row =>
      cases inner : forIn row.missing a (add row.item.grant.request.claimant) with
      | none => simp [charge, found, inner] at ok
      | some next =>
        simp [charge, found, inner] at ok
        rw [← Array.forIn_toList] at inner
        obtain ⟨set, sizes⟩ := h row (Array.mem_of_find?_eq_some found)
        have step := entries _ row.missing.toList
          (fun pair hp => sizes pair (by simpa using hp)) start inner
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
  unfold resolve at ok
  split at ok
  · contradiction
  · simp only [Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, ok⟩ := ok
    split at ok
    · split at ok
      · cases ok; rfl
      · contradiction
    · contradiction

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
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases e : resolve policy offers ⟨key, .realization, x⟩ with
    | none => simp [includeOffer, e] at ok
    | some t =>
      simp [includeOffer, e, guard] at ok
      split_ifs at ok <;> simp at ok
      rw [ih _ ok]
      simp [resolved e]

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
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases found : offers.snapshot.requests.find? (·.id == x.requestId) with
    | none => simp [includeWork, found, guard] at ok
    | some r =>
      simp [includeWork, found, guard] at ok
      split_ifs at ok <;> simp at ok
      rename_i good
      cases inner : forIn r.alternatives (a, none) (includeOffer r.id) with
      | none => simp [inner] at ok
      | some out =>
        simp [inner] at ok
        rw [← Array.forIn_toList] at inner
        rw [ih _ ok, included _ _ _ _ inner, List.flatMap_cons,
          ← unique_match _ unique _ r found]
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
  have key : x.requestId ∈ inc.selected.toList.map Selection.requestId := by
    rw [← eligible.1]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, same⟩ := List.mem_map.mp key
  obtain ⟨_, _, allowed⟩ := offers.snapshot.validate_selections _ eligible.2
  obtain ⟨req, hr, id, kind, alt⟩ := allowed x hx
  have listed : x ∈ inc.selected.toList.flatMap
      (fun y => Locality.Grouped.choices offers.snapshot y.requestId) := by
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    rw [same]
    unfold Locality.Grouped.choices
    refine List.mem_flatMap.mpr ⟨req, hr, ?_⟩
    rw [ite_eq_left id]
    exact List.mem_map.mpr ⟨x.alternative, alt, by simp [id, kind]⟩
  have order := (accepted rows).1
  simp [request?, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, batch, built, _, rfl⟩ := made
  rw [← allTargets unique built] at listed
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp listed
  have mem : item t ∈ rows.val.map Reply.item := by
    rw [order]
    exact Array.mem_map.mpr ⟨t, by simpa using ht, rfl⟩
  obtain ⟨row, hrow, eq⟩ := Array.mem_map.mp mem
  cases found : rows.val.find? (lookup t.choice) with
  | some result => exact ⟨result, rfl⟩
  | none =>
    apply False.elim
    apply Array.find?_eq_none.mp found row hrow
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

end Hydra.Controller.Planning.WorkerLocality.Roster
