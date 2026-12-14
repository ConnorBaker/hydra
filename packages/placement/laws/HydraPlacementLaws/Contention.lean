module

public import HydraPlacementLaws.Visits
public import HydraPlacementSession.Protocol.Placement.Service
public import Mathlib.Order.Filter.Finite
import all HydraPlacementLaws.Visits
import all HydraPlacement.Snapshot

/-! Selection under contention. Count committed visits to a
persistent row. The capacity test allows the target to fit alone, without
reserving the maximum charge of every preceding alternative. A separate
capacity argument excludes some offers from every maximum-count reply. -/

namespace Hydra.Scheduler.Visits

open Snapshot Filter

private theorem conflict {s : Snapshot} (loads : Loads s) (seen : Std.HashSet String)
    (out : Array Selection) (pre post : List Request) (target : Request)
    (fresh : target.id ∉ seen) (unique : ∀ b ∈ pre, b.id ≠ target.id)
    (a : Alternative) (eligible : a ∈ target.alternatives.toList)
    (fits : ∀ i : Fin s.resources.size, loads[i.val] + cost s i a ≤ s.resources[i.val].limit)
    (miss : ∀ b ∈ target.alternatives.toList, Selection.mk target.id target.kind b ∉
      scan s loads seen out (pre ++ target :: post)) :
    ∃ r ∈ pre, ∃ b ∈ r.alternatives.toList,
      Selection.mk r.id r.kind b ∈ scan s loads seen out (pre ++ target :: post) ∧
      ∃ i, 0 < cost s i a ∧ 0 < cost s i b := by
  induction pre generalizing loads seen out with
  | nil =>
    obtain ⟨b, hb, chosen⟩ := reaches loads seen out [] post target fresh unique a eligible
      (by simpa using fits)
    exact (miss b hb chosen).elim
  | cons r rs ih =>
    have tail : ∀ b ∈ rs, b.id ≠ target.id := fun b hb => unique b (List.mem_cons_of_mem _ hb)
    rw [List.cons_append, scan] at miss ⊢
    by_cases already : r.id ∈ seen
    · simp only [ite_eq_left already] at miss ⊢
      obtain ⟨q, hq, chosen⟩ := ih _ _ _ fresh tail fits miss
      exact ⟨q, List.mem_cons_of_mem _ hq, chosen⟩
    simp only [ite_eq_right already] at miss ⊢
    cases h : pick s loads r with
    | none =>
      simp only [h] at miss
      obtain ⟨q, hq, chosen⟩ := ih _ _ _ fresh tail fits miss
      exact ⟨q, List.mem_cons_of_mem _ hq, chosen⟩
    | some b =>
      let next := addLoad s loads ⟨r.id, r.kind, b⟩
      by_cases room : ∀ i : Fin s.resources.size,
          next[i.val] + cost s i a ≤ s.resources[i.val].limit
      · have apart : target.id ∉ seen.insert r.id := by
          simp [Std.HashSet.mem_insert, fresh, unique r (by simp)]
        simp only [h] at miss
        obtain ⟨q, hq, chosen⟩ := ih _ _ _ apart tail room miss
        exact ⟨q, List.mem_cons_of_mem _ hq, chosen⟩
      obtain ⟨i, failed⟩ := not_forall.mp room
      have bound := List.find?_some h
      simp only [canPlace, decide_eq_true_eq] at bound
      specialize bound i
      specialize fits i
      change loads[i.val] + cost s i b ≤ s.resources[i.val].limit at bound
      simp only [next, addLoad, Vector.getElem_ofFn] at failed
      change ¬ loads[i.val] + cost s i b + cost s i a ≤ s.resources[i.val].limit at failed
      refine ⟨r, by simp, b, List.mem_of_find?_eq_some h, ?_, i, by omega, by omega⟩
      exact persists _ _ _ _ _ (Array.mem_push.mpr (.inr rfl))

/-- The actual first-fit plan spends a resource on an earlier request
that an individually affordable target alternative also needs. This does
not assert that removing this competitor alone would suffice. -/
@[expose] public def Competes (s : Snapshot) (target : Request) (id : String) : Prop :=
  ∃ pre post : List Request, s.requests.toList = pre ++ target :: post ∧
    ∃ r ∈ pre, r.id = id ∧ id ≠ target.id ∧
    ∃ plan, s.plan = .ok plan ∧ ∃ b ∈ r.alternatives.toList,
      Selection.mk id r.kind b ∈ plan.selected ∧
      ∃ a ∈ target.alternatives.toList,
        (∀ i : Fin s.resources.size, s.resources[i.val].held + cost s i a ≤ s.resources[i.val].limit) ∧
        ∃ i, 0 < cost s i a ∧ 0 < cost s i b

/-- A listed request fitting against baseline load can miss first fit
only if the plan selects a competitor on a shared resource. -/
public theorem competes_of_miss {s : Snapshot} {target : Request}
    {reserve : Fin s.resources.size → Nat} (listed : Listed s target reserve)
    (alone : Room s target.alternatives (fun _ => 0)) (miss : ¬ Selected s target) :
    ∃ id, Competes s target id := by
  obtain ⟨checked, pre, post, order, unique, _⟩ := listed
  obtain ⟨a, eligible, fits⟩ := alone
  simp only [Nat.add_zero] at fits
  let loads : Loads s := Vector.ofFn fun i => s.resources[i.val].held
  have planned : s.plan = .ok ⟨s.id, scan s loads ∅ #[] (pre ++ target :: post)⟩ := by
    rw [plan_eq_fast]
    simp only [planFast, ((validate_iff _ _).mp checked).1, Bind.bind, Except.bind,
      Pure.pure, Except.pure, order, loads]
  obtain ⟨r, earlier, b, offered, chosen, overlap⟩ :=
    conflict loads ∅ #[] pre post target (by simp) unique a eligible
      (by simpa [loads] using fits) (fun b hb h => miss ⟨_, planned, b, hb, h⟩)
  exact ⟨r.id, pre, post, order, r, earlier, rfl, unique r earlier, _, planned,
    b, offered, chosen, a, eligible, fits, overlap⟩

variable {n : Nat} {i : Fin (n+1)} {s : Nat → Snapshot} (w : Watch i s)

/-- A full visit window of isolated affordability. No allowance for
earlier rows is charged against the target during this test. -/
@[expose] public def Watch.alone (start : Nat) : Prop :=
  ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
    Room (s (slot i t)) (w.offers t) (fun _ => 0)

/-- The watched target at this source turn. -/
@[expose] public def Watch.request (t : Nat) : Request := ⟨w.id, w.kind, w.offers t⟩

/-- With a finite pool of competitors, recurring affordability windows
force recurring target selection or one recurring competitor on missed visits. -/
public theorem recurring_or_contention
    (turns : ∀ t, Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t)
    (windows : ∃ᶠ start in atTop, w.alone start)
    (pool : Finset String)
    (finite : ∀ t id, Competes (s (slot i t)) (w.request t) id → id ∈ pool) :
    (∃ᶠ t in atTop, (w.page t).visits w.rank ∧ Selected (s (slot i t)) (w.request t)) ∨
    ∃ id ∈ pool, ∃ᶠ t in atTop, (w.page t).visits w.rank ∧
      ¬ Selected (s (slot i t)) (w.request t) ∧ Competes (s (slot i t)) (w.request t) id := by

  classical
  by_cases chosen : ∃ᶠ t in atTop, (w.page t).visits w.rank ∧ Selected (s (slot i t)) (w.request t)
  · exact .inl chosen
  right
  let blocks := fun id t => (w.page t).visits w.rank ∧
    ¬ Selected (s (slot i t)) (w.request t) ∧ Competes (s (slot i t)) (w.request t) id
  by_contra missing
  have quiet : ∀ᶠ t in atTop, ∀ id ∈ pool, ¬ blocks id t :=
    (eventually_all_finset pool).mpr fun id member => not_frequently.mp fun often =>
      missing ⟨id, member, often⟩
  obtain ⟨bound, late⟩ := eventually_atTop.mp ((not_frequently.mp chosen).and quiet)
  obtain ⟨start, le, window⟩ := frequently_atTop.mp windows bound
  obtain ⟨t, lo, hi, hit⟩ := bounded (pages := w.page) (k := w.rank) start
    (fun t _ _ => (turns t).1)
  have room := window t lo hi
  have avail : (w.offers t).toList ≠ [] := by
    obtain ⟨a, member, _⟩ := room
    exact List.ne_nil_of_mem member
  obtain ⟨miss, none⟩ := late t (le.trans lo)
  have failed : ¬ Selected (s (slot i t)) (w.request t) := fun h => miss ⟨hit, h⟩
  obtain ⟨id, competes⟩ := competes_of_miss ((turns t).2 hit avail) room failed
  exact none id (finite t id competes) ⟨hit, failed, competes⟩

/-- If each member of that finite pool is eventually absent from the
selections, the watched row is chosen at arbitrarily late global revisions. -/
public theorem recurring_of_turnover
    (turns : ∀ t, Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t)
    (windows : ∃ᶠ start in atTop, w.alone start)
    (pool : Finset String)
    (finite : ∀ t id, Competes (s (slot i t)) (w.request t) id → id ∈ pool)
    (turnover : ∀ id ∈ pool, ∀ᶠ t in atTop, ∀ plan, (s (slot i t)).plan = .ok plan →
      ∀ pick ∈ plan.selected, pick.requestId ≠ id) :
    ∃ᶠ revision in atTop, ∃ t, revision = slot i t ∧ (w.page t).visits w.rank ∧
      Selected (s revision) (w.request t) := by
  rcases recurring_or_contention w turns windows pool finite with chosen | ⟨id, member, often⟩
  · rw [frequently_atTop] at chosen ⊢
    intro bound
    obtain ⟨t, later, hit, selected⟩ := chosen bound
    have : t ≤ t * (n+1) := Nat.le_mul_of_pos_right t (Nat.succ_pos n)
    exact ⟨slot i t, by unfold slot; omega, t, rfl, hit, selected⟩
  obtain ⟨t, ⟨_, _, _, _, _, _, _, _, _, plan, ok, _, _, picked, _⟩, gone⟩ :=
    (often.and_eventually (turnover id member)).exists
  exact (gone plan ok _ picked rfl).elim

namespace Contention
open Hydra.Protocol.Placement.Service

/-- When every offer spends a positive amount of one shared resource,
an offer needing all remaining capacity must run alone. -/
public theorem alone_of_exhausts {s : Snapshot} {p : Plan}
    (i : Fin s.resources.size)
    (positive : ∀ r ∈ s.requests.toList, ∀ a ∈ r.alternatives.toList, 0 < cost s i a)
    (accepted : s.validate p = .ok ())
    (pick : Selection) (chosen : pick ∈ p.selected.toList)
    (full : s.resources[i.val].limit ≤ s.resources[i.val].held + cost s i pick.alternative) :
    p.selected = #[pick] := by
  let charge := fun x : Selection => cost s i x.alternative
  have bound := s.validate_capacity p accepted i
  change s.resources[i.val].held + (p.selected.toList.map charge).sum ≤ s.resources[i.val].limit at bound
  have pos (x) (hx : x ∈ p.selected.toList) : 0 < charge x := by
    obtain ⟨r, listed, _, _, offered⟩ := (s.validate_selections p accepted).2.2 x hx
    exact positive r listed _ offered
  obtain ⟨before, after, eq⟩ := List.append_of_mem chosen
  rw [eq] at pos bound
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at bound
  change s.resources[i.val].limit ≤ s.resources[i.val].held + charge pick at full
  apply Array.toList_inj.mp
  rw [eq]
  cases before with
  | cons x xs =>
    have := pos x (by simp)
    simp only [List.map_cons, List.sum_cons] at bound
    omega
  | nil =>
    cases after with
    | cons x xs =>
      have := pos x (by simp)
      simp only [List.map_cons, List.sum_cons] at bound
      omega
    | nil => rfl

/-- A feasible pair rules out every maximum-count reply selecting an
offer that exhausts a shared resource, even at the head of the batch. -/
public theorem maximum_excludes_full {s : Snapshot} {p pair : Plan}
    (i : Fin s.resources.size)
    (positive : ∀ r ∈ s.requests.toList, ∀ a ∈ r.alternatives.toList, 0 < cost s i a)
    (fits : s.validate pair = .ok ()) (two : 2 ≤ pair.selected.size)
    (delivered : Delivered maximumCardinality s p)
    (pick : Selection) (chosen : pick ∈ p.selected.toList) :
    s.resources[i.val].held + cost s i pick.alternative < s.resources[i.val].limit := by
  by_contra! full
  have valid := (s.validate_iff p).mpr ((exchange_iff ..).mp delivered).2
  apply excludes_maximumCardinality fits _ delivered
  rw [alone_of_exhausts i positive valid pick chosen full]
  exact two


/-- Give the only free unit to the first of two unit requests. -/
@[expose] public def pair (kind : Kind) (first : String) : Snapshot :=
  ⟨"batch", #[⟨"pool", 1, 0⟩], #[⟨first, kind, #[unitOffer]⟩, row kind]⟩

/-- Every turn submits the entire page containing the same target. -/
@[expose] public def schedule (kind : Kind) (seq : Nat → String) :
    Watch (n := 0) 0 (fun t => pair kind (seq t)) :=
  ⟨1, "wanted", kind, fun _ => ⟨0, 2, 2⟩, fun _ => #[unitOffer], fun _ _ => 1⟩

#guard [Kind.evaluation, Kind.realization].all fun k => ["p", "px", "pxx"].all fun id =>
  ((pair k id).validate ⟨"batch", #[]⟩).toOption.isSome &&
  ((pair k id).validate ⟨"batch", #[⟨"wanted", k, unitOffer⟩]⟩).toOption.isSome &&
  ((pair k id).plan.toOption == some ⟨"batch", #[⟨id, k, unitOffer⟩]⟩)

variable (kind : Kind) (seq : Nat → String)
  (distinct : ∀ t, seq t ≠ "wanted")
  (valid : ∀ t, (pair kind (seq t)).validate ⟨"batch", #[]⟩ = .ok ())

include distinct valid

/-- Constant and changing predecessors both defeat service even with a
visit and a fitting standalone offer on every turn of the snapshot model. -/
public theorem starves (t : Nat) :
    let w := schedule kind seq
    Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t ∧ (w.page t).visits w.rank ∧
      w.alone t ∧
      (pair kind (seq t)).plan = .ok ⟨"batch", #[⟨seq t, kind, unitOffer⟩]⟩ ∧
      ¬ Selected (pair kind (seq t)) (w.request t) := by
  have planned : (pair kind (seq t)).plan = .ok ⟨"batch", #[⟨seq t, kind, unitOffer⟩]⟩ := by
    rw [plan_eq_fast]
    have checked := ((validate_iff _ _).mp (valid t)).1
    simp only [planFast, checked, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [pair, scan, pick, row, canPlace, limit, charge, unitOffer, addLoad,
      Std.HashSet.mem_insert, distinct t]
  refine ⟨by simp [schedule, Step], ?_, by simp [schedule, Page.visits], ?_, planned, ?_⟩
  · intro _ _
    rw [show slot (n := 0) 0 t = t by simp [slot]]
    refine ⟨valid t, [⟨seq t, kind, #[unitOffer]⟩], [], rfl, by simp [schedule, distinct t], ?_⟩
    intro i
    have z : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    simp [schedule, peak, cost, pair, z, unitOffer]
  · intro u _ _
    refine ⟨unitOffer, by simp [schedule], ?_⟩
    intro i
    have z : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    simp [cost, pair, z, unitOffer]
  · simp [Selected, planned, Watch.request, schedule, Ne.symm (distinct t)]

/-- With fresh predecessors every turn, no one ID recurs in the plans. -/
public theorem rotating (fresh : Function.Injective seq) (id : String) :
    ∀ᶠ t in atTop, ∀ plan, (pair kind (seq t)).plan = .ok plan →
      ∀ pick ∈ plan.selected, pick.requestId ≠ id := by
  have eq (t : Nat) := (starves kind seq distinct valid t).2.2.2.2.1
  simp only [eq, Except.ok.injEq]
  simp
  by_cases seen : ∃ t, seq t = id
  · obtain ⟨a, ha⟩ := seen
    exact ⟨a+1, fun b le h => Nat.ne_of_lt le (fresh (ha.trans h.symm))⟩
  · exact ⟨0, fun b _ h => seen ⟨b, h⟩⟩

end Contention

end Hydra.Scheduler.Visits
