module

public import HydraPlacement.Snapshot
public meta import HydraPlacementApi.Snapshot.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraPlacement.Snapshot

/-! Fresh first-fit advice on one projected registration source. Count
committed source turns, not polls or seconds. Rows have zero-based ranks in
one append-only order. Independent sources can have different cuts and page
sizes. The correspondence from registration ranks to offered requests is
explicit, as are the periods when a row has eligible, affordable offers. -/

namespace Hydra.Scheduler.Visits

open Snapshot Filter

/-- Half-open considered prefix within the current fixed cut, in row ranks.
The end can be earlier than the end of the fetched page. -/
public structure Page where
  /-- First row rank considered on this turn. -/
  start : Nat
  /-- Exclusive end of the considered rows. -/
  stop : Nat
  /-- Exclusive end of the source prefix fixed for the current round. -/
  cut : Nat

/-- Exactly the rows for which this turn advances its anchor. -/
@[expose] public def Page.visits (p : Page) (k : Nat) : Prop :=
  p.start ≤ k ∧ k < p.stop

/-- A nonempty considered prefix advances within one finite cut. Only after
finishing it can the next turn start again with a new cut covering rank k.
We start on a nonempty source after k is registered. -/
@[expose] public def Step (k : Nat) (p q : Page) : Prop :=
  p.start < p.stop ∧ p.stop ≤ p.cut ∧
  if p.stop = p.cut then q.start = 0 ∧ k < q.cut ∧ p.cut ≤ q.cut
  else q.start = p.stop ∧ q.cut = p.cut

/-- Maximum number of intervening own-source turns. A rank behind the
anchor or beyond the current cut requires finishing the suffix first. -/
@[expose] public def Page.delay (p : Page) (k : Nat) : Nat :=
  if p.start ≤ k ∧ k < p.cut then k - p.start else p.cut - p.start + k

/-- Appending new rows, even at every turn, cannot reset the distance to k. -/
public theorem decrease {p q : Page} {k : Nat} (step : Step k p q)
    (miss : ¬ p.visits k) : q.delay k < p.delay k := by
  unfold Page.delay
  unfold Page.visits at miss
  unfold Step at step
  split at step <;> split_ifs <;> omega

/-- The page covering any retained row is reached within the initial bound. -/
public theorem bounded {pages : Nat → Page} {k : Nat}
    (start : Nat) (next : ∀ t, start ≤ t → t ≤ start + (pages start).delay k →
      Step k (pages t) (pages (t+1))) :
    ∃ t, start ≤ t ∧ t ≤ start + (pages start).delay k ∧ (pages t).visits k := by
  suffices ∀ fuel s, start ≤ s → s + fuel ≤ start + (pages start).delay k →
      (pages s).delay k ≤ fuel →
      ∃ t, s ≤ t ∧ t ≤ s + fuel ∧ (pages t).visits k from this _ start le_rfl le_rfl le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro s lo hi h
    refine ⟨s, le_rfl, le_rfl, Classical.byContradiction fun missing => ?_⟩
    have := decrease (next s lo (by omega)) missing
    omega
  | succ n ih =>
    intro s lo hi h
    by_cases hit : (pages s).visits k
    · exact ⟨s, le_rfl, by omega, hit⟩
    have := decrease (next s lo (by omega)) hit
    obtain ⟨t, left, right, visit⟩ := ih (s+1) (by omega) (by omega) (by omega)
    exact ⟨t, by omega, by omega, visit⟩

/-- Cost of a selected option on one schema-checked dimension. -/
@[expose] public def cost (s : Snapshot) (i : Fin s.resources.size) (a : Alternative) : Nat :=
  a.charges[i.val]?.getD (s.resources[i.val].limit + 1)

/-- An upper bound on any one choice for a preceding request. -/
@[expose] public def peak (s : Snapshot) (i : Fin s.resources.size) (r : Request) : Nat :=
  (r.alternatives.toList.map (cost s i)).foldr max 0

private theorem below_peak {s : Snapshot} (i : Fin s.resources.size)
    {r : Request} {a : Alternative} (mem : a ∈ r.alternatives.toList) :
    cost s i a ≤ peak s i r := by
  unfold peak
  have present := List.mem_map_of_mem (f := cost s i) mem
  generalize r.alternatives.toList.map (cost s i) = xs at *
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp present with h | h
    · exact h ▸ le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem persists {s : Snapshot} (loads : Loads s) (seen : Std.HashSet String)
    (out : Array Selection) (rest : List Request) (x : Selection) (found : x ∈ out) :
    x ∈ scan s loads seen out rest := by
  induction rest generalizing loads seen out with
  | nil => exact found
  | cons r rs ih =>
    rw [scan]
    split
    · exact ih _ _ _ found
    · split
      · exact ih _ _ _ found
      · exact ih _ _ _ (Array.mem_push.mpr (.inl found))

private theorem reaches {s : Snapshot} (loads : Loads s) (seen : Std.HashSet String)
    (out : Array Selection) (pre post : List Request) (target : Request)
    (fresh : target.id ∉ seen) (unique : ∀ b ∈ pre, b.id ≠ target.id)
    (a : Alternative) (eligible : a ∈ target.alternatives.toList)
    (budget : ∀ i : Fin s.resources.size, loads[i.val] +
      (pre.map (peak s i)).sum + cost s i a ≤ s.resources[i.val].limit) :
    ∃ choice ∈ target.alternatives.toList, Selection.mk target.id target.kind choice ∈
      scan s loads seen out (pre ++ target :: post) := by
  induction pre generalizing loads seen out with
  | nil =>
    simp only [List.nil_append, scan, ite_eq_right fresh]
    cases h : pick s loads target with
    | none =>
      have denied := List.find?_eq_none.mp h a eligible
      apply False.elim
      apply denied
      rw [canPlace, decide_eq_true_eq]
      simpa [cost, charge, limit] using budget
    | some b =>
      exact ⟨b, List.mem_of_find?_eq_some h, persists _ _ _ _ _ (Array.mem_push.mpr (.inr rfl))⟩
  | cons r rs ih =>
    have tail : ∀ b ∈ rs, b.id ≠ target.id :=
      fun b hb => unique b (List.mem_cons_of_mem _ hb)
    have skip : ∀ i : Fin s.resources.size, loads[i.val] +
        (rs.map (peak s i)).sum + cost s i a ≤ s.resources[i.val].limit := by
      intro i
      have := budget i
      rw [List.map_cons, List.sum_cons] at this
      omega
    rw [List.cons_append, scan]
    split
    · exact ih _ _ _ fresh tail skip
    · cases h : pick s loads r with
      | none => exact ih _ _ _ fresh tail skip
      | some b =>
        have apart : target.id ∉ seen.insert r.id := by
          simp [Std.HashSet.mem_insert, fresh, unique r (by simp)]
        apply ih _ _ _ apart tail
        intro i
        have prior := below_peak (s := s) i (r := r) (a := b) (List.mem_of_find?_eq_some h)
        have := budget i
        rw [List.map_cons, List.sum_cons] at this
        simp only [addLoad, Vector.getElem_ofFn]
        change loads[i.val] + cost s i b + _ + _ ≤ _
        omega

/-- One currently eligible alternative fits in addition to the baseline
and a per-dimension allowance for competing requests. -/
@[expose] public def Room (s : Snapshot) (alts : Array Alternative)
    (reserve : Fin s.resources.size → Nat) : Prop :=
  ∃ a ∈ alts.toList, ∀ i : Fin s.resources.size, s.resources[i.val].held +
    reserve i + cost s i a ≤ s.resources[i.val].limit

/-- At a visit, the supplied eligible offers really enter a well-formed
first-fit input. Charge bounds concern only predecessors in this batch. -/
@[expose] public def Listed (s : Snapshot) (target : Request)
    (reserve : Fin s.resources.size → Nat) : Prop :=
  s.validate ⟨s.id, #[]⟩ = .ok () ∧ ∃ pre post : List Request,
    s.requests.toList = pre ++ target :: post ∧
    (∀ b ∈ pre, b.id ≠ target.id) ∧
    ∀ i, (pre.map (peak s i)).sum ≤ reserve i

/-- The actual reference result includes an original alternative at the
specified identity and kind. -/
@[expose] public def Selected (s : Snapshot) (target : Request) : Prop :=
  ∃ plan, s.plan = .ok plan ∧ ∃ a ∈ target.alternatives.toList,
    Selection.mk target.id target.kind a ∈ plan.selected

/-- Earlier choices need not be known. Budgeting the dimensionwise maximum
of each predecessor suffices for selection somewhere in the batch. -/
public theorem selected {s : Snapshot} {target : Request}
    {reserve : Fin s.resources.size → Nat} (listed : Listed s target reserve)
    (room : Room s target.alternatives reserve) : Selected s target := by
  obtain ⟨checked, pre, post, order, unique, ceil⟩ := listed
  obtain ⟨a, eligible, budget⟩ := room
  rw [Selected, plan_eq_fast]
  unfold planFast
  simp only [(validate_iff s _).mp checked |>.1, Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  rw [order]
  apply reaches _ _ _ _ _ _ (by simp) unique a eligible
  intro i
  simp only [Vector.getElem_ofFn]
  specialize ceil i
  specialize budget i
  omega

/-- With n+1 stable sources and the time origin at source zero, the global
cursor revision of the t-th successful visit to this source. -/
@[expose] public def slot {n : Nat} (i : Fin (n+1)) (t : Nat) := t * (n+1) + i.val

/-- These are turns of the cyclic next-source rule. -/
public theorem slot_mod {n : Nat} (i : Fin (n+1)) (t : Nat) :
    slot i t % (n+1) = i.val := by
  simp [slot, Nat.add_comm (_ * _), Nat.mod_eq_of_lt i.isLt]

/-- One projected registration source and one persistent request on it.
Offers describe eligibility for this request at each source turn, whether
or not the current page reaches it. The allowance uses that turn's resources.
The shared snapshots are indexed by committed advances across all sources. -/
public structure Watch {n : Nat} (i : Fin (n+1)) (snapshots : Nat → Snapshot) where
  /-- Zero-based rank of the persistent registration within this source. -/
  rank : Nat
  /-- Request identifier kept across planning observations. -/
  id : String
  /-- Work class of this request, evaluation or realization. -/
  kind : Kind
  /-- Considered rows and retained cut on each turn of this source. -/
  page : Nat → Page
  /-- Eligible alternatives for the request on each turn of this source. -/
  offers : Nat → Array Alternative
  /-- Upper bound on the earlier requests’ charges in each dimension on this turn. -/
  allowance : (t : Nat) → Fin (snapshots (slot i t)).resources.size → Nat

variable {n : Nat} {i : Fin (n+1)} {s : Nat → Snapshot} (w : Watch i s)

/-- Eligibility and capacity throughout a finite interval in the projected
source. The budget need not hold on turns for other sources. -/
@[expose] public def Watch.window (start : Nat) : Prop :=
  ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
    Room (s (slot i t)) (w.offers t) (w.allowance t)

/-- A usable row considered on this turn enters the original ordered planner
request with enough allowance for all earlier competitors. -/
@[expose] public def Watch.submitted (t : Nat) : Prop :=
  (w.page t).visits w.rank → (w.offers t).toList ≠ [] →
    Listed (s (slot i t)) ⟨w.id, w.kind, w.offers t⟩ (w.allowance t)

/-- A finite window through the rank bound suffices. No assumptions about
later planner decisions, service or additional appends are needed. -/
public theorem within (start : Nat)
    (turns : ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
      Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t)
    (window : w.window start) :
    ∃ t, start ≤ t ∧ t ≤ start + (w.page start).delay w.rank ∧
      (w.page t).visits w.rank ∧ Selected (s (slot i t)) ⟨w.id, w.kind, w.offers t⟩ := by
  obtain ⟨t, lo, hi, hit⟩ := bounded (pages := w.page) (k := w.rank) start
    fun t l h => (turns t l h).1
  have room := window t lo hi
  refine ⟨t, lo, hi, hit, selected ((turns t lo hi).2 hit ?_) room⟩
  obtain ⟨a, ha, _⟩ := room
  exact List.ne_nil_of_mem ha

/-- Recurring finite windows give recurring actual first-fit selections
at global revisions, for either class and any retained source position. -/
public theorem recurring
    (turns : ∀ t, Step w.rank (w.page t) (w.page (t+1)) ∧ w.submitted t)
    (windows : ∃ᶠ start in atTop, w.window start) :
    ∃ᶠ revision in atTop, ∃ t, revision = slot i t ∧ (w.page t).visits w.rank ∧
      Selected (s revision) ⟨w.id, w.kind, w.offers t⟩ := by
  rw [frequently_atTop] at windows ⊢
  intro bound
  obtain ⟨start, later, window⟩ := windows bound
  obtain ⟨t, lo, _, hit, chosen⟩ := within w start (fun t _ _ => turns t) window
  have : t ≤ t * (n+1) := Nat.le_mul_of_pos_right t (Nat.succ_pos n)
  exact ⟨slot i t, by unfold slot; omega, t, rfl, hit, chosen⟩

/-- One unit on the sole dimension. -/
@[expose] public def unitOffer : Alternative := ⟨"local", "worker", #[1]⟩
/-- The eligible request in the example. -/
@[expose] public def row (kind : Kind) : Request := ⟨"wanted", kind, #[unitOffer]⟩
/-- Alternating valid samples, occupied on visits and empty otherwise. -/
@[expose] public def batch (kind : Kind) (t : Nat) : Snapshot :=
  if t % 2 = 0 then ⟨"full", #[⟨"pool", 1, 1⟩], #[row kind]⟩
  else ⟨"space", #[⟨"pool", 1, 0⟩], #[]⟩

private def alternating (kind : Kind) : Watch (n := 0) 0 (batch kind) :=
  ⟨0, "wanted", kind, fun t => ⟨t%2, t%2+1, 2⟩, fun _ => #[unitOffer], fun _ _ => 0⟩

/-- Schema premise on the two snapshots in the counterexample. -/
@[expose] public def Checked (kind : Kind) : Prop :=
  (batch kind 0).validate ⟨"full", #[]⟩ = .ok () ∧
  (batch kind 1).validate ⟨"space", #[]⟩ = .ok ()

#guard [Kind.evaluation, Kind.realization].all fun k =>
  [0,1].all fun t => ((batch k t).validate ⟨(batch k t).id, #[]⟩).toOption.isSome

private theorem empty_plan (kind : Kind) (valid : Checked kind) (t : Nat) :
    (batch kind t).plan = .ok ⟨(batch kind t).id, #[]⟩ := by
  rw [plan_eq_fast]
  by_cases even : t%2 = 0
  · rw [show batch kind t = batch kind 0 by simp [batch, even]]
    have checked := ((validate_iff _ _).mp valid.1).1
    simp only [planFast, checked, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [batch, scan, pick, row, canPlace, limit, charge, unitOffer]
  · rw [show batch kind t = batch kind 1 by simp [batch, even]]
    have checked := ((validate_iff _ _).mp valid.2).1
    simp only [planFast, checked, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [batch, scan]

private theorem spare (kind : Kind) :
    Room (batch kind 1) #[unitOffer] (fun _ => 0) := by
  refine ⟨unitOffer, by simp, fun i => ?_⟩
  have zero : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  unfold cost
  simp [batch, zero, unitOffer]

/-- Even eligible offers on every turn, actual regular visits and recurring
spare capacity do not imply a single selection. The watched row is in every
even batch, with the only unit free precisely on odd turns. -/
public theorem misaligned (kind : Kind) (checked : Checked kind) :
    ∃ (stream : Nat → Snapshot) (target : Watch (n := 0) 0 stream),
      target.kind = kind ∧ (∀ t, target.offers t ≠ #[]) ∧
      (∀ t, Step target.rank (target.page t) (target.page (t+1)) ∧ target.submitted t) ∧
      (∃ᶠ t in atTop, (target.page t).visits target.rank) ∧
      (∃ᶠ t in atTop, Room (stream (slot (n := 0) 0 t)) (target.offers t) (target.allowance t)) ∧
      (∀ t, (stream t).plan = .ok ⟨(stream t).id, #[]⟩) := by
  refine ⟨batch kind, alternating kind, rfl, fun _ => by simp [alternating], ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · simp only [Step, alternating]
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
    · intro hit _
      simp only [Page.visits, alternating] at hit
      have even : t%2 = 0 := by omega
      simp only [Listed, alternating, slot, Fin.val_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero]
      have eq : batch kind t = batch kind 0 := by simp [batch, even]
      rw [eq]
      exact ⟨checked.1, [], [], rfl, by simp, by simp⟩
  · apply frequently_atTop.mpr
    intro n
    exact ⟨2*n, by omega, by simp [alternating, Page.visits]⟩
  · apply frequently_atTop.mpr
    intro n
    refine ⟨2*n+1, by omega, ?_⟩
    have eq : batch kind (2*n+1) = batch kind 1 := by
      have : (2*n+1)%2 ≠ 0 := by omega
      simp [batch]
    change Room (batch kind ((2*n+1) * 1 + 0)) #[unitOffer] (fun _ => 0)
    rw [Nat.mul_one, Nat.add_zero]
    rw [eq]
    exact spare kind
  · exact empty_plan kind checked

end Hydra.Scheduler.Visits
