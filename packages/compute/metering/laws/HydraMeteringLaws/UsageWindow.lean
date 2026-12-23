module

public import HydraMetering.EvaluationCost
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.List.Chain
import all HydraMetering.EvaluationCost

/-! Finite accounting over distinct physical charges, revision refreshes, delivery
histories, and provider partitioning. A key identifies one attempt, or one
disjoint increment of an attempt for interval accounting. -/

namespace Hydra.UsageWindow

variable {Key Owner Weight Cost : Type*} [AddCommMonoid Cost]

/-- Sharing each cost exactly once conserves total usage. -/
private theorem conserve [Semiring Weight] [Module Weight Cost]
    (owners : Finset Owner) (keys : Finset Key) (weight : Owner → Key → Weight)
    (used : Key → Cost) (shares : ∀ k ∈ keys, ∑ o ∈ owners, weight o k = 1) :
    ∑ o ∈ owners, ∑ k ∈ keys, weight o k • used k = ∑ k ∈ keys, used k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => by rw [← Finset.sum_smul, shares k hk, one_smul]

variable [DecidableEq Key]

/-- Filter observations by a window predicate and identify repeats by key. -/
public def window (deliveries : List Key) (active : Key → Prop) [DecidablePred active] : Finset Key :=
  deliveries.toFinset.filter active

/-- Replaying a delivery changes no window, even when the key has expired. -/
public theorem replay (deliveries : List Key) (active : Key → Prop) [DecidablePred active]
    (k : Key) (seen : k ∈ deliveries) :
    window (k :: deliveries) active = window deliveries active := by
  simp [window, Finset.insert_eq_of_mem (List.mem_toFinset.mpr seen)]

private theorem split_sum (f : Key → Cost) (s t : Finset Key) :
    (∑ k ∈ s, f k) = (∑ k ∈ s ∩ t, f k) + ∑ k ∈ s \ t, f k := by
  have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  rw [add_comm, Finset.sdiff_inter_self_left] at h
  exact h.symm

/-- The old total plus entering charges equals the new total plus
departures. Only keys present in both windows need stable values. -/
public theorem balance (prior next : Key → Cost) (old new : Finset Key)
    (stable : ∀ k ∈ old ∩ new, prior k = next k) :
    (∑ k ∈ old, prior k) + (∑ k ∈ new \ old, next k) =
      (∑ k ∈ new, next k) + (∑ k ∈ old \ new, prior k) := by
  rw [split_sum prior old new, split_sum next new old, Finset.inter_comm new old,
    Finset.sum_congr rfl stable, add_right_comm]

/-- Update a cached sum using only costs on the two differences of known key sets. -/
public def advance [Sub Cost] (prior next : Key → Cost) (old new : Finset Key) (cached : Cost) :
    Cost :=
  cached - (∑ k ∈ old \ new, prior k) + (∑ k ∈ new \ old, next k)

/-- Remove departures and the old values of revised continuing keys, then add
entrants and new values for revised keys. Redundant revisions are harmless. -/
public def refresh [Sub Cost] (prior next : Key → Cost) (old new revised : Finset Key)
    (cached : Cost) : Cost :=
  let kept := (old ∩ new) \ revised
  cached - (∑ k ∈ old \ kept, prior k) + ∑ k ∈ new \ kept, next k

/-- With no revisions the original membership-only update is recovered. -/
private theorem refresh_empty [Sub Cost] (prior next : Key → Cost) (old new : Finset Key)
    (cached : Cost) :
    refresh prior next old new ∅ cached = advance prior next old new cached := by
  simp [refresh, advance]

section OrderedSub

variable [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]

/-- From an exact old sum, refresh recovers the new sum exactly when the
unrevised continuing keys have unchanged aggregate cost. Removing old
contributions first works even for truncated subtraction on natural costs. -/
public theorem refresh_iff (prior next : Key → Cost) (old new revised : Finset Key) :
    refresh prior next old new revised (∑ k ∈ old, prior k) = (∑ k ∈ new, next k) ↔
      (∑ k ∈ (old ∩ new) \ revised, prior k) = ∑ k ∈ (old ∩ new) \ revised, next k := by
  let kept := (old ∩ new) \ revised
  have left : kept ⊆ old := Finset.sdiff_subset.trans Finset.inter_subset_left
  have right : kept ⊆ new := Finset.sdiff_subset.trans Finset.inter_subset_right
  simp only [refresh]
  rw [← Finset.sum_sdiff (f := prior) left, ← Finset.sum_sdiff (f := next) right,
    add_comm (∑ k ∈ old \ kept, prior k), add_tsub_cancel_right,
    add_comm (∑ k ∈ new \ kept, next k) (∑ k ∈ kept, next k), add_right_cancel_iff]

/-- For ordered subtraction, including natural costs, only the aggregate
on the continuing keys must be stable to recover the new total exactly. -/
private theorem advance_iff (prior next : Key → Cost) (old new : Finset Key) :
    advance prior next old new (∑ k ∈ old, prior k) = (∑ k ∈ new, next k) ↔
      (∑ k ∈ old ∩ new, prior k) = ∑ k ∈ old ∩ new, next k := by
  simpa [refresh_empty] using refresh_iff prior next old new ∅

/-- If only active keys are retained, incoming observations must include
every historical key entering the next window. This criterion concerns
membership even for charges with zero cost. -/
private theorem retained_iff (history incoming : Finset Key)
    (old new : Key → Prop) [DecidablePred old] [DecidablePred new] :
    (history.filter old ∪ incoming).filter new = (history ∪ incoming).filter new ↔
      ∀ k ∈ history, new k → ¬ old k → k ∈ incoming := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_union]
  grind

end OrderedSub

/-- One finite observation. Only values on the supplied keys contribute.
Revision notices concern the transition into this observation. -/
public structure Snapshot (Key Owner Weight Cost : Type*) where
  /-- Distinct charge identities in the window. -/
  keys : Finset Key
  /-- Measured cost at this cut. -/
  used : Key → Cost
  /-- Allocation at this cut. -/
  weight : Owner → Key → Weight
  /-- Keys to reconsider even if they remain in the window. -/
  revised : Finset Key

variable [Semiring Weight] [Module Weight Cost]

/-- One owner's assigned part of one charge. -/
public def Snapshot.charge (s : Snapshot Key Owner Weight Cost) (o : Owner) (k : Key) : Cost :=
  s.weight o k • s.used k

/-- Reconstruct every owner's bill directly from this observation. -/
public def Snapshot.totals (s : Snapshot Key Owner Weight Cost) (o : Owner) : Cost :=
  ∑ k ∈ s.keys, s.charge o k

/-- Each change to a continuing key's attributed cost is announced.
This sufficient condition permits changes to both cost and ownership.
It is stronger than aggregate stability when individual changes cancel. -/
public def Snapshot.Covers (a b : Snapshot Key Owner Weight Cost) : Prop :=
  ∀ k ∈ (a.keys ∩ b.keys) \ b.revised, ∀ o, a.charge o k = b.charge o k

/-- Update the owner caches along a sequence of observations. The initial
cache may itself have been reconstructed after a restart. -/
private def replayUpdates [Sub Cost] (start : Snapshot Key Owner Weight Cost)
    (steps : List (Snapshot Key Owner Weight Cost)) (cached : Owner → Cost) : Owner → Cost :=
  match steps with
  | [] => cached
  | next :: tail => replayUpdates next tail fun o =>
      refresh (start.charge o) (next.charge o) start.keys next.keys next.revised (cached o)

variable {start : Snapshot Key Owner Weight Cost} {steps : List (Snapshot Key Owner Weight Cost)}
    {cached : Owner → Cost}

section RefreshChain
variable [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]

end RefreshChain

/-! # From deliveries to physical charges and provider partitioning -/

variable {Time : Type*} [LinearOrder Time]

/-- One delivery or a summary of any number of deliveries. -/
@[ext]
public structure Batch (Time Key : Type*) where
  /-- Inclusive lower bound on the timestamp of a live charge. -/
  cutoff : Time
  /-- Distinct charge identities reported in this batch. -/
  keys : Finset Key

public instance : SemilatticeSup (Batch Time Key) where
  sup a b := ⟨max a.cutoff b.cutoff, a.keys ∪ b.keys⟩
  le a b := a.cutoff ≤ b.cutoff ∧ a.keys ⊆ b.keys
  le_refl _ := ⟨le_rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := Batch.ext (le_antisymm h1.1 h2.1) (Finset.Subset.antisymm h1.2 h2.2)
  le_sup_left _ _ := ⟨le_max_left _ _, Finset.subset_union_left⟩
  le_sup_right _ _ := ⟨le_max_right _ _, Finset.subset_union_right⟩
  sup_le _ _ _ h1 h2 := ⟨max_le h1.1 h2.1, Finset.union_subset h1.2 h2.2⟩

private theorem le_foldl_sup {α : Type*} [SemilatticeSup α] (l : List α) (x : α) :
    x ≤ l.foldl (· ⊔ ·) x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y ys ih => exact le_sup_left.trans (ih _)

public theorem foldl_sup_idem {α : Type*} [SemilatticeSup α] (a d : α) (l : List α)
    (mem : d ∈ l) : (l.foldl (· ⊔ ·) a) ⊔ d = l.foldl (· ⊔ ·) a := by
  apply sup_eq_left.mpr
  induction l generalizing a with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact le_sup_right.trans (le_foldl_sup xs _)
    · exact ih _ tail

/-- Reference history retains expired identities. -/
public def Batch.merge (a b : Batch Time Key) : Batch Time Key :=
  ⟨max a.cutoff b.cutoff, a.keys ∪ b.keys⟩

/-- Materialized state keeps only current keys alongside their owner totals. -/
public structure Cache (Time Key Owner Cost : Type*) where
  /-- Greatest cutoff seen and the reported keys that still qualify. -/
  active : Batch Time Key
  /-- Cached bill for each owner across the active keys. -/
  totals : Owner → Cost

variable (stamp : Key → Time) (charge : Owner → Key → Cost)

/-- Reconstruct the cache from the complete delivery history. -/
public def rebuild (history : Batch Time Key) : Cache Time Key Owner Cost :=
  let keys := history.keys.filter (fun k => history.cutoff ≤ stamp k)
  ⟨⟨history.cutoff, keys⟩, fun o => ∑ k ∈ keys, charge o k⟩

/-- Apply one delivery by debiting departed keys and crediting arrivals. -/
public def ingest [Sub Cost] (cache : Cache Time Key Owner Cost) (batch : Batch Time Key) :
    Cache Time Key Owner Cost :=
  let combined := cache.active.merge batch
  let keys := combined.keys.filter (fun k => combined.cutoff ≤ stamp k)
  ⟨⟨combined.cutoff, keys⟩,
    fun o => advance (charge o) (charge o) cache.active.keys keys (cache.totals o)⟩

section History
variable [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]

/-- Permanently expired keys are irrelevant even for out-of-order arrivals. -/
public theorem ingest_rebuild (history batch : Batch Time Key) :
    ingest stamp charge (rebuild stamp charge history) batch =
      rebuild stamp charge (history.merge batch) := by
  have keys :
      ((history.keys.filter (fun k => history.cutoff ≤ stamp k)) ∪ batch.keys).filter
        (fun k => max history.cutoff batch.cutoff ≤ stamp k) =
      (history.keys ∪ batch.keys).filter (fun k => max history.cutoff batch.cutoff ≤ stamp k) := by
    apply (retained_iff _ _ _ _).mpr
    exact fun _ _ active hidden => False.elim (hidden (max_le_iff.mp active).1)
  simp only [ingest, rebuild, Batch.merge, Cache.mk.injEq]
  refine ⟨congrArg (Batch.mk _) keys, funext fun o => ?_⟩
  exact ((advance_iff (charge o) (charge o) _ _).mpr rfl).trans
    (Finset.sum_congr keys (fun _ _ => rfl))

/-- Every prefix can be replaced by a rebuild, including at restart. -/
public theorem ingest_exact (history : Batch Time Key) (batches : List (Batch Time Key)) :
    batches.foldl (ingest stamp charge) (rebuild stamp charge history) =
      rebuild stamp charge (batches.foldl Batch.merge history) :=
  List.foldl_hom _ (ingest_rebuild stamp charge)

/-- Any serialization of the same batches yields the same retained keys
and charges. This assumes each update sees its predecessor's full state. -/
private theorem ingest_perm (history : Batch Time Key) {a b : List (Batch Time Key)}
    (perm : a.Perm b) :
    a.foldl (ingest stamp charge) (rebuild stamp charge history) =
      b.foldl (ingest stamp charge) (rebuild stamp charge history) := by
  rw [ingest_exact, ingest_exact]
  exact congrArg (rebuild stamp charge)
    (perm.foldl_eq' (fun _ _ _ _ _ => sup_right_comm ..) history)

/-- A duplicate contributes nothing even if intervening batches have
expired the original keys. The first batch can follow any rebuilt prefix. -/
public theorem ingest_replay (history batch : Batch Time Key)
    (between after : List (Batch Time Key)) :
    (batch :: (between ++ batch :: after)).foldl (ingest stamp charge)
        (rebuild stamp charge history) =
      (batch :: (between ++ after)).foldl (ingest stamp charge) (rebuild stamp charge history) := by
  rw [ingest_perm stamp charge history (List.Perm.cons batch List.perm_middle),
    ingest_exact, ingest_exact]
  simp only [List.foldl_cons]
  exact congrArg (rebuild stamp charge)
    (congrArg ((between ++ after).foldl Batch.merge)
      (by change (history ⊔ batch) ⊔ batch = history ⊔ batch; rw [sup_assoc, sup_idem]))

/-- Compare the cache to an independently timed physical history. Requiring
a witness for each live key rules out spurious use. Coverage, distinctness
and attribution concern only live events. Only the classification of live keys
and absence of spurious retained keys matter at this cut. -/
public theorem ingest_conserve {Event : Type*} (history : Batch Time Key) (batches : List (Batch Time Key))
    (events : Finset Event) (time : Event → Time) (key : Event → Key)
    (used : Event → Cost) (weight : Owner → Event → Weight) (owners : Finset Owner) :
    let delivered := batches.foldl Batch.merge history
    let live := events.filter fun e => delivered.cutoff ≤ time e
    let cache := batches.foldl (ingest stamp charge) (rebuild stamp charge history)
    (∀ e ∈ live, key e ∈ delivered.keys ∧ delivered.cutoff ≤ stamp (key e)) →
    (∀ k ∈ delivered.keys, delivered.cutoff ≤ stamp k → ∃ e ∈ live, key e = k) →
    Set.InjOn key ↑live →
    (∀ e ∈ live, ∀ o ∈ owners, charge o (key e) = weight o e • used e) →
    cache.active.keys = live.image key ∧
    (∀ o ∈ owners, cache.totals o = ∑ e ∈ live, weight o e • used e) ∧
    ((∀ e ∈ live, ∑ o ∈ owners, weight o e = 1) →
      (∑ o ∈ owners, cache.totals o) = ∑ e ∈ live, used e) := by
  intro delivered live cache complete authentic distinct faithful
  have keys : delivered.keys.filter (fun k => delivered.cutoff ≤ stamp k) = live.image key := by
    ext k
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h => authentic k h.1 h.2, by rintro ⟨e, he, rfl⟩; exact complete e he⟩
  have rebuilt : cache = rebuild stamp charge delivered := ingest_exact stamp charge history batches
  have bills : ∀ o ∈ owners, cache.totals o = ∑ e ∈ live, weight o e • used e := fun o ho => by
    rw [rebuilt]; simp only [rebuild, keys, Finset.sum_image distinct]
    exact Finset.sum_congr rfl fun e he => faithful e he o ho
  refine ⟨by rw [rebuilt]; exact keys, bills, fun shares =>
    (Finset.sum_congr rfl bills).trans (conserve owners live weight used shares)⟩

end History

variable {Atom : Type*} [DecidableEq Atom]

/-- The live records jointly cover the specified physical uses exactly
once. A physical unit of work shared by several requests still occurs once. -/
public def Partitions (records : Finset Key) (scope : Key → Finset Atom)
    (physical : Finset Atom) : Prop :=
  records.biUnion scope = physical ∧ (↑records : Set Key).PairwiseDisjoint scope

omit [DecidableEq Key] in
/-- Exact coverage with no overlap is necessary and sufficient for the
sum of the record totals to agree with every natural-valued measure. -/
public theorem partitions_iff (records : Finset Key) (scope : Key → Finset Atom)
    (physical : Finset Atom) :
    Partitions records scope physical ↔ ∀ used : Atom → ℕ,
      (∑ k ∈ records, ∑ a ∈ scope k, used a) = ∑ a ∈ physical, used a := by
  constructor
  · rintro ⟨rfl, disjoint⟩ used; exact (Finset.sum_biUnion disjoint).symm
  intro all
  have count (a : Atom) :
      (records.filter fun k => a ∈ scope k).card = if a ∈ physical then 1 else 0 := by
    rw [Finset.card_filter]
    simpa only [Finset.sum_ite_eq'] using all (fun b => if b = a then 1 else 0)
  have listed (a : Atom) : a ∈ records.biUnion scope ↔ a ∈ physical := by
    rw [Finset.mem_biUnion, show (∃ k ∈ records, a ∈ scope k) ↔
      (records.filter fun k => a ∈ scope k).Nonempty by simp [Finset.Nonempty],
      ← Finset.card_pos, count]
    split <;> simp_all
  refine ⟨Finset.ext listed, fun k hk j hj ne => Finset.disjoint_left.mpr fun a ka ja => ?_⟩
  have ha := (listed a).mp (Finset.mem_biUnion.mpr ⟨k, hk, ka⟩)
  obtain ⟨only, one⟩ := Finset.card_eq_one.mp ((count a).trans (ite_eq_left ha))
  have same (i : Key) (hi : i ∈ records) (ia : a ∈ scope i) : i = only :=
    Finset.mem_singleton.mp (one ▸ Finset.mem_filter.mpr ⟨hi, ia⟩)
  exact ne ((same k hk ka).trans (same j hj ja).symm)

omit [DecidableEq Key] in
/-- Restrict to a window or operation when every increment of a record
lies on the same side of the selection as its key. -/
private theorem Partitions.restrict {records : Finset Key} {scope : Key → Finset Atom}
    {physical : Finset Atom} (partitioned : Partitions records scope physical)
    (selected : Key → Prop) (included : Atom → Prop)
    [DecidablePred selected] [DecidablePred included]
    (aligned : ∀ k ∈ records, ∀ a ∈ scope k, selected k ↔ included a) :
    Partitions (records.filter selected) scope (physical.filter included) := by
  refine ⟨?_, fun k hk j hj ne =>
    partitioned.2 (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hj).1 ne⟩
  rw [← partitioned.1]
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨k, ⟨hk, c⟩, ha⟩ => ⟨⟨k, hk, ha⟩, (aligned k hk a ha).mp c⟩,
    fun ⟨⟨k, hk, ha⟩, c⟩ => ⟨k, ⟨hk, (aligned k hk a ha).mpr c⟩, ha⟩⟩

/-- Cache one additive resource for a selected class, such as the
attempts and segments of a provider operation. Selecting all records
recovers the overall bill. Classification is fixed by charge identity. -/
public def selectedCharge (select : Key → Prop) [DecidablePred select]
    {Resource : Type*} (bill : Resource → Owner → Key → ℕ) (r : Resource) (o : Owner) (k : Key) : ℕ :=
  if select k then bill r o k else 0

/-- At a cut, a record may represent many increments but must be wholly in
or out of the requested class and window. For each resource independently,
reconcile the billed amount with the meter and the meter with its physical
population. No estimate is substituted for a missing observation. -/
public theorem provider_conserve {Resource : Type*} (history : Batch Time Key)
    (batches : List (Batch Time Key)) (stamp : Key → Time) (time : Atom → Time)
    (physical : Resource → Finset Atom) (scope : Resource → Key → Finset Atom)
    (used : Resource → Atom → ℕ) (select : Key → Prop) (includeAtom : Atom → Prop)
    [DecidablePred select] [DecidablePred includeAtom]
    (meter : Resource → Key → Option ℕ) (bill : Resource → Owner → Key → ℕ)
    (owners : Finset Owner) (r : Resource) :
    let delivered := batches.foldl Batch.merge history
    let live := delivered.keys.filter fun k => delivered.cutoff ≤ stamp k
    let charge := selectedCharge select bill r
    let cache := batches.foldl (ingest stamp charge) (rebuild stamp charge history)
    Partitions delivered.keys (scope r) (physical r) →
    (∀ k ∈ delivered.keys, ∀ a ∈ scope r k,
      (delivered.cutoff ≤ stamp k ∧ select k) ↔ (delivered.cutoff ≤ time a ∧ includeAtom a)) →
    (∀ k ∈ live, select k → meter r k = some (∑ a ∈ scope r k, used r a)) →
    (∀ k ∈ live, select k → meter r k = some (∑ o ∈ owners, bill r o k)) →
    (∑ o ∈ owners, cache.totals o) =
      ∑ a ∈ physical r with delivered.cutoff ≤ time a ∧ includeAtom a, used r a := by
  intro delivered live charge cache whole aligned measured billed
  have slices : Partitions (live.filter select) (scope r)
      ((physical r).filter fun a => delivered.cutoff ≤ time a ∧ includeAtom a) := by
    simpa only [live, Finset.filter_filter] using
      whole.restrict (fun k => delivered.cutoff ≤ stamp k ∧ select k)
        (fun a => delivered.cutoff ≤ time a ∧ includeAtom a) aligned
  have exactCache : cache = rebuild stamp charge delivered := ingest_exact stamp charge history batches
  rw [exactCache, ← (partitions_iff _ _ _).mp slices (used r)]
  change (∑ o ∈ owners, ∑ k ∈ live, charge o k) = _
  simp only [charge, selectedCharge, ← Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨active, chosen⟩ := Finset.mem_filter.mp hk
  exact Option.some.inj ((billed k active chosen).symm.trans (measured k active chosen))

/-- Two complete feeds can overlap. Their union accounts for each use
once exactly when every common physical increment is already covered by a
common record identity, under a fixed interpretation of these identities. -/
public theorem Partitions.union_iff
    {left right : Finset Key} {scope : Key → Finset Atom} {a b : Finset Atom}
    (first : Partitions left scope a) (second : Partitions right scope b) :
    Partitions (left ∪ right) scope (a ∪ b) ↔
      a ∩ b ⊆ (left ∩ right).biUnion scope := by
  constructor
  · intro whole atom both
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp both
    obtain ⟨k, hk, ka⟩ := Finset.mem_biUnion.mp (first.1.symm ▸ ha)
    obtain ⟨j, hj, ja⟩ := Finset.mem_biUnion.mp (second.1.symm ▸ hb)
    have same : k = j := by
      by_contra ne
      exact Finset.disjoint_left.mp
        (whole.2 (Finset.mem_union_left _ hk) (Finset.mem_union_right _ hj) ne) ka ja
    subst j
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_inter.mpr ⟨hk, hj⟩, ka⟩
  · intro shared
    refine ⟨by rw [Finset.union_biUnion, first.1, second.1], ?_⟩
    rw [Finset.coe_union]
    refine first.2.union second.2 fun k hk j hj ne => Finset.disjoint_left.mpr fun atom ka ja => ?_
    have belongs : atom ∈ a ∩ b := by
      rw [← first.1, ← second.1]
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨k, hk, ka⟩, Finset.mem_biUnion.mpr ⟨j, hj, ja⟩⟩
    obtain ⟨i, hi, ia⟩ := Finset.mem_biUnion.mp (shared belongs)
    obtain ⟨il, ir⟩ := Finset.mem_inter.mp hi
    by_cases same : k = i
    · exact Finset.disjoint_left.mp (second.2 (same.symm ▸ ir) hj ne) ka ja
    · exact Finset.disjoint_left.mp (first.2 hk il same) ka ia

end Hydra.UsageWindow
