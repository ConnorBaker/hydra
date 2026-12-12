module

public import Hydra.Denotation.UsageRefresh
import all Hydra.Denotation.UsageWindow

/-!
# From deliveries to physical charges

A batch reports distinct keys and an inclusive lower bound on the charge
timestamp. A cutoff permanently retires earlier charges. A delayed batch can
still report new keys, but cannot undo expiration. The upper boundary is the
observed history itself. Each key denotes an entire attempt charged at one
instant, or one disjoint increment with its own fixed attribution.
-/

namespace Hydra.UsageWindow

variable {Time Key Owner Cost : Type*} [LinearOrder Time] [DecidableEq Key]

/-- One delivery or a summary of any number of deliveries. -/
public structure Batch (Time Key : Type*) where
  /-- Inclusive lower bound on the timestamp of a live charge. -/
  cutoff : Time
  /-- Distinct charge identities reported in this batch. -/
  keys : Finset Key

/-- Reference history retains expired identities. -/
public def Batch.merge (a b : Batch Time Key) : Batch Time Key :=
  ⟨max a.cutoff b.cutoff, a.keys ∪ b.keys⟩

/-- A duplicate delivery contributes neither a new key nor a new cutoff. -/
public theorem Batch.merge_self (a : Batch Time Key) : a.merge a = a := by
  simp [merge]

/-- Materialized state keeps only current keys alongside their owner totals. -/
public structure Cache (Time Key Owner Cost : Type*) where
  /-- Greatest cutoff seen and the reported keys that still qualify. -/
  active : Batch Time Key
  /-- Cached bill for each owner across the active keys. -/
  totals : Owner → Cost

variable (stamp : Key → Time) (charge : Owner → Key → Cost) [AddCommMonoid Cost]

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
  constructor
  · exact congrArg (Batch.mk _) keys
  funext o
  exact ((advance_iff (charge o) (charge o) _ _).mpr rfl).trans
    (Finset.sum_congr keys (fun _ _ => rfl))

/-- Every prefix can be replaced by a rebuild, including at restart. -/
public theorem ingest_exact (history : Batch Time Key) (batches : List (Batch Time Key)) :
    batches.foldl (ingest stamp charge) (rebuild stamp charge history) =
      rebuild stamp charge (batches.foldl Batch.merge history) := by
  induction batches generalizing history with
  | nil => rfl
  | cons batch tail ih => rw [List.foldl_cons, ingest_rebuild, List.foldl_cons, ih]

/-- Any serialization of the same batches yields the same retained keys
and charges. This assumes each update sees its predecessor's full state. -/
public theorem ingest_perm (history : Batch Time Key) {a b : List (Batch Time Key)}
    (perm : a.Perm b) :
    a.foldl (ingest stamp charge) (rebuild stamp charge history) =
      b.foldl (ingest stamp charge) (rebuild stamp charge history) := by
  rw [ingest_exact, ingest_exact]
  congr 1
  refine perm.foldl_eq' (fun x _ y _ z => ?_) history
  simp only [Batch.merge, max_right_comm z.cutoff x.cutoff y.cutoff,
    Finset.union_right_comm z.keys x.keys y.keys]

/-- A duplicate contributes nothing even if intervening batches have
expired the original keys. The first batch can follow any rebuilt prefix. -/
public theorem ingest_replay (history batch : Batch Time Key)
    (between after : List (Batch Time Key)) :
    (batch :: (between ++ batch :: after)).foldl (ingest stamp charge)
        (rebuild stamp charge history) =
      (batch :: (between ++ after)).foldl (ingest stamp charge) (rebuild stamp charge history) := by
  have assoc : (history.merge batch).merge batch = history.merge (batch.merge batch) := by
    simp only [Batch.merge, max_assoc, Finset.union_assoc]
  rw [ingest_perm stamp charge history (List.Perm.cons batch List.perm_middle),
    ingest_exact, ingest_exact]
  simp only [List.foldl_cons, assoc, Batch.merge_self]

variable {Event Weight : Type*} [Semiring Weight] [Module Weight Cost]

/-- Compare the cache to an independently timed physical history. Requiring
a witness for each live key rules out spurious use. Coverage, distinctness
and attribution concern only live events. Only the classification of live keys
and absence of spurious retained keys matter at this cut. -/
public theorem ingest_conserve (history : Batch Time Key) (batches : List (Batch Time Key))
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
    constructor
    · exact fun h => authentic k h.1 h.2
    · rintro ⟨e, he, rfl⟩
      exact complete e he
  have rebuilt : cache = rebuild stamp charge delivered := ingest_exact stamp charge history batches
  have bills : ∀ o ∈ owners, cache.totals o = ∑ e ∈ live, weight o e • used e := by
    intro o ho
    rw [rebuilt]
    simp only [rebuild, keys, Finset.sum_image distinct]
    exact Finset.sum_congr rfl (fun e he => faithful e he o ho)
  refine ⟨by rw [rebuilt]; exact keys, bills, fun shares => ?_⟩
  exact (Finset.sum_congr rfl bills).trans (conserve owners live weight used shares)

/-- At the inclusive cutoff an observed attempt is reported twice, while
its retry is missing. The same omission can hide positive CPU use or be
invisible in the total when the missing increment happens to be zero. -/
public theorem missing_retry :
    let physical : Finset Bool := {false, true}
    let stamp := fun _ : Bool => 7
    let used := fun n (e : Bool) => if e then n else 10
    let batch : Batch ℕ Bool := ⟨7, {false}⟩
    let cache := [batch, batch].foldl (ingest stamp (fun _ : Unit => used 20))
      (rebuild stamp (fun _ : Unit => used 20) ⟨0, ∅⟩)
    cache.active.keys ≠ physical ∧ cache.totals () = 10 ∧
      EvaluationCost.cpuTotal (used 20) physical = 30 ∧
      EvaluationCost.cpuTotal (used 0) physical = cache.totals () := by
  decide

end Hydra.UsageWindow
