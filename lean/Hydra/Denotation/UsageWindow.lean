module

public import Hydra.Denotation.EvaluationCost
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Sub.Basic
import all Hydra.Denotation.EvaluationCost

/-! Finite accounting over distinct physical charges. A key identifies one
attempt, or one disjoint increment of an attempt for interval accounting.
The caller supplies exact membership and compatible additive costs. -/

namespace Hydra.UsageWindow

variable {Key Owner Weight Cost : Type*} [AddCommMonoid Cost]

/-- Sharing each cost exactly once conserves total usage. -/
public theorem conserve [Semiring Weight] [Module Weight Cost]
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
  have same : (∑ k ∈ old ∩ new, prior k) = ∑ k ∈ old ∩ new, next k :=
    Finset.sum_congr rfl stable
  rw [split_sum prior old new, split_sum next new old, Finset.inter_comm new old, same, add_right_comm]

/-- Update a cached sum using only costs on the two differences of known key sets. -/
public def advance [Sub Cost] (prior next : Key → Cost) (old new : Finset Key) (cached : Cost) :
    Cost :=
  cached - (∑ k ∈ old \ new, prior k) + (∑ k ∈ new \ old, next k)

/-- For ordered subtraction, including natural costs, only the aggregate
on the continuing keys must be stable to recover the new total exactly. -/
public theorem advance_iff [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]
    (prior next : Key → Cost) (old new : Finset Key) :
    advance prior next old new (∑ k ∈ old, prior k) = (∑ k ∈ new, next k) ↔
      (∑ k ∈ old ∩ new, prior k) = ∑ k ∈ old ∩ new, next k := by
  rw [advance, split_sum prior old new, split_sum next new old, Finset.inter_comm new old,
    add_tsub_cancel_right, add_right_cancel_iff]

/-- Exact replay of a fixed CPU history, restricted to charges with a
measured increment. A caller may supply the observations from `cpuDelta`.
An unmeasured key cannot supply a zero by default. -/
public theorem cpu_advance (observed : Key → Option ℕ)
    (old new : Finset {k // (observed k).isSome}) :
    let used := fun k : {k // (observed k).isSome} => (observed k.val).get k.property
    advance used used old new (EvaluationCost.cpuTotal used old) = EvaluationCost.cpuTotal used new := by
  intro used
  exact (advance_iff used used old new).mpr rfl

/-- If only active keys are retained, incoming observations must include
every historical key entering the next window. This criterion concerns
membership even for charges with zero cost. -/
public theorem retained_iff (history incoming : Finset Key)
    (old new : Key → Prop) [DecidablePred old] [DecidablePred new] :
    (history.filter old ∪ incoming).filter new = (history ∪ incoming).filter new ↔
      ∀ k ∈ history, new k → ¬ old k → k ∈ incoming := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_union]
  grind

/-- Expire old keys and incorporate incoming observations using only the
active cache. For a fixed cost per key this agrees with rebuilding the new
window from all deliveries, provided any hidden entrants are supplied. -/
public theorem advance_window [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]
    (used : Key → Cost) (history incoming : List Key)
    (old new : Key → Prop) [DecidablePred old] [DecidablePred new]
    (complete : ∀ k ∈ history, new k → ¬ old k → k ∈ incoming) :
    let active := window history old
    let updated := (active ∪ incoming.toFinset).filter new
    advance used used active updated (∑ k ∈ active, used k) =
      ∑ k ∈ window (history ++ incoming) new, used k := by
  intro active updated
  have exactKeys : updated = window (history ++ incoming) new := by
    unfold updated active window
    rw [List.toFinset_append, retained_iff]
    simpa using complete
  rw [exactKeys]
  exact (advance_iff used used _ _).mpr rfl

/-- A historical key outside the previous window can enter a later one
without any new delivery. The active cache alone then misses its cost. -/
public theorem hidden_entrant :
    let history := [3]
    let used := fun _ : ℕ => 10
    let active := window history (· < 3)
    let rebuilt := window history (· < 4)
    advance used used active (active.filter (· < 4)) 0 = 0 ∧
      (∑ k ∈ rebuilt, used k) = 10 := by
  decide

/-- Two attempts at one time use ten and twenty seconds. Replaying the
first changes nothing. Expiring both clears the sum, while expiring only
the last cost stored for that time leaves ten seconds behind. -/
public theorem timestamp_collision :
    let stamp := fun _ : Bool => 7
    let used := fun k : Bool => if k then 20 else 10
    let active := window [false, false, true] (fun k => stamp k = 7)
    let expired := window [false, false, true] (fun k => 7 < stamp k)
    let total := ∑ k ∈ active, used k
    let overwritten := ∑ _ ∈ active.image stamp, used true
    total = 30 ∧ overwritten = 20 ∧ advance used used active expired total = 0 ∧
      total - overwritten = 10 := by
  decide

end Hydra.UsageWindow
