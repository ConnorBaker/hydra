module

public import HydraMeteringLaws.ProviderUsage
public import HydraMeteringLaws.ProfileCharge
import all HydraMeteringLaws.ProviderUsage
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseSampler
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import HydraMeteringLaws.PhaseAccounting

/-! A resource total can be exact without determining who incurred it.
Fix the population of each meter record independently of its reading. -/

namespace Hydra.UsageWindow

variable {Key Atom : Type*} [DecidableEq Atom] {records : Finset Key}
  {scope : Key → Finset Atom} {physical : Finset Atom}

/-- Every available meter reading agrees with the elementary costs.
A missing reading places no constraint on its population. -/
public def Agrees (records : Finset Key) (scope : Key → Finset Atom)
    (meter : Key → Option ℕ) (cost : Atom → ℕ) : Prop :=
  ∀ k ∈ records, ∀ n, meter k = some n → (∑ a ∈ scope k, cost a) = n

/-- On a partition, the readings alone determine a selected subtotal
exactly when every record meeting the selection is measured and either
wholly selected or measured at zero. The witness rules out inconsistent data. -/
public theorem Partitions.subtotal_iff (partition : Partitions records scope physical)
    {meter : Key → Option ℕ} {cost : Atom → ℕ} (witness : Agrees records scope meter cost)
    (selected : Atom → Prop) [DecidablePred selected] :
    (∀ other, Agrees records scope meter other →
      (∑ a ∈ physical with selected a, other a) = ∑ a ∈ physical with selected a, cost a) ↔
    ∀ k ∈ records, (∃ a ∈ scope k, selected a) →
      ∃ n, meter k = some n ∧ (n = 0 ∨ ∀ a ∈ scope k, selected a) := by
  constructor
  · rintro unique k hk ⟨a, ha, chosen⟩
    let outside := fun x => if x ∈ scope k then 0 else cost x
    -- Concentrate the entire reading at any one increment of the record.
    have move (x : Atom) (hx : x ∈ scope k) (n : ℕ)
        (fits : ∀ m, meter k = some m → n = m) :
        (∑ b ∈ physical with selected b, outside b) + (if selected x then n else 0) =
          ∑ b ∈ physical with selected b, cost b := by
      have member : x ∈ physical := by
        rw [← partition.1]
        exact Finset.mem_biUnion.mpr ⟨k, hk, hx⟩
      suffices Agrees records scope meter (fun b => outside b + if b = x then n else 0) by
        simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
          member, true_and] using unique _ this
      intro j hj m measured
      by_cases same : j = k
      · subst j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hx,
          Finset.sum_eq_zero (fun b hb => ite_eq_left hb : ∀ b ∈ scope k, outside b = 0), zero_add]
        exact fits m measured
      rw [← witness j hj m measured]
      apply Finset.sum_congr rfl
      intro b hb
      have absent := Finset.disjoint_left.mp (partition.2 hj hk same) hb
      have different : b ≠ x := by rintro rfl; exact absent hx
      simp [outside, absent, different]
    cases measured : meter k with
    | none =>
      have one := move a ha 1 (by simp [measured])
      have zero := move a ha 0 (by simp [measured])
      simp [chosen] at one zero
      omega
    | some n =>
      refine ⟨n, rfl, or_iff_not_imp_left.mpr ?_⟩
      intro positive b hb
      by_contra excluded
      have left := move a ha n (by simp [measured])
      have right := move b hb n (by simp [measured])
      simp [chosen, excluded] at left right
      omega
  · intro covered other agree
    rw [Finset.sum_filter, Finset.sum_filter, ← partition.1,
      Finset.sum_biUnion partition.2, Finset.sum_biUnion partition.2]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hit : ∃ a ∈ scope k, selected a
    · obtain ⟨n, read, zero | all⟩ := covered k hk hit
      · subst n
        have vanishes (f : Atom → ℕ) (ok : Agrees records scope meter f) :
            (∑ a ∈ scope k, if selected a then f a else 0) = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine le_trans ?_ (le_of_eq (ok k hk 0 read))
          exact Finset.sum_le_sum fun a _ => by split <;> simp
        rw [vanishes other agree, vanishes cost witness]
      · rw [Finset.sum_ite_of_true all, Finset.sum_ite_of_true all,
          witness k hk n read, agree k hk n read]
    · push Not at hit
      rw [Finset.sum_ite_of_false hit, Finset.sum_ite_of_false hit]

end Hydra.UsageWindow

namespace Hydra.Usage.PhaseProfile

open UsageWindow PhaseAccounting PhaseSampler

/-- Fix the recording contract for one execution. Attribute each physical
increment to one owner. The exported CPU charges determine all owner totals
exactly when every nonempty segment is measured and each positive segment
belongs to a single owner. No intermediate samples enter this observation. -/
public theorem owner_totals_iff {Key Atom Owner : Type*} [DecidableEq Atom] [DecidableEq Owner]
    {segments : Finset Key} {population : Key → Finset Atom} {physical : Finset Atom}
    (partition : Partitions segments population physical) (owner : Atom → Owner)
    (profiles : Key → RetainedProfile) (scope : Scope) (clock : Clock)
    (execution : Execution) (kind : Kind) (worker workKey : String) (cost : Atom → ℕ) :
    let meter := fun k => (profiles k).cpuFor scope clock execution kind worker workKey
    Agrees segments population meter cost →
    ((∀ other, Agrees segments population meter other → ∀ o,
      (∑ a ∈ physical with owner a = o, other a) = ∑ a ∈ physical with owner a = o, cost a) ↔
    ∀ k ∈ segments, (population k).Nonempty →
      ∃ n, meter k = some n ∧ (n = 0 ∨ ∃ o, ∀ a ∈ population k, owner a = o)) := by
  intro meter witness
  constructor
  · rintro unique k hk ⟨a, ha⟩
    have criterion := partition.subtotal_iff witness (fun b => owner b = owner a)
    obtain ⟨n, read, zero | same⟩ :=
      criterion.mp (fun other ok => unique other ok (owner a)) k hk ⟨a, ha, rfl⟩
    · exact ⟨n, read, .inl zero⟩
    · exact ⟨n, read, .inr ⟨owner a, same⟩⟩
  · intro covered other ok o
    apply (partition.subtotal_iff witness (fun a => owner a = o)).mpr _ other ok
    rintro k hk ⟨a, ha, selected⟩
    obtain ⟨n, read, zero | ⟨who, same⟩⟩ := covered k hk ⟨a, ha⟩
    · exact ⟨n, read, .inl zero⟩
    · exact ⟨n, read, .inr fun b hb => (same b hb).trans ((same a ha).symm.trans selected)⟩

/-- The same endpoint readings justify one coarse ten-unit charge.
Sampling at a handoff can reveal either split. Losing that reading makes
both adjacent charges unavailable. Adding the coarse record to its own
refinement counts the same CPU twice and cannot form a single chain. -/
public theorem handoff_observations :
    let read := fun t cpu => Reading.mk "sample" t cpu none none
    let point := fun cpu => Point.mk 10 cpu none none
    let sample := fun middle x y =>
      Chain (read 0 (some 0)) [read 10 middle, read 20 (some 10)] [point x, point y] (read 20 (some 10))
    let coarse := Point.mk 20 (some 10) none none
    interval (read 0 (some 0)) (read 20 (some 10)) = some coarse ∧
    sample (some 1) (some 1) (some 9) ∧ sample (some 9) (some 9) (some 1) ∧
    sample none none none ∧
    cpuTotal [point (some 1), point (some 9)] = some 10 ∧
    cpuTotal [point (some 9), point (some 1)] = some 10 ∧
    cpuTotal [point none, point none] = none ∧
    cpuTotal [coarse, point (some 1), point (some 9)] = some 20 ∧
    ¬ ∃ tail, Chain (read 0 (some 0)) tail [coarse, point (some 1), point (some 9)] (read 20 (some 10)) := by
  intro read point sample coarse
  refine ⟨rfl, .cons rfl (.cons rfl (.nil _)), .cons rfl (.cons rfl (.nil _)),
    .cons rfl (.cons rfl (.nil _)), rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨_, chain⟩
  have wrong : 40 = (20 : ℕ) := chain.elapsed
  contradiction

end Hydra.Usage.PhaseProfile
