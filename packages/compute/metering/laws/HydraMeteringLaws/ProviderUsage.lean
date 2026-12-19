module

public import HydraMeteringLaws.UsageHistory
import all HydraMeteringLaws.UsageHistory

/-! A meter record may summarize many elementary physical increments.
Keys identify observations, including a retry's physical identity and
segment. Distinct keys do not guarantee disjoint measured populations.
Use one additive unit per resource, excluding sampled gauges and peaks. -/

namespace Hydra.UsageWindow

variable {Key Atom : Type*} [DecidableEq Atom]

/-- The live records jointly cover the specified physical uses exactly
once. A physical unit of work shared by several requests still occurs once. -/
public def Partitions (records : Finset Key) (scope : Key → Finset Atom)
    (physical : Finset Atom) : Prop :=
  records.biUnion scope = physical ∧ (↑records : Set Key).PairwiseDisjoint scope

/-- Exact coverage with no overlap is necessary and sufficient for the
sum of the record totals to agree with every natural-valued measure. -/
public theorem partitions_iff (records : Finset Key) (scope : Key → Finset Atom)
    (physical : Finset Atom) :
    Partitions records scope physical ↔ ∀ used : Atom → ℕ,
      (∑ k ∈ records, ∑ a ∈ scope k, used a) = ∑ a ∈ physical, used a := by
  constructor
  · rintro ⟨rfl, disjoint⟩ used
    exact (Finset.sum_biUnion disjoint).symm
  intro all
  have count (a : Atom) :
      (records.filter fun k => a ∈ scope k).card = if a ∈ physical then 1 else 0 := by
    rw [Finset.card_filter]
    simpa only [Finset.sum_ite_eq'] using all (fun b => if b = a then 1 else 0)
  have listed (a : Atom) : a ∈ records.biUnion scope ↔ a ∈ physical := by
    rw [Finset.mem_biUnion]
    have witness : (∃ k ∈ records, a ∈ scope k) ↔
        (records.filter fun k => a ∈ scope k).Nonempty := by
      simp [Finset.Nonempty]
    rw [witness, ← Finset.card_pos, count]
    split <;> simp_all
  refine ⟨Finset.ext listed, ?_⟩
  intro k hk j hj ne
  refine Finset.disjoint_left.mpr fun a ka ja => ?_
  have ha := (listed a).mp (Finset.mem_biUnion.mpr ⟨k, hk, ka⟩)
  obtain ⟨only, one⟩ := Finset.card_eq_one.mp ((count a).trans (ite_eq_left ha))
  have same (i : Key) (hi : i ∈ records) (ia : a ∈ scope i) : i = only :=
    Finset.mem_singleton.mp (one ▸ Finset.mem_filter.mpr ⟨hi, ia⟩)
  exact ne ((same k hk ka).trans (same j hj ja).symm)

/-- Restrict to a window or operation when every increment of a record
lies on the same side of the selection as its key. -/
public theorem Partitions.restrict {records : Finset Key} {scope : Key → Finset Atom}
    {physical : Finset Atom} (partitioned : Partitions records scope physical)
    (selected : Key → Prop) (included : Atom → Prop)
    [DecidablePred selected] [DecidablePred included]
    (aligned : ∀ k ∈ records, ∀ a ∈ scope k, selected k ↔ included a) :
    Partitions (records.filter selected) scope (physical.filter included) := by
  refine ⟨?_, ?_⟩
  · rw [← partitioned.1]
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk, choose⟩, ha⟩
      exact ⟨⟨k, hk, ha⟩, (aligned k hk a ha).mp choose⟩
    · rintro ⟨⟨k, hk, ha⟩, choose⟩
      exact ⟨k, ⟨hk, (aligned k hk a ha).mpr choose⟩, ha⟩
  · intro k hk j hj ne
    exact partitioned.2 (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hj).1 ne

variable {Time Resource Owner : Type*} [LinearOrder Time] [DecidableEq Key]

/-- Cache one additive resource for a selected class, such as the
attempts and segments of a provider operation. Selecting all records
recovers the overall bill. Classification is fixed by charge identity. -/
public def selectedCharge (select : Key → Prop) [DecidablePred select]
    (bill : Resource → Owner → Key → ℕ) (r : Resource) (o : Owner) (k : Key) : ℕ :=
  if select k then bill r o k else 0

/-- At a cut, a record may represent many increments but must be wholly in
or out of the requested class and window. For each resource independently,
reconcile the billed amount with the meter and the meter with its physical
population. No estimate is substituted for a missing observation. -/
public theorem provider_conserve (history : Batch Time Key) (batches : List (Batch Time Key))
    (stamp : Key → Time) (time : Atom → Time) (physical : Resource → Finset Atom)
    (scope : Resource → Key → Finset Atom) (used : Resource → Atom → ℕ)
    (select : Key → Prop) (includeAtom : Atom → Prop)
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
  have selected := whole.restrict (fun k => delivered.cutoff ≤ stamp k ∧ select k)
    (fun a => delivered.cutoff ≤ time a ∧ includeAtom a) aligned
  have slices : Partitions (live.filter select) (scope r)
      ((physical r).filter fun a => delivered.cutoff ≤ time a ∧ includeAtom a) := by
    simpa only [live, Finset.filter_filter] using selected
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
    rw [← first.1] at ha
    rw [← second.1] at hb
    obtain ⟨k, hk, ka⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, hj, ja⟩ := Finset.mem_biUnion.mp hb
    have same : k = j := by
      by_contra ne
      exact Finset.disjoint_left.mp
        (whole.2 (Finset.mem_union_left _ hk) (Finset.mem_union_right _ hj) ne) ka ja
    subst j
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_inter.mpr ⟨hk, hj⟩, ka⟩
  · intro shared
    refine ⟨by rw [Finset.union_biUnion, first.1, second.1], ?_⟩
    rw [Finset.coe_union]
    apply first.2.union second.2
    intro k hk j hj ne
    refine Finset.disjoint_left.mpr fun atom ka ja => ?_
    have belongs : atom ∈ a ∩ b := by
      rw [← first.1, ← second.1]
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨k, hk, ka⟩, Finset.mem_biUnion.mpr ⟨j, hj, ja⟩⟩
    obtain ⟨i, hi, ia⟩ := Finset.mem_biUnion.mp (shared belongs)
    obtain ⟨il, ir⟩ := Finset.mem_inter.mp hi
    by_cases same : k = i
    · exact Finset.disjoint_left.mp (second.2 (same.symm ▸ ir) hj ne) ka ja
    · exact Finset.disjoint_left.mp (first.2 hk il same) ka ia

/-- Two providers both count an 11-unit execution but neither counts its
11-unit retry. The total happens to match. A measure distinguishing the
first execution exposes the duplication. Replaying either record is inert. -/
public theorem offsetting_omissions :
    let physical : Finset Bool := {false, true}
    let scope := fun _ : Bool => ({false} : Finset Bool)
    let batch : Batch ℕ Bool := ⟨1, {false, true}⟩
    let stamp := fun _ : Bool => 1
    let used := fun _ : Bool => 11
    let bill := fun (_ : Unit) (k : Bool) => ∑ a ∈ scope k, used a
    let initial := rebuild stamp bill batch
    let onlyFirst := fun a : Bool => if a then 0 else 11
    (ingest stamp bill initial batch).totals () = (∑ a ∈ physical, used a) ∧
      (∑ k ∈ batch.keys, ∑ a ∈ scope k, onlyFirst a) = 22 ∧
      (∑ a ∈ physical, onlyFirst a) = 11 ∧
      ¬ Partitions batch.keys scope physical := by
  intro physical scope batch stamp used bill initial onlyFirst
  refine ⟨by decide, by decide, by decide, fun partitioned => ?_⟩
  have h := (partitions_iff _ _ _).mp partitioned onlyFirst
  have wrong : (∑ k ∈ batch.keys, ∑ a ∈ scope k, onlyFirst a) ≠
      (∑ a ∈ physical, onlyFirst a) := by decide
  exact wrong h

end Hydra.UsageWindow
