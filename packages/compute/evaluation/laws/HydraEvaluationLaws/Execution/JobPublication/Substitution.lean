module

public import HydraEvaluationLaws.Execution.JobPublication.Reads
public import Mathlib.Topology.Constructions
import all HydraEvaluationLaws.Execution.JobPublication.Reads

/-! Compare permitted observations of one successful publication at a pinned
source. One complete order can test a finite selection, even when there are
many possible answers. The comparison quantifies over all possible replies. -/

namespace Hydra.JobPublication

variable {Source Name Artifact : Type*}

/-- One query order tests exactly the joint restriction to the names it visits.
The original answer may depend on the replacement answer, never on the row. -/
public theorem reads_subset_iff (replacement original : Set (Source × (Name → Artifact)))
    (source : Source) (order : List Name) :
    reads replacement source order ⊆ reads original source order ↔
      ∀ answer, (source, answer) ∈ replacement →
        ∃ other, (source, other) ∈ original ∧ ∀ n ∈ order, other n = answer n := by
  constructor
  · intro sub answer permitted
    let rows := order.map fun n => (n, answer n)
    have exchange (results : Set (Source × (Name → Artifact))) :
        rows.map Prod.snd ∈ reads results source order ↔
          ∃ other, (source, other) ∈ results ∧ ∀ n ∈ order, other n = answer n := by
      simpa [rows, Function.comp_def] using mem_reads_iff results source rows
    exact (exchange original).mp (sub ((exchange replacement).mpr ⟨answer, permitted, by simp⟩))
  · rintro preserve trace ⟨_, ⟨⟨⟨s, answer⟩, queries⟩, ⟨⟨permitted, _⟩, same⟩, rfl⟩, seen⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨other, allowed, agrees⟩ := preserve answer permitted
    dsimp only at agrees seen
    rw [← List.map_eq_map_iff.mpr agrees] at seen
    exact ⟨_, ⟨((s, other), queries), ⟨⟨allowed, trivial⟩, rfl⟩, rfl⟩, seen⟩

/-- Testing one covering order is equivalent to preserving every finite order,
including repetitions and partial replies. Even the empty order requires an original
publication whenever a replacement answer exists. -/
public theorem covering_reads_iff (replacement original : Set (Source × (Name → Artifact)))
    (source : Source) (order : List Name) (covers : ∀ n, n ∈ order) :
    reads replacement source order ⊆ reads original source order ↔
      ∀ queries, reads replacement source queries ⊆ reads original source queries := by
  refine ⟨fun sub queries => (reads_subset_iff ..).mpr ?_, fun all => all order⟩
  intro answer permitted
  obtain ⟨other, allowed, agrees⟩ := (reads_subset_iff ..).mp sub answer permitted
  exact ⟨other, allowed, fun n _ => agrees n (covers n)⟩

/-- Even every repeated read of either output alone loses the correlation.
Exactly the orders that ask for both names distinguish an unconstrained
replacement from an original requiring the two values to agree. -/
public theorem separate_reads_miss_correlation :
    let original : Set (Unit × (Bool → Bool)) := {p | p.2 false = p.2 true}
    ∀ order, reads Set.univ () order ⊆ reads original () order ↔
      false ∉ order ∨ true ∉ order := by
  intro original order
  rw [reads_subset_iff]
  constructor
  · intro allows
    obtain ⟨other, same, agrees⟩ := allows id trivial
    by_cases f : false ∈ order
    · right
      intro t
      exact Bool.noConfusion ((agrees false f).symm.trans (same.trans (agrees true t)))
    · exact .inl f
  · intro omitted answer _
    rcases omitted with missing | missing
    · refine ⟨fun _ => answer true, rfl, ?_⟩
      intro b hb
      cases b <;> simp_all
    · refine ⟨fun _ => answer false, rfl, ?_⟩
      intro b hb
      cases b <;> simp_all

/-- Which whole output tables can a caller distinguish at a pinned source?
Give exact artifact identities the discrete topology. Every finite order of
reads is preserved exactly when each replacement answer lies in the closure
of the original answers for that source in the product topology. -/
public theorem reads_subset_iff_subset_closure [TopologicalSpace Artifact] [DiscreteTopology Artifact]
    (replacement original : Set (Source × (Name → Artifact))) (source : Source) :
    (∀ queries, reads replacement source queries ⊆ reads original source queries) ↔
      {answer | (source, answer) ∈ replacement} ⊆ closure {answer | (source, answer) ∈ original} := by
  have basis (answer : Name → Artifact) :
      (nhds answer).HasBasis Set.Finite (fun names => {other | ∀ n ∈ names, other n = answer n}) := by
    rw [nhds_pi, nhds_discrete Artifact]
    exact Filter.hasBasis_pi_pure answer
  constructor
  · intro all answer allowed
    apply (mem_closure_iff_nhds_basis (basis answer)).mpr
    intro names finite
    obtain ⟨other, permitted, same⟩ := (reads_subset_iff ..).mp (all finite.toFinset.toList)
      answer allowed
    exact ⟨other, permitted, fun n member => same n (by simpa using member)⟩
  · intro included queries
    apply (reads_subset_iff ..).mpr
    intro answer allowed
    exact (mem_closure_iff_nhds_basis (basis answer)).mp (included allowed) _ queries.finite_toSet

/-- Finite reads force one original witness for each complete replacement
answer, for every replacement, exactly when the original answer set is closed. -/
public theorem reads_determine_answers_iff [TopologicalSpace Artifact] [DiscreteTopology Artifact]
    (original : Set (Source × (Name → Artifact))) (source : Source) :
    (∀ replacement, (∀ queries, reads replacement source queries ⊆ reads original source queries) →
      ∀ answer, (source, answer) ∈ replacement → (source, answer) ∈ original) ↔
      IsClosed {answer | (source, answer) ∈ original} := by
  simp only [reads_subset_iff_subset_closure]
  constructor
  · intro sound
    apply isClosed_of_closure_subset
    intro answer limit
    exact sound {(source, answer)} (by simpa using limit) answer rfl
  · intro closed replacement sub answer allowed
    rw [closed.closure_eq] at sub
    exact sub allowed

/-- Every finite read can miss a false output somewhere else. The table
returning true everywhere passes all those tests but has no original witness. -/
public theorem finite_reads_miss_answer :
    let original : Set (Unit × (Nat → Bool)) := {p | ∃ i, p.2 i = false}
    let replacement : Set (Unit × (Nat → Bool)) := {((), fun _ => true)}
    (∀ qs, reads replacement () qs ⊆ reads original () qs) ∧ ¬ replacement ⊆ original := by
  intro original replacement
  constructor
  · intro qs
    apply (reads_subset_iff ..).mpr
    intro a ha
    have eq : a = fun _ => true := (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).2
    subst a
    obtain ⟨k, bound⟩ := qs.finite_toSet.bddAbove
    refine ⟨fun i => decide (i ≤ k), ⟨k+1, by simp⟩, ?_⟩
    intro i hi
    exact decide_eq_true (bound hi)
  · intro sub
    obtain ⟨i, bad⟩ := sub (show ((), fun _ => true) ∈ replacement from rfl)
    cases bad

end Hydra.JobPublication
