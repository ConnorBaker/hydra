module

public import HydraExecutionLaws.JobPublication.Reads
import all HydraExecutionLaws.JobPublication.Reads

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

end Hydra.JobPublication
