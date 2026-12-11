module

public import Hydra.Denotation.Demand
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ScottContinuity.Complete

/-! Represent positive demands by finite sufficient sets of evidence. -/

namespace Hydra

/-- Alternative finite sufficient sets for each result. -/
public abbrev FiniteSupports (Fact Result : Type*) := Result → Set (Finset Fact)

namespace FiniteSupports

variable {Fact A B : Type*}

/-- Join the supports of each intermediate result with the supports of its continuation. -/
public def bind [DecidableEq Fact] (supports : FiniteSupports Fact A)
    (next : A → FiniteSupports Fact B) : FiniteSupports Fact B :=
  fun result => {support | ∃ value first second,
    first ∈ supports value ∧ second ∈ next value result ∧ support = first ∪ second}

end FiniteSupports

namespace Demand

variable {Fact A B : Type*}

/-- A result is justified if one of its finite sufficient sets is contained
in the accepted facts. -/
public def ofSupports (supports : FiniteSupports Fact A) : Demand Fact A :=
  fun facts => {result | ∃ support ∈ supports result, (↑support : Set Fact) ⊆ facts}

/-- Observe the interpreted result by finding a sufficient accepted support. -/
public theorem mem_ofSupports (supports : FiniteSupports Fact A) (facts : Set Fact)
    (result : A) :
    result ∈ ofSupports supports facts ↔
      ∃ support ∈ supports result, (↑support : Set Fact) ⊆ facts := by
  simp only [ofSupports, Set.mem_ofPred_eq]

/-- Adding accepted facts preserves each result justified by a finite support. -/
public theorem ofSupports_mono (supports : FiniteSupports Fact A) :
    Monotone (ofSupports supports) := by
  intro known updated includes result hresult
  obtain ⟨support, sufficient, accepted⟩ := (mem_ofSupports supports known result).mp hresult
  exact (mem_ofSupports supports updated result).mpr
    ⟨support, sufficient, fun _ h => includes (accepted h)⟩

/-- A result justified in the union of nonempty directed evidence stages is
already justified at one stage. -/
public theorem ofSupports_scottContinuous (supports : FiniteSupports Fact A) :
    ScottContinuous (ofSupports supports) := by
  apply ScottContinuous.of_map_sSup
  intro stages nonempty directed
  change ofSupports supports (⋃₀ stages) = ⋃₀ (ofSupports supports '' stages)
  ext result
  constructor
  · intro justified
    obtain ⟨support, sufficient, included⟩ := (mem_ofSupports supports (⋃₀ stages) result).mp justified
    obtain ⟨stage, belongs, witnessed⟩ :=
      directed.exists_mem_subset_of_finite_of_subset_sUnion nonempty
        (Finset.finite_toSet support) included
    exact Set.mem_sUnion.mpr ⟨ofSupports supports stage, ⟨stage, belongs, rfl⟩,
      (mem_ofSupports supports stage result).mpr ⟨support, sufficient, witnessed⟩⟩
  · intro justified
    obtain ⟨_, ⟨stage, member, rfl⟩, accepted⟩ := Set.mem_sUnion.mp justified
    exact ofSupports_mono supports (Set.subset_sUnion_of_mem member) accepted

/-- Every result of a Scott-continuous demand is justified by a finite subset
of the accepted facts. -/
public theorem finite_witness_of_scottContinuous (demand : Demand Fact A)
    (continuous : ScottContinuous demand) (accepted : Set Fact) {result : A}
    (justified : result ∈ demand accepted) :
    ∃ support : Finset Fact, (↑support : Set Fact) ⊆ accepted ∧ result ∈ demand ↑support := by
  classical
  let finiteSubsets : Set (Set Fact) := {stage | stage ⊆ accepted ∧ stage.Finite}
  have nonempty : finiteSubsets.Nonempty := ⟨∅, Set.empty_subset _, Set.finite_empty⟩
  have directed : DirectedOn (· ≤ ·) finiteSubsets := by
    intro left hl right hr
    exact ⟨left ∪ right, ⟨Set.union_subset hl.1 hr.1, hl.2.union hr.2⟩,
      Set.subset_union_left, Set.subset_union_right⟩
  have covers : ⋃₀ finiteSubsets = accepted := by
    apply Set.Subset.antisymm
    · exact Set.sUnion_subset fun _ h => h.1
    · intro fact member
      exact Set.mem_sUnion.mpr ⟨{fact}, ⟨Set.singleton_subset_iff.mpr member, Set.finite_singleton fact⟩,
        Set.mem_singleton fact⟩
  have eq := continuous.map_sSup nonempty directed
  change demand (⋃₀ finiteSubsets) = ⋃₀ (demand '' finiteSubsets) at eq
  rw [covers] at eq
  rw [eq] at justified
  obtain ⟨_, ⟨stage, fits, rfl⟩, acceptedThere⟩ := Set.mem_sUnion.mp justified
  refine ⟨fits.2.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using fits.1
  · simpa only [Set.Finite.coe_toFinset] using acceptedThere

/-- Finite sets of sufficient facts represent exactly the Scott-continuous
demands. Each result may have any set of alternative supports. -/
public theorem scottContinuous_iff_exists_ofSupports (demand : Demand Fact A) :
    ScottContinuous demand ↔ ∃ supports : FiniteSupports Fact A, ofSupports supports = demand := by
  constructor
  · intro continuous
    let supports : FiniteSupports Fact A := fun result => {w | result ∈ demand (↑w : Set Fact)}
    refine ⟨supports, ?_⟩
    funext accepted
    ext result
    rw [mem_ofSupports]
    constructor
    · rintro ⟨support, sufficient, included⟩
      exact continuous.monotone included sufficient
    · intro justified
      obtain ⟨support, included, sufficient⟩ :=
        finite_witness_of_scottContinuous demand continuous accepted justified
      exact ⟨support, sufficient, included⟩
  · rintro ⟨supports, rfl⟩
    exact ofSupports_scottContinuous supports

/-- Interpretation preserves dependent composition of finite supports. Both
supports belong to the same intermediate result, and shared facts count once. -/
public theorem bind_ofSupports [DecidableEq Fact] (supports : FiniteSupports Fact A)
    (next : A → FiniteSupports Fact B) :
    Demand.bind (ofSupports supports) (fun value => ofSupports (next value)) =
      ofSupports (FiniteSupports.bind supports next) := by
  funext facts
  ext result
  simp only [mem_bind, mem_ofSupports, FiniteSupports.bind, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨value, ⟨first, hfirst, firstAccepted⟩, second, hsecond, secondAccepted⟩
    refine ⟨first ∪ second, ⟨value, first, second, hfirst, hsecond, rfl⟩, ?_⟩
    exact fun _ h => (Finset.mem_union.mp h).elim (fun hf => firstAccepted hf)
      (fun hf => secondAccepted hf)
  · rintro ⟨_, ⟨value, first, second, hfirst, hsecond, rfl⟩, accepted⟩
    refine ⟨value, ⟨first, hfirst, ?_⟩, second, hsecond, ?_⟩
    · exact fun _ h => accepted (Finset.mem_union.mpr (Or.inl h))
    · exact fun _ h => accepted (Finset.mem_union.mpr (Or.inr h))

end Demand
end Hydra
