module

public import Hydra.Denotation.Publication

namespace Hydra

/-- One interpretation of a destination observation. `Artifact` identifies
exact artifacts. The adapter supplies the complete resolved reference relation
and the artifacts available together under the caller's acceptance policy.
References to known unavailable identities still belong to the relation. -/
public structure StoreObservation (Artifact : Type*) where
  /-- Complete immediate references resolved to exact identities in this observation. -/
  refersTo : Artifact → Artifact → Prop
  /-- Exact artifacts available together under the destination's acceptance policy. -/
  available : Set Artifact

namespace StoreObservation

variable {Derivation Name Artifact Destination Observation : Type*}

/-- Publish the selected outputs under the references and availability of one observation. -/
public def published (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (observation : Observation) : Prop :=
  Publication.published interpretation (observe destination observation).refersTo
    (fun target snapshot => (observe target snapshot).available) derivation names destination observation

/-- The same selected output identities are usable in each observation under
the references resolved there. This policy allows the resolved closure to vary. -/
public def retained (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (interval : Set Observation) : Prop :=
  ∀ observation ∈ interval, published interpretation observe derivation names destination observation

/-- Every observation resolves the given roots to the promised set of exact
artifact identities and makes all of them available together. -/
public def retainsExactClosure (observe : Destination → Observation → StoreObservation Artifact)
    (roots : Set Artifact) (destination : Destination) (interval : Set Observation)
    (closure : Set Artifact) : Prop :=
  ∀ observation ∈ interval,
    Availability.referenceClosure (observe destination observation).refersTo roots = closure ∧
      closure ⊆ (observe destination observation).available

public theorem published_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (observation : Observation) :
    published interpretation observe derivation names destination observation ↔
      (∀ name ∈ names, (interpretation.output derivation name).isSome) ∧
      Availability.usable (observe destination observation).refersTo
        (observe destination observation).available
        {artifact | ∃ name ∈ names, interpretation.output derivation name = some artifact} :=
  Publication.published_iff interpretation (observe destination observation).refersTo
    (fun target snapshot => (observe target snapshot).available) derivation names destination observation

/-- A view-independent reference relation recovers the original publication contract. -/
public theorem published_fixed_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (derivation : Derivation) (names : Set Name) (destination : Destination)
    (observation : Observation) :
    published interpretation (fun target snapshot => ⟨refersTo, available target snapshot⟩)
        derivation names destination observation ↔
      Publication.published interpretation refersTo available derivation names destination observation :=
  Iff.rfl

/-- A view-independent reference relation recovers the original retention contract. -/
public theorem retained_fixed_iff (interpretation : Realization.Interpretation Derivation Name Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (derivation : Derivation) (names : Set Name) (destination : Destination)
    (interval : Set Observation) :
    retained interpretation (fun target snapshot => ⟨refersTo, available target snapshot⟩)
        derivation names destination interval ↔
      Publication.retained interpretation refersTo available derivation names destination interval := by
  rw [retained, Publication.retained_iff]
  simp only [published_fixed_iff]

/-- With all names resolved, retaining their exact closure implies publication
at every observation. -/
public theorem retained_of_exactClosure
    (interpretation : Realization.Interpretation Derivation Name Artifact)
    (observe : Destination → Observation → StoreObservation Artifact) (derivation : Derivation)
    (names : Set Name) (destination : Destination) (interval : Set Observation)
    (defined : ∀ name ∈ names, (interpretation.output derivation name).isSome)
    {closure : Set Artifact}
    (stable : retainsExactClosure observe
      {artifact | ∃ name ∈ names, interpretation.output derivation name = some artifact}
      destination interval closure) :
    retained interpretation observe derivation names destination interval := by
  intro observation included
  obtain ⟨resolved, present⟩ := stable observation included
  apply (published_iff interpretation observe derivation names destination observation).mpr
  exact ⟨defined, (Availability.usable_iff _ _ _).mpr (resolved.symm ▸ present)⟩

/-- An immutable root can remain usable at a stable dependency address while
the exact artifact accepted at that address changes between observations. -/
public theorem retained_publication_does_not_imply_stable_closure :
    ∃ (interpretation : Realization.Interpretation Unit Unit (Option Bool))
      (address : Option Bool → Bool) (observe : Unit → Bool → StoreObservation (Option Bool)),
      (∀ name, interpretation.output () name = some none) ∧
      (∀ observation, ∃ dependency, address dependency = true ∧
        (observe () observation).refersTo none dependency ∧
        dependency ∈ (observe () observation).available) ∧
      retained interpretation observe () Set.univ () Set.univ ∧
      ¬ ∃ closure, retainsExactClosure observe {none} () Set.univ closure := by
  let interpretation : Realization.Interpretation Unit Unit (Option Bool) :=
    fun _ => some (fun _ => some none)
  let observe (_ : Unit) (snapshot : Bool) : StoreObservation (Option Bool) :=
    ⟨fun parent child => parent = none ∧ child = some snapshot,
      {artifact | artifact = none ∨ artifact = some snapshot}⟩
  have selected (name : Unit) : interpretation.output () name = some none := by
    rw [Realization.Interpretation.output_eq]
    rfl
  refine ⟨interpretation, Option.isSome, observe, selected, ?_, ?_, ?_⟩
  · intro snapshot
    exact ⟨some snapshot, rfl, ⟨rfl, rfl⟩, Or.inr rfl⟩
  · intro snapshot _
    apply (published_iff interpretation observe () Set.univ () snapshot).mpr
    refine ⟨fun name _ => Option.isSome_iff_exists.mpr ⟨none, selected name⟩, ?_⟩
    apply (Availability.usable_iff_exists_closed_subset _ _ _).mpr
    refine ⟨(observe () snapshot).available, ?_, Set.Subset.rfl, ?_⟩
    · rintro artifact ⟨name, _, output⟩
      exact Or.inl (Option.some.inj (output.symm.trans (selected name)))
    · intro _ _ _ reference
      exact Or.inr reference.2
  · rintro ⟨closure, stable⟩
    obtain ⟨equalAtFirst, _⟩ := stable false (Set.mem_univ false)
    obtain ⟨_, presentAtSecond⟩ := stable true (Set.mem_univ true)
    have inFirstClosure : some false ∈ Availability.referenceClosure (observe () false).refersTo
        {none} :=
      (Availability.mem_referenceClosure _ _ _).mpr
        ⟨none, Set.mem_singleton none, .single ⟨rfl, rfl⟩⟩
    rw [equalAtFirst] at inFirstClosure
    have impossible := presentAtSecond inFirstClosure
    change some false = none ∨ some false = some true at impossible
    simp at impossible

end StoreObservation
end Hydra
