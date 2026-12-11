module

public import Hydra.Denotation.Availability
public import Hydra.Denotation.Realization

/-! Publication and retention of named outputs at a destination. A selected
realization supplies output identities and the reference relation gives their
dependencies. Each destination observation supplies the artifacts the caller
can accept together there, including any validity or trust requirements.
-/

namespace Hydra.Publication

variable {Derivation Name Artifact Destination Observation : Type*}
variable (interpretation : Realization.Interpretation Derivation Name Artifact)
  (refersTo : Artifact → Artifact → Prop)
  (available : Destination → Observation → Set Artifact)
  (derivation : Derivation)

/-- Every requested name selects a usable root in the same destination observation. -/
public def published (names : Set Name) (destination : Destination) (observation : Observation) :
    Prop :=
  names ⊆ {name | ∃ artifact, interpretation.output derivation name = some artifact ∧
    artifact ∈ Availability.usableRoots refersTo (available destination observation)}

/-- All requested outputs stay published at every declared observation, such
as every instant of a time interval. -/
public def retained (names : Set Name) (destination : Destination) (interval : Set Observation) :
    Prop :=
  ∀ observation ∈ interval, published interpretation refersTo available derivation names
    destination observation

public theorem retained_iff (names : Set Name) (destination : Destination)
    (interval : Set Observation) :
    retained interpretation refersTo available derivation names destination interval ↔
      ∀ observation ∈ interval,
        published interpretation refersTo available derivation names destination observation :=
  Iff.rfl

/-- Publication is total lookup on the requested names followed by closure
usability of their joint set of roots. -/
public theorem published_iff (names : Set Name) (destination : Destination)
    (observation : Observation) :
    published interpretation refersTo available derivation names destination observation ↔
      (∀ name ∈ names, (interpretation.output derivation name).isSome) ∧
      Availability.usable refersTo (available destination observation)
        {artifact | ∃ name ∈ names, interpretation.output derivation name = some artifact} := by
  rw [Availability.usable_iff_subset_usableRoots]
  constructor
  · intro publication
    refine ⟨?_, ?_⟩
    · intro name requested
      obtain ⟨artifact, selected, _⟩ := publication requested
      exact Option.isSome_iff_exists.mpr ⟨artifact, selected⟩
    · rintro artifact ⟨name, requested, selected⟩
      obtain ⟨root, resolved, usable⟩ := publication requested
      exact (Option.some.inj (resolved.symm.trans selected)) ▸ usable
  · rintro ⟨defined, usable⟩ name requested
    obtain ⟨artifact, selected⟩ := Option.isSome_iff_exists.mp (defined name requested)
    exact ⟨artifact, selected, usable ⟨name, requested, selected⟩⟩

/-- Batching requests preserves publication under one witness and one store observation. -/
public theorem published_union (left right : Set Name) (destination : Destination)
    (observation : Observation) :
    published interpretation refersTo available derivation (left ∪ right) destination observation ↔
      published interpretation refersTo available derivation left destination observation ∧
      published interpretation refersTo available derivation right destination observation :=
  Set.union_subset_iff

/-- A nonempty generated-output request resolves one terminal derivation and
publishes its outputs exactly when every requested lookup succeeds and the
destination observation contains their joint reference closure. -/
public theorem resolved_publication_iff (asDerivation : Artifact → Option Derivation)
    (chain : List Name) {names : Set Name} (requested : names.Nonempty)
    (destination : Destination) (observation : Observation) :
    (∃ terminal, interpretation.resolveChain asDerivation derivation chain = some terminal ∧
      published interpretation refersTo available terminal names destination observation) ↔
      (∀ name ∈ names, (interpretation.resolveOutput asDerivation derivation chain name).isSome) ∧
      Availability.usable refersTo (available destination observation)
        {artifact | ∃ name ∈ names,
          interpretation.resolveOutput asDerivation derivation chain name = some artifact} := by
  cases reached : interpretation.resolveChain asDerivation derivation chain with
  | none =>
    constructor
    · rintro ⟨terminal, impossible, _⟩
      cases impossible
    · rintro ⟨defined, _⟩
      obtain ⟨name, included⟩ := requested
      have output := defined name included
      simp [Realization.Interpretation.resolveOutput_eq, reached] at output
  | some terminal =>
    have resolved (name : Name) : interpretation.resolveOutput asDerivation derivation chain name =
        interpretation.output terminal name := by
      simp [Realization.Interpretation.resolveOutput_eq, reached]
    simp only [resolved, Option.some.injEq]
    constructor
    · rintro ⟨_, rfl, publication⟩
      exact (published_iff interpretation refersTo available terminal names destination observation).mp
        publication
    · intro conditions
      exact ⟨terminal, rfl,
        (published_iff interpretation refersTo available terminal names destination observation).mpr
          conditions⟩

/-- A request to resolve the path still requires a terminal derivation when
its output request is empty. An empty output-only request is vacuous. -/
public theorem resolved_publication_empty_iff (asDerivation : Artifact → Option Derivation)
    (chain : List Name) (destination : Destination) (observation : Observation) :
    (∃ terminal, interpretation.resolveChain asDerivation derivation chain = some terminal ∧
      published interpretation refersTo available terminal ∅ destination observation) ↔
      (interpretation.resolveChain asDerivation derivation chain).isSome := by
  have empty (terminal : Derivation) :
      published interpretation refersTo available terminal ∅ destination observation :=
    Set.empty_subset _
  simp only [empty, and_true, Option.isSome_iff_exists]

/-- The same selected output can be usable now and unavailable later. -/
public theorem publication_does_not_imply_retention :
    ∃ (interpretation : Realization.Interpretation Unit Unit Unit)
      (refersTo : Unit → Unit → Prop) (available : Unit → Bool → Set Unit),
      published interpretation refersTo available () Set.univ () false ∧
      ¬ retained interpretation refersTo available () Set.univ () Set.univ := by
  let interpretation : Realization.Interpretation Unit Unit Unit := fun _ => some (fun _ => some ())
  let refersTo : Unit → Unit → Prop := fun _ _ => False
  let available (_ : Unit) (observation : Bool) : Set Unit := if observation then ∅ else Set.univ
  have selected (name : Unit) : interpretation.output () name = some () := by
    rw [Realization.Interpretation.output_eq]
    rfl
  refine ⟨interpretation, refersTo, available, ?_, ?_⟩
  · apply (published_iff _ _ _ _ _ _ _).mpr
    refine ⟨fun name _ => Option.isSome_iff_exists.mpr ⟨(), selected name⟩, ?_⟩
    simp [Availability.usable_iff, available]
  · intro retention
    have publication := retention true (Set.mem_univ true)
    obtain ⟨_, usable⟩ := (published_iff _ _ _ _ _ _ _).mp publication
    rw [Availability.usable_iff] at usable
    have present := usable ((Availability.mem_referenceClosure _ _ ()).mpr
      ⟨(), ⟨(), Set.mem_univ (), selected ()⟩, Relation.ReflTransGen.refl⟩)
    simp [available] at present

end Hydra.Publication
