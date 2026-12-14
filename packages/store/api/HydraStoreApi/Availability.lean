module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-! Closure usability in one interpreted store observation. The reference
relation is supplied by a complete interpretation of object identities and
their references. The available set is supplied for the chosen store and time.
-/

namespace Hydra.Availability

variable {Artifact : Type*}

private def reaches (refersTo : Artifact → Artifact → Prop) : SetRel Artifact Artifact :=
  {pair | Relation.ReflTransGen refersTo pair.1 pair.2}

/-- All objects reachable from a requested root, including the roots. -/
public def referenceClosure (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact) :
    Set Artifact :=
  (reaches refersTo).image roots

public theorem mem_referenceClosure (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact)
    (artifact : Artifact) :
    artifact ∈ referenceClosure refersTo roots ↔
      ∃ root ∈ roots, Relation.ReflTransGen refersTo root artifact :=
  SetRel.mem_image

/-- The store observation contains all objects needed by all requested roots. -/
public def usable (refersTo : Artifact → Artifact → Prop) (available roots : Set Artifact) : Prop :=
  referenceClosure refersTo roots ⊆ available

public theorem usable_iff (refersTo : Artifact → Artifact → Prop) (available roots : Set Artifact) :
    usable refersTo available roots ↔ referenceClosure refersTo roots ⊆ available :=
  Iff.rfl

/-- The roots whose references are all present in the same store observation. -/
public def usableRoots (refersTo : Artifact → Artifact → Prop) (available : Set Artifact) :
    Set Artifact :=
  (reaches refersTo).core available

/-- `usableRoots` is the largest family of roots with all its references present. -/
public theorem usable_iff_subset_usableRoots (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔ roots ⊆ usableRoots refersTo available :=
  SetRel.image_subset_iff

public theorem referenceClosure_union (refersTo : Artifact → Artifact → Prop)
    (left right : Set Artifact) :
    referenceClosure refersTo (left ∪ right) =
      referenceClosure refersTo left ∪ referenceClosure refersTo right :=
  SetRel.image_union (reaches refersTo) left right

/-- A joint usability query agrees with querying each family in the same context. -/
public theorem usable_union (refersTo : Artifact → Artifact → Prop)
    (available left right : Set Artifact) :
    usable refersTo available (left ∪ right) ↔
      usable refersTo available left ∧ usable refersTo available right := by
  simp only [usable, referenceClosure_union, Set.union_subset_iff]

/-- A closure certificate covers the roots, lies within one store observation,
and contains every immediate reference of each artifact it certifies. -/
public theorem usable_iff_exists_closed_subset (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔
      ∃ certificate : Set Artifact, roots ⊆ certificate ∧ certificate ⊆ available ∧
        ∀ ⦃parent child⦄, parent ∈ certificate → refersTo parent child → child ∈ certificate := by
  rw [usable_iff]
  constructor
  · intro present
    refine ⟨referenceClosure refersTo roots, ?_, present, ?_⟩
    · intro root included
      exact (mem_referenceClosure refersTo roots root).mpr ⟨root, included, .refl⟩
    · intro parent child certified reference
      obtain ⟨root, included, reachesParent⟩ :=
        (mem_referenceClosure refersTo roots parent).mp certified
      exact (mem_referenceClosure refersTo roots child).mpr
        ⟨root, included, reachesParent.tail reference⟩
  · rintro ⟨certificate, coversRoots, certifiedPresent, closed⟩ artifact included
    obtain ⟨root, rootIncluded, reachable⟩ :=
      (mem_referenceClosure refersTo roots artifact).mp included
    apply certifiedPresent
    clear included
    induction reachable with
    | refl => exact coversRoots rootIncluded
    | tail _ reference ih => exact closed ih reference

/-- Finite certificates exist exactly for usable queries with finite reference
closure. The observed store itself can be infinite. -/
public theorem finite_usable_iff_exists_finite_closed_subset (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    (referenceClosure refersTo roots).Finite ∧ usable refersTo available roots ↔
      ∃ certificate : Set Artifact, certificate.Finite ∧
        roots ⊆ certificate ∧ certificate ⊆ available ∧
        ∀ ⦃parent child⦄, parent ∈ certificate → refersTo parent child → child ∈ certificate := by
  constructor
  · rintro ⟨finite, usableAtDestination⟩
    have usableInClosure : usable refersTo (referenceClosure refersTo roots) roots :=
      (usable_iff _ _ _).mpr Set.Subset.rfl
    obtain ⟨certificate, coversRoots, inClosure, closed⟩ :=
      (usable_iff_exists_closed_subset _ _ _).mp usableInClosure
    exact ⟨certificate, finite.subset inClosure, coversRoots,
      inClosure.trans ((usable_iff _ _ _).mp usableAtDestination), closed⟩
  · rintro ⟨certificate, finite, coversRoots, present, closed⟩
    have usableInCertificate : usable refersTo certificate roots :=
      (usable_iff_exists_closed_subset _ _ _).mpr ⟨certificate, coversRoots, Set.Subset.rfl, closed⟩
    have inCertificate := (usable_iff _ _ _).mp usableInCertificate
    exact ⟨finite.subset inCertificate, (usable_iff _ _ _).mpr (inCertificate.trans present)⟩

/-- A present root with a missing reference refutes the root-presence criterion. -/
public theorem root_presence_is_insufficient :
    ∃ (refersTo : Bool → Bool → Prop) (available roots : Set Bool),
      roots ⊆ available ∧ ¬ usable refersTo available roots := by
  let refersTo (parent child : Bool) : Prop := parent = false ∧ child = true
  let singletonRoot : Set Bool := {root | root = false}
  refine ⟨refersTo, singletonRoot, singletonRoot, fun _ h => h, ?_⟩
  intro usableRoot
  have reachable : Relation.ReflTransGen refersTo false true := .single ⟨rfl, rfl⟩
  have needed : true ∈ referenceClosure refersTo singletonRoot :=
    (mem_referenceClosure refersTo singletonRoot true).mpr ⟨false, rfl, reachable⟩
  have present : true = false := usableRoot needed
  exact Bool.noConfusion present

end Hydra.Availability
