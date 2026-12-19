module

public import Mathlib.Basic.Rel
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

end Hydra.Availability
