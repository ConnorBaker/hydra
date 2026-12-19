module

public import HydraStoreApi.Availability
public import HydraAuthorityLaws.Execution.StandingPolicy

/-!
# Releasing shared retention reasons

At a destination with fixed reference identities, an active reason protects
its roots and every transitive dependency. The reason includes any pending
authority that can still commit to that closure, any promised retention
interval still in force, and any independent hold on the objects.
-/

namespace Hydra.RetentionRelease

variable {Reason Artifact : Type*}

/-- Relate a reason to every artifact in its roots' reference closure. -/
public def protects (refersTo : Artifact → Artifact → Prop) (roots : SetRel Reason Artifact) :
    SetRel Reason Artifact :=
  roots.comp {edge | Relation.ReflTransGen refersTo edge.1 edge.2}

/-- The protected artifacts are the joint reference closure of all active roots. -/
public theorem protects_image (refersTo : Artifact → Artifact → Prop) (roots : SetRel Reason Artifact)
    (active : Set Reason) :
    (protects refersTo roots).image active = Availability.referenceClosure refersTo (roots.image active) := by
  rw [protects, SetRel.image_comp]
  ext artifact
  rw [SetRel.mem_image, Availability.mem_referenceClosure]
  rfl

/-- An artifact loses protection exactly when it had a reason and every
active reason reaching it was withdrawn. -/
public theorem loses_protection_iff (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) (active withdrawn : Set Reason) (artifact : Artifact) :
    artifact ∈ ((protects refersTo roots).image active \
      (protects refersTo roots).image (active \ withdrawn)) ↔
      let reasons := StandingPolicy.reasons (protects refersTo roots) active artifact
      reasons.Nonempty ∧ reasons ⊆ withdrawn :=
  StandingPolicy.work_removed_iff (protects refersTo roots) active withdrawn artifact

/-- At the collection effect, removing objects preserves usability for all
active roots exactly when they were usable and the removal misses their
joint reference closure. The operation here changes only availability. -/
public theorem usable_after_collection_iff (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) (active : Set Reason) (available collected : Set Artifact) :
    Availability.usable refersTo (available \ collected) (roots.image active) ↔
      Availability.usable refersTo available (roots.image active) ∧
      Disjoint ((protects refersTo roots).image active) collected := by
  simp only [Availability.usable_iff, protects_image, Set.subset_sdiff]

/-- A prior observation remains enough for the disjointness check if the
effect can only see a subset of its active reasons and their bindings and
the reference relation are fixed. -/
public theorem disjoint_at_effect_of_subset (refersTo : Artifact → Artifact → Prop)
    (roots : SetRel Reason Artifact) {observed current : Set Reason} {collected : Set Artifact}
    (noNewReasons : current ⊆ observed)
    (allowed : Disjoint ((protects refersTo roots).image observed) collected) :
    Disjoint ((protects refersTo roots).image current) collected :=
  allowed.mono_left (SetRel.image_mono noNewReasons)

/-- An observation with no active reasons permits collecting an object. A
new hold can protect that object as a dependency of a different root. The
old observation and the new set of direct roots both miss this dependency. -/
public theorem stale_collection_can_break_dependency :
    let roots : SetRel Bool Bool := SetRel.id
    let refersTo : Bool → Bool → Prop := fun parent child => parent = true ∧ child = false
    Disjoint ((protects refersTo roots).image (∅ : Set Bool)) ({false} : Set Bool) ∧
      Availability.usable refersTo Set.univ (roots.image {true}) ∧
      Disjoint (roots.image {true}) ({false} : Set Bool) ∧
      ¬ Availability.usable refersTo (Set.univ \ {false}) (roots.image {true}) := by
  dsimp only
  refine ⟨?_, ?_, by simp [SetRel.image_id], ?_⟩
  · rw [Set.disjoint_singleton_right, SetRel.mem_image]
    simp
  · exact (Availability.usable_iff _ _ _).mpr (Set.subset_univ _)
  · intro usable
    have collected := ((usable_after_collection_iff _ _ _ _ _).mp usable).2
    apply Set.disjoint_singleton_right.mp collected
    rw [protects_image, SetRel.image_id, Availability.mem_referenceClosure]
    exact ⟨true, Set.mem_singleton true, .single ⟨rfl, rfl⟩⟩

end Hydra.RetentionRelease
