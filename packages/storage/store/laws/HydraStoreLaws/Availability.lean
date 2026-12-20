module

public import HydraStoreApi.Availability
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Closure
import all HydraStoreApi.Availability

/-! Union, finite-certificate, and counterexample laws for reference closure usability. -/

namespace Hydra.Availability

variable {Artifact : Type*}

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

/-- The Mathlib `ClosureOperator` induced by `referenceClosure refersTo` via
`ClosureOperator.ofPred`, with closed sets equal to `refersTo`-closed sets. -/
@[expose] public def referenceClosureOp (refersTo : Artifact → Artifact → Prop) :
    ClosureOperator (Set Artifact) :=
  ClosureOperator.ofPred
    (referenceClosure refersTo)
    (fun S => ∀ ⦃parent child⦄, parent ∈ S → refersTo parent child → child ∈ S)
    (fun _ x hx => (mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)
    (fun _ _ _ hx step => by
      obtain ⟨root, hroot, path⟩ := (mem_referenceClosure ..).mp hx
      exact (mem_referenceClosure ..).mpr ⟨root, hroot, path.tail step⟩)
    (fun _ _ sub closed =>
      (usable_iff ..).mp ((usable_iff_exists_closed_subset ..).mpr ⟨_, sub, Set.Subset.rfl, closed⟩))

@[simp] public theorem referenceClosureOp_apply (refersTo : Artifact → Artifact → Prop)
    (roots : Set Artifact) :
    referenceClosureOp refersTo roots = referenceClosure refersTo roots := rfl

/-- `referenceClosureOp` is lower adjoint to `usableRoots`. -/
public theorem referenceClosureOp_gc (refersTo : Artifact → Artifact → Prop) :
    GaloisConnection (referenceClosureOp refersTo) (usableRoots refersTo) :=
  fun roots available =>
    (usable_iff refersTo available roots).symm.trans
      (usable_iff_subset_usableRoots refersTo available roots)

/-- Usability is equivalent to the existence of a `referenceClosureOp`-closed
certificate covering the roots inside `available`. -/
public theorem usable_iff_isClosed_subset (refersTo : Artifact → Artifact → Prop)
    (available roots : Set Artifact) :
    usable refersTo available roots ↔
      ∃ certificate : Set Artifact,
        (referenceClosureOp refersTo).IsClosed certificate ∧
        roots ⊆ certificate ∧ certificate ⊆ available := by
  rw [usable_iff_exists_closed_subset]
  exact ⟨fun ⟨c, h1, h2, h3⟩ => ⟨c, h3, h1, h2⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, h2, h3, h1⟩⟩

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
