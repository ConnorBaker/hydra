module

public import HydraCompletionApi.EvidencedCompletion
public import HydraStoreApi.Capabilities
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Closure
import all HydraCompletionApi.EvidencedCompletion
import all HydraStoreApi.Availability
import all HydraStoreApi.Capabilities

/-! Availability, closure, capability selection, and publication completion laws. -/

namespace Hydra.Availability

variable {Artifact : Type*}

public theorem referenceClosure_union (refersTo : Artifact → Artifact → Prop) (left right : Set Artifact) :
    referenceClosure refersTo (left ∪ right) =
      referenceClosure refersTo left ∪ referenceClosure refersTo right :=
  SetRel.image_union (reaches refersTo) left right

/-- A joint usability query agrees with querying each family in the same context. -/
public theorem usable_union (refersTo : Artifact → Artifact → Prop) (available left right : Set Artifact) :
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
  · rintro ⟨finite, usableAtDest⟩
    obtain ⟨cert, covers, inClosure, closed⟩ := (usable_iff_exists_closed_subset _ _ _).mp
      ((usable_iff _ _ _).mpr (Set.Subset.rfl : referenceClosure refersTo roots ⊆ _))
    exact ⟨cert, finite.subset inClosure, covers, inClosure.trans ((usable_iff _ _ _).mp usableAtDest), closed⟩
  · rintro ⟨cert, finite, covers, present, closed⟩
    have inCert := (usable_iff _ _ _).mp ((usable_iff_exists_closed_subset _ _ _).mpr ⟨cert, covers, Set.Subset.rfl, closed⟩)
    exact ⟨finite.subset inCert, (usable_iff _ _ _).mpr (inCert.trans present)⟩

/-- The Mathlib `ClosureOperator` induced by `referenceClosure refersTo` via
`ClosureOperator.ofPred`, with closed sets equal to `refersTo`-closed sets. -/
@[expose] public def referenceClosureOp (refersTo : Artifact → Artifact → Prop) :
    ClosureOperator (Set Artifact) :=
  ClosureOperator.ofPred (referenceClosure refersTo)
    (fun S => ∀ ⦃parent child⦄, parent ∈ S → refersTo parent child → child ∈ S)
    (fun _ x hx => (mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)
    (fun _ _ _ hx step => let ⟨r, hr, path⟩ := (mem_referenceClosure ..).mp hx
      (mem_referenceClosure ..).mpr ⟨r, hr, path.tail step⟩)
    (fun _ _ sub closed => (usable_iff ..).mp ((usable_iff_exists_closed_subset ..).mpr ⟨_, sub, Set.Subset.rfl, closed⟩))

@[simp] public theorem referenceClosureOp_apply (refersTo : Artifact → Artifact → Prop) (roots : Set Artifact) :
    referenceClosureOp refersTo roots = referenceClosure refersTo roots := rfl

/-- `referenceClosureOp` is lower adjoint to `usableRoots`. -/
public theorem referenceClosureOp_gc (refersTo : Artifact → Artifact → Prop) :
    GaloisConnection (referenceClosureOp refersTo) (usableRoots refersTo) := fun roots available =>
  (usable_iff refersTo available roots).symm.trans (usable_iff_subset_usableRoots refersTo available roots)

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
      roots ⊆ available ∧ ¬ usable refersTo available roots :=
  ⟨fun p c => p = false ∧ c = true, {r | r = false}, {r | r = false}, fun _ h => h, fun u =>
    Bool.noConfusion (u ((mem_referenceClosure _ {r | r = false} true).mpr ⟨false, rfl, .single ⟨rfl, rfl⟩⟩))⟩

end Hydra.Availability

namespace Hydra.Store.Capabilities

variable {Derivation Name Artifact : Type*}

/-- The same chain resolves under an interpretation that agrees with every
successful generated-artifact classification in the supplied view. -/
public theorem RealizationView.resolveChain_of_classified
    (view : RealizationView Derivation Name Artifact) (asDerivation : Artifact → Option Derivation)
    (classified : ∀ artifact derivation, view.asDerivation artifact = some derivation →
      asDerivation artifact = some derivation)
    {root terminal : Derivation} {chain : List Name}
    (reached : view.outputs.resolveChain view.asDerivation root chain = some terminal) :
    view.outputs.resolveChain asDerivation root chain = some terminal := by
  induction chain generalizing root with
  | nil => simpa only [Hydra.Realization.Interpretation.resolveChain_nil] using reached
  | cons name chain ih =>
    rw [Hydra.Realization.Interpretation.resolveChain_cons] at reached ⊢
    obtain ⟨next, first, rem⟩ := Option.bind_eq_some_iff.mp reached
    obtain ⟨art, out, gen⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr ⟨next, Option.bind_eq_some_iff.mpr ⟨art, out, classified art next gen⟩, ih rem⟩

/-- Selection establishes the complete chain and joint named answer exactly in
the supplied view. -/
public theorem Request.select_eq_some_iff {request : Request Derivation Name}
    {view : RealizationView Derivation Name Artifact} {selection : Selection request Artifact} :
    request.select view = some selection ↔
      view.outputs.resolveChain view.asDerivation request.root request.chain = some selection.terminal ∧
        ∀ name, view.outputs.output selection.terminal name.1 = some (selection.output name) := by
  cases reached : view.outputs.resolveChain view.asDerivation request.root request.chain with
  | none => simp [Request.select, reached]
  | some terminal =>
    by_cases complete : ∀ name ∈ request.names, (view.outputs.output terminal name).isSome = true
    · simp only [Request.select, reached, dite_eq_left complete, Option.some.injEq]
      refine ⟨fun h => h ▸ ⟨rfl, fun name => (Option.some_get (complete name.1 name.2)).symm⟩, ?_⟩
      obtain ⟨_, _⟩ := selection; rintro ⟨rfl, sup⟩; congr 1
      exact funext fun n => Option.some.inj ((Option.some_get (complete n.1 n.2)).trans (sup n))
    · simp only [Request.select, reached, dite_eq_right complete, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, sup⟩; exact complete fun n h => by rw [sup ⟨n, h⟩]; rfl

public theorem Selection.coe_roots [DecidableEq Artifact] {request : Request Derivation Name}
    (selection : Selection request Artifact) :
    (selection.roots : Set Artifact) = Set.range selection.output := by
  ext; simp only [Selection.roots, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Set.mem_range]

/-- A certified destination view establishes usability at that observation. -/
public theorem CertifiedView.usable {Destination Revision Address : Type*}
    {destination : Destination} {roots : Set Artifact}
    (certificate : CertifiedView destination Revision Artifact Address roots) :
    AddressedClosure.usable certificate.view.declared certificate.view.resolve certificate.view.accepted roots :=
  (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
    ⟨certificate.artifacts, certificate.covers, certificate.included, certificate.closed⟩

/-- A selected admissible realization and a certified destination observation
establish usability for the very same joint set of exact roots. The caller
establishes that the interpretation is allowed and that its successful
generated-derivation classifications agree with the request context.
The store's evidence applies at the captured revision. -/
public theorem selected_and_usable {Fact Destination Revision Address : Type*} [DecidableEq Artifact]
    {request : Request Derivation Name} {view : RealizationView Derivation Name Artifact}
    {selection : Selection request Artifact}
    (allowed : Hydra.Demand Fact (Hydra.Realization.Interpretation Derivation Name Artifact))
    (facts : Set Fact) (accepted : view.outputs ∈ allowed facts) (asDerivation : Artifact → Option Derivation)
    (classified : ∀ artifact derivation, view.asDerivation artifact = some derivation →
      asDerivation artifact = some derivation)
    (selected : request.select view = some selection) {destination : Destination}
    (certificate : CertifiedView destination Revision Artifact Address selection.roots) :
    selection.output ∈ Hydra.Realization.admissibleResults allowed asDerivation request.root
      request.chain request.names facts ∧
    AddressedClosure.usable certificate.view.declared certificate.view.resolve certificate.view.accepted
      (Set.range selection.output) := by
  obtain ⟨reached, supplies⟩ := Request.select_eq_some_iff.mp selected
  exact ⟨(Hydra.Realization.mem_admissibleResults_iff ..).mpr
    ⟨view.outputs, accepted, selection.terminal, view.resolveChain_of_classified asDerivation classified reached, supplies⟩,
    selection.coe_roots ▸ certificate.usable⟩

end Hydra.Store.Capabilities

/-!
# Publication evidence and historical completion

A reference to an accepted publication observation keeps its meaning after a
terminal decision. Usability at another destination or time depends on that
view's accepted artifacts and resolved references.
-/

namespace Hydra.AddressedClosure

variable {Artifact Address : Type*}

/-- A relation that records only resolved edges captures addressed usability
exactly when the resolved closure is usable and every declaration in that
closure resolves. Missing references outside the closure are irrelevant. -/
public theorem usable_iff_resolved_usable_and_total
    (declared : Artifact → Set Address) (resolve : Address → Option Artifact)
    (accepted roots : Set Artifact) (refersTo : Artifact → Artifact → Prop)
    (exactReferences : ∀ source target, refersTo source target ↔
      ∃ address ∈ declared source, resolve address = some target) :
    usable declared resolve accepted roots ↔
      Availability.usable refersTo accepted roots ∧
      ∀ source ∈ Availability.referenceClosure refersTo roots,
        ∀ address ∈ declared source, (resolve address).isSome := by
  rw [usable_iff_exists_closed_subset]
  constructor
  · rintro ⟨cert, includesRoots, accepts, closed⟩
    have closureSub := (Availability.usable_iff _ _ _).mp ((Availability.usable_iff_exists_closed_subset _ _ _).mpr
      ⟨cert, includesRoots, Set.Subset.rfl, fun s t inc ref => by
        obtain ⟨addr, named, res⟩ := (exactReferences s t).mp ref; obtain ⟨other, c, same⟩ := closed inc named
        exact (Option.some.inj (same.symm.trans res)) ▸ c⟩)
    exact ⟨(Availability.usable_iff _ _ _).mpr (closureSub.trans accepts), fun s reach addr named =>
      let ⟨t, _, res⟩ := closed (closureSub reach) named; Option.isSome_iff_exists.mpr ⟨t, res⟩⟩
  · rintro ⟨available, total⟩
    refine ⟨Availability.referenceClosure refersTo roots,
      fun r hr => (Availability.mem_referenceClosure _ _ _).mpr ⟨r, hr, .refl⟩,
      (Availability.usable_iff _ _ _).mp available, fun s reach addr named => ?_⟩
    obtain ⟨t, res⟩ := Option.isSome_iff_exists.mp (total s reach addr named)
    obtain ⟨r, hr, path⟩ := (Availability.mem_referenceClosure _ _ _).mp reach
    exact ⟨t, (Availability.mem_referenceClosure _ _ _).mpr ⟨r, hr, path.tail ((exactReferences s t).mpr ⟨addr, named, res⟩)⟩, res⟩

end Hydra.AddressedClosure

namespace Hydra.Completion.Evidenced

/-- A recorded success can cite a usable publication while another destination
lacks a dependency. The original destination can lose the dependency later
and still accept the root. The historical decision continues to cite the
original publication observation. -/
public theorem completion_survives_unusable_destinations :
    let key : Key := ⟨0, 0⟩
    let initial : State Unit Unit Unit (Bool × Bool) := .empty
    let pending := (initial.reserve key).grant key () ⟨(), none, ()⟩
    let completed := pending.2.resolve key () 0 (.succeeded (false, false))
    let declared (artifact : Bool) : Set Bool := if artifact then ∅ else {true}
    let published : Bool × Bool → Prop := fun (destination, afterCollection) =>
      let accepted : Set Bool := if destination || afterCollection then {false} else Set.univ
      AddressedClosure.usable declared some accepted {false}
    completed.1 = .committed ∧
      completed.2.read key = .terminal (.succeeded (false, false)) ∧
      published (false, false) ∧ ¬ published (true, false) ∧ ¬ published (false, true) := by
  dsimp only
  refine ⟨rfl, rfl, (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
    ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, fun _ _ addr _ => ⟨addr, Set.mem_univ _, rfl⟩⟩, ?_, ?_⟩
  all_goals
    intro available
    obtain ⟨cert, inc, accepts, closed⟩ := (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mp available
    obtain ⟨target, c, res⟩ := closed (inc (Set.mem_singleton false)) (address := true) (by simp)
    have h := (Option.some.inj res).symm ▸ accepts c
    simp at h

end Hydra.Completion.Evidenced
