module

public import HydraStoreApi.AddressedClosure
public import HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.EvidencedCompletion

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
  · rintro ⟨certificate, includesRoots, accepts, closed⟩
    have inCertificate : Availability.usable refersTo certificate roots := by
      refine (Availability.usable_iff_exists_closed_subset _ _ _).mpr
        ⟨certificate, includesRoots, Set.Subset.rfl, ?_⟩
      intro source target included reference
      obtain ⟨address, named, resolved⟩ := (exactReferences source target).mp reference
      obtain ⟨other, certified, sameResolution⟩ := closed included named
      exact (Option.some.inj (sameResolution.symm.trans resolved)) ▸ certified
    have closureIncluded := (Availability.usable_iff _ _ _).mp inCertificate
    refine ⟨(Availability.usable_iff _ _ _).mpr (closureIncluded.trans accepts), ?_⟩
    intro source reachable address named
    obtain ⟨target, _, resolved⟩ := closed (closureIncluded reachable) named
    exact Option.isSome_iff_exists.mpr ⟨target, resolved⟩
  · rintro ⟨available, total⟩
    refine ⟨Availability.referenceClosure refersTo roots, ?_,
      (Availability.usable_iff _ _ _).mp available, ?_⟩
    · intro root requested
      exact (Availability.mem_referenceClosure _ _ _).mpr ⟨root, requested, .refl⟩
    · intro source reachable address named
      obtain ⟨target, resolved⟩ := Option.isSome_iff_exists.mp (total source reachable address named)
      obtain ⟨root, requested, reachesSource⟩ :=
        (Availability.mem_referenceClosure _ _ _).mp reachable
      have reference := (exactReferences source target).mpr ⟨address, named, resolved⟩
      exact ⟨target, (Availability.mem_referenceClosure _ _ _).mpr
        ⟨root, requested, reachesSource.tail reference⟩, resolved⟩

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
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · refine (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
      ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, ?_⟩
    intro _ _ address _
    exact ⟨address, Set.mem_univ _, rfl⟩
  all_goals
    intro available
    obtain ⟨certificate, includesRoots, accepts, closed⟩ :=
      (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mp available
    obtain ⟨target, certified, resolved⟩ :=
      closed (includesRoots (Set.mem_singleton false)) (address := true) (by simp)
    have accepted := accepts certified
    have targetIsDependency := (Option.some.inj resolved).symm
    simp [targetIsDependency] at accepted

end Hydra.Completion.Evidenced
