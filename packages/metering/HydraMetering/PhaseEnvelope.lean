module

public import HydraCompletionApi.Capacity
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all HydraCompletionApi.Capacity

/-!
At one physical cut, execution may be in any of several phases. A phase can
represent delayed start, staging, continuing work, or frozen work with memory
still charged. Given an enforced bound per phase, the envelope is the least
pointwise bound obtained from the possible phases of each allocation. This
construction does not infer phase coverage or enforce resource bounds.
-/

namespace Hydra.PhaseEnvelope

variable {Allocation Phase Resource Quantity : Type*}

/-- At one cut, consider every possible phase's charge for this resource. -/
public def envelope [SemilatticeSup Quantity] [OrderBot Quantity]
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (allocation : Allocation) (resource : Resource) : Quantity :=
  (possible allocation).sup (fun phase => charge allocation phase resource)

/-- A checked envelope bound transfers to actual simultaneous load when the
phase of every counted allocation is covered and every charge obeys its bound. -/
public theorem withinCapacity_of_envelope [AddCommMonoid Quantity] [SemilatticeSup Quantity]
    [OrderBot Quantity] [AddLeftMono Quantity] (limit : Resource → Quantity)
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (counted : Finset Allocation) (phaseAtCut : Allocation → Phase)
    (actual : Allocation → Resource → Quantity)
    (covered : ∀ allocation ∈ counted, phaseAtCut allocation ∈ possible allocation)
    (regulated : ∀ allocation ∈ counted, ∀ resource,
      actual allocation resource ≤ charge allocation (phaseAtCut allocation) resource)
    (fits : Capacity.withinCapacity limit (envelope possible charge) counted) :
    Capacity.withinCapacity limit actual counted := by
  intro resource
  have bounded : Capacity.load actual counted resource ≤
      Capacity.load (envelope possible charge) counted resource :=
    Finset.sum_le_sum fun allocation member =>
      (regulated allocation member resource).trans
        (Finset.le_sup (f := fun phase => charge allocation phase resource) (covered allocation member))
  exact bounded.trans (fits resource)

/-- For independent phase choices, some assignment attains the envelope's
sum of phase bounds in each coordinate. Choice is needed only for counted
allocations. -/
public theorem envelope_iff_independent_phases [AddCommMonoid Quantity] [LinearOrder Quantity]
    [OrderBot Quantity] [AddLeftMono Quantity] (limit : Resource → Quantity)
    (possible : Allocation → Finset Phase) (charge : Allocation → Phase → Resource → Quantity)
    (counted : Finset Allocation)
    (feasible : ∀ allocation ∈ counted, (possible allocation).Nonempty) :
    Capacity.withinCapacity limit (envelope possible charge) counted ↔
      ∀ selection : ↥counted → Phase,
        (∀ allocation : ↥counted, selection allocation ∈ possible allocation) →
        Capacity.withinCapacity limit
          (fun (allocation : ↥counted) resource => charge allocation (selection allocation) resource) counted.attach := by
  constructor
  · intro fits selection admissible resource
    calc
      Capacity.load (fun (allocation : ↥counted) dimension => charge allocation (selection allocation) dimension)
          counted.attach resource ≤
          ∑ allocation ∈ counted.attach, envelope possible charge allocation resource :=
        Finset.sum_le_sum fun allocation _ =>
          Finset.le_sup (f := fun phase => charge allocation phase resource) (admissible allocation)
      _ = Capacity.load (envelope possible charge) counted resource :=
        Finset.sum_attach counted (fun allocation => envelope possible charge allocation resource)
      _ ≤ limit resource := fits resource
  · intro all resource
    classical
    have attain (allocation : ↥counted) : ∃ phase ∈ possible allocation,
        envelope possible charge allocation resource = charge allocation phase resource :=
      Finset.exists_mem_eq_sup _ (feasible allocation allocation.property) _
    let maximizing (allocation : ↥counted) : Phase := (attain allocation).choose
    have admissible (allocation : ↥counted) : maximizing allocation ∈ possible allocation :=
      (attain allocation).choose_spec.1
    calc
      Capacity.load (envelope possible charge) counted resource =
          ∑ allocation ∈ counted.attach, envelope possible charge allocation resource :=
        (Finset.sum_attach counted (fun allocation => envelope possible charge allocation resource)).symm
      _ = Capacity.load (fun (allocation : ↥counted) dimension => charge allocation (maximizing allocation) dimension)
          counted.attach resource :=
        Finset.sum_congr rfl fun allocation _ => (attain allocation).choose_spec.2
      _ ≤ limit resource := all maximizing admissible resource

/-- If two allocations can burst but can never burst together, the exact
marginal phase sets can overstate the joint simultaneous load. -/
public theorem correlated_phases_can_fit :
    let counted : Finset Bool := {false, true}
    let phases (_ : Bool) : Finset Bool := {false, true}
    let charge (_ : Bool) (burst : Bool) (_ : Unit) : ℕ := if burst then 3 else 1
    let limit (_ : Unit) : ℕ := 4
    let allowed (assignment : Bool → Bool) : Prop := assignment false ≠ assignment true
    (∀ assignment, allowed assignment →
      Capacity.withinCapacity limit (fun allocation resource => charge allocation (assignment allocation) resource)
        counted) ∧
    (∀ allocation phase, ∃ assignment, allowed assignment ∧ assignment allocation = phase) ∧
    ¬ Capacity.withinCapacity limit (envelope phases charge) counted := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro assignment compatible resource
    cases left : assignment false <;> cases right : assignment true <;>
      simp_all [Capacity.load]
  · intro allocation phase
    refine ⟨fun other => if other = allocation then phase else !phase, ?_, by simp⟩
    cases allocation <;> cases phase <;> decide
  · intro fits
    have bound := fits ()
    simp [Capacity.load, envelope, Finset.sup_insert] at bound

end Hydra.PhaseEnvelope
