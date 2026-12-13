module

public import HydraEvaluation.IetsInventory
import HydraExecutionLaws.DistributedEvaluation
import all HydraEvaluation.IetsInventory

namespace Hydra.Evaluator.IetsInventory

/-- Inventories grouped at one branch admit a common child set exactly when
their pairwise overlap checks pass. This describes the observed membership.
A joint evaluator interpretation carries separate provenance evidence. -/
public theorem Frame.pairwise_agrees_iff_exists_represents {geometry : ShardPlanner.Geometry} {Index : Sort*}
    (frames : Index → Frame geometry) :
    (∀ first second, (frames first).agrees (frames second) = true) ↔
      ∃ children : Set String, ∀ index, (frames index).Represents children := by
  let scope (index : Index) : Set String := {child | (frames index).coversChild child = true}
  let observed (index : Index) : Set String := {child | child ∈ (frames index).children}
  have agrees (first second : Index) :
      (frames first).agrees (frames second) = true ↔
        Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second) := by
    rw [Frame.agrees_iff_eqOn]
    constructor
    · intro same child overlap
      exact propext (Array.contains_iff_mem.symm.trans
        ((Bool.eq_iff_iff.mp (same overlap)).trans Array.contains_iff_mem))
    · intro same child overlap
      exact Bool.eq_iff_iff.mpr (Array.contains_iff_mem.trans
        ((Iff.of_eq (same overlap)).trans Array.contains_iff_mem.symm))
  rw [show (∀ first second, (frames first).agrees (frames second) = true) ↔
    ∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second)
    from ⟨fun same first second => (agrees first second).mp (same first second),
      fun same first second => (agrees first second).mpr (same first second)⟩]
  rw [← Evaluation.Distributed.scoped_membership_common_iff scope observed]
  exact ⟨fun ⟨children, same⟩ => ⟨children, fun index _ covered => Iff.of_eq (same index covered)⟩,
    fun ⟨children, same⟩ => ⟨children, fun index _ covered => propext (same index _ covered)⟩⟩

end Hydra.Evaluator.IetsInventory
