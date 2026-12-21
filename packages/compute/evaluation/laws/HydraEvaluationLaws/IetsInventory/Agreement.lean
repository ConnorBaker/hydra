module

public import HydraEvaluation.IetsInventory
import HydraEvaluationLaws.Execution.DistributedEvaluation
import all HydraEvaluation.IetsInventory

namespace Hydra.Evaluator.IetsInventory

private theorem includesSharedChildren_iff {geometry : ShardPlanner.Geometry}
    (reported compared : Frame geometry) :
    includesSharedChildren reported compared = true ↔
      ∀ child ∈ reported.children, reported.coversChild child = true ∧ compared.coversChild child = true →
        child ∈ compared.children := by
  rw [includesSharedChildren, Array.all_eq_true_iff_forall_mem]
  refine ⟨fun checked child p c => by simpa [c.1, c.2, Array.contains_iff_mem] using checked child p,
    fun checked child p => ?_⟩
  by_cases own : reported.coversChild child = true
  · by_cases other : compared.coversChild child = true
    · simpa [own, other] using checked child p ⟨own, other⟩
    · simp [own, Bool.eq_false_iff.mpr other]
  · simp [Bool.eq_false_iff.mpr own]

/-- The finite comparison is exactly equality on the common enumerated scope. -/
public theorem Frame.agrees_iff_eqOn {geometry : ShardPlanner.Geometry} (first second : Frame geometry) :
    first.agrees second = true ↔
      Set.EqOn first.children.contains second.children.contains
        {child | first.coversChild child = true ∧ second.coversChild child = true} := by
  rw [Frame.agrees, Bool.and_eq_true_iff, includesSharedChildren_iff, includesSharedChildren_iff]
  refine ⟨fun cmp _ scope => Bool.eq_iff_iff.mpr (Array.contains_iff_mem.trans
      ⟨fun p => cmp.1 _ p scope, fun p => cmp.2 _ p ⟨scope.2, scope.1⟩⟩ |>.trans Array.contains_iff_mem.symm),
    fun same => ⟨fun child p scope => Array.contains_iff_mem.mp ((Bool.eq_iff_iff.mp (same scope)).mp (Array.contains_iff_mem.mpr p)),
      fun child p scope => Array.contains_iff_mem.mp ((Bool.eq_iff_iff.mp (same ⟨scope.2, scope.1⟩)).mpr (Array.contains_iff_mem.mpr p))⟩⟩

/-- The check compares the segmented leaf path and the frame's covered slice. -/
public theorem Frame.compatibleWithJob_iff {geometry : ShardPlanner.Geometry} (frame : Frame geometry)
    (job : List String) : frame.compatibleWithJob job = true ↔
    ¬job <+: frame.request.path ∧ job ∉ frame.coverage := by
  simp only [Frame.compatibleWithJob, Frame.coverage, Set.mem_ofPred_eq, Bool.and_eq_true_iff,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix]

/-- Frame and job observations of the same tree must agree. A job stops
traversal, and every edge to a job exists in that tree. -/
public theorem Frame.compatibleWithJob_of_tree {geometry : ShardPlanner.Geometry} (frame : Frame geometry)
    {actualChildren : Set String} (represents : frame.Represents actualChildren) (job : List String)
    (stops : ¬job <+: frame.request.path)
    (edges : ∀ child suffix, job = frame.request.path ++ (child :: suffix) → child ∈ actualChildren) :
    frame.compatibleWithJob job = true := by
  refine (frame.compatibleWithJob_iff job).mpr ⟨stops, fun excluded => ?_⟩
  obtain ⟨child, suffix, path, missing⟩ := frame.coverage_sound represents excluded
  exact missing (edges child suffix path)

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
    exact ⟨fun same _ o => propext (Array.contains_iff_mem.symm.trans ((Bool.eq_iff_iff.mp (same o)).trans Array.contains_iff_mem)),
      fun same _ o => Bool.eq_iff_iff.mpr (Array.contains_iff_mem.trans ((Iff.of_eq (same o)).trans Array.contains_iff_mem.symm))⟩
  rw [show (∀ first second, (frames first).agrees (frames second) = true) ↔
      ∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second)
      from forall₂_congr agrees,
    ← Evaluation.Distributed.scoped_membership_common_iff scope observed]
  exact ⟨fun ⟨c, same⟩ => ⟨c, fun i _ h => Iff.of_eq (same i h)⟩,
    fun ⟨c, same⟩ => ⟨c, fun i _ h => propext (same i _ h)⟩⟩

end Hydra.Evaluator.IetsInventory
