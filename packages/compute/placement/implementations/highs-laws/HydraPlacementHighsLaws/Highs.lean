module

public import HydraPlacementHighs.Highs
import all HydraPlacementHighs.Highs

/-! Conformance proofs for HiGHS primal solution interpretation. -/

namespace Hydra.Scheduler.Highs

private theorem columnValues_prefix {offers selected : Array Snapshot.Selection} {lines : List String}
    (ok : columnValues offers lines = .ok selected) :
    ∃ objective report heading body, lines = objective :: report ∧
      (objective.splitOn " ").filter (!·.isEmpty) = ["Objective", toString selected.size] ∧
      (heading.splitOn " ").filter (!·.isEmpty) = ["#", "Columns", toString offers.size] ∧
      (report = heading :: body ∨ ∃ bound gap, report = bound :: gap :: heading :: body ∧
        bound.startsWith "Objective_bound " ∧ gap.startsWith "MIP_rel_gap ") := by
  unfold columnValues at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  split at ok <;> try contradiction
  rename_i objective report
  split at ok <;> try contradiction
  rename_i heading body start
  split at ok <;> try contradiction
  rename_i header
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i count
  cases ok
  refine ⟨objective, report, heading, body, rfl, eq_of_beq count, eq_of_beq header, ?_⟩
  split at start
  · rename_i bound gap tail
    split at start
    · rename_i diagnostics
      exact .inr ⟨bound, gap, by rw [start], Bool.and_eq_true _ _ |>.mp diagnostics⟩
    · exact .inl start
  · exact .inl start

/-- Candidate reports contain a feasible primal heading with the exact
selected count. The column heading follows immediately or after the two
MIP diagnostics. No bound, gap or optimality claim is verified. -/
public theorem candidate_primal {s : Snapshot} {raw : String} {termination : Termination}
    {plan : { plan : Snapshot.Plan // s.validate plan = .ok () }}
    (ok : interpretSolution s raw = .ok (.candidate plan termination)) :
    ∃ status objective report heading body,
      ((raw.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty) =
        "Model status" :: status :: "# Primal solution values" :: "Feasible" :: objective :: report ∧
      (objective.splitOn " ").filter (!·.isEmpty) = ["Objective", toString plan.val.selected.size] ∧
      (heading.splitOn " ").filter (!·.isEmpty) = ["#", "Columns", toString (s.requests.flatMap (·.alternatives)).size] ∧
      (report = heading :: body ∨ ∃ bound gap, report = bound :: gap :: heading :: body ∧
        bound.startsWith "Objective_bound " ∧ gap.startsWith "MIP_rel_gap ") := by
  unfold interpretSolution at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i status availability lines header
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals try solve | cases ok
  all_goals
    split at ok <;> try contradiction
    rename_i values found
    split at ok <;> try contradiction
    rename_i answer passed
    cases ok
    obtain ⟨objective, report, heading, body, rfl, count, columns, layout⟩ :=
      columnValues_prefix found
    unfold checked at passed
    dsimp only at passed
    split at passed <;> cases passed
    refine ⟨status, objective, report, heading, body, header, count, ?_, layout⟩
    simpa [Highs.columns, Array.size_flatMap] using columns
