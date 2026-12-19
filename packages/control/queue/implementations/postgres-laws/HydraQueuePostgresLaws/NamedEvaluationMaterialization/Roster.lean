module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ScheduledObservation

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open Hydra.Evaluator DurableQueue Hydra.WP Std.WP

open Lean (toJson fromJson? Json)

local notation "Entry" => ByteArray × JobsetRunRegistry.Run ByteArray ByteArray

/-- A nonempty selection came from the actual bounded reply and advances
strictly without consuming a late arrival. -/
public theorem selected {after through rows row} (ok : select after through rows = .ok row) :
    row ∈ rows ∧ after < row.2.attempt.invocation ∧ row.2.attempt.invocation ≤ through := by
  unfold select at ok
  generalize h : boundedRegistrations _ _ _ _ _ _ _ = reply at ok
  cases reply with
  | error => contradiction
  | ok a =>
    rcases a with ⟨_ | ⟨x, _ | _⟩⟩ <;> try contradiction
    cases ok
    obtain ⟨mem, _, low, high⟩ :=
      (boundedRegistrations_exact h).2.2.2.2.2.2 x |>.mp (by simp)
    exact ⟨mem, low, high⟩

local notation "Token" => World

section
set_option experimental.vcgen true

/-- The callback's turn uses this jobset's registry and a width-one read.
The selected invocation equals the minimum reported by that statement.
Trust the scoped snapshot and the independent minimum observation. -/
public theorem next_selected {c turn} {s t : Token}
    (ok : next c s = .ok (some turn) t) :
    ∃ source u a b d after rows,
      verify c s = .ok () u ∧
      PostgresCursor.observe c.link.evaluator.writer (cursor c) u = .ok turn.saved a ∧
      Scheduled.registry c.link.evaluator a = .ok source b ∧
      interval c turn.saved source b = .ok (after, turn.through) d ∧
      PostgresJobsetRunRegistry.firstThroughUsing
        (PostgresAdmission.Identity.read c.link.evaluator.source c.link.evaluator.config)
        c.scope.toUTF8 after turn.through c.link.evaluator.config.allocation d =
          .ok (turn.trigger.run.attempt.invocation, rows) t ∧
      turn.trigger.scope = c.scope ∧
      (turn.trigger.token, turn.trigger.run) ∈ rows ∧
      after < turn.trigger.run.attempt.invocation ∧
      turn.trigger.run.attempt.invocation ≤ turn.through := by
  apply Triple.of_ok ok
  unfold next Traversal.next
  vcgen
  all_goals try (exfalso; grind)
  subst_vars
  rename_i hsel hsome hfirst
  obtain ⟨rfl⟩ := Option.some.inj hsome
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
    hfirst, rfl, selected hsel⟩

/-- A returned comparison, including a loss, follows an actual visit of
the selected token with the reported outcome between two checks of that
full registration. It compares the observed cursor using that invocation
and retained cut. Trust the source to preserve its history between reads. -/
public theorem attempted {c visit result} {s t : Token}
    (ok : runOnce c visit s = .ok (some result) t) :
    ∃ turn a b d e f, next c s = .ok (some turn) a ∧
      Scheduled.lookup c.link.evaluator turn.trigger a = .ok turn.trigger.run b ∧
      (match result.outcome with
       | .ok value => visit turn.trigger.token b = .ok value d
       | .error cause => visit turn.trigger.token b = .error cause d) ∧
      verify c d = .ok () e ∧
      Scheduled.lookup c.link.evaluator turn.trigger e = .ok turn.trigger.run f ∧
      result.invocation = turn.trigger.run.attempt.invocation ∧
      turn.saved.advance (marker c (result.invocation, turn.through)) f =
        .ok result.advanced t := by
  apply Triple.of_ok ok
  unfold runOnce Traversal.runOnce Traversal.attempt
  vcgen
  all_goals try (exfalso; grind)
  · rename_i hlook1 _ _ hvisit _ _ hver _ _ hlook2 _ hadv hsome _
    obtain ⟨rfl⟩ := Option.some.inj hsome
    obtain ⟨h1, _⟩ := Scheduled.lookedUp hlook1
    obtain ⟨h2, _⟩ := Scheduled.lookedUp hlook2
    subst_vars
    exact ⟨_, _, _, _, _, _, by assumption, hlook1, hvisit, hver, hlook2, rfl, hadv⟩
  · rename_i hlook1 _ _ hvisit _ _ hver _ _ hlook2 _ hadv hsome _
    obtain ⟨rfl⟩ := Option.some.inj hsome
    obtain ⟨h1, _⟩ := Scheduled.lookedUp hlook1
    obtain ⟨h2, _⟩ := Scheduled.lookedUp hlook2
    subst_vars
    exact ⟨_, _, _, _, _, _, by assumption, hlook1, hvisit, hver, hlook2, rfl, hadv⟩

end

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
