module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.Cursor
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open DurableQueue
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A new traversal with no saved marker starts before all positive keys. -/
public theorem interval_initial {c source after through} {saved : WindowCursor} {s t : Token}
    (empty : saved.after = none)
    (ran : interval c saved source s = .ok (after, through) t) :
    after = 0 := by
  unfold interval Traversal.interval at ran
  rw [empty] at ran
  obtain ⟨_, _, initial, ran⟩ := EST.bind_ok.mp ran
  cases initial
  simp only [registrationBounds, freshCut, BEq.rfl, Bool.or_true, ite_true] at ran
  obtain ⟨latest, _, _, ran⟩ := EST.bind_ok.mp ran
  cases latest with
  | none =>
    obtain ⟨_, _, zero, ran⟩ := EST.bind_ok.mp ran
    cases zero
    cases ran
    rfl
  | some entry =>
    rcases entry with ⟨_, run⟩
    dsimp only at ran
    split at ran
    · cases ran
    obtain ⟨_, _, upper, ran⟩ := EST.bind_ok.mp ran
    cases upper
    split at ran <;> cases ran
    rfl

/-- A valid nonempty cursor retains its exclusive lower key and inclusive
cut until completion. Only a completed marker can reopen from zero. -/
public theorem interval_saved {c source raw after through} {saved : WindowCursor} {s t : Token}
    (present : saved.after = some raw)
    (ran : interval c saved source s = .ok (after, through) t) :
    ∃ previous cut, raw = marker c (previous, cut) ∧
      ((previous < cut ∧ after = previous ∧ through = cut ∧ s = t) ∨
        (previous = cut ∧ after = 0 ∧ cut ≤ through)) := by
  unfold interval Traversal.interval at ran
  rw [present] at ran
  obtain ⟨⟨previous, cut⟩, u, parsed, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨decoded, rfl⟩ := PostgresCursor.ofExcept_ok.mp parsed
  have valid : marker c (previous, cut) = raw ∧ 0 < previous ∧ previous ≤ cut := by
    unfold Traversal.decode at decoded
    simp only [bind, Except.bind] at decoded
    split at decoded
    · cases decoded
    split at decoded
    · cases decoded
    rename_i parsedValue _
    obtain ⟨_, _, _⟩ := parsedValue
    split at decoded
    · cases decoded
      rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2⟩
    · cases decoded
  obtain ⟨same, positive, bound⟩ := valid
  refine ⟨previous, cut, same.symm, ?_⟩
  by_cases complete : previous = cut
  · subst previous
    simp only [registrationBounds, freshCut, BEq.rfl, Bool.or_true, ite_true] at ran
    obtain ⟨latest, _, _, ran⟩ := EST.bind_ok.mp ran
    cases latest with
    | none =>
      obtain ⟨_, _, zero, ran⟩ := EST.bind_ok.mp ran
      cases zero
      split at ran <;> cases ran
    | some entry =>
      rcases entry with ⟨_, run⟩
      dsimp only at ran
      split at ran
      · cases ran
      obtain ⟨_, _, upper, ran⟩ := EST.bind_ok.mp ran
      cases upper
      split at ran <;> cases ran
      exact .inr ⟨rfl, rfl, UInt64.not_lt.mp (by assumption)⟩
  · have keep : freshCut previous cut = false := by
      simp [freshCut, complete, show cut ≠ 0 by
        intro eq
        subst cut
        exact UInt64.not_lt.mpr bound positive]
    simp only [keep, Bool.false_eq_true, ite_false] at ran
    obtain ⟨_, _, zero, ran⟩ := EST.bind_ok.mp ran
    cases zero
    simp [registrationBounds, keep, complete, show ¬ previous > cut from UInt64.not_lt.mpr bound] at ran
    cases ran
    exact .inl ⟨UInt64.lt_of_le_of_ne bound complete, rfl, rfl, rfl⟩

/-- The actual callback on the selected token returned or raised an error.
Neither outcome establishes that the transfer completed. -/
public def Visited (visit : ByteArray → IO Bool) (token : ByteArray) (b d : Token)
    (outcome : Except IO.Error Bool) : Prop :=
  match outcome with
  | .ok value => visit token b = .ok value d
  | .error cause => visit token b = .error cause d

/-- After selection and both protected point checks, the comparison uses
the observed revision and the selected invocation and cut. The same callback
precedes either an acknowledged advance or a transaction error. The latter
requires independent evidence of commit to count as a winning comparison. -/
public theorem comparison {c : Config} {visit : ByteArray → IO Bool} {turn : Turn}
    {s a b e f : Token}
    (seen : next c s = .ok (some turn) a)
    (pre : Scheduled.lookup c.link.evaluator turn.trigger a = .ok turn.trigger.run b)
    (checked : verify c ((visit turn.trigger.token).toBaseIO b).state = .ok () e)
    (post : Scheduled.lookup c.link.evaluator turn.trigger e = .ok turn.trigger.run f) :
    let n := turn.trigger.run.attempt.invocation
    let tx := c.link.evaluator.writer
    ∃ source u v x y after rows query reply revision outcome d,
      verify c s = .ok () u ∧
      PostgresCursor.observe tx (cursor c) u = .ok turn.saved v ∧
      PostgresCursor.statement (cursor c) = .ok query ∧ tx query true u = .ok reply v ∧
      PostgresCursor.snapshot (cursor c) reply = .ok (revision, turn.saved.after) ∧
      Scheduled.registry c.link.evaluator v = .ok source x ∧
      interval c turn.saved source x = .ok (after, turn.through) y ∧
      PostgresJobsetRunRegistry.firstThroughUsing
        (PostgresAdmission.Identity.read c.link.evaluator.source c.link.evaluator.config)
        c.scope.toUTF8 after turn.through c.link.evaluator.config.allocation y = .ok (n, rows) a ∧
      turn.trigger.scope = c.scope ∧ (turn.trigger.token, turn.trigger.run) ∈ rows ∧
      after < n ∧ n ≤ turn.through ∧
      Visited visit turn.trigger.token b d outcome ∧ verify c d = .ok () e ∧
      ∀ sql, PostgresCursor.update (cursor c) revision turn.saved.after
          (marker c (n, turn.through)) = .ok sql →
        ∀ t, (tx sql false f = .ok "advanced" t →
              runOnce c visit s = .ok (some ⟨n, outcome, true⟩) t) ∧
          ∀ cause, tx sql false f = .error cause t → runOnce c visit s = .error cause t := by
  obtain ⟨source, u, v, x, y, after, rows, verified, observed, opened, intervalOk, page, scope, member, low, high⟩ :=
    next_selected seen
  obtain ⟨query, reply, revision, statement, requested, snapshot, advance⟩ := PostgresCursor.observed observed
  let result := (visit turn.trigger.token).toBaseIO b
  refine ⟨source, u, v, x, y, after, rows, query, reply, revision, result.val, result.state,
    verified, observed, statement, requested, snapshot, opened, intervalOk, page, scope, member, low, high, ?_, checked, ?_⟩
  · unfold result Visited EIO.toBaseIO
    cases visit turn.trigger.token b <;> rfl
  intro sql formed t
  have called : (liftM (visit turn.trigger.token).toBaseIO : IO _) b = .ok result.val result.state := rfl
  unfold runOnce Traversal.runOnce Traversal.attempt
  constructor
  · intro won
    refine EST.bind_ok.mpr ⟨_, a, seen, EST.bind_ok.mpr ⟨_, t, ?_, rfl⟩⟩
    refine EST.bind_ok.mpr ⟨_, b, pre, EST.bind_ok.mpr ⟨_, _, called, ?_⟩⟩
    refine EST.bind_ok.mpr ⟨_, e, checked, EST.bind_ok.mpr ⟨_, f, post, ?_⟩⟩
    refine EST.bind_ok.mpr ⟨true, t, ?_, rfl⟩
    rw [advance]
    unfold PostgresCursor.advance
    exact EST.bind_ok.mpr ⟨sql, f, PostgresCursor.ofExcept_ok.mpr ⟨formed, rfl⟩,
      EST.bind_ok.mpr ⟨_, t, won, rfl⟩⟩
  · intro cause lost
    refine EST.bind_error.mpr (.inr ⟨_, a, seen, EST.bind_error.mpr (.inl ?_)⟩)
    refine EST.bind_error.mpr (.inr ⟨_, b, pre, EST.bind_error.mpr (.inr ⟨_, _, called, ?_⟩)⟩)
    refine EST.bind_error.mpr (.inr ⟨_, e, checked, EST.bind_error.mpr (.inr ⟨_, f, post, ?_⟩)⟩)
    rw [advance]
    exact EST.bind_error.mpr (.inl (PostgresCursor.interrupted formed lost))

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
