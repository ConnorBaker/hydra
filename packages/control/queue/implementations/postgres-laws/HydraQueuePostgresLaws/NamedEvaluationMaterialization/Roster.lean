module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.Cursor
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open Hydra.Evaluator DurableQueue Hydra.WP Std.WP

section Top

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

section
set_option experimental.vcgen true

/-- The callback's turn uses this jobset's registry and a width-one read.
The selected invocation equals the minimum reported by that statement.
Trust the scoped snapshot and the independent minimum observation. -/
public theorem next_selected {c turn} {s t : World}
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
public theorem attempted {c visit result} {s t : World}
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

end Top

section Comparison

open Std.Do
set_option experimental.vcgen true

/-- A new traversal with no saved marker starts before all positive keys. -/
public theorem interval_initial {c source after through} {saved : WindowCursor} {s t : World}
    (empty : saved.after = none)
    (ran : interval c saved source s = .ok (after, through) t) :
    after = 0 := by
  apply Triple.of_ok ran
  unfold interval Traversal.interval
  rw [empty]
  vcgen <;> simp_all [registrationBounds, freshCut]

/-- A valid nonempty cursor retains its exclusive lower key and inclusive
cut until completion. Only a completed marker can reopen from zero. -/
public theorem interval_saved {c source raw after through} {saved : WindowCursor} {s t : World}
    (present : saved.after = some raw)
    (ran : interval c saved source s = .ok (after, through) t) :
    ∃ previous cut, raw = marker c (previous, cut) ∧
      ((previous < cut ∧ after = previous ∧ through = cut ∧ s = t) ∨
        (previous = cut ∧ after = 0 ∧ cut ≤ through)) := by
  have decode_valid : ∀ (previous cut : UInt64), (traversal c).decode raw = .ok (previous, cut) →
      marker c (previous, cut) = raw ∧ 0 < previous ∧ previous ≤ cut := by
    intro previous cut decoded
    unfold Traversal.decode at decoded
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at decoded
    cases h1 : Lean.Json.parse raw with
    | error => rw [h1] at decoded; cases decoded
    | ok j =>
      rw [h1] at decoded; dsimp only at decoded
      cases h2 : Lean.fromJson? (α := String × UInt64 × UInt64) j with
      | error => rw [h2] at decoded; cases decoded
      | ok p => rw [h2] at decoded; dsimp only at decoded; split at decoded <;> simp_all [marker]
  apply Triple.of_ok ran
  unfold interval Traversal.interval
  rw [present]
  vcgen
  all_goals try (exfalso; grind)
  · rename_i a b hdec' hfc _ _ _ hlt _ _
    have ⟨_, hpos, _⟩ := decode_valid a b hdec'
    simp only [registrationBounds, hfc, ↓reduceIte] at hlt
    exact absurd hpos (by grind)
  · rename_i a b hdec' hfc _ _ _ _ _ _ hlt hres _
    obtain ⟨same, hpos, hle⟩ := decode_valid a b hdec'
    have hne0 : b ≠ 0 := fun h => by subst h; exact UInt64.not_lt.mpr hle hpos
    simp only [freshCut, Bool.or_eq_true, beq_iff_eq, hne0, false_or] at hfc
    simp only [registrationBounds, freshCut, hfc, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hres hlt
    exact ⟨a, b, same.symm, .inr ⟨hfc, by grind, UInt64.not_lt.mp (by grind)⟩⟩
  · rename_i a b hdec' hfc _ hres hst
    obtain ⟨same, _, hle⟩ := decode_valid a b hdec'
    have hne : a ≠ b := fun h => by simp [freshCut, h] at hfc
    dsimp only [registrationBounds] at hres
    simp only [Bool.eq_false_iff.mpr hfc] at hres
    exact ⟨a, b, same.symm, .inl ⟨UInt64.lt_of_le_of_ne hle hne, by grind, by grind, hst⟩⟩

/-- The actual callback on the selected token returned or raised an error.
Neither outcome establishes that the transfer completed. -/
public def Visited (visit : ByteArray → IO Bool) (token : ByteArray) (b d : World)
    (outcome : Except IO.Error Bool) : Prop :=
  match outcome with
  | .ok value => visit token b = .ok value d
  | .error cause => visit token b = .error cause d

/-- After selection and both protected point checks, the comparison uses
the observed revision and the selected invocation and cut. The same callback
precedes either an acknowledged advance or a transaction error. The latter
requires independent evidence of commit to count as a winning comparison. -/
public theorem comparison {c : Config} {visit : ByteArray → IO Bool} {turn : Turn}
    {s a b e f : World}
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
  · cases hvis : visit turn.trigger.token b <;> simp [Visited, result, EIO.toBaseIO_eq, hvis]
  intro sql formed t
  unfold runOnce Traversal.runOnce Traversal.attempt; dsimp only [traversal]
  unfold next at seen; dsimp only [traversal] at seen
  unfold marker at formed; dsimp only [traversal] at formed
  have called : (liftM (visit turn.trigger.token).toBaseIO : IO _) b = .ok result.val result.state :=
    EIO.lift_BaseIO_eq _ _
  constructor
  · intro won
    have hadv : turn.saved.advance
        ((traversal c).marker (turn.trigger.run.attempt.invocation, turn.through)) f = .ok true t := by
      dsimp only [traversal]; rw [advance]; apply Triple.ok_of; unfold PostgresCursor.advance
      vcgen <;> simp_all [PostgresCursor.answer]
    dsimp only [traversal] at hadv
    rw [EIO.bind_of_ok _ seen]; dsimp only; simp only [bind_assoc]
    rw [EIO.bind_of_ok _ pre, EIO.bind_of_ok _ called, EIO.bind_of_ok _ checked,
      EIO.bind_of_ok _ post, EIO.bind_of_ok _ hadv, pure_bind, EIO.pure_eq]
  · intro cause lost
    rw [EIO.bind_of_ok _ seen]; dsimp only; refine EIO.bind_of_error _ ?_
    rw [EIO.bind_of_ok _ pre, EIO.bind_of_ok _ called, EIO.bind_of_ok _ checked,
      EIO.bind_of_ok _ post, advance]
    exact EIO.bind_of_error _ (PostgresCursor.interrupted formed lost)

end Comparison

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
