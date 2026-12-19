module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.Cursor
import HydraFoundationProof.WP
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open DurableQueue
local notation "Token" => ST.Internal.Void IO.RealWorld

open Std.Do Hydra.WP

set_option experimental.vcgen true

/-- A new traversal with no saved marker starts before all positive keys. -/
public theorem interval_initial {c source after through} {saved : WindowCursor} {s t : Token}
    (empty : saved.after = none)
    (ran : interval c saved source s = .ok (after, through) t) :
    after = 0 := by
  apply Triple.of_ok ran
  unfold interval Traversal.interval
  rw [empty]
  vcgen <;> simp_all [registrationBounds, freshCut]

/-- A valid nonempty cursor retains its exclusive lower key and inclusive
cut until completion. Only a completed marker can reopen from zero. -/
public theorem interval_saved {c source raw after through} {saved : WindowCursor} {s t : Token}
    (present : saved.after = some raw)
    (ran : interval c saved source s = .ok (after, through) t) :
    ∃ previous cut, raw = marker c (previous, cut) ∧
      ((previous < cut ∧ after = previous ∧ through = cut ∧ s = t) ∨
        (previous = cut ∧ after = 0 ∧ cut ≤ through)) := by
  have decode_valid : ∀ (previous cut : UInt64), (traversal c).decode raw = .ok (previous, cut) →
      marker c (previous, cut) = raw ∧ 0 < previous ∧ previous ≤ cut := by
    intro previous cut decoded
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
  have hdec : ∃ previous cut, (traversal c).decode raw = .ok (previous, cut) ∧
      ((freshCut previous cut = false ∧ after = previous ∧ through = cut ∧ s = t) ∨
        (freshCut previous cut = true ∧ after = 0 ∧ cut ≤ through)) := by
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
      have ⟨_, hpos, hle⟩ := decode_valid a b hdec'
      have hne0 : b ≠ 0 := fun h => by subst h; exact UInt64.not_lt.mpr hle hpos
      simp only [freshCut, Bool.or_eq_true, beq_iff_eq, hne0, false_or] at hfc
      simp only [registrationBounds, freshCut, hfc, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hres hlt
      refine ⟨a, b, hdec', .inr ⟨by simp [freshCut, hfc], by grind, ?_⟩⟩
      exact UInt64.not_lt.mp (by grind)
    · rename_i a b hdec' hfc _ hres hst
      have hne : a ≠ b := fun h => by simp [freshCut, h] at hfc
      dsimp only [registrationBounds] at hres
      simp only [Bool.eq_false_iff.mpr hfc] at hres
      exact ⟨a, b, hdec', .inl ⟨Bool.eq_false_iff.mpr hfc, by grind, by grind, hst⟩⟩
  rcases hdec with ⟨previous, cut, decoded, hbranch⟩
  obtain ⟨same, positive, bound⟩ := decode_valid previous cut decoded
  refine ⟨previous, cut, same.symm, ?_⟩
  rcases hbranch with ⟨hfc, h1, h2, h3⟩ | ⟨hfc, rfl, hle⟩
  · have hne : previous ≠ cut := by
      intro eq
      subst eq
      simp [freshCut] at hfc
    exact .inl ⟨UInt64.lt_of_le_of_ne bound hne, h1, h2, h3⟩
  · have hne0 : cut ≠ 0 := by
      intro eq
      subst eq
      exact UInt64.not_lt.mpr bound positive
    simp only [freshCut, Bool.or_eq_true, beq_iff_eq, hne0, false_or] at hfc
    exact .inr ⟨hfc, rfl, hle⟩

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
  · unfold Visited
    cases hvis : visit turn.trigger.token b with
    | ok val d =>
      have hb : result = .mk (.ok val) d := EIO.toBaseIO_eq_ok.mpr hvis
      simp only [hb]
    | error err d =>
      have hb : result = .mk (.error err) d := EIO.toBaseIO_eq_error.mpr hvis
      simp only [hb]
  intro sql formed t
  have called : (liftM (visit turn.trigger.token).toBaseIO : IO _) b = .ok result.val result.state := by
    apply Triple.ok_of
    vcgen <;> dsimp only [result]
    · rename_i _ _ h; simp [EIO.toBaseIO_eq_ok.mpr h]
    · rename_i _ _ h; simp [EIO.toBaseIO_eq_ok.mpr h]
    · rename_i _ _ h; simp [EIO.toBaseIO_eq_error.mpr h]
    · rename_i _ _ h; simp [EIO.toBaseIO_eq_error.mpr h]
  unfold runOnce Traversal.runOnce Traversal.attempt
  dsimp only [traversal]
  unfold next at seen
  dsimp only [traversal] at seen
  unfold marker at formed
  dsimp only [traversal] at formed
  constructor
  · intro won
    rw [EIO.bind_of_ok _ seen]
    dsimp only
    simp only [bind_assoc]
    rw [EIO.bind_of_ok _ pre]
    rw [EIO.bind_of_ok _ called]
    rw [EIO.bind_of_ok _ checked]
    rw [EIO.bind_of_ok _ post]
    have hadv : turn.saved.advance
        ((traversal c).marker (turn.trigger.run.attempt.invocation, turn.through)) f = .ok true t := by
      dsimp only [traversal]
      rw [advance]
      unfold PostgresCursor.advance
      rw [EIO.bind_of_ok _ (PostgresCursor.ofExcept_ok.mpr ⟨formed, rfl⟩)]
      rw [EIO.bind_of_ok _ won]
      apply Triple.ok_of
      vcgen <;> simp_all [PostgresCursor.answer]
    dsimp only [traversal] at hadv
    rw [EIO.bind_of_ok _ hadv]
    apply Triple.ok_of
    vcgen
  · intro cause lost
    rw [EIO.bind_of_ok _ seen]
    dsimp only
    refine EIO.bind_of_error _ ?_
    rw [EIO.bind_of_ok _ pre]
    rw [EIO.bind_of_ok _ called]
    rw [EIO.bind_of_ok _ checked]
    rw [EIO.bind_of_ok _ post]
    rw [advance]
    exact EIO.bind_of_error _ (PostgresCursor.interrupted formed lost)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
