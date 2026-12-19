module

public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.RegistrationPage
public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.RegistrationAdmission
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.RegistrationPage

namespace Hydra.Controller.DurableQueue.PostgresRegistration.Cursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

open Hydra.WP Std.WP

open Lean (Json FromJson ToJson fromJson? toJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Equal accepted keys fix both authorized histories, sorted roster,
realization interval and activation, even across process restarts. -/
public theorem Scope.same {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) : a.identity = b.identity := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  exact Option.some.inj (ha.2.symm.trans ((congrArg (fun k => (decodeIdentity k).toOption) key).trans hb.2))

/-- A previously installed valid scope cannot be reopened as an unbound
roster or under a different managed admission policy using the same key. -/
public theorem Scope.same_policy {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) : a.policy = b.policy :=
  congrArg Identity.policy? (Scope.same ha hb key)

/-- Equal valid row keys force the same physical source order and
registration origins. The last column is always the realization source. -/
public theorem Scope.roster {a b : Scope} (ha : a.valid) (hb : b.valid)
    (key : a.key = b.key) :
    a.scopes.qsort (· < ·) = b.scopes.qsort (· < ·) ∧
    a.binding.expected = b.binding.expected ∧ a.binding.pinned = b.binding.pinned ∧
    a.scopes.size = b.scopes.size := by
  have h := Scope.same ha hb key
  simp only [identity, Identity.mk.injEq] at h
  obtain ⟨_, _, _, sorted, _, evaluation, realization, activation, pin, _⟩ := h
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ha hb
  refine ⟨sorted, ?_, pin, ha.1.2.symm.trans ((congrArg Array.size sorted).trans hb.1.2)⟩
  generalize a.binding.expected = x at *
  generalize b.binding.expected = y at *
  cases x with
  | mk left _ =>
    cases y with
    | mk right _ =>
      cases left
      cases right
      simp_all

/-- A decoded position and its cuts have precisely one column for each
scope and one for realization, with an in-range next source. -/
public theorem width {s : Scope} {text position} (ok : decode s text = .ok position) :
    position.after.size = s.scopes.size + 1 ∧ position.nextSource < s.scopes.size + 1 ∧
    ∃ cuts, position.through = some cuts ∧ cuts.size = s.scopes.size + 1 := by
  unfold decode at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · rename_i cuts found
    split at ok
    · rename_i check
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
      cases ok
      exact ⟨check.1.1.1.2, check.1.2, cuts, found, check.1.1.2⟩
    · contradiction
  · contradiction

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

/-- The planner sees only the unwrapped marker, but its callback still
compares the original scoped predecessor at the captured revision. -/
public theorem observed {tx : Tx} {s : Scope} {cursor : WindowCursor} {u v : Token}
    (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision saved,
      PostgresCursor.statement s.cursor = .ok sql ∧ tx sql true u = .ok reply v ∧
      PostgresCursor.snapshot s.cursor reply = .ok (revision, saved.after) ∧
      saved.after.mapM (unpack s) = .ok cursor.after ∧
      saved.advance = PostgresCursor.advance tx s.cursor revision saved.after ∧
      cursor.advance = advance s saved := by
  apply Triple.of_ok ok
  unfold observe
  vcgen
  rename_i hcur hv
  cases hcur
  cases hv
  obtain ⟨sql, reply, revision, formed, sent, decoded, bound⟩ := PostgresCursor.observed (by assumption)
  exact ⟨sql, reply, revision, _, formed, sent, decoded, by assumption, bound, rfl⟩

/-- Both responses of the comparison require a successful recheck
and a matching reply for the exact revision and enveloped marker. -/
public theorem compared {tx : Tx} {s : Scope} {cursor : WindowCursor} {u v a b : Token}
    {next : String} {won : Bool}
    (ok : observe tx s u = .ok cursor v)
    (result : cursor.advance next a = .ok won b) :
    ∃ query response revision before source x y sql,
      PostgresCursor.statement s.cursor = .ok query ∧ tx query true u = .ok response v ∧
      PostgresCursor.snapshot s.cursor response = .ok (revision, before) ∧
      s.binding.observe a = .ok source x ∧ s.binding.permitted source ∧
      s.binding.authorize x = .ok s.binding.expected y ∧
      PostgresCursor.update s.cursor revision before (envelope s next) = .ok sql ∧
      tx sql false y = .ok (if won then "advanced" else "lost") b := by
  obtain ⟨query, response, revision, saved, formed, sent, decoded, _, bound, callback⟩ := observed ok
  rw [callback] at result
  apply Triple.of_ok result
  unfold advance
  vcgen
  rename_i hwon hb
  cases hwon
  cases hb
  rename_i y hver hmov
  obtain ⟨source, x, seen, allowed, authorized⟩ := RegistrationBinding.verified hver
  rw [bound] at hmov
  obtain ⟨sql, update, ack⟩ := PostgresCursor.advanced hmov
  exact ⟨query, response, revision, saved.after, source, x, y, sql, formed, sent, decoded,
    seen, allowed, authorized, update, ack⟩

end

end Hydra.Controller.DurableQueue.PostgresRegistration.Cursor
