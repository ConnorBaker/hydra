module

public import HydraQueuePostgres.RegistrationPage
public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.RegistrationAdmission
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresRegistration.Cursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Lean (Json FromJson ToJson fromJson? toJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Fixed deployment parameters for fresh admission. -/
public structure Scope where
  /-- Independently pinned scheduler ledger. -/
  pin : LedgerLineage
  /-- Named pool. -/
  pool : String
  /-- Provisioned resource limits. -/
  limits : Array ResourceReservation.Limit
  /-- Exactly the evaluation scopes served by this scheduler. -/
  scopes : Array String
  /-- Original registration pair and authorization rechecks. -/
  binding : RegistrationBinding
  /-- The immutable reservation and launch binding. -/
  mode : Mode := .ordinary
  /-- Present only for a dedicated managed realization roster. -/
  policy : Option RegistrationAdmission.ManagedPolicy
  /-- Optional pinned invocation range on the trigger source registry. -/
  allocation : Option JobsetRunRegistry.Assignment := none

/-- The logical identity serialized into the cursor row and every marker. -/
public structure Identity where
  /-- Versioned stream discriminator. -/
  stream : String
  /-- Reservation history. -/
  ledger : String
  /-- Exact named pool binding in hexadecimal. -/
  pool : String
  /-- Evaluation sources in traversal order. -/
  evaluations : Array String
  /-- Inclusive interval of the final realization source. -/
  realizations : UInt64 × UInt64
  /-- Authorized invocation history. -/
  evaluationOrigin : String
  /-- Authorized selection history. -/
  realizationOrigin : String
  /-- Authorized ledger activation, if any. -/
  activation : Option String
  /-- Whether the source required this activation at startup. -/
  pinned : Bool
  /-- Omission preserves the original serialized scope and journal name. -/
  policy? : Option RegistrationAdmission.ManagedPolicy
  deriving FromJson, ToJson, DecidableEq

private def Scope.poolBinding (s : Scope) :=
  (HeldPage.window s.pin s.pool s.limits 0 0 s.mode).binding

/-- Bind the same order as the common registration reader. -/
public def Scope.identity (s : Scope) : Identity :=
  let auth := s.binding.expected
  let stream := if s.policy.isSome then "managed-realization-v2" else "registration-v1"
  ⟨stream, s.pin.identity, Sql.encodeBlob s.poolBinding, s.scopes.qsort (· < ·),
   (firstRealization, lastRealization), auth.origin.evaluation, auth.origin.realization,
   auth.activation, s.binding.pinned, s.policy⟩

/-- Full key bytes. The database digest alone never identifies a roster. -/
public def Scope.key (s : Scope) := (toJson s.identity).compress.toUTF8

private def decodeIdentity (bytes : ByteArray) : Except String Identity := do
  let some text := String.fromUTF8? bytes | throw "invalid registration scope"
  fromJson? (← Json.parse text)

/-- Require a canonical round trip and a duplicate-free roster. -/
public def Scope.valid (s : Scope) : Bool :=
  s.policy.all (fun p => s.mode == .managedWarm && s.scopes.isEmpty && p.valid) &&
    s.scopes.toList.eraseDups.length == s.scopes.size && s.identity.evaluations.size == s.scopes.size &&
    decide ((decodeIdentity s.key).toOption = some s.identity)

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

private def inRole (evaluation : Bool) (key : UInt64) : Bool :=
  key == 0 || (isEvaluationRequest key == evaluation)

/-- Validate all saved positions, including sources not active this turn.
This new table has no legacy markers without cuts. -/
public def decode (s : Scope) (text : String) : Except String PagePosition := do
  let position : PagePosition ← fromJson? (← Json.parse text)
  let some cuts := position.through | throw "missing registration cuts"
  let width := s.scopes.size + 1
  unless (toJson position).compress == text && position.after.size == width &&
      cuts.size == width && position.nextSource < width &&
      (List.range width).all (fun i =>
        let evaluation := decide (i < s.scopes.size)
        inRole evaluation position.after[i]! && inRole evaluation cuts[i]! &&
        position.after[i]! ≤ cuts[i]!) do throw "invalid registration scan position"
  return position

/-- The stored envelope retains the scope even for equal-width rosters. -/
public def envelope (s : Scope) (text : String) :=
  (toJson (Sql.encodeBlob s.key, text)).compress

/-- Remove the envelope only after comparing its scope against the
configured key and checking the shape of the entire position. -/
public def unpack (s : Scope) (stored : String) : Except String String := do
  let (_, text) : String × String ← fromJson? (← Json.parse stored)
  unless envelope s text == stored do throw "crossed registration marker"
  let _ ← decode s text
  return text

/-- Only the registration stream uses this marker codec. -/
public def Scope.cursor (s : Scope) : PostgresCursor.Scope :=
  ⟨.registration, s.pin, s.poolBinding, s.key, s.valid, fun m => discard (unpack s m)⟩

/-- Explicit setup on the original ledger. Reopening never installs a row. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  PostgresCursor.provision tx .registration #[s.cursor]

/-- Wrap the generic planner marker and recheck the binding before the
revision comparison. The caller must supply the actual considered prefix. -/
public def advance (s : Scope) (saved : WindowCursor) (next : String) : IO Bool := do
  s.binding.verify
  saved.advance (envelope s next)

/-- Preserve the exact revision closure while exposing the common marker
to the scheduler. -/
public def observe (tx : Tx) (s : Scope) : IO WindowCursor := do
  let saved ← PostgresCursor.observe tx s.cursor
  let after ← IO.ofExcept (saved.after.mapM (unpack s))
  return ⟨after, advance s saved, true⟩

/-- One bounded turn using the original ledger, binding, roster and limits.
The supplied reader must guard the source histories in each transaction. -/
public def page (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat) : IO RegistrationPage :=
  PostgresRegistration.page read s.binding s.limits s.scopes limit (observe tx s) s.allocation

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
  unfold observe at ok
  obtain ⟨saved, _, read, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨after, _, checked, done⟩ := EST.bind_ok.mp ok
  obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp checked
  cases done
  obtain ⟨sql, reply, revision, formed, sent, decoded, bound⟩ := PostgresCursor.observed read
  exact ⟨sql, reply, revision, saved, formed, sent, decoded, parsed, bound, rfl⟩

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
  unfold advance at result
  obtain ⟨⟨⟩, y, valid, moved⟩ := EST.bind_ok.mp result
  obtain ⟨source, x, seen, allowed, authorized⟩ := RegistrationBinding.verified valid
  rw [bound] at moved
  obtain ⟨sql, update, ack⟩ := PostgresCursor.advanced moved
  exact ⟨query, response, revision, saved.after, source, x, y, sql, formed, sent, decoded,
    seen, allowed, authorized, update, ack⟩

end Hydra.Controller.DurableQueue.PostgresRegistration.Cursor
