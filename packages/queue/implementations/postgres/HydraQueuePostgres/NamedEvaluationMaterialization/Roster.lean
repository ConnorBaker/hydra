module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Cyclic discovery for a single installed evaluation transfer. The
cursor records an attempted visit, never a grant, release or transfer. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open Hydra.Evaluator DurableQueue
open Lean (toJson fromJson? Json)

/-- Roles and immutable policy of one supervised traversal. -/
public structure Config where
  /-- Installed evaluator and managed destination. -/
  link : ManagedWarm.Link
  /-- Exact encoded project and jobset. -/
  scope : String
  /-- Accepted evaluator enrollment. -/
  placement : EvaluationEnrollment.Placement
  /-- Whether a direct successful command proves quiescence. -/
  trustDirectSuccess : Bool
  /-- When enabled, pin the replacement authority and permission to repair
  previously accepted tickets. The transport address may change. -/
  successor : Option (JournalAuthority.Id × Bool) := none

/-- Keep the original scope, both ledger and registration identities, worker
audience and report policy, even when the caller or client endpoint changes. -/
private def key (c : Config) :=
  let policy := Sql.encodeBlob (ScheduledObservation.policyBytes c.link)
  match c.successor with
  | none => (toJson ("scheduled-trigger-v1", c.scope, policy, c.placement, c.trustDirectSuccess)).compress
  | some (target, repair) =>
    (toJson ("scheduled-trigger-v2", c.scope, policy, c.placement,
      c.trustDirectSuccess, target.val, repair)).compress

/-- Include the complete cursor identity in each saved position. -/
public def marker (c : Config) (position : UInt64 × UInt64) :=
  (toJson (key c, position)).compress

private def decode (c : Config) (text : String) : Except String (UInt64 × UInt64) := do
  let (_, p) : String × UInt64 × UInt64 ← fromJson? (← Json.parse text)
  unless marker c p == text && 0 < p.1 && p.1 ≤ p.2 && p.2 ≤ lastEvaluation do
    throw "invalid scheduled trigger cursor"
  return p

/-- Original trigger stream and validated ledger scope for one installation. -/
public def cursor (c : Config) : PostgresCursor.Scope :=
  let e := c.link.evaluator
  let s := PostgresAdmission.Identity.scope e.source e.writer e.config
  ⟨.trigger, e.config.pin, s.cursor.binding, (key c).toUTF8,
   s.valid && e.config.scopes == #[c.scope], fun m => discard (decode c m)⟩

/-- Check both protected histories and the original report policy. -/
public def verify (c : Config) : IO Unit := do
  discard <| IO.ofExcept (JournalAuthority.parse c.link.rule.authority)
  if c.successor.any (fun pair => pair.1.val == c.link.rule.authority) then
    throw (IO.userError "expected a distinct successor authority")
  ScheduledObservation.verifyTransfer c.link

/-- Install once with operator authority. Neither a read nor a failed
comparison provisions or resets this independent ledger table. -/
public def install (c : Config) : IO Unit := do
  verify c
  PostgresCursor.provision c.link.evaluator.writer .trigger #[cursor c]

local notation "Entry" => ByteArray × JobsetRunRegistry.Run ByteArray ByteArray

/-- Take exactly one original row in the suffix through the saved cut. -/
public def select (after through : UInt64) (rows : Array Entry) : Except String Entry := do
  let #[row] ← boundedRegistrations (·.2.attempt.invocation) 1 lastEvaluation after through 1 rows
    | throw "missing scheduled trigger below retained cut"
  return row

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

/-- The observed revision, high-water mark and exact full row. -/
public structure Turn where
  /-- Observation and its revision comparison. -/
  saved : WindowCursor
  /-- Inclusive final invocation in the current traversal. -/
  through : UInt64
  /-- Original registration selected for this visit. -/
  trigger : Scheduled.Trigger

/-- Read an upper key at a round boundary and preserve an unfinished cut. -/
public def interval (c : Config) (saved : WindowCursor)
    (source : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray) :
    IO (UInt64 × UInt64) := do
  let (previous, retained) ← match saved.after with
    | none => pure (0, 0)
    | some raw => IO.ofExcept (decode c raw)
  let latest ← if freshCut previous retained then do
      match ← source.latest c.scope.toUTF8 with
      | none => pure 0
      | some (_, run) =>
        if run.attempt.invocation == 0 then throw (IO.userError "zero scheduled invocation")
        pure run.attempt.invocation
    else pure 0
  let (after, through) := registrationBounds previous retained latest
  if previous > through then throw (IO.userError "scheduled history regressed")
  return (after, through)

/-- Never move an unfinished cut. Refresh it only on first use or after
the last key, rejecting regression even at the wrap. -/
public def next (c : Config) : IO (Option Turn) := do
  verify c
  let e := c.link.evaluator
  let saved ← PostgresCursor.observe e.writer (cursor c)
  let source ← Scheduled.registry e
  let (after, through) ← interval c saved source
  if through == 0 then return none
  let (least, rows) ← PostgresJobsetRunRegistry.firstThroughUsing
    (PostgresAdmission.Identity.read e.source e.config) c.scope.toUTF8 after through
  let (token, run) ← IO.ofExcept (select after through rows)
  unless run.attempt.invocation = least do throw (IO.userError "skipped scheduled registration")
  return some ⟨saved, through, c.scope, token, run⟩

/-- A lost comparison does not erase the visit or certify its effects. -/
public structure Result where
  /-- Invocation whose visit returned or raised an error. -/
  invocation : UInt64
  /-- Returned transfer observation or original visit failure. -/
  outcome : Except IO.Error Bool
  /-- True only when this cursor comparison won. -/
  advanced : Bool

/-- Keep per-trigger failures visible and give the next trigger a turn.
Failures to authenticate the page, policy or point read do not advance it. -/
private def attempt (c : Config) (turn : Turn)
    (visit : ByteArray → IO Bool) : IO Result := do
  let t := turn.trigger
  let _ ← Scheduled.lookup c.link.evaluator t
  let outcome ← (visit t.token).toBaseIO
  verify c
  let _ ← Scheduled.lookup c.link.evaluator t
  let n := t.run.attempt.invocation
  let advanced ← turn.saved.advance (marker c (n, turn.through))
  return ⟨n, outcome, advanced⟩

/-- Attempt the single row selected from this scope, if any. Supply the
exact reconciler for this same configuration and protected history. -/
public def runOnce (c : Config) (visit : ByteArray → IO Bool) :
    IO (Option Result) := do
  let some turn ← next c | return none
  return some (← attempt c turn visit)

local notation "Token" => ST.Internal.Void IO.RealWorld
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
        c.scope.toUTF8 after turn.through d =
          .ok (turn.trigger.run.attempt.invocation, rows) t ∧
      turn.trigger.scope = c.scope ∧
      (turn.trigger.token, turn.trigger.run) ∈ rows ∧
      after < turn.trigger.run.attempt.invocation ∧
      turn.trigger.run.attempt.invocation ≤ turn.through := by
  unfold next at ok
  obtain ⟨⟨⟩, _, verified, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, saved, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨_, _⟩, _, bounds, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨⟨least, rows⟩, _, page, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨_, _⟩, _, selectedRow, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨row, rfl⟩ := PostgresCursor.ofExcept_ok.mp selectedRow
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  rw [← same] at page
  exact ⟨_, _, _, _, _, _, _, verified, saved, opened, bounds, page, rfl, selected row⟩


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
  unfold runOnce at ok
  obtain ⟨_ | turn, _, seen, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  obtain ⟨_, _, tried, ok⟩ := EST.bind_ok.mp ok
  cases ok
  unfold attempt at tried
  obtain ⟨_, _, pre, tried⟩ := EST.bind_ok.mp tried
  obtain ⟨first, _⟩ := Scheduled.lookedUp pre
  subst_vars
  obtain ⟨_, _, invoked, tried⟩ := EST.bind_ok.mp tried
  obtain ⟨⟨⟩, _, checked, tried⟩ := EST.bind_ok.mp tried
  obtain ⟨_, _, post, tried⟩ := EST.bind_ok.mp tried
  obtain ⟨last, _⟩ := Scheduled.lookedUp post
  subst_vars
  obtain ⟨_, _, compared, tried⟩ := EST.bind_ok.mp tried
  cases tried
  refine ⟨turn, _, _, _, _, _, seen, pre, ?_, checked, post, rfl, compared⟩
  change EST.Out.ok ((visit turn.trigger.token).toBaseIO _).val
    ((visit turn.trigger.token).toBaseIO _).state = _ at invoked
  unfold EIO.toBaseIO at invoked
  split at invoked <;> cases invoked <;> assumption

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
