module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled

/-! Cyclic discovery for single and grouped installed evaluation transfers. The
cursor records an attempted visit, never a grant, release or transfer. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster

open Hydra.Evaluator DurableQueue
open Lean (toJson fromJson? Json)

/-- Roles and immutable policy of one supervised traversal, parameterized by
whether the installed evaluation transfer targets a single worker (`false`) or
an ordered group (`true`). -/
public structure TransferConfig (grouped : Bool) where
  /-- Installed evaluator and managed destination. -/
  link : ManagedWarm.Transfer grouped
  /-- Exact encoded project and jobset. -/
  scope : String
  /-- Accepted evaluator enrollment. -/
  placement : EvaluationEnrollment.Placement
  /-- Whether a direct successful command proves quiescence. -/
  trustDirectSuccess : Bool

/-- Single-worker supervised traversal configuration with optional successor
authority policy. -/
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
  previously accepted tickets. -/
  successor : Option (JournalAuthority.Id × Bool) := none

/-- Keep the original scope, both ledger and registration identities, worker
audience and report policy, even when the caller or client endpoint changes. -/
private def key (c : Config) :=
  let policy := Sql.encodeBlob (ScheduledObservation.policyBytes c.link)
  match c.successor with
  | none => (toJson ("scheduled-trigger-v1", c.scope, policy, c.placement, c.trustDirectSuccess)).compress
  | some (target, repair) =>
    (toJson ("scheduled-trigger-v2", c.scope, policy, c.placement, c.trustDirectSuccess, target.val, repair)).compress

/-- Check both protected histories and the original report policy. -/
public def verify (c : Config) : IO Unit := do
  discard <| IO.ofExcept (JournalAuthority.parse c.link.rule.authority)
  if c.successor.any (fun pair => pair.1.val == c.link.rule.authority) then
    throw (IO.userError "expected a distinct successor authority")
  ScheduledObservation.verifyTransfer c.link

private structure Traversal where
  evaluator : ManagedWarm.Ledger
  scope : String
  key : String
  verify : IO Unit

private def traversal (c : Config) : Traversal := ⟨c.link.evaluator, c.scope, key c, verify c⟩

/-- Include the complete cursor identity in each saved position. -/
private def Traversal.marker (c : Traversal) (position : UInt64 × UInt64) :=
  (toJson (c.key, position)).compress

private def Traversal.decode (c : Traversal) (text : String) : Except String (UInt64 × UInt64) := do
  let (_, p) : String × UInt64 × UInt64 ← fromJson? (← Json.parse text)
  unless c.marker p == text && 0 < p.1 && p.1 ≤ p.2 && p.2 ≤ lastEvaluation do
    throw "invalid scheduled trigger cursor"
  return p

/-- Original trigger stream and validated ledger scope for one installation. -/
private def Traversal.cursor (c : Traversal) : PostgresCursor.Scope :=
  let e := c.evaluator
  let s := PostgresAdmission.Identity.scope e.source e.writer e.config
  ⟨.trigger, e.config.pin, s.cursor.binding, c.key.toUTF8,
   s.valid && e.config.scopes == #[c.scope], fun m => discard (c.decode m)⟩

/-- Include the complete cursor identity in each saved position. -/
public def marker (c : Config) (position : UInt64 × UInt64) := (traversal c).marker position
/-- Original trigger stream and validated ledger scope for one installation. -/
public def cursor (c : Config) : PostgresCursor.Scope := (traversal c).cursor
/-- Install once with operator authority. Neither a read nor a failed
comparison provisions or resets this independent ledger table. -/
public def install (c : Config) : IO Unit := do verify c; PostgresCursor.provision c.link.evaluator.writer .trigger #[cursor c]

local notation "Entry" => ByteArray × JobsetRunRegistry.Run ByteArray ByteArray

/-- Take exactly one original row in the suffix through the saved cut. -/
public def select (after through : UInt64) (rows : Array Entry) : Except String Entry := do
  let #[row] ← boundedRegistrations (·.2.attempt.invocation) 1 lastEvaluation after through 1 rows
    | throw "missing scheduled trigger below retained cut"
  return row

/-- The observed revision, high-water mark and exact full row. -/
public structure Turn where
  /-- Observation and its revision comparison. -/
  saved : WindowCursor
  /-- Inclusive final invocation in the current traversal. -/
  through : UInt64
  /-- Original registration selected for this visit. -/
  trigger : Scheduled.Trigger

/-- Read an upper key at a round boundary and preserve an unfinished cut. -/
private def Traversal.interval (c : Traversal) (saved : WindowCursor)
    (source : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray) : IO (UInt64 × UInt64) := do
  let (previous, retained) ← match saved.after with | none => pure (0, 0) | some raw => IO.ofExcept (c.decode raw)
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
private def Traversal.next (c : Traversal) : IO (Option Turn) := do
  c.verify
  let e := c.evaluator
  let saved ← PostgresCursor.observe e.writer c.cursor
  let (after, through) ← c.interval saved (← Scheduled.registry e)
  if through == 0 then return none
  let (least, rows) ← PostgresJobsetRunRegistry.firstThroughUsing
    (PostgresAdmission.Identity.read e.source e.config) c.scope.toUTF8 after through e.config.allocation
  let (token, run) ← IO.ofExcept (select after through rows)
  unless run.attempt.invocation = least do throw (IO.userError "skipped scheduled registration")
  return some ⟨saved, through, c.scope, token, run⟩

/-- Read an upper key at a round boundary and preserve an unfinished cut. -/
public def interval (c : Config) (saved : WindowCursor)
    (source : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray) :
    IO (UInt64 × UInt64) := (traversal c).interval saved source
/-- Select one row in the authenticated jobset's protected window. -/
public def next (c : Config) : IO (Option Turn) := (traversal c).next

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
private def Traversal.attempt (c : Traversal) (turn : Turn) (visit : ByteArray → IO Bool) : IO Result := do
  let t := turn.trigger
  let _ ← Scheduled.lookup c.evaluator t
  let outcome ← (visit t.token).toBaseIO
  c.verify
  let _ ← Scheduled.lookup c.evaluator t
  let n := t.run.attempt.invocation
  return ⟨n, outcome, ← turn.saved.advance (c.marker (n, turn.through))⟩

/-- Attempt the single row selected from this scope, if any. Supply the
exact reconciler for this same configuration and protected history. -/
private def Traversal.runOnce (c : Traversal) (visit : ByteArray → IO Bool) : IO (Option Result) := do
  let some turn ← c.next | return none
  return some (← c.attempt turn visit)

/-- Run the supplied reconciler once on the next original token. -/
public def runOnce (c : Config) (visit : ByteArray → IO Bool) : IO (Option Result) := (traversal c).runOnce visit

namespace Group

/-- Poll one scheduled evaluator with a fixed ordered group of managed offers.
This cursor has no successor journal or replacement policy. -/
public abbrev Config := TransferConfig true

/-- Check both histories, the shared fleet and the complete ordered rule
before reading even an empty roster and again before advancing. -/
public def verify (c : Config) : IO Unit := do
  discard <| IO.ofExcept (JournalAuthority.parse c.link.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.placement))
  unless c.link.evaluator.config.scopes == #[c.scope] do throw (IO.userError "changed grouped trigger scope")
  ScheduledObservation.verifyGroup c.link

private def traversal (c : Config) : Traversal :=
  let policy := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes c.link)
  ⟨c.link.evaluator, c.scope, (toJson ("scheduled-trigger-group-v1", c.scope, policy, c.placement, c.trustDirectSuccess)).compress, verify c⟩

/-- Retain the group identity with the last attempted invocation and cut. -/
public def marker (c : Config) (position : UInt64 × UInt64) := (traversal c).marker position
/-- A group uses a distinct cursor identity from either single-worker mode. -/
public def cursor (c : Config) : PostgresCursor.Scope := (traversal c).cursor
/-- Provision once. Replacement pollers must reopen the original cursor. -/
public def install (c : Config) : IO Unit := do verify c; PostgresCursor.provision c.link.evaluator.writer .trigger #[cursor c]
/-- Select the least remaining registration through the retained cut. -/
public def next (c : Config) : IO (Option Turn) := (traversal c).next
/-- Attempt one token with this group's reconciler. A competing cursor
advance does not undo the callback or establish its transfer outcome. -/
public def runOnce (c : Config) (visit : ByteArray → IO Bool) : IO (Option Result) := (traversal c).runOnce visit

end Group
end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster
