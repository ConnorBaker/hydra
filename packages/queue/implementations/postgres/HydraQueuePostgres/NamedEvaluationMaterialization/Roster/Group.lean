module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Group

open Hydra.Evaluator DurableQueue
open Lean (toJson)

/-- Poll one scheduled evaluator with a fixed ordered group of managed offers.
This cursor has no successor journal or replacement policy. -/
public structure Config where
  /-- Installed evaluator and dedicated managed fleet. -/
  link : ManagedWarm.GroupLink
  /-- Encoded project and jobset. -/
  scope : String
  /-- Original evaluator enrollment. -/
  placement : EvaluationEnrollment.Placement
  /-- Whether a direct successful command proves quiescence. -/
  trustDirectSuccess : Bool

/-- Check both histories, the shared fleet and the complete ordered rule
before reading even an empty roster and again before advancing. -/
public def verify (c : Config) : IO Unit := do
  discard <| IO.ofExcept (JournalAuthority.parse c.link.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.placement))
  unless c.link.evaluator.config.scopes == #[c.scope] do
    throw (IO.userError "changed grouped trigger scope")
  ScheduledObservation.verifyGroup c.link

private def traversal (c : Config) : Traversal :=
  let policy := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes c.link)
  let key := (toJson ("scheduled-trigger-group-v1", c.scope, policy, c.placement,
    c.trustDirectSuccess)).compress
  ⟨c.link.evaluator, c.scope, key, verify c⟩

/-- Retain the group identity with the last attempted invocation and cut. -/
public def marker (c : Config) (position : UInt64 × UInt64) := (traversal c).marker position

/-- A group uses a distinct cursor identity from either single-worker mode. -/
public def cursor (c : Config) : PostgresCursor.Scope := (traversal c).cursor

/-- Provision once. Replacement pollers must reopen the original cursor. -/
public def install (c : Config) : IO Unit := do
  verify c
  PostgresCursor.provision c.link.evaluator.writer .trigger #[cursor c]

/-- Select the least remaining registration through the retained cut. -/
public def next (c : Config) : IO (Option Turn) := (traversal c).next

/-- Attempt one token with this group's reconciler. A competing cursor
advance does not undo the callback or establish its transfer outcome. -/
public def runOnce (c : Config) (visit : ByteArray → IO Bool) :
    IO (Option Result) := (traversal c).runOnce visit

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Group
