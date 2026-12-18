module

public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer
import all HydraCompletionPostgres.ResourceReserved

/-! Opt-in traversal for previously authorized transfers. Successor
dispatch belongs to the original trigger, outside ordinary held visits. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork
open NamedEvaluationMaterialization.Successor

/-- Immutable roster policy. Listener addresses can move independently. -/
public structure Config where
  /-- The installed registration and ordered group. -/
  group : Roster.Group.Config
  /-- The sole replacement journal on this traversal. -/
  target : JournalAuthority.Id
  /-- Automatically reserve an in-flight assignment-1 successor when the
  original evaluator is unreachable after committing prefix reports. -/
  autoRoute : Bool := false

private def verify (c : Config) : IO Unit := do
  Roster.Group.verify c.group
  let l := c.group.link
  unless JournalAuthority.valid c.target.val && c.target.val != l.rule.authority do
    throw (IO.userError "expected a distinct protected replacement journal")
  -- Resolve all three relations even on an empty roster. Foreign keys
  -- tie delivery to selection and selection to a retained transfer.
  let answer ← l.tx "SELECT 'ready' WHERE NOT EXISTS (
    SELECT s.evidence, t.ticket, d.child FROM hydra_resource_reserved.report_successors s
    JOIN hydra_resource_reserved.successor_selection t USING (request_id, generation)
    JOIN hydra_resource_reserved.successor_delivery d USING (request_id, generation)
    WHERE false)" true
  unless answer == "ready" do throw (IO.userError "missing grouped successor histories")

private def traversal (c : Config) : Roster.Traversal :=
  let g := c.group
  let policy := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes g.link)
  let key := (Lean.toJson ("scheduled-trigger-group-v2", g.scope, policy, g.placement,
    g.trustDirectSuccess, c.target.val, "select-group")).compress
  ⟨g.link.evaluator, g.scope, key, verify c⟩

/-- Only fresh installation creates this cursor. Never reset an existing roster. -/
public def install (c : Config) : IO Unit := do
  verify c
  PostgresCursor.provision c.group.link.evaluator.writer .trigger #[(traversal c).cursor]

/-- Verify the exact installed policy before entering a polling loop. -/
public def reopen (c : Config) : IO Unit := do
  verify c
  discard <| PostgresCursor.observe c.group.link.evaluator.writer (traversal c).cursor

-- Both holds for a transferred trigger may share a page with unrelated
-- ordinary work. Skip assignment one and its superseded predecessor.
private def originals (l : ManagedWarm.GroupLink) {id : JournalAuthority.Id}
    (route : Protected ε id) (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Unit := do
  let e := l.evaluator
  let c := e.config
  let routes := #[Endpoint.bound route]
  let verify := (PostgresAdmission.Identity.scope e.source e.writer c).binding.verify
  verify
  let tx := NamedEvaluationConsumer.Postgres.guarded e.source e.writer c
  let held ← HeldRound.Postgres.Cursor.openSource tx
    ⟨NamedEvaluationConsumer.Postgres.role routes, c.pin, c.pool, c.limits, .ordinary⟩ 8
  let store ← ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity
  HeldRound.run held (fun row => do
    if row.assignment == 1 then return
    unless row.assignment == 0 do throw (IO.userError "unsupported grouped evaluator assignment")
    if (← hint l row.call).isSome then return
    NamedEvaluationConsumer.Postgres.visit e.source e.writer c routes decode quiescent store row) verify true

/-- Visit one token from the authenticated window. No replacement is
reserved here. An accepted selection can be recovered with both producers
offline, including after an intervening terminal decision. -/
public def runOnce (c : Config) (render : Render) {original target : JournalAuthority.Id}
    (source : Protected ε original) (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO (Option Roster.Result) := do
  let g := c.group
  let l := g.link
  unless original.val == l.rule.authority && target == c.target &&
      source.claimant == g.placement.claimant && replacement.claimant == g.placement.claimant do
    throw (IO.userError "crossed grouped evaluator route")
  (traversal c).runOnce fun token =>
    let runReconcile := Reconciliation.run {
      discover := discover l g.scope g.placement original target token
      ordinary := Reconcile.visitGroupUsing l render g.scope token g.placement source
        (originals l source decode quiescent)
      selected := fun d => ticket l true d.receipt
      active := Discovery.active
      accept := selectGroup l render replacement
      repair := fun d => discard <| Selection.repairGroup l render d.intent target replacement.claimant }
    if !c.autoRoute then runReconcile
    else do
      try runReconcile
      catch originalErr =>
        match ← AutoRoute.reserveInFlight l g.scope g.placement original replacement token with
        | .ineligible => throw originalErr
        | .existing _ | .reserved _ => runReconcile

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll
