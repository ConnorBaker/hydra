module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer
import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.Cursor
import HydraSqlApi.Contention

/-! Single-route and grouped opt-in roster polling for successor reconciliation. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork
open NamedEvaluationMaterialization.Successor
open ResourceReservedPostgres (table)

/-- Outcomes of one opt-in roster callback. -/
public abbrev Poll := NamedEvaluationMaterialization.Successor.PollResult Visit

/-- Test ticket presence for the original parent, rejecting an orphan
delivery. A positive answer still requires full decoding at repair. -/
public def ticket (l : ManagedWarm.Transfer grouped) (enabled : Bool) (r : Receipt) : IO Bool := do
  if !enabled then return false
  let answer ← Selection.ticketState l r.original.call.key
  match answer with
  | "accepted" => return true
  | "absent" => return false
  | _ => throw (IO.userError "invalid successor ticket observation")

/-- Check a live discovery before asking for selection. The provider
rechecks assignment one and the frozen prefix before accepting a row. -/
public def selectGroup (l : ManagedWarm.GroupLink) (render : Render) {id : JournalAuthority.Id}
    (route : Protected ε id) (d : Discovery)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  unless d.canSelect do throw (IO.userError "inactive grouped successor")
  Selection.acceptGroup l render d.intent route ⟨d.receipt.successor, 1⟩ mkRender

/-- Route one registered token using the authority and repair policy pinned
in this roster. Never create an evaluator grant or accept a new selection.
When `settle` is supplied, also settles a delivered assignment-1 successor
and attempts optional journal-quiescent predecessor retirement. -/
public def poll (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray)
    (settle : Option (ExecutionDecoder × (Seal → IO Bool)) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Poll := do
  let some (target, repair) := c.successor | throw (IO.userError "missing successor policy")
  unless target = id ∧ route.claimant = c.placement.claimant do throw (IO.userError "crossed successor route")
  let ops : NamedEvaluationMaterialization.Successor.PollOps IO Discovery Visit := {
    discover := discover c.link c.scope c.placement original id token
    ticket := fun d => ticket c.link repair d.receipt
    repair := fun d => do
      discard <| Selection.repair c.link render d.intent id route.claimant
      if let some (decode, quiescent) := settle then
        let e := c.link.evaluator
        let cfg := e.config
        let store ← ResourceReservedPostgres.reopen c.link.tx cfg.pool cfg.limits cfg.pin.identity
        let view ← ResourceReservedPostgres.Decision.read c.link.tx cfg.pin cfg.pool cfg.limits d.receipt.successor
        if view.entry == .pending (some 1) then
          match ← NamedCapacity.settle decode store (.bound route) d.receipt.successor quiescent with
          | .ok _ => pure ()
          | .error err =>
            throw (IO.userError s!"successor settlement refused: {formatWorkError err}")
        else if view.winner.any (fun w => w.row.assignment == 1 && w.held) then
          discard <| store.authority.release d.receipt.successor.key 1
        Reconcile.syncGroupBudget c.link groupBudget groupService
    active := Discovery.active
    visit := fun d => visitScheduled c.link c.scope c.placement original route d.request }
  NamedEvaluationMaterialization.Successor.pollM ops

namespace GroupPoll

/-- Immutable roster policy. Listener addresses can move independently. -/
public structure Config where
  /-- The installed registration and ordered group. -/
  group : Roster.Group.Config
  /-- The sole replacement journal on this traversal. -/
  target : JournalAuthority.Id
  /-- Probe the original Start route even after a successful open read.
  A refusal can trigger automatic reservation on an eligible prefix. -/
  autoRoute : Bool := false
  /-- Automatically settle a delivered assignment-1 successor once it seals
  and is quiescent, independently of assignment-0 predecessor retirement. -/
  autoSettle : Bool := false

private def verify (c : Config) : IO Unit := do
  Roster.Group.verify c.group
  let l := c.group.link
  unless JournalAuthority.valid c.target.val && c.target.val != l.rule.authority do
    throw (IO.userError "expected a distinct protected replacement journal")
  Hydra.Sql.checkReply l.tx s!"SELECT 'ready' WHERE NOT EXISTS (
    SELECT s.evidence, t.ticket, d.child FROM {table}.report_successors s
    JOIN {table}.successor_selection t USING (request_id, generation)
    JOIN {table}.successor_delivery d USING (request_id, generation) WHERE false)"
    "ready" "missing grouped successor histories" true

private def traversal (c : Config) : Roster.Traversal :=
  let g := c.group
  let policy := Sql.encodeBlob (ScheduledObservation.groupPolicyBytes g.link)
  let key := (Lean.toJson ("scheduled-trigger-group-v2", g.scope, policy, g.placement,
    g.trustDirectSuccess, c.target.val, "select-group")).compress
  Roster.representation.2 ⟨g.link.evaluator, g.scope, key, verify c⟩

/-- Only fresh installation creates the group successor cursor. -/
public def install (c : Config) : IO Unit := (traversal c).install

/-- Verify the exact installed policy before entering a polling loop. -/
public def reopen (c : Config) : IO Unit := (traversal c).reopen

private def isOriginalUnreachable (err : IO.Error) : Bool :=
  let lower := err.toString.map Char.toLower
  !Hydra.Sql.hasSqlBackendMarker err.toString && (
    Hydra.Sql.isTransientTransportError err ||
    lower.contains "failed managed report lookup" ||
    lower.contains "could not obtain the original evaluator start observation" ||
    lower.contains "could not observe the exact granted evaluator terminal" ||
    lower.contains "evaluator transport" ||
    lower.contains "unavailable" ||
    lower.contains "eof")

private def originals (l : ManagedWarm.GroupLink) {id : JournalAuthority.Id}
    (route : Protected ε id) (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (autoRoute : Bool) (sawUnreachable : IO.Ref Bool) : IO Unit := do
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
    try
      -- A draining listener can still serve the prefix but refuse the exact Start.
      NamedEvaluationConsumer.Postgres.visitWithPolicy e.source e.writer c routes decode quiescent store row
        .legacy (probeBoundOpen := autoRoute)
    catch err =>
      if isOriginalUnreachable err then sawUnreachable.set true
      throw err) verify true

/-- Visit one token from the authenticated window. Only `autoRoute` can
reserve on an original route failure, including a Start refusal. An accepted
selection can be recovered with both producers offline, even after a terminal
decision. With `autoSettle` disabled, repair leaves both holds alone. -/
public def runOnce (c : Config) (render : Render) {original target : JournalAuthority.Id}
    (source : Protected ε original) (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO (Option Roster.Result) := do
  let (g, l) := (c.group, c.group.link)
  unless original.val == l.rule.authority && target == c.target &&
      source.claimant == g.placement.claimant && replacement.claimant == g.placement.claimant do
    throw (IO.userError "crossed grouped evaluator route")
  (traversal c).runOnce fun token => do
    let sawUnreachable ← IO.mkRef false
    let afterDelivery {b : Bool} : Reconciliation.FollowUp Discovery b → IO Unit := fun
        | .settle =>
          discard <| Settlement.settleSuccessorGroup l render g.scope g.placement
            (original := original) (target := target) replacement decode quiescent token mkRender
            groupBudget groupService
        | .mirror d => do
          -- Repairing delivery is not permission to settle an evaluator. Only
          -- mirror holds already changed by a separate settlement operation.
          let cfg := l.evaluator.config
          let view ← ResourceReservedPostgres.Decision.read l.tx cfg.pin cfg.pool cfg.limits d.receipt.successor
          if let .terminal 1 _ := view.entry then
            Reconcile.syncGroupBudget l groupBudget groupService
    let actions : Reconciliation.Ops IO Discovery c.autoSettle := {
      discover := discover l g.scope g.placement original target token mkRender
      selected := fun d => ticket l true d.receipt
      active := Discovery.canSelect
      accept := fun d => selectGroup l render replacement d mkRender
      repair := fun d => discard <| Selection.repairGroup l render d.intent target replacement.claimant mkRender
      afterDelivery := afterDelivery }
    let runReconcile := Reconciliation.poll actions <| Reconcile.visitOriginal l render g.scope token g.placement source
      (originals l source decode quiescent c.autoRoute sawUnreachable) mkRender groupBudget groupService
    if !c.autoRoute then runReconcile
    else try runReconcile catch originalErr =>
      let unreachable := isOriginalUnreachable originalErr || (← sawUnreachable.get)
      unless unreachable do throw originalErr
      match ← AutoRoute.reserveInFlight l g.scope g.placement original replacement token groupBudget groupService mkRender with
      | .ineligible => throw originalErr
      | .existing _ | .reserved _ => runReconcile

end GroupPoll
end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
