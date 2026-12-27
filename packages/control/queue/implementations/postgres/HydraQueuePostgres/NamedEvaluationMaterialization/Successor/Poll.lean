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
  let parent := PostgresSql.parentKey r.original.call.key
  let answer ← l.tx s!"SELECT CASE
    WHEN EXISTS (SELECT FROM {table}.successor_selection WHERE {parent}) THEN 'accepted'
    WHEN EXISTS (SELECT FROM {table}.successor_delivery WHERE {parent}) THEN 'orphan'
    ELSE 'absent' END" true
  match answer with
  | "accepted" => return true
  | "absent" => return false
  | _ => throw (IO.userError "invalid successor ticket observation")

/-- Check a live discovery before asking for selection. The provider
rechecks assignment one and the frozen prefix before accepting a row. -/
public def selectGroup (l : ManagedWarm.GroupLink) (render : Render) {id : JournalAuthority.Id}
    (route : Protected ε id) (d : Discovery) : IO Bool := do
  unless d.canSelect do throw (IO.userError "inactive grouped successor")
  Selection.acceptGroup l render d.intent route ⟨d.receipt.successor, 1⟩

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
        if groupBudget.isSome then
          let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
          discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
            (fun sql _ => e.writer sql true) cfg.pin.identity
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
  /-- Automatically reserve an in-flight assignment-1 successor when the
  original evaluator is unreachable after committing prefix reports. -/
  autoRoute : Bool := false
  /-- Automatically settle a delivered assignment-1 successor once it seals
  and is quiescent, independently of assignment-0 predecessor retirement. -/
  autoSettle : Bool := false

private def verify (c : Config) : IO Unit := do
  Roster.Group.verify c.group
  let l := c.group.link
  unless JournalAuthority.valid c.target.val && c.target.val != l.rule.authority do
    throw (IO.userError "expected a distinct protected replacement journal")
  PostgresSql.checkReply l.tx s!"SELECT 'ready' WHERE NOT EXISTS (
    SELECT s.evidence, t.ticket, d.child FROM {table}.report_successors s
    JOIN {table}.successor_selection t USING (request_id, generation)
    JOIN {table}.successor_delivery d USING (request_id, generation) WHERE false)"
    "ready" "missing grouped successor histories" true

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
    (sawUnreachable : Option (IO.Ref Bool) := none) : IO Unit := do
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
      NamedEvaluationConsumer.Postgres.visit e.source e.writer c routes decode quiescent store row
    catch err =>
      if let some flag := sawUnreachable then
        if isOriginalUnreachable err then flag.set true
      throw err) verify true

/-- Visit one token from the authenticated window. No replacement is
reserved here unless `autoRoute` is enabled and the original evaluator
transport is unreachable. An accepted selection can be recovered with both
producers offline, including after an intervening terminal decision. -/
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
    let runReconcile := Reconciliation.run {
      discover := discoverWith l g.scope g.placement original target token mkRender
      ordinary := Reconcile.visitGroupUsing l render g.scope token g.placement source
        (originals l source decode quiescent (some sawUnreachable)) mkRender groupBudget groupService
      selected := fun d => ticket l true d.receipt
      active := Discovery.canSelect
      accept := selectGroup l render replacement
      repair := fun d => do
        discard <| Selection.repairGroup l render d.intent target replacement.claimant mkRender
        if c.autoSettle then
          discard <| Settlement.settleSuccessorGroup l render g.scope g.placement
            (original := original) (target := target) replacement decode quiescent token mkRender
            groupBudget groupService
        else
          let cfg := l.evaluator.config
          let view ← ResourceReservedPostgres.Decision.read l.tx cfg.pin cfg.pool cfg.limits d.receipt.successor
          match view.entry with
          | .terminal 1 _ =>
            if view.winner.any (fun w => w.row.assignment == 1 && w.held) then
              let store ← ResourceReservedPostgres.reopen l.tx cfg.pool cfg.limits cfg.pin.identity
              discard <| store.authority.release d.receipt.successor.key 1
            if groupBudget.isSome then
              let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
              discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
                (fun sql _ => l.evaluator.writer sql true) cfg.pin.identity
          | _ => pure () }
    if !c.autoRoute then runReconcile
    else try runReconcile catch originalErr =>
      let unreachable := isOriginalUnreachable originalErr || (← sawUnreachable.get)
      unless unreachable do throw originalErr
      match ← AutoRoute.reserveInFlight l g.scope g.placement original replacement token groupBudget groupService with
      | .ineligible => throw originalErr
      | .existing _ | .reserved _ => runReconcile

end GroupPoll
end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
