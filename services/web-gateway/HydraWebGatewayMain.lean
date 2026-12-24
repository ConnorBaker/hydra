module

import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraCompletionPostgres.ResourceReserved
import HydraDeliveryNix.NamedDelivery.Publication.Managed
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryRpc.NamedDelivery.Archive
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraNixExecution.NativeResult
import HydraPlacementRpc.Grpc
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraSqlSQLite.Client
import HydraWeb.Jobsets.NamedPublication
import HydraWeb.Jobsets.Remote
import HydraWeb.Runtime.NamedPublication
import HydraWeb.Runtime.Notifications
import HydraWebLocal.Command
import HydraWorker.ReservationScope.Core

open Lean Hydra.Web Std.Async

namespace HydraWebGateway.NamedPublication

open Hydra.Controller.NamedDelivery

abbrev Receiver := Hydra.Web.Runtime.NamedPublication.Receiver

/-- Bind one authenticated receiver to exactly one source for its
protected issuance records using the transport RPC and archive clients. -/
def openConfig (json : Json) (managed : Option Jobsets.RemoteConfig) : IO Receiver :=
  Hydra.Web.Runtime.NamedPublication.openConfigWith json managed Grpc.client Archive.lookup

end HydraWebGateway.NamedPublication

namespace HydraWebGateway.ManagedWarm

open Hydra Hydra.Controller Hydra.Completion Hydra.Web.Jobsets
open Hydra.Controller.DurableQueue
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Hydra.Sql.Postgres (Transaction readOnlyTx)
open Hydra.Web.Runtime.NamedPublication (ManagedSuccessor observeArtifact rejectNestedManagedKeys
  journalBackedPub parseManagedSuccessor)

abbrev Config := ScheduledConfig.Config

private abbrev Lookup := ByteArray → ByteArray → IO (Option (JobsetRunRegistry.Run ByteArray ByteArray))

private def registration (lookup : Lookup) (receipt : DurableReceipt) : IO (Scheduled.Trigger × Json) := do
  let (run, raw) ← receipt.verifyRegistration lookup
    "missing scheduled trigger" "invalid scheduled binding" "changed scheduled registration" true
  return (⟨(toJson receipt.scope).compress, receipt.triggerId.toUTF8, run⟩, raw)

-- The replacement can supply an accepted row while evaluation and
-- accounting remain pending. Never open the old journal for that row.
private def citation (receipt : DurableReceipt) (g : Successor.Observation.Producer)
    (item : RealizationHandoff.SelectedIntent) := do
  if g.assignment == 0 then
    return ← NamedQueue.citedReport receipt g.authority g.operation g.assignment item
  unless receipt.binding.producer.authority.isSome &&
      receipt.binding.producer.authority != some g.authority do
    throw "invalid managed successor authority"
  NamedQueue.citedReportAt receipt g.authority g.operation g.assignment g.attempt g.source item

private def evaluation (reader : ScheduledObservation.Reader) (lookup : Lookup)
    (receipt : DurableReceipt) :
    IO (Option (NamedQueue.EvaluationGrant × Array (RealizationHandoff.SelectedIntent × Key))) := OptionT.run do
  let (trigger, _) ← OptionT.lift <| registration lookup receipt
  let (g, child) ← OptionT.mk <| Successor.Observation.inspectLive reader trigger
  let grant : NamedQueue.EvaluationGrant := ⟨g.authority, g.operation, g.assignment⟩
  let some (intent, call) := child | return (grant, #[])
  let (drv, outputs) ← OptionT.lift <| IO.ofExcept (citation receipt g intent)
  return (grant, #[({intent with evidence := WorkEvidence.encode drv outputs}, call.key)])

/-- A fresh by-key read under the original allocator and registration identities.
The immutable key joins the cited selection to its charged placement. -/
private def selected (reader : ScheduledObservation.Reader) (key : Key) :
    IO (RealizationHandoff.SelectedIntent × ResourceReservedPostgres.Decision.Call) := do
  let r := reader.results
  let read := PostgresAdmission.Identity.read r.source r.config
  let some item ← PostgresRealizationRegistration.byKeyUsing
      (PostgresRealizationRegistration.inRange read firstRealization lastRealization) key
    | throw (IO.userError "missing scheduled realization")
  let offer ← Early.validateOffer r.config reader.rule item
  return (item, ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩)

private def readNamedResult (handle : Agent.NativeResult.Dispatch) (bytes : ByteArray) :
    Option (Agent.NativeResult.Receipt handle .named) :=
  Agent.NativeResult.read handle bytes .named

private def enrollPlacement (placement : EvaluationEnrollment.Placement) (service : DurableService) :
    DurableService :=
  service.withField "evaluationPlacement" (toJson placement) fun json =>
    discard (EvaluationEnrollment.Schedule.decode json)

private abbrev DecisionSnapshot := ResourceReservedPostgres.Decision.Call × ResourceReservedPostgres.Decision.View

private def fetchDecision (e : ManagedWarm.Ledger) (link : ManagedWarm.Transfer grouped)
    (trigger : Scheduled.Trigger) (id : Evaluator.JournalAuthority.Id) (claimant : UInt64) :
    IO DecisionSnapshot := do
  let (call, _) ← Scheduled.proposalAt link trigger id claimant
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  let view ← ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits call
  return (call, view)

private def ledgerAbandonedEvaluationOf (e : ManagedWarm.Ledger)
    (call : ResourceReservedPostgres.Decision.Call) (view : ResourceReservedPostgres.Decision.View) :
    IO (Option Hydra.Jobset.EvaluationStatus) := do
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  let some winner := view.winner | return none
  unless winner.row.assignment == 0 do return none
  let table := ResourceReservedPostgres.table
  let hasAbandoned ← tx s!"SELECT to_regclass('{table}.abandoned_evaluations') IS NOT NULL" true
  if hasAbandoned == "t" then
    let abandoned ← tx s!"SELECT COALESCE((
      SELECT a.mode
      FROM {table}.abandoned_evaluations a
      WHERE a.request_id = {call.key.request} AND a.generation = {call.key.generation}
        AND a.operation = {call.operation}), 'none')" true
    if !abandoned.isEmpty && abandoned != "none" then
      return some ⟨.failed, some s!"Abandoned evaluation disposed ({abandoned})"⟩
  if view.entry == .terminal 0 .cancelled then
    return some ⟨.failed, some "Evaluation cancelled"⟩
  return none

private def ledgerSettledEvaluationOf (e : ManagedWarm.Ledger) (link : ManagedWarm.Transfer grouped)
    (render : NamedEvaluationMaterialization.Render) (trigger : Scheduled.Trigger)
    (id : Evaluator.JournalAuthority.Id) (hasChild : Bool)
    (call : ResourceReservedPostgres.Decision.Call) (view : ResourceReservedPostgres.Decision.View) :
    IO (Option Hydra.Jobset.EvaluationStatus) := do
  let c := e.config
  let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
  let some winner := view.winner | return none
  let parent := PostgresSql.parentKey call.key
  let table := ResourceReservedPostgres.table
  if winner.row.assignment == 0 then
    match view.entry with
    | .terminal 0 .failed => return some ⟨.failed, none⟩
    | .terminal 0 .cancelled =>
      match ← ledgerAbandonedEvaluationOf e call view with
      | some status => return some status
      | none => return some ⟨.failed, some "Evaluation cancelled"⟩
    | .terminal 0 .succeeded =>
      if hasChild then return some ⟨.succeeded, none⟩
      let sealedOk ← tx s!"SELECT EXISTS (
        SELECT 1 FROM {table}.report_cursor
        WHERE {parent} AND operation = {call.operation}
          AND total IS NOT NULL AND frontier = total
          AND outcome = {PostgresSql.sqlBytes (Evaluator.IetsJournal.encodeTerminal .completed)})" true
      if sealedOk == "t" then return some ⟨.succeeded, none⟩
      return none
    | _ =>
      return ← ledgerAbandonedEvaluationOf e call view
  else if winner.row.assignment == 1 then
    match view.entry with
    | .terminal 1 .failed => return some ⟨.failed, none⟩
    | .terminal 1 .succeeded =>
      let delivered ← tx s!"SELECT EXISTS (
        SELECT 1 FROM {table}.successor_selection s
        JOIN {table}.successor_delivery d USING (request_id, generation)
        WHERE s.request_id = {call.key.request} AND s.generation = {call.key.generation})" true
      if delivered == "t" then return some ⟨.succeeded, none⟩
      return none
    | .pending (some 1) =>
      -- Check if the immutable successor_selection ticket itself already recorded
      -- a completed terminal seal and delivery receipt (before H8 parent settlement).
      let raw ← tx s!"SELECT COALESCE((
        SELECT encode(s.ticket, 'hex') FROM {table}.successor_selection s
        JOIN {table}.successor_delivery d USING (request_id, generation)
        WHERE s.request_id = {call.key.request} AND s.generation = {call.key.generation}), 'none')" true
      if raw == "none" then return none
      let some bytes := Sql.decodeBlob raw | return none
      let .ok decoded := Successor.Selection.decode link render trigger ⟨call, 0, id.val⟩ bytes
        | return none
      match decoded.suffix.terminal with
      | some m =>
        if decide (m.outcome = .completed) then return some ⟨.succeeded, none⟩
        else return none
      | none => return none
    | _ => return none
  else
    return none

private def ledgerSettledEvaluation (e : ManagedWarm.Ledger) (link : ManagedWarm.Transfer grouped)
    (render : NamedEvaluationMaterialization.Render) (trigger : Scheduled.Trigger)
    (id : Evaluator.JournalAuthority.Id) (claimant : UInt64) (hasChild : Bool)
    (cached : Option DecisionSnapshot := none) :
    IO (Option Hydra.Jobset.EvaluationStatus) := do
  let (call, view) ← match cached with
    | some pair => pure pair
    | none => fetchDecision e link trigger id claimant
  ledgerSettledEvaluationOf e link render trigger id hasChild call view

private def ledgerAbandonedEvaluation (e : ManagedWarm.Ledger) (link : ManagedWarm.Transfer grouped)
    (trigger : Scheduled.Trigger) (id : Evaluator.JournalAuthority.Id) (claimant : UInt64)
    (cached : Option DecisionSnapshot := none) :
    IO (Option Hydra.Jobset.EvaluationStatus) := do
  let (call, view) ← match cached with
    | some pair => pure pair
    | none => fetchDecision e link trigger id claimant
  ledgerAbandonedEvaluationOf e call view

private def queue (reader : ScheduledObservation.Reader) (lookup : Lookup)
    (placement : EvaluationEnrollment.Placement) : NamedQueue.Gateway where
  enroll := enrollPlacement placement
  evaluation := evaluation reader lookup
  abandonedEvaluation := fun receipt => do
    let action : IO (Option Hydra.Jobset.EvaluationStatus) := do
      let (trigger, _) ← registration lookup receipt
      let e := reader.evaluator
      let d := reader.destination
      let ro := readOnlyTx "write during abandoned evaluation observation"
      let eLedger : ManagedWarm.Ledger := ⟨ro e.source, ro e.ledger, e.config⟩
      let dLedger : ManagedWarm.Ledger := ⟨ro d.source, ro d.ledger, d.config⟩
      let link : ManagedWarm.Link := ⟨eLedger, dLedger, reader.route, reader.rule⟩
      ledgerAbandonedEvaluation eLedger link trigger reader.authority reader.claimant
    match ← action.toBaseIO with
    | .ok status => return status
    | .error err =>
      IO.eprintln s!"Hydra web gateway: abandonedEvaluation lookup failed: {err}"
      return none
  settledEvaluation := fun receipt => do
    let action : IO (Option Hydra.Jobset.EvaluationStatus) := do
      let (trigger, _) ← registration lookup receipt
      let e := reader.evaluator
      let d := reader.destination
      let ro := readOnlyTx "write during settled evaluation observation"
      let eLedger : ManagedWarm.Ledger := ⟨ro e.source, ro e.ledger, e.config⟩
      let dLedger : ManagedWarm.Ledger := ⟨ro d.source, ro d.ledger, d.config⟩
      let link : ManagedWarm.Link := ⟨eLedger, dLedger, reader.route, reader.rule⟩
      let hasChild ← do
        match ← Successor.Observation.inspectLive reader trigger with
        | some (_, some _) => pure true
        | _ => pure false
      ledgerSettledEvaluation eLedger link reader.render trigger reader.authority reader.claimant hasChild
    match ← action.toBaseIO with
    | .ok status => return status
    | .error err =>
      IO.eprintln s!"Hydra web gateway: settledEvaluation lookup failed: {err}"
      return none
  progress key := do
    let (item, call) ← selected reader key
    let view ← ManagedObservation.progress reader.results item call
    return (view.entry, none)
  results _ q := do
    let (item, call) ← selected reader q.key
    unless item.origin.name == q.selection.name && item.origin.selection == q.selection.output do
      throw (IO.userError "changed scheduled output")
    let some receipt ← ManagedObservation.readResult readNamedResult
        reader.results item call q.assignment | return none
    return NamedResult.recorded q (ManagedObservation.dispatch call q.assignment) receipt.result.evidence none

-- A grouped read has no admission or repair capability. In particular
-- both destination checks run through the same read-only client.
private abbrev readOnly := readOnlyTx "write during grouped observation"

-- The preliminary read chooses a verifier only. Each verifier rechecks
-- its own winner and the complete history. Never retry on the other path.
-- Populate `decisionCache` with the latest `(call, view)` so `settledEvaluation`
-- does not re-query `proposalAt` / `Decision.read` on the same request.
private def groupedHistory (link : ManagedWarm.GroupLink) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (target : Option Evaluator.JournalAuthority.Id)
    (decisionCache : IO.Ref (Option DecisionSnapshot)) :
    IO (Option (NamedQueue.EvaluationGrant × Option (Evaluator.Journal.Attempt × ByteArray) ×
      Option (Successor.Observation.Producer × RealizationHandoff.SelectedIntent × Key))) := OptionT.run do
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  if let some peer := target then
    let (call, view) ← OptionT.lift <| fetchDecision link.evaluator link trigger id placement.claimant
    OptionT.lift <| decisionCache.set (some (call, view))
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment == 1 then
      let work ← OptionT.lift <| IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret winner.row.call.request.descriptor)
      unless work.authority == peer.val && work.attempt.invocation == trigger.run.attempt.invocation &&
          trigger.run.attempt.number < work.attempt.number do
        OptionT.lift <| throw (IO.userError "unexpected grouped successor descriptor")
      let result ← match ← (Successor.Observation.inspectGroup link render trigger.scope
          trigger.token placement id peer (some NamedPlacement.encodeOffer)).toBaseIO with
        | .ok r => pure r
        | .error e =>
          if e.toString.contains "fresh unenrolled child" then pure none
          else OptionT.lift (throw e)
      let grant : NamedQueue.EvaluationGrant := ⟨peer.val, winner.row.call.operation, 1⟩
      let some (g, child) := result | return (grant, some (work.attempt, work.source), none)
      unless g.operation == grant.operation && g.attempt == work.attempt && g.source == work.source do
        OptionT.lift <| throw (IO.userError "changed successor operation")
      return (grant, some (work.attempt, work.source), child.map (g, ·))
    unless winner.row.assignment == 0 do
      OptionT.lift <| throw (IO.userError "unsupported evaluator assignment")
  match ← (ScheduledObservation.observeGroupLive link render trigger.scope
      trigger.token placement id (some NamedPlacement.encodeOffer)).toBaseIO with
  | .ok (some (g, child)) =>
    let work ← OptionT.lift <| IO.ofExcept g.work
    let original : Successor.Observation.Producer :=
      ⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩
    return (⟨g.authority, g.call.operation, g.assignment⟩, none, child.map (original, ·))
  | .ok none => failure
  | .error err =>
    if let some peer := target then
      let e := link.evaluator
      let c := e.config
      let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
      let call ← OptionT.lift do
        match ← decisionCache.get with
        | some (savedCall, _) => pure savedCall
        | none => (·.1) <$> Scheduled.proposalAt link trigger id placement.claimant
      let view2 ← OptionT.lift <| ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits call
      OptionT.lift <| decisionCache.set (some (call, view2))
      let some winner2 := view2.winner | OptionT.lift (throw err)
      if winner2.row.assignment == 1 then
        let work ← OptionT.lift <| IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret winner2.row.call.request.descriptor)
        unless work.authority == peer.val && work.attempt.invocation == trigger.run.attempt.invocation &&
            trigger.run.attempt.number < work.attempt.number do
          OptionT.lift <| throw (IO.userError "unexpected grouped successor descriptor")
        let result ← match ← (Successor.Observation.inspectGroup link render trigger.scope
            trigger.token placement id peer (some NamedPlacement.encodeOffer)).toBaseIO with
          | .ok r => pure r
          | .error e =>
            if e.toString.contains "fresh unenrolled child" then pure none
            else OptionT.lift (throw e)
        let grant : NamedQueue.EvaluationGrant := ⟨peer.val, winner2.row.call.operation, 1⟩
        let some (g, child) := result | return (grant, some (work.attempt, work.source), none)
        unless g.operation == grant.operation && g.attempt == work.attempt && g.source == work.source do
          OptionT.lift <| throw (IO.userError "changed successor operation")
        return (grant, some (work.attempt, work.source), child.map (g, ·))
    OptionT.lift (throw err)

private def groupedQueue (link : ManagedWarm.GroupLink) (lookup : Lookup)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (target : Option Evaluator.JournalAuthority.Id)
    (receiver : Option HydraWebGateway.NamedPublication.Receiver) (run : DurableReceipt) :
    IO (NamedQueue.Gateway × Option Hydra.Web.Jobsets.NamedPublication.Observer) := do
  let (trigger, raw) ← registration lookup run
  let d := link.destination
  let empty : NamedQueue.Gateway := {
    enroll := fun service => service
    evaluation := fun _ => pure none
    progress := fun _ => throw (IO.userError "missing grouped realization")
    results := fun _ _ => throw (IO.userError "missing grouped realization") }
  let decisionCache ← IO.mkRef (none : Option DecisionSnapshot)
  let some (grant, producer, child) ← groupedHistory link trigger placement id target decisionCache
    | return (empty, none)
  let abandonedEval (receipt : DurableReceipt) : IO (Option Hydra.Jobset.EvaluationStatus) := do
    unless receipt == run do return none
    let res ← (do
      let pair ← match ← decisionCache.get with
        | some saved => pure saved
        | none =>
          let fresh ← fetchDecision link.evaluator link trigger id placement.claimant
          decisionCache.set (some fresh)
          pure fresh
      ledgerAbandonedEvaluationOf link.evaluator pair.1 pair.2).toBaseIO
    match res with
    | .ok status => return status
    | .error err =>
      IO.eprintln s!"Hydra web gateway: grouped abandonedEvaluation lookup failed: {err}"
      return none
  let settledEval (hasChild : Bool) (receipt : DurableReceipt) : IO (Option Hydra.Jobset.EvaluationStatus) := do
    unless receipt == run do return none
    let render := NamedPlacement.encodeOffer link.destination.config.limits
    let res ← (do
      let pair ← match ← decisionCache.get with
        | some saved => pure saved
        | none =>
          let fresh ← fetchDecision link.evaluator link trigger id placement.claimant
          decisionCache.set (some fresh)
          pure fresh
      ledgerSettledEvaluationOf link.evaluator link render trigger id hasChild pair.1 pair.2).toBaseIO
    match res with
    | .ok status => return status
    | .error err =>
      IO.eprintln s!"Hydra web gateway: grouped settledEvaluation lookup failed: {err}"
      return none
  let evaluation := fun rows receipt => do
    unless receipt == run do throw (IO.userError "changed grouped registration")
    return some (grant, rows)
  let evaluationAttempt := fun receipt => do
    unless receipt == run do throw (IO.userError "changed grouped registration")
    return producer.map Prod.fst
  let evaluationSource := fun receipt => do
    unless receipt == run do throw (IO.userError "changed grouped registration")
    return producer.map Prod.snd
  let some (g, item, key) := child | return ({ empty with
    evaluation := evaluation #[]
    evaluationAttempt
    evaluationSource
    abandonedEvaluation := abandonedEval
    settledEvaluation := settledEval false }, none)
  let (drv, outputs) ← IO.ofExcept (citation run g item)
  let (effRule, _, _) ← GroupExpansion.resolveRuleForItem
    (link.evaluator.readTx · true) (d.writer · true)
    (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link)) link.rule d.config.limits item
  let ⟨o, result⟩ ← ManagedObservation.readPlacementResult readNamedResult
    (d.writer · true) d.config link.route.history link.route.scope effRule item key
    (some (link.rule.placements.map (·.claimant)))
  let projected := {item with evidence := WorkEvidence.encode drv outputs}
  let refused := (Array.ofFn o.views).any (·.receipt == some (.recorded .rejected))
  let diagnostic := if refused then match o.entry with
    | .unknown => some "A placement was refused. No scheduler entry was observed for this realization."
    | .pending none => some "A placement was refused. The realization is pending without an assignment."
    | _ => none
    else none
  let matchesQuery := fun (q : NamedResult.Query) =>
    q.key == key && o.entry.assignment == some q.assignment && q.selection.name == item.origin.name &&
      q.selection.output == item.origin.selection && q.derivationPath == drv && q.outputs == outputs
  let mounted : Option Hydra.Web.Jobsets.NamedPublication.Observer := do
    let endpoint ← receiver
    let directory ← endpoint.journalDirectory
    let r ← result
    let winningHandle := ManagedObservation.dispatch r.grant.row.call r.grant.row.assignment
    return {
      deadlineMs := endpoint.deadlineMs
      read receipt producer intent q seen deadline := do
        unless receipt == run && grant == producer && intent = projected && matchesQuery q &&
            seen.recorded && seen.handle == winningHandle &&
            seen.evidence == r.evidence.result.evidence do return none
        let .ok scope := NamedDelivery.Postgres.Journal.ofPlacement link.evaluator.config.origin.evaluation
          run.scope.1 run.scope.2 run.triggerId link.route.history link.route.scope
          ⟨endpoint.name, directory⟩ raw r | return none
        observeArtifact endpoint scope.artifact scope.query deadline }
  let gateway : NamedQueue.Gateway := { empty with
    evaluation := evaluation #[(projected, key)]
    evaluationAttempt
    evaluationSource
    abandonedEvaluation := abandonedEval
    settledEvaluation := settledEval child.isSome
    progress := fun k => do
      unless k == key do throw (IO.userError "changed grouped realization")
      return (o.entry, diagnostic)
    results := fun _ q => do
      unless matchesQuery q do
        throw (IO.userError "changed grouped result request")
      let some r := result | throw (IO.userError "missing grouped result")
      let handle := ManagedObservation.dispatch r.grant.row.call r.grant.row.assignment
      let some accepted := NamedResult.recorded q handle r.evidence.result.evidence none
        | throw (IO.userError "grouped result differs from report")
      return some accepted }
  return (gateway, mounted)

private def observe (reader : ScheduledObservation.Reader) (lookup : Lookup)
    (receiver : HydraWebGateway.NamedPublication.Receiver) (run : DurableReceipt)
    (grant : NamedQueue.EvaluationGrant) (intent : RealizationHandoff.SelectedIntent)
    (q : NamedResult.Query) (result : NamedResult.Result q) (deadline : Nat) :
    IO (Option Hydra.Jobset.Publication) := OptionT.run do
  let (trigger, raw) ← OptionT.lift <| registration lookup run
  let (g, some (item, call)) ← OptionT.mk <| Successor.Observation.inspect reader trigger | failure
  let expected : NamedQueue.EvaluationGrant := ⟨g.authority, g.operation, g.assignment⟩
  guard (grant == expected && result.recorded && call.key == q.key &&
    result.handle == ManagedObservation.dispatch call q.assignment)
  let (drv, outputs) ← OptionT.lift <| IO.ofExcept (citation run g item)
  guard (drv == q.derivationPath && outputs == q.outputs &&
    intent = {item with evidence := WorkEvidence.encode drv outputs})
  let original ← OptionT.mk <| ManagedObservation.readResult readNamedResult
    reader.results item call q.assignment
  guard (original.result.evidence == result.evidence)
  let query ← OptionT.lift <| IO.ofExcept (NamedDelivery.Publication.Managed.query
    reader.evaluator.config.origin.evaluation run.scope.1 run.scope.2 run.triggerId
    receiver.name reader.route raw item original)
  OptionT.mk <| observeArtifact receiver original.result.artifact query deadline

private def observer (reader : ScheduledObservation.Reader) (lookup : Lookup)
    (receiver : HydraWebGateway.NamedPublication.Receiver) : Hydra.Web.Jobsets.NamedPublication.Observer where
  deadlineMs := receiver.deadlineMs
  read run grant intent q result deadline := do
    let action := observe reader lookup receiver run grant intent q result deadline
    return (← action.toBaseIO).toOption.join

def readQueue (value : Json) : IO (Config × Bool) := do
  let options ← IO.ofExcept value.getObj?
  rejectNestedManagedKeys options
  let holds ← IO.ofExcept (fromJson? (options.getD "readRouteHolds" (toJson false)))
  return (← IO.ofExcept (fromJson? value), holds)

/-- Validate local inputs eagerly. The returned action rechecks the
protected transfer policy before serving any command for this jobset. -/
def prepare (jobs : Array Jobset) (remote : RemoteConfig) (c : Config) (readRouteHolds : Bool)
    (publication : Option HydraWebGateway.NamedPublication.Receiver) (grouped := false)
    (target : Option ManagedSuccessor := none) : IO (IO Hydra.Jobset.Service) := do
  let .postgres (some psql) (some writable) none := remote.registry
    | throw (IO.userError "managedWarmQueue needs an explicit PostgreSQL client and trigger service")
  let #[job] := jobs | throw (IO.userError "expected one managed jobset")
  let #[profile] := remote.profiles | throw (IO.userError "expected one managed profile")
  if grouped then
    unless !readRouteHolds && publication.all (·.journalDirectory.isSome) && !c.rule.placements.isEmpty &&
        c.evaluator.admissionPolicy.isNone && c.destination.admissionPolicy.isNone &&
        toJson c.destination.registry == toJson c.destination.ledger do
      throw (IO.userError "expected one dedicated managed group without holds and with only journal-backed publication")
  else unless c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  if target.any (·.id.val == authority.val) then throw (IO.userError "expected a distinct successor authority")
  if let some extra := target.bind (·.route) then
    unless extra.authority != authority.val && Hydra.Transport.Grpc.validClientHost extra.host &&
        0 < extra.port && extra.port < UInt16.size do
      throw (IO.userError "invalid managed successor evaluator route")
  unless profile.profile == c.rule.profile && remote.evaluator.any (·.authority == authority.val) &&
      job.selections == #[⟨c.rule.name, c.rule.output⟩] && Agent.ReservationScope.valid c.scope &&
      Agent.ReservationScope.valid c.wireHistory && c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "changed managed evaluator, selection or route")
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  discard <| validateScheduledGateway jobs remote
  let writer := writable.connection psql
  writer.validate
  for h in #[c.evaluator, c.destination] do
    ResourceReservedPostgres.validateLimits h.pool h.resourceLimits
    (h.registry.connection psql).validate
    (h.ledger.connection psql).validate
    unless (Sql.decodeBlob h.ledgerHistory).any (·.size == 16) &&
        Agent.ReservationScope.valid h.evaluationOrigin && Agent.ReservationScope.valid h.realizationOrigin &&
        h.evaluationOrigin != h.realizationOrigin do
      throw (IO.userError "invalid managed history identities")
  return do
    let e ← c.evaluator.open psql #[(toJson (job.project, job.name)).compress] .ordinary
    let d ← c.destination.open psql #[] .managedWarm
    let source : Transaction := fun sql ro => if ro then e.source sql else writer.transaction sql false
    let registry ← Scheduled.registry ⟨source, readOnly e.ledger, e.config⟩
    if grouped then
      let link : ManagedWarm.GroupLink :=
        ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩, ⟨readOnly d.ledger, readOnly d.ledger, d.config⟩,
          ⟨c.wireHistory, c.scope⟩, c.rule⟩
      ScheduledObservation.verifyGroup link
      return ← openScheduledGatewayFor jobs remote registry (enrollPlacement c.evaluationPlacement)
        (groupedQueue link registry.lookup c.evaluationPlacement authority (target.map (·.id)) publication)
        (extraRoutes := (target.bind (·.route)).toList.toArray)
    let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
    let reader : ScheduledObservation.Reader := ⟨e, d, authority, c.evaluationPlacement.claimant,
      ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule, NamedPlacement.encodeOffer d.config.limits⟩
    reader.verifyPolicy
    openScheduledGateway jobs remote registry (queue reader registry.lookup c.evaluationPlacement)
      (publication.map (observer reader registry.lookup))
      (if readRouteHolds then some (reader.route.claimant, reader.heldCounts) else none)

/-- An independently installed evaluator and realization route for one
jobset. The retained policies of each route are checked when opened. -/
structure Member where
  project : String
  jobset : String
  remote : RemoteConfig
  config : Config
  readRouteHolds : Bool
  publication : Option HydraWebGateway.NamedPublication.Receiver
  grouped : Bool := false
  successor : Option ManagedSuccessor := none

def Member.read (json : Json) : IO Member := do
  let (project, jobset, remote, queueJson, namedPub, grouped, successor) ←
    IO.ofExcept <| Hydra.Config.decodeStrictObj json
      #["project", "jobset", "remote", "groupedManaged", "reserveWhileCold", "managedSuccessor"]
      (fun top =>
        let reserveCheck := Hydra.Config.fieldD top "reserveWhileCold" false
        let remoteCheck := Hydra.Config.fieldWith top "remote" fun value =>
          match value.getObj? with
          | .error err => .fail err
          | .ok fields =>
            let remoteAllowed := Hydra.Config.checkFields fields
              #["registry", "profiles", "evaluator", "managedWarmQueue",
                "namedPublication", "reportReconstructionBytes"]
              (fun _ => "expected one exclusive managed PostgreSQL route per jobset")
            (fun r q => (r, q, fields.get? "namedPublication")) <$>
              (remoteAllowed *> Hydra.Config.Validate.ofExcept (fromJson? (α := RemoteConfig) value)) <*>
              Hydra.Config.field (α := Json) fields "managedWarmQueue"
        reserveCheck *>
          ((fun p j (r, q, np) g s => (p, j, r, q, np, g, s)) <$>
            Hydra.Config.field top "project" <*>
            Hydra.Config.field top "jobset" <*>
            remoteCheck <*>
            Hydra.Config.fieldD top "groupedManaged" false <*>
            parseManagedSuccessor top))
      (fun _ => "unexpected managed jobset route field")
  let (config, holds) ← readQueue queueJson
  if grouped then
    let pubOk := journalBackedPub namedPub
    unless !holds && pubOk do
      throw (IO.userError "groupedManaged portfolio route requires no holds and only journal-backed publication")
  let publication ← match namedPub with
    | none | some .null => pure none
    | some spec => some <$> HydraWebGateway.NamedPublication.openConfig spec (some remote)
  return ⟨project, jobset, remote, config, holds, publication, grouped, successor⟩

private def sameDestination (a b : Member) : Bool :=
  a.grouped && b.grouped &&
    a.config.destination.ledgerHistory == b.config.destination.ledgerHistory &&
    a.config.destination.evaluationOrigin == b.config.destination.evaluationOrigin &&
    a.config.destination.realizationOrigin == b.config.destination.realizationOrigin &&
    a.config.destination.pool == b.config.destination.pool &&
    a.config.destination.resourceLimits == b.config.destination.resourceLimits &&
    a.config.wireHistory == b.config.wireHistory &&
    a.config.scope == b.config.scope

private def disjointRanges (a b : Member) : Bool :=
  match a.config.evaluator.invocationRange, b.config.evaluator.invocationRange with
  | some ra, some rb =>
    ra.owner != rb.owner && toJson ra.ranges == toJson rb.ranges &&
      ra.assignment.isOk && rb.assignment.isOk
  | _, _ => false

private def validPortfolioMembers (members : Array Member) : Bool := Id.run do
  let evalIds := members.map (·.config.evaluator.ledgerHistory)
  if !evalIds.allDistinct then return false
  let evalOrigins := members.flatMap fun m =>
    #[m.config.evaluator.evaluationOrigin, m.config.evaluator.realizationOrigin]
  if !evalOrigins.allDistinct then return false
  for m in members do
    if evalIds.contains m.config.destination.ledgerHistory then return false
    if evalOrigins.contains m.config.destination.evaluationOrigin ||
        evalOrigins.contains m.config.destination.realizationOrigin then return false
  for i in [:members.size] do
    for j in [i + 1 : members.size] do
      let some a := members[i]? | continue
      let some b := members[j]? | continue
      if a.config.rule.authority == b.config.rule.authority && !disjointRanges a b then
        return false
      let sharesDest :=
        a.config.destination.ledgerHistory == b.config.destination.ledgerHistory ||
        a.config.destination.evaluationOrigin == b.config.destination.evaluationOrigin ||
        a.config.destination.realizationOrigin == b.config.destination.realizationOrigin ||
        a.config.wireHistory == b.config.wireHistory
      if sharesDest then
        if !(sameDestination a b && disjointRanges a b) then return false
  return true

def openPortfolio (jobs : Array Jobset) (members : Array Member) : IO Scoped.Portfolio := do
  validateJobsets jobs
  unless !jobs.isEmpty && jobs.size == members.size && validPortfolioMembers members do
    throw (IO.userError "managed jobset routes require distinct protected histories and exact scope coverage")
  let routes ← jobs.mapM fun job => do
    let #[member] := members.filter fun member =>
        member.project == job.project && member.jobset == job.name
      | throw (IO.userError s!"expected one managed route for {job.project}/{job.name}")
    return (job, member)
  let lanes ← routes.mapM fun (job, member) => do
    let service ← prepare #[job] member.remote member.config member.readRouteHolds member.publication member.grouped member.successor
    return ⟨job.project, job.name, service⟩
  Scoped.compose lanes

end HydraWebGateway.ManagedWarm

private def usage := String.intercalate "\n" [
  "usage: hydra-web-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-web-gateway --reconcile CONFIG (no listener)",
  "       hydra-web-gateway --audit-shard-inventory CONFIG PROJECT JOBSET TRIGGER",
  "       hydra-web-gateway --provision-notifications ABSOLUTE_DATABASE",
  "       hydra-web-gateway --provision-postgres-notifications SERVICE_FILE SERVICE",
  "       hydra-web-gateway --provision-postgres-notification-source CONFIG",
  "Provision the ordinary fixed PostgreSQL source without sourceIdentity, then set it to the printed value.",
  "Set remote.headlessReconciliation to true for separate reconciliation.",
  "For an installed PostgreSQL transfer, configure remote.managedWarmQueue with explicit read services.",
  "For independent jobsets, supply remote.managedWarmQueues and optionally remote.readinessBudgetMs.",
  "For scheduled receiving observations, configure remote.namedPublication with remote.namedQueue or remote.managedWarmQueue.",
  "Reconciliation requires SQLite, fixed PostgreSQL or externally routed PostgreSQL, evaluator admission and a fixed reserved worker endpoint.",
  "For remote.plannedRealization configure realizationPlanner only on --reconcile."]

private inductive Gateway where
  | portfolio (group : Jobsets.Scoped.Portfolio) (routes : Http.Routes)
  | managed (jobs : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig)
      (config : HydraWebGateway.ManagedWarm.Config) (readRouteHolds grouped : Bool)
      (publication : Option HydraWebGateway.NamedPublication.Receiver)
      (target : Option Hydra.Web.Runtime.NamedPublication.ManagedSuccessor)
  | direct (config : Jobsets.Config) (remote : Option Jobsets.RemoteConfig)
  | scheduled (jobsets : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig) (fallbackIets : Option String)
      (publication : Option HydraWebGateway.NamedPublication.Receiver)

private def readConfig (config : Json) : IO Gateway := do
  let (fields, grouped, target) ← IO.ofExcept <| Hydra.Config.decodeObj config fun fields =>
    (fun g t => (fields, g, t)) <$>
      Hydra.Config.fieldD fields "groupedManaged" false <*>
      Hydra.Web.Runtime.NamedPublication.parseManagedSuccessor fields
  let remoteJson? := fields.get? "remote"
  let remoteObj? ← remoteJson?.mapM (IO.ofExcept ∘ Json.getObj?)
  if grouped then
    let options ← match remoteObj? with
      | some o => pure o
      | none => IO.ofExcept <| Hydra.Config.decodeObj config fun top =>
        Hydra.Config.fieldWith top "remote" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
    let controlled ← IO.ofExcept <| Hydra.Config.decodeObj config fun top =>
      Hydra.Config.fieldD top "reserveWhileCold" false *>
      Hydra.Config.fieldD top "controlledIntake" false
    unless options.contains "managedWarmQueue" && !options.contains "managedWarmQueues" &&
        Hydra.Web.Runtime.NamedPublication.journalBackedPub (options.get? "namedPublication") && !controlled do
      throw (IO.userError "groupedManaged requires one managedWarmQueue without controlled intake and with only journal-backed publication")
  for (keys, msg) in [
      (["managedWarmQueue", "managedWarmQueues"], "set managedWarmQueue or managedWarmQueues inside remote"),
      (["readinessBudgetMs"], "set readinessBudgetMs inside remote"),
      (["plannedRealization"], "set plannedRealization inside remote"),
      (["headlessReconciliation"], "set headlessReconciliation inside remote"),
      (["namedPublication"], "set namedPublication inside remote")] do
    if keys.any fields.contains then throw (IO.userError msg)
  let hasExclusiveConflict := fields.contains "workers" || (fields.get? "realizationPlanner").any (· != .null)
  let hasLocalBuildLogs := (fields.get? "localBuildLogs").any (· != .bool false)
  if let some options := remoteObj? then
    Hydra.Web.Runtime.NamedPublication.rejectNestedManagedKeys options
    if let some routes := options.get? "managedWarmQueues" then
      unless options.toList.all (fun (k, _) => k == "managedWarmQueues" || k == "readinessBudgetMs") &&
          !hasExclusiveConflict && !hasLocalBuildLogs do
        throw (IO.userError "managedWarmQueues requires exclusive scheduler control and per-jobset routes")
      let (budget, jobsets) ← IO.ofExcept <| Hydra.Config.Validate.toExceptString <|
        Prod.mk <$>
          Hydra.Config.fieldD options "readinessBudgetMs" 300 <*>
          Hydra.Config.field (α := Array Jobsets.Jobset) fields "jobsets"
      let members ← (← IO.ofExcept routes.getArr?).mapM HydraWebGateway.ManagedWarm.Member.read
      let group ← HydraWebGateway.ManagedWarm.openPortfolio jobsets members
      return .portfolio group (← Http.Routes.create group.members budget)
    if options.contains "readinessBudgetMs" then
      throw (IO.userError "readinessBudgetMs requires managedWarmQueues")
  let remote : Option Jobsets.RemoteConfig ← IO.ofExcept (remoteJson?.mapM fromJson?)
  let publication ← match remoteObj?.bind (·.get? "namedPublication") with
    | none | some .null => pure none
    | some receiver => do
      let hasManaged := remoteObj?.any (·.contains "managedWarmQueue")
      unless hasManaged || remote.any (fun route => route.namedQueue.isSome) do
        throw (IO.userError "remote.namedPublication requires remote.namedQueue or remote.managedWarmQueue")
      some <$> HydraWebGateway.NamedPublication.openConfig receiver (if hasManaged then remote else none)
  let tools ← Command.readTools config
  if let some route := remote then
    if hasLocalBuildLogs then
      throw (IO.userError "localBuildLogs requires a local gateway without remote")
    let jobsets ← IO.ofExcept <| Hydra.Config.Validate.toExceptString <|
      Hydra.Config.field (α := Array Jobsets.Jobset) fields "jobsets"
    if let some value := remoteObj?.bind (·.get? "managedWarmQueue") then
      unless !hasExclusiveConflict && route.namedQueue.isNone do
        throw (IO.userError "managedWarmQueue requires exclusive scheduler control")
      let (queue, holds) ← HydraWebGateway.ManagedWarm.readQueue value
      return .managed jobsets route queue holds grouped publication target
    if route.namedQueue.isSome then
      if hasExclusiveConflict then
        throw (IO.userError "namedQueue requires exclusive scheduler control")
      let fallback ← match (← IO.ofExcept tools.getObj?).get? "iets" with
        | some path => some <$> IO.ofExcept path.getStr?
        | none => IO.getEnv "HYDRA_WEB_IETS"
      return .scheduled jobsets route fallback publication
  return .direct (← Command.directConfig config tools) remote

private def reconcile (terminate interrupt : Signal.Waiter) (gateway : Gateway) : IO Bool := do
  let .direct config (some remote) := gateway
    | throw (IO.userError "--reconcile requires a direct remote configuration")
  let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
  Jobsets.withReconciliation config remote (planner := planner) do
    IO.eprintln "Hydra reconciliation started"
    (Selectable.one #[
      .case terminate.selector fun () => pure true,
      .case interrupt.selector fun () => pure true]).block

private def withService (gateway : Gateway) (serve : Jobsets.Service → IO Bool) : IO Bool := do
  match gateway with
  | .portfolio group _ => serve group.service
  | .managed jobs remote config holds grouped publication target =>
    let start ← HydraWebGateway.ManagedWarm.prepare jobs remote config holds publication grouped target
    serve (← start)
  | .scheduled jobsets remote fallback none =>
    serve (← Jobsets.openScheduledService jobsets remote fallback)
  | .scheduled jobsets remote fallback (some publication) =>
    serve (← Jobsets.openScheduledServiceWithPublication jobsets remote fallback {
      receiver := publication.name
      deadlineMs := publication.deadlineMs
      reader := publication.reader none })
  | .direct config none =>
    let planner ← config.realizationPlanner.mapM Hydra.Scheduler.Grpc.configuredPlanner
    Jobsets.withLocalService config serve planner
  | .direct config (some remote) =>
    Jobsets.withRemoteService config remote serve

private inductive GatewayCommand where
  | auditShardInventory (file project jobset trigger : String)
  | reconcile (file : String)
  | provisionNotifications (database : System.FilePath)
  | provisionPostgresNotifications (serviceFile service : String)
  | provisionPostgresNotificationSource (file : String)
  | listen (args : List String)

private def parseArgs : List String → Except String GatewayCommand
  | ["--audit-shard-inventory", file, project, jobset, trigger] =>
    .ok (.auditShardInventory file project jobset trigger)
  | ["--reconcile", file] => .ok (.reconcile file)
  | ["--provision-notifications", database] => .ok (.provisionNotifications database)
  | ["--provision-postgres-notifications", serviceFile, service] =>
    .ok (.provisionPostgresNotifications serviceFile service)
  | ["--provision-postgres-notification-source", file] =>
    .ok (.provisionPostgresNotificationSource file)
  | args => .ok (.listen args)

private def execute : GatewayCommand → IO Unit
  | .auditShardInventory file project jobset trigger => do
    let .direct config (some remote) ← readConfig (← Hydra.Cli.parseJsonFile file)
      | throw (IO.userError "expected a direct remote gateway configuration")
    let some result ← remote.auditShardInventory config (project, jobset) trigger
      | throw (IO.userError "static shard report coverage unavailable")
    IO.println result.compress
  | .reconcile file => Command.run usage readConfig reconcile file
  | .provisionNotifications database => Hydra.Web.Runtime.Notifications.provisionSQLite database
  | .provisionPostgresNotifications serviceFile service =>
    Hydra.Web.Runtime.Notifications.provisionPostgres serviceFile service
  | .provisionPostgresNotificationSource file =>
    Hydra.Web.Runtime.Notifications.provisionPostgresSource file
  | .listen args =>
    Command.listen usage readConfig withService args (routes := fun
      | .portfolio _ routes => some routes
      | _ => none)

public def main (args : List String) : IO Unit :=
  try
    Hydra.Cli.dispatchUnit usage parseArgs execute args
  finally
    try Hydra.Sql.Postgres.closePool
    finally Hydra.Sql.SQLite.closePool
