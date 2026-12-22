module

import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraCompletionPostgres.ResourceReserved
import HydraNixExecution.NativeResult
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraWorker.ReservationScope.Core
import HydraWebLocal.Command
import HydraWeb.Jobsets.Notifications
import HydraWeb.Jobsets.NamedPublication
import HydraWeb.Jobsets.Remote
import HydraPlacementRpc.Grpc
import HydraNotificationsSQLite.SQLite
import HydraNotificationsPostgres.Postgres
import HydraDeliveryFiles.NamedDelivery.Acknowledgement
import HydraDeliveryNix.NamedDelivery.Publication.Managed
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryRpc.NamedDelivery.Archive
import HydraFoundation.Cli
import HydraFoundation.Distinct

open Lean Hydra.Web Std.Async

namespace HydraWebGateway.NamedPublication

open Hydra.Controller.NamedDelivery

open Hydra.Web.Jobsets.NamedPublication (SelectionKey AckPaths indexedReader indexedCall)

private structure Acknowledgement where
  project : String
  jobset : String
  invocation : String
  job : List String
  output : String
  path : String
  deriving FromJson

private def Acknowledgement.key (ack : Acknowledgement) : SelectionKey :=
  (ack.project, ack.jobset, ack.invocation, ack.job, ack.output)

private structure RemoteArchive where
  host : String
  port : Nat
  maxBytes : Nat
  deriving FromJson

private structure SharedJournal where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  identity : String
  directory : String
  deriving FromJson

private structure Config where
  receiver : String
  host : String
  port : Nat
  deadlineMs : Nat
  maxBytes : Nat
  acknowledgements : Option (Array Acknowledgement)
  archive : Option RemoteArchive
  journal : Option SharedJournal
  deriving FromJson

private abbrev Expected := Option Hydra.Store.PublicationEvidence.Artifact

structure Receiver where
  name : String
  deadlineMs : Nat
  reader : Expected → Nat → Publication.Reader
  journalDirectory : Option String

private def validHostPortBytes (host : String) (port maxBytes : Nat) : Bool :=
  !host.trimAscii.isEmpty && !host.contains '\x00' &&
    0 < port && port < UInt16.size && 0 < maxBytes && maxBytes < UInt32.size

/-- Bind one authenticated receiver to exactly one source for its
protected issuance records. All paths use the same attribution check
before challenging the receiver with the remaining budget. -/
def openConfig (json : Json) (managed : Option Jobsets.RemoteConfig) : IO Receiver := do
  let config : Config ← IO.ofExcept (fromJson? json)
  unless !config.receiver.trimAscii.isEmpty && !config.receiver.contains '\x00' &&
      validHostPortBytes config.host config.port config.maxBytes && 0 < config.deadlineMs do
    throw (IO.userError "invalid remote.namedPublication receiver or endpoint")
  let client := fun (expected : Expected) (remaining : Nat) (request : Request) => do
    unless expected.all (fun root => Publication.Managed.permits root request.order) do
      throw (IO.userError "wrong named publication artifact")
    Grpc.client ⟨config.host, config.port.toUInt16, remaining⟩ config.maxBytes request
  let timedReader := fun (lookup : Expected → Nat → Publication.Query → IO (Option Publication.Entry))
      (expected : Expected) (remaining : Nat) (query : Publication.Query) => do
    if remaining == 0 then return .unavailable
    let deadline := (← IO.monoMsNow) + min remaining config.deadlineMs
    Publication.reader (lookup expected deadline) (indexedCall (client expected) deadline) query
  let reader : Expected → Nat → Publication.Reader ←
      match config.acknowledgements, config.archive, config.journal with
  | some acks, none, none =>
    Command.checkAckPaths (acks.map (·.path))
    let mut paths : AckPaths := {}
    for ack in acks do
      unless ack.invocation.toNat?.any (fun n => n < UInt64.size && toString n == ack.invocation) do
        throw (IO.userError "named publication acknowledgements require a canonical invocation")
      if paths.contains ack.key then
        throw (IO.userError "duplicate named publication selection")
      paths := paths.insert ack.key (System.FilePath.mk ack.path)
    pure fun expected => indexedReader paths config.deadlineMs (client expected)
  | none, some archive, none =>
    unless validHostPortBytes archive.host archive.port archive.maxBytes do
      throw (IO.userError "invalid named publication archive endpoint")
    let lookup := Archive.lookup ⟨archive.host, archive.port.toUInt16, config.deadlineMs⟩ archive.maxBytes
    pure (timedReader fun _ => lookup)
  | none, none, some journal =>
    let some remote := managed | throw (IO.userError "publication journal requires managedWarmQueue")
    let .postgres (some psql) _ _ := remote.registry
      | throw (IO.userError "publication journal requires an explicit PostgreSQL client")
    unless !journal.identity.trimAscii.isEmpty && journal.directory.startsWith "/" do
      throw (IO.userError "invalid publication history or receiving directory")
    let service := journal.postgres.connection psql
    service.validate
    pure fun expected remaining query => do
      let some root := expected | return .unavailable
      timedReader (fun _ deadline =>
        let shared : Postgres.Journal :=
          ⟨Hydra.Sql.Postgres.readOnlyTx "publication journal requires a read-only query"
            (service.readUntil deadline), journal.identity⟩
        shared.lookup journal.directory root) expected remaining query
  | _, _, _ => throw (IO.userError "choose exactly one named publication source")
  return ⟨config.receiver, config.deadlineMs, reader, config.journal.map (·.directory)⟩

end HydraWebGateway.NamedPublication

namespace HydraWebGateway.ManagedWarm

open Hydra Hydra.Controller Hydra.Completion Hydra.Web.Jobsets
open Hydra.Controller.DurableQueue
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Hydra.Sql.Postgres (ServiceTarget Transaction readOnlyTx)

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

private def queue (reader : ScheduledObservation.Reader) (lookup : Lookup)
    (placement : EvaluationEnrollment.Placement) : NamedQueue.Gateway where
  enroll := enrollPlacement placement
  evaluation := evaluation reader lookup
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

private def observeArtifact (receiver : HydraWebGateway.NamedPublication.Receiver)
    (artifact : Hydra.Store.PublicationEvidence.Artifact)
    (query : NamedDelivery.Publication.Query) (deadline : Nat) :
    BaseIO (Option Hydra.Jobset.Publication) := do
  let remaining := deadline - (← IO.monoMsNow)
  if remaining == 0 then return none
  let .observed root ← receiver.reader (some artifact) remaining query | return none
  unless root == artifact do return none
  return some ⟨receiver.name, true, none⟩

-- The preliminary read chooses a verifier only. Each verifier rechecks
-- its own winner and the complete history. Never retry on the other path.
private def groupedHistory (link : ManagedWarm.GroupLink) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) (id : Evaluator.JournalAuthority.Id)
    (target : Option Evaluator.JournalAuthority.Id) :
    IO (Option (NamedQueue.EvaluationGrant × Option (Evaluator.Journal.Attempt × ByteArray) ×
      Option (Successor.Observation.Producer × RealizationHandoff.SelectedIntent × Key))) := OptionT.run do
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  if let some peer := target then
    let e := link.evaluator
    let c := e.config
    let tx := PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c)
    let (call, _) ← OptionT.lift <| Scheduled.proposalAt link trigger id placement.claimant
    let view ← OptionT.lift <| ResourceReservedPostgres.Decision.read tx c.pin c.pool c.limits call
    let winner ← OptionT.mk (pure view.winner)
    if winner.row.assignment == 1 then
      let work ← OptionT.lift <| IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret winner.row.call.request.descriptor)
      unless work.authority == peer.val && work.attempt.invocation == trigger.run.attempt.invocation &&
          trigger.run.attempt.number < work.attempt.number do
        OptionT.lift <| throw (IO.userError "unexpected grouped successor descriptor")
      let result ← OptionT.lift <| Successor.Observation.inspectGroup link render trigger.scope
        trigger.token placement id peer
      let grant : NamedQueue.EvaluationGrant := ⟨peer.val, winner.row.call.operation, 1⟩
      let some (g, child) := result | return (grant, some (work.attempt, work.source), none)
      unless g.operation == grant.operation && g.attempt == work.attempt && g.source == work.source do
        OptionT.lift <| throw (IO.userError "changed successor operation")
      return (grant, some (work.attempt, work.source), child.map (g, ·))
    unless winner.row.assignment == 0 do
      OptionT.lift <| throw (IO.userError "unsupported evaluator assignment")
  let (g, child) ← OptionT.mk <| ScheduledObservation.observeGroupLive link render trigger.scope
    trigger.token placement id
  let work ← OptionT.lift <| IO.ofExcept g.work
  let original : Successor.Observation.Producer :=
    ⟨g.authority, g.call.operation, g.assignment, work.attempt, work.source⟩
  return (⟨g.authority, g.call.operation, g.assignment⟩, none, child.map (original, ·))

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
  let some (grant, producer, child) ← groupedHistory link trigger placement id target | return (empty, none)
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
    evaluationSource }, none)
  let (drv, outputs) ← IO.ofExcept (citation run g item)
  -- Keep the original item for enrollment and receipt recovery. Only the
  -- accounting projection substitutes the cited report's work evidence.
  let ⟨o, result⟩ ← ManagedObservation.readPlacementResult readNamedResult
    (d.writer · true) d.config link.route.history link.route.scope link.rule item key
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
  -- Use the same original observation for the scope and the displayed
  -- result. Only historical reads can invoke this optional receiver.
  let mounted : Option Hydra.Web.Jobsets.NamedPublication.Observer := do
    guard (g.assignment == 0)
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

def rejectNestedManagedKeys (options : Hydra.Config.JsonObj) : IO Unit := do
  if options.contains "managedSuccessor" then throw (IO.userError "set managedSuccessor at the top level")
  if options.contains "groupedManaged" then throw (IO.userError "set groupedManaged at the top level")

def readQueue (value : Json) : IO (Config × Bool) := do
  let options ← IO.ofExcept value.getObj?
  rejectNestedManagedKeys options
  let holds ← IO.ofExcept (fromJson? (options.getD "readRouteHolds" (toJson false)))
  return (← IO.ofExcept (fromJson? value), holds)

structure ManagedSuccessor where
  id : Evaluator.JournalAuthority.Id
  route : Option Jobsets.RemoteEvaluator := none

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
    unless !readRouteHolds && publication.all (·.journalDirectory.isSome) && c.rule.placements.size > 1 &&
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

def parseManagedSuccessor (fields : Hydra.Config.JsonObj) :
    Hydra.Config.Validate String (Option ManagedSuccessor) :=
  match fields.get? "managedSuccessor" with
  | none => .ok none
  | some peer =>
    (Hydra.Config.fieldD fields "groupedManaged" false).andThen fun grouped =>
      if !grouped then .fail "managedSuccessor requires groupedManaged"
      else match peer.getObj? with
      | .error err => .fail err
      | .ok options =>
        let fieldCheck := Hydra.Config.checkFields options
          #["authority", "host", "port", "maxConcurrent", "deadlineMs", "reportReconstructionBytes"]
          (fun _ => "unexpected managedSuccessor field")
        let authCheck := (Hydra.Config.field (α := String) options "authority").andThen fun authority =>
          Hydra.Config.Validate.ofExcept (Evaluator.JournalAuthority.parse authority)
        let routeCheck :=
          (fun host port maxConc deadline recon => (host, port, maxConc, deadline, recon)) <$>
            Hydra.Config.optField (α := String) options "host" <*>
            Hydra.Config.optField (α := Nat) options "port" <*>
            Hydra.Config.optField (α := Nat) options "maxConcurrent" <*>
            Hydra.Config.optField (α := Nat) options "deadlineMs" <*>
            Hydra.Config.optField (α := Nat) options "reportReconstructionBytes"
        (fieldCheck *> Prod.mk <$> authCheck <*> routeCheck).andThen
          fun (id, (host?, port?, maxConc?, deadline?, recon?)) =>
            let checks :=
              Hydra.Config.Validate.guard (maxConc?.all fun mc => 0 < mc && mc ≤ 256)
                "invalid managedSuccessor maxConcurrent" *>
              Hydra.Config.Validate.guard (deadline?.all (0 < ·))
                "invalid managedSuccessor deadlineMs" *>
              Hydra.Config.Validate.guard (recon?.all fun bytes => 0 < bytes && bytes < UInt32.size)
                "invalid managedSuccessor reportReconstructionBytes"
            let builtRoute := match host?, port? with
              | none, none => .ok none
              | some host, some port =>
                Hydra.Config.Validate.ensure
                  (Hydra.Transport.Grpc.validClientHost host && 0 < port && port < UInt16.size)
                  "invalid managedSuccessor host or port"
                  (some ⟨id.val, host, port, none⟩)
              | _, _ => .fail "managedSuccessor route requires both host and port"
            (checks *> builtRoute).map fun route => some ⟨id, route⟩

def journalBackedPub (pub : Option Json) : Bool :=
  pub.all fun p => p == .null ||
    (Hydra.Config.decodeObj p (Hydra.Config.optField (α := Json) · "journal")).toOption.join.isSome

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
      (target : Option HydraWebGateway.ManagedWarm.ManagedSuccessor)
  | direct (config : Jobsets.Config) (remote : Option Jobsets.RemoteConfig)
  | scheduled (jobsets : Array Jobsets.Jobset) (remote : Jobsets.RemoteConfig) (fallbackIets : Option String)
      (publication : Option HydraWebGateway.NamedPublication.Receiver)

private def readConfig (config : Json) : IO Gateway := do
  let (fields, grouped, target) ← IO.ofExcept <| Hydra.Config.decodeObj config fun fields =>
    (fun g t => (fields, g, t)) <$>
      Hydra.Config.fieldD fields "groupedManaged" false <*>
      HydraWebGateway.ManagedWarm.parseManagedSuccessor fields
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
        HydraWebGateway.ManagedWarm.journalBackedPub (options.get? "namedPublication") && !controlled do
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
    HydraWebGateway.ManagedWarm.rejectNestedManagedKeys options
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

private def provisionNotifications (database : System.FilePath) : IO Unit := do
  unless database.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute database path")
  let some configured ← IO.getEnv "HYDRA_WEB_SQLITE"
    | throw (IO.userError "set HYDRA_WEB_SQLITE to the absolute SQLite client path")
  let executable := System.FilePath.mk configured
  unless executable.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute SQLite client path")
  let history ← Hydra.Controller.Notifications.SQLite.provision executable database
  IO.println history.identity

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
  | .provisionNotifications database => provisionNotifications database
  | .provisionPostgresNotifications serviceFile service => do
    let writer ← Jobsets.BuildNotifications.postgresService ⟨service, serviceFile⟩
    let history ← Hydra.Controller.Notifications.Postgres.provision writer
    IO.println history.identity
  | .provisionPostgresNotificationSource file => do
    let remote ← Hydra.Cli.readJsonWith file fun config =>
      Hydra.Config.decodeObj config (Hydra.Config.field (α := Jobsets.RemoteConfig) · "remote")
    IO.println (← remote.provisionNotificationSource)
  | .listen args =>
    Command.listen usage readConfig withService args (routes := fun
      | .portfolio _ routes => some routes
      | _ => none)

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs execute
