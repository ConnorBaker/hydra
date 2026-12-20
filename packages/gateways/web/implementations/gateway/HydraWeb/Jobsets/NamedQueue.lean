module

public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.NamedObservation
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.Recovery.DirectObservation
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionSQLite.ResourceReserved
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueSQLite.DurableQueue.Capacity
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraAdmission.EvaluationEnrollment
public import HydraAdmission.EvaluationEnrollment.Selection
public import HydraAdmissionSQLite.GrantProposalJournal
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.SQLiteMode
public import HydraWeb.Jobsets.NamedResult
public import HydraWeb.Jobsets.RouteLoad
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraTransport.Grpc
import HydraSqlApi.Batch
import HydraFoundation.Config

/-! In scheduled mode the gateway registers a trigger, reads the original
attributed evaluator journal and observes realization decisions. The queue
consumers alone initiate evaluation, register positive reports and execute
charged work. A launch claim records possible execution, never success. -/

public section

namespace Hydra.Web.Jobsets.NamedQueue

open Lean Hydra.Jobset Hydra.Controller Hydra.Completion

open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Optional projection of the scheduler's startup configuration. -/
structure SchedulerRoster where
  /-- The queue's registration database. -/
  registrations : System.FilePath
  /-- The realization consumer's ledger, pool and route configuration. -/
  consumer : NamedRealizationConsumer.Config

instance : FromJson SchedulerRoster where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    SchedulerRoster.mk <$>
      Hydra.Config.field fields "registrations" <*>
      Hydra.Config.Validate.ofExcept (fromJson? json)

structure Config where
  ledger : System.FilePath
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  evaluation : EvaluationEnrollment.Schedule
  /-- Optional read-only routes for historical observations of successful realizations. -/
  resultWorkers : Option (Array NamedRealizationConsumer.Route) := none
  /-- Read optional diagnostics only after a checked worker output. -/
  readActivities : Bool := false
  /-- Allow reads from the protected named ledger for configured result claimants. -/
  readRetainedObservations : Bool := false
  /-- Publish reservation usage across the whole pool, including other jobsets. -/
  readCapacity : Bool := false
  /-- Challenge disclosed scheduler routes on each operations read. -/
  readRouteChecks : Bool := false
  /-- Disclose counts across all jobsets for each realization claimant. -/
  readRouteHolds : Bool := false
  /-- Independently assigned meter for each disclosed route. -/
  routeLoads : Option RouteLoad.Manifest := none
  /-- Private observation supplied by the named scheduler launcher. -/
  proposalDirectory : Option System.FilePath := none
  /-- Opt in to publishing realization route IDs for this queue. -/
  schedulerRoster : Option SchedulerRoster := none

instance : FromJson Config where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    Config.mk <$>
      Hydra.Config.field fields "ledger" <*>
      Hydra.Config.field fields "pool" <*>
      Hydra.Config.field fields "resourceLimits" <*>
      Hydra.Config.Validate.ofExcept (EvaluationEnrollment.Schedule.decode json) <*>
      Hydra.Config.optField fields "resultWorkers" <*>
      Hydra.Config.fieldD fields "readActivities" false <*>
      Hydra.Config.fieldD fields "readRetainedObservations" false <*>
      Hydra.Config.fieldD fields "readCapacity" false <*>
      Hydra.Config.fieldD fields "readRouteChecks" false <*>
      Hydra.Config.fieldD fields "readRouteHolds" false <*>
      Hydra.Config.optField fields "routeLoads" <*>
      Hydra.Config.optField fields "proposalDirectory" <*>
      Hydra.Config.optField fields "schedulerRoster"

/-- Validate the startup inventory against the effective queue configuration.
The operator must supply the same configuration to the scheduler. -/
def Config.checkRoster (config : Config) (database : System.FilePath) : Except String Unit := do
  let some roster := config.schedulerRoster | do
    if config.readRouteHolds then throw "readRouteHolds requires a scheduler roster"
    if config.readRouteChecks then throw "readRouteChecks requires a scheduler roster"
    return ()
  let consumer := roster.consumer
  let sorted := fun (limits : Array ResourceReservation.Limit) => limits.qsort (fun x y => x.name < y.name)
  unless roster.registrations == database && consumer.ledger == config.ledger &&
      consumer.pool == config.pool && sorted consumer.resourceLimits == sorted config.resourceLimits do
    throw "scheduler roster must match the registration database, ledger, pool and limits"
  discard <| consumer.clients (fun _ => ())

/-- Expose only claimant IDs from the realization consumer. Historical
result readers and possible placement offers are separate configurations. -/
def Config.realizationRoutes (config : Config) : Option (Array UInt64) :=
  config.schedulerRoster.map fun roster => roster.consumer.realizationWorkers.map (·.claimant)

/-- Candidate authorities to check against configured routes at startup.
A legacy placement continues to use its original single producer. -/
def Config.evaluationPlacements (config : Config) : Option (Array EvaluationEnrollment.Alternative) :=
  match config.evaluation with
  | .single _ => none
  | .alternatives first others => some (#[first] ++ others)

/-- One original evaluation assignment. Include all three fields when
reusing accounting results across requests. -/
structure EvaluationGrant where
  authority : String
  operation : UInt64
  assignment : Nat
  deriving BEq

/-- The gateway receives just the registration and observation operations. -/
structure Gateway where
  enroll : DurableService → DurableService
  /-- Select the journal and its cited reports using the same granted assignment. -/
  evaluation : DurableReceipt → IO (Option (EvaluationGrant × Array (SelectedIntent × Key)))
  /-- Keep the winning assignment and outcome together in the authority's entry.
  The optional message describes launch progress while a decision is pending. -/
  progress : Key → IO (Authorized.Entry × Option String)
  results : Nat → NamedResult.Reader
  /-- Reuse the confirmed result's route for optional, read-only enrichment. -/
  activityRoute : UInt64 → Option (String × Transport.Grpc.Endpoint) := fun _ => none
  resources : IO (Option (Array PoolResource)) := pure none
  routeChecks : IO (Option (Array RouteObservation)) := pure none
  /-- Complete ordered reading of unreleased assignments, if supplied. -/
  routeHolds : IO (Option (Array RouteHold)) := pure none
  routeLoads : IO (Option (Array RouteLoad)) := pure none

private def parse (bytes : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? bytes | throw "invalid scheduled work binding"
  Json.parse text

private def offers (config : Config) (json : Json) (attempt : Evaluator.Journal.Attempt) :
    Except String (Array EvaluationEnrollment.GrantOffer) := do
  let fields ← json.getObj?
  unless fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" do
    throw "missing scheduled evaluator enrollment"
  let expanded ← EvaluationEnrollment.expand json attempt
  let rows ← expanded.getObjValAs? (Array Json) "placements"
  rows.mapM fun offer => do
    let descriptor ← (DurableQueue.Capacity.Mode.named config.resourceLimits).descriptor offer
    EvaluationEnrollment.grantOffer (← offer.getObjValAs? UInt64 "operation")
      (← offer.getObjValAs? UInt64 "claimant") descriptor

/-- Recover the original placement offers from one retained launch binding. -/
def decodeOffers (config : Config) (binding : ByteArray) (attempt : Evaluator.Journal.Attempt) :
    Except String (Array EvaluationEnrollment.GrantOffer) :=
  parse binding >>= fun json => offers config json attempt

/-- Check every offer at the largest possible invocation before registration. -/
def enroll (config : Config) (service : DurableService) : DurableService :=
  let (field, value) := config.evaluation.field
  service.withField field value fun json => do
    discard <| offers config json ⟨DurableQueue.lastEvaluation, 0⟩

/-- Exclude the original grant's authority even if placement order changed.
A single placement takes its authority from the freshly resolved producer. -/
def restartSchedule (schedule : EvaluationEnrollment.Schedule) (previous : String)
    (fresh : ProducerBinding) : Option EvaluationEnrollment.Schedule := do
  match schedule with
  | .single _ =>
    let authority ← fresh.authority
    guard (Evaluator.JournalAuthority.valid authority && authority != previous)
    return schedule
  | .alternatives first others =>
    let next :: rest := (first :: others.toList).filter (·.authority != previous) | none
    return .alternatives next rest.toArray

/-- A fresh scheduled evaluation needs a positively identified parent grant.
Read the retained enrollment and citations without consulting the old journal.
Only the new invocation can consume the new offer set. -/
def Gateway.restart (gateway : Gateway) (config : Config) (service : DurableService) :
    String → String → String → Restart → IO RestartResult :=
  service.restart fun parent fresh => do
    let some (grant, _) ← gateway.evaluation parent | return none
    let some schedule := restartSchedule config.evaluation grant.authority fresh | return none
    return some (NamedQueue.enroll { config with evaluation := schedule } service)

/-- Verify a retained launch registration against the durable receipt and decode its raw JSON. -/
@[expose, reducible]
def _root_.Hydra.Web.Jobsets.DurableReceipt.verifyRegistration
    (lookup : ByteArray → ByteArray → IO (Option (JobsetRunRegistry.Run ByteArray ByteArray)))
    (run : DurableReceipt) (missingMsg invalidMsg mismatchMsg : String)
    (requireEpoch : Bool := false) :
    IO (JobsetRunRegistry.Run ByteArray ByteArray × Json) := do
  let some registered ← lookup (toJson run.scope).compress.toUTF8 run.triggerId.toUTF8
    | throw (IO.userError missingMsg)
  let some text := String.fromUTF8? registered.binding
    | throw (IO.userError invalidMsg)
  let raw ← IO.ofExcept (Json.parse text)
  let retained : LaunchBinding ← IO.ofExcept (fromJson? raw)
  unless registered.attempt == run.attempt && registered.request == run.request &&
      retained == run.binding && (!requireEpoch || retained.producer.historyEpoch.isSome) do
    throw (IO.userError mismatchMsg)
  return (registered, raw)

/-- Recover the offers for this registered trigger, independently of current policy. -/
def registeredOffers (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (config : Config) (run : DurableReceipt) : IO (Array EvaluationEnrollment.GrantOffer) := do
  let (_, json) ← run.verifyRegistration registry.lookup
    "missing scheduled evaluator enrollment" "invalid scheduled work binding"
    "scheduled registration does not match this trigger"
  IO.ofExcept (offers config json run.attempt)

/-- Recover the original grant from the committed roster, independent of
current policy and whether its reservation is still held. No grant means
there is no journal to read yet. -/
def winner (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (config : Config) (store : ReservedStore) (run : DurableReceipt) :
    IO (Option (String × UInt64 × Nat)) := do
  let enrolled ← registeredOffers registry config run
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let reads ← enrolled.mapM fun (authority, operation, request) => do
    return (authority, operation, ← store.lookupGrantReceipt key operation request)
  IO.ofExcept (EvaluationEnrollment.selectGrant reads.toList)

/-- Verify a physical citation against an independently recovered producer.
The selection still belongs to the registered logical attempt. -/
def citedReportAt (run : DurableReceipt) (authority : String) (operation : UInt64) (assignment : Nat)
    (attempt : Evaluator.Journal.Attempt) (source : ByteArray) (intent : SelectedIntent) :
    Except String (String × Array (String × Option String)) := do
  let doc ← parse intent.evidence
  let (name, output, rAuth, rInv, rAtt, rBind, rOp, rAssign, rOrd, outputs, derivation) ←
    Hydra.Config.decodeObj doc fun obj =>
      Hydra.Config.fieldWith obj "headlessReport" fun ref =>
        Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj ref fun rObj =>
          (fun nm out au inv att bnd op asg ord outs drv =>
            (nm, out, au, inv, att, bnd, op, asg, ord, outs, drv)) <$>
            Hydra.Config.field rObj "name" <*>
            Hydra.Config.field rObj "output" <*>
            Hydra.Config.field rObj "authority" <*>
            Hydra.Config.field rObj "invocation" <*>
            Hydra.Config.field rObj "attempt" <*>
            Hydra.Config.field rObj "binding" <*>
            Hydra.Config.field rObj "operation" <*>
            Hydra.Config.field rObj "assignment" <*>
            Hydra.Config.field rObj "ordinal" <*>
            Hydra.Config.field rObj "outputs" <*>
            Hydra.Config.field rObj "derivation"
  unless intent.origin.attempt == run.attempt && attempt.invocation == run.attempt.invocation &&
      authority == rAuth &&
      rInv == toString run.attempt.invocation &&
      rAtt == toString attempt.number &&
      rBind == Sql.encodeBlob source &&
      rOp == toString operation && rAssign == toString assignment &&
      rOrd == toString intent.ordinal && name == intent.origin.name &&
      output == intent.origin.selection && run.binding.selections.contains ⟨name, output⟩ do
    throw "scheduled realization does not cite this trigger's evaluation grant and selection"
  unless outputs.any (·.1 == output) do throw "the scheduled report lacks the selected output"
  return (derivation, outputs)

/-- Ordinary citations use the attempt and source in the original registration. -/
def citedReport (run : DurableReceipt) (authority : String) (operation : UInt64) (assignment : Nat)
    (intent : SelectedIntent) : Except String (String × Array (String × Option String)) :=
  citedReportAt run authority operation assignment run.attempt run.binding.producer.reportSource intent

/-- Observe the registered prefix for one exact invocation and attempt, in
registration order. The provider pins this history to the trigger registry
and reservation authority. An unavailable history must fail the read. -/
abbrev ReportReader := Evaluator.Journal.Attempt → IO (Array (SelectedIntent × Key))

/-- Check every cited row before forwarding any results. The producer may
still be emitting reports, so an empty prefix says nothing about completion. -/
def selected (read : ReportReader)
    (encode : String → Array (String × Option String) → ByteArray) (run : DurableReceipt)
    (authority : String) (operation : UInt64) (assignment : Nat) :
    IO (Array (SelectedIntent × Key)) := do
  let rows ← read run.attempt
  rows.mapM fun (intent, key) => do
    let (drv, outputs) ← IO.ofExcept (citedReport run authority operation assignment intent)
    return ({ intent with evidence := encode drv outputs }, key)

private def progress (store : ReservedStore) (launches : Agent.Recovery.Journal UInt64 UInt64 String)
    (key : Key) : IO (Authorized.Entry × Option String) := do
  let entry ← store.authority key
  if let .terminal .. := entry then return (entry, none)
  let some dispatch ← store.dispatch key | return (entry, none)
  match ← launches.read key dispatch with
  | .claimed | .retiredClaimed => return (entry, some "The worker claimed launch permission. Execution is unconfirmed.")
  | _ => return (entry, some "The scheduler granted a realization")

/-- All optional calls for a page share a deadline, including across workers.
When authorized, a retained observation of the winning claimant takes
precedence. Only a clean miss permits the live probe. The gateway never
asks to bind, launch, settle or refresh a store path. -/
def openResults (sqlite database : System.FilePath) (store : ReservedStore)
    (scope : String) (workers : Array NamedRealizationConsumer.Route) (activities retained : Bool) :
    IO ((Nat → NamedResult.Reader) × (UInt64 → Option (String × Transport.Grpc.Endpoint))) := do
  let some lineage := store.lineage | throw (IO.userError "missing named result lineage")
  let mut routes : Std.HashMap UInt64 Transport.Grpc.Endpoint := {}
  for worker in workers do
    let timeout := worker.timeoutMs.getD 5000
    unless !worker.host.trimAscii.isEmpty && 0 < worker.port && worker.port < UInt16.size &&
        0 < timeout && !routes.contains worker.claimant do
      throw (IO.userError "expected distinct result claimants, host, port and positive timeout")
    routes := routes.insert worker.claimant ⟨worker.host, worker.port.toUInt16, timeout⟩
  let reader : Nat → NamedResult.Reader := fun started q => do
    try
      -- Reserve most of the five-second frontend timeout for the mandatory reads.
      let deadline := started + 1000
      if routes.isEmpty || (← IO.monoMsNow) ≥ deadline then return none
      let some dispatch ← ResourceReservedSQLite.successfulDispatch sqlite database lineage scope q.key
        | return none
      let some route := routes[dispatch.claimant]? | return none
      unless dispatch.assignment == q.assignment do return none
      let h : Agent.Control.DispatchHandle := ⟨q.key, dispatch⟩
      if retained then
        if (← IO.monoMsNow) ≥ deadline then return none
        if let some (ev, rows) ← Agent.NamedObservation.readUsing
            (Agent.Recovery.DirectObservation.read sqlite database lineage) scope h then
          return NamedResult.recorded q h ev (if activities then rows else none)
      let untilMs := min deadline (← route.deadline)
      NamedResult.probe q scope h (WorkerDispatch.ScopedTransport.viaGrpc
        (fun service method body => route.callBefore untilMs service method body))
    catch _ => return none
  return (reader, fun claimant => if activities then routes[claimant]?.map (scope, ·) else none)

/-- Recover the grant before checking any cited reports. -/
def readAssignment (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (config : Config) (store : ReservedStore)
    (rows : DurableReceipt → String → UInt64 → Nat → IO (Array (SelectedIntent × Key)))
    (run : DurableReceipt) : IO (Option (EvaluationGrant × Array (SelectedIntent × Key))) := do
  let some (authority, operation, assignment) ← winner registry config store run
    | return none
  let reports ← rows run authority operation assignment
  return some (EvaluationGrant.mk authority operation assignment, reports)

private structure SQLiteEnv where
  sqlite : System.FilePath
  config : Config
  lineage : LedgerLineage
  identity : String

private def readResourcesM : ReaderT SQLiteEnv (OptionT IO) (Array PoolResource) := fun env => do
  guard env.config.readCapacity
  let .ok loads ← OptionT.lift <| (ResourceReservedSQLite.scopedCapacity env.sqlite env.config.ledger
    env.lineage env.identity env.config.pool).toBaseIO | failure
  let limits := env.config.resourceLimits.qsort (fun x y => x.name < y.name)
  guard (loads.map (fun l => (l.name, l.limit)) == limits.map (fun l => (l.name, l.maximum)))
  loads.mapM fun row =>
    if h : row.held ≤ row.limit then
      return (⟨row.name, row.limit, row.held, h⟩ : PoolResource)
    else failure

/-- Sample all dimensions together through the scheduler's capacity reader.
Guard both original identities and the configured pool in that transaction.
An unavailable reading must never appear as a pool with no charges. -/
def readResources (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array PoolResource)) :=
  (readResourcesM.run ⟨sqlite, config, lineage, identity⟩).run

/-- A partial or reordered reading cannot supply zeros for missing routes. -/
def checkedHolds (routes : Array UInt64) (counts : Array (UInt64 × Nat)) :
    Option (Array RouteHold) :=
  let rows := counts.map fun (id, n) => RouteHold.mk id n
  if rows.map (·.claimant) = routes then some rows else none

private def readRouteHoldsM : ReaderT SQLiteEnv (OptionT IO) (Array RouteHold) := fun env => do
  guard env.config.readRouteHolds
  let routes ← OptionT.mk (pure env.config.realizationRoutes)
  let counts ← OptionT.lift <| (ResourceReservedSQLite.scopedHeldCounts env.sqlite env.config.ledger
    env.lineage env.identity env.config.pool DurableQueue.firstRealization
    DurableQueue.lastRealization routes).toBaseIO
  let raw ← OptionT.mk (pure counts.toOption)
  OptionT.mk (pure (checkedHolds routes raw))

/-- Read the realization interval only. The grant remains counted until
release even when the work is terminal or a successor has taken over. -/
def readRouteHolds (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array RouteHold)) :=
  (readRouteHoldsM.run ⟨sqlite, config, lineage, identity⟩).run

/-- Check one scheduler route against the queue pins captured at open. -/
def checkRoute (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) : IO RouteObservation := do
  let timeout := min remaining (min 500 (worker.timeoutMs.getD 500))
  let answered ← Agent.Grpc.RouteCheck.client ⟨worker.host, worker.port.toUInt16, timeout⟩
    ⟨history, scope, worker.claimant⟩
  return ⟨worker.claimant, if answered then .answered else .unconfirmed⟩

private def readRouteChecksM (config : Config) (history scope : String) (cursor : Std.Mutex Nat) :
    OptionT IO (Array RouteObservation) := do
  guard config.readRouteChecks
  let roster ← OptionT.mk (pure config.schedulerRoster)
  let workers := roster.consumer.realizationWorkers
  let start ← OptionT.lift <| cursor.atomically do
    let start ← get
    set ((start + 1) % workers.size)
    return start
  let deadline := (← OptionT.lift IO.monoMsNow) + 1000
  let mut checks := workers.map fun w => (⟨w.claimant, .skipped⟩ : RouteObservation)
  for offset in [:min workers.size 16] do
    let i := (start + offset) % workers.size
    let some worker := workers[i]? | break
    let remaining := deadline - (← OptionT.lift IO.monoMsNow)
    if remaining == 0 then break
    checks := checks.setIfInBounds i (← OptionT.lift <| checkRoute history scope worker remaining)
  return checks

/-- Advance the starting point by one on each read so slow workers cannot
permanently exclude later routes. Report in the original roster order. -/
def readRouteChecks (config : Config) (history scope : String) (cursor : Std.Mutex Nat) :
    IO (Option (Array RouteObservation)) :=
  (readRouteChecksM config history scope cursor).run

def Config.checkLoads (config : Config) (history scope : String) : Except String Unit := do
  let some manifest := config.routeLoads | return ()
  let some roster := config.schedulerRoster | throw "route loads require a scheduler roster"
  manifest.validate roster.consumer.realizationWorkers history scope

/-- A meter manifest describes a previously activated ledger. Reject a
crossed manifest before the gateway provisions either SQLite history.
The opened handles are checked again before publishing the callback. -/
private def preflightLoads (sqlite : System.FilePath) (config : Config) : IO Unit := do
  let some _ := config.routeLoads | return
  unless ← config.ledger.pathExists do throw (IO.userError "route loads require an existing ledger")
  let (history, some scope) ← Agent.ReservationScope.observeSQLite sqlite config.ledger .named
    | throw (IO.userError "route loads require an activated worker scope")
  IO.ofExcept (config.checkLoads history scope)

private def loadGuardM : ReaderT SQLiteEnv IO Unit := fun env =>
  discard <| ResourceReservedSQLite.scopedCapacity env.sqlite env.config.ledger env.lineage
    env.identity env.config.pool

def loadGuard (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO Unit :=
  loadGuardM.run ⟨sqlite, config, lineage, identity⟩

def readMeter (source : RouteLoad.Source) := WarmPool.Pressure.readFile source.meter.sample

private def readRouteLoadsM : ReaderT SQLiteEnv (OptionT IO) (Array RouteLoad) := fun env => do
  let manifest ← OptionT.mk (pure env.config.routeLoads)
  let .ok () := env.config.checkLoads env.lineage.identity env.identity | failure
  OptionT.lift <| RouteLoad.observe manifest.sources readMeter (loadGuardM.run env) RouteLoad.utcMs

def readRouteLoads (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array RouteLoad)) :=
  (readRouteLoadsM.run ⟨sqlite, config, lineage, identity⟩).run

/-- Open the queue's two protected histories and pin the registry to its
configured completion authority. Jobsets share this single named ledger.
Each deployment preserves both histories, including their identity binding. -/
def openSQLiteWithIdentity (sqlite database : System.FilePath) (config : Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (encode : String → Array (String × Option String) → ByteArray) : IO (Gateway × LedgerLineage × String) := do
  unless config.ledger.isAbsolute do throw (IO.userError "expected an absolute named queue ledger path")
  IO.ofExcept (config.checkRoster database)
  preflightLoads sqlite config
  let mode := DurableQueue.Capacity.Mode.named config.resourceLimits
  IO.ofExcept (mode.validate config.pool)
  IO.ofExcept config.evaluation.validate
  for placement in config.evaluation.placements do
    discard <| IO.ofExcept (ResourceReservation.Binding.encode ⟨"", placement.demand⟩)
    for charge in placement.demand do
      unless config.resourceLimits.any (fun limit => limit.name == charge.name && charge.units ≤ limit.maximum) do
        throw (IO.userError "the evaluator demand does not fit this queue")
  discard <| SQLiteGrantProposalJournal.openJournal sqlite config.ledger config.pool
  mode.bind sqlite config.ledger
  let store ← ResourceReservedSQLite.openStore sqlite config.ledger config.pool config.resourceLimits
  DurableQueue.SQLiteIdentity.bind sqlite database config.ledger true
  let identity ← Agent.ReservationScope.readNamedSQLite sqlite config.ledger
  let binding := Json.mkObj [("namedQueue.v1", toJson identity), ("pool", toJson config.pool),
    ("limits", toJson (config.resourceLimits.qsort (fun left right => left.name < right.name)))]
  SQLiteMode.bind sqlite database (.namedQueue binding.compress.toUTF8)
  DurableQueue.SQLiteIdentity.pin sqlite database identity
  let launches ← Agent.Recovery.openNamedSQLite sqlite config.ledger
  let (results, activityRoute) ← openResults sqlite config.ledger store.authority identity (config.resultWorkers.getD #[])
    config.readActivities config.readRetainedObservations
  let evaluation := readAssignment registry config store.authority
    (selected (SQLiteRealizationRegistration.byAttempt sqlite database) encode)
  let some lineage := store.authority.lineage | throw (IO.userError "missing named queue lineage")
  IO.ofExcept (config.checkLoads lineage.identity identity)
  let cursor ← Std.Mutex.new 0
  return (⟨enroll config, evaluation, progress store.authority launches, results, activityRoute,
    readResources sqlite config lineage identity, readRouteChecks config lineage.identity identity cursor,
    readRouteHolds sqlite config lineage identity, readRouteLoads sqlite config lineage identity⟩, lineage, identity)

/-- Open the scheduled observations without a batched reader. -/
def openSQLite (sqlite database : System.FilePath) (config : Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (encode : String → Array (String × Option String) → ByteArray) : IO Gateway := do
  return (← openSQLiteWithIdentity sqlite database config registry encode).1

end Hydra.Web.Jobsets.NamedQueue
