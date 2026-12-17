import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedObservation
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.Recovery.DirectObservation
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved
import HydraQueue.DurableQueue.RequestRange
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmission.EvaluationEnrollment
import HydraAdmission.EvaluationEnrollment.Selection
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistryRealizationApi.RealizationRegistration
import HydraRegistrySQLite.RealizationRegistration
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.SQLiteMode
import HydraWeb.Jobsets.NamedResult
import HydraWeb.Jobsets.RouteLoad
import HydraQueueSQLite.NamedRealizationConsumer
import HydraTransport.Grpc

/-! In scheduled mode the gateway registers a trigger, reads the original
attributed evaluator journal and observes realization decisions. The queue
consumers alone initiate evaluation, register positive reports and execute
charged work. A launch claim records possible execution, never success. -/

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
  fromJson? json := do return ⟨← json.getObjValAs? _ "registrations", ← fromJson? json⟩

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
  fromJson? json := do
    return {
      ledger := ← json.getObjValAs? System.FilePath "ledger"
      pool := ← json.getObjValAs? String "pool"
      resourceLimits := ← json.getObjValAs? (Array ResourceReservation.Limit) "resourceLimits"
      evaluation := ← EvaluationEnrollment.Schedule.decode json
      resultWorkers := ← json.getObjValAs? (Option (Array NamedRealizationConsumer.Route)) "resultWorkers"
      readActivities := ← fromJson? ((← json.getObj?).getD "readActivities" (toJson false))
      readRetainedObservations := ← fromJson? ((← json.getObj?).getD "readRetainedObservations" (toJson false))
      readCapacity := ← fromJson? ((← json.getObj?).getD "readCapacity" (toJson false))
      readRouteChecks := ← fromJson? ((← json.getObj?).getD "readRouteChecks" (toJson false))
      readRouteHolds := ← fromJson? ((← json.getObj?).getD "readRouteHolds" (toJson false))
      routeLoads := ← json.getObjValAs? (Option RouteLoad.Manifest) "routeLoads"
      proposalDirectory := ← json.getObjValAs? (Option System.FilePath) "proposalDirectory"
      schedulerRoster := ← json.getObjValAs? (Option SchedulerRoster) "schedulerRoster" }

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

/-- Every accepted roster restart retains exactly the ordered alternatives
whose journal differs from the parent's. -/
theorem restartSchedule_alternatives (first : EvaluationEnrollment.Alternative) (others : Array EvaluationEnrollment.Alternative)
    (previous : String) (fresh : ProducerBinding) (next : EvaluationEnrollment.Alternative) (rest : Array EvaluationEnrollment.Alternative) :
    restartSchedule (.alternatives first others) previous fresh = some (.alternatives next rest) ↔
      (first :: others.toList).filter (·.authority != previous) = next :: rest.toList := by
  unfold restartSchedule
  dsimp only
  cases h : (first :: others.toList).filter (·.authority != previous) with
  | nil => simp
  | cons head tail => simp [← Array.toList_inj]

/-- A single target requires a protected authority distinct from the parent. -/
theorem restartSchedule_single (placement : EvaluationEnrollment.Placement) (previous : String)
    (fresh : ProducerBinding) :
    restartSchedule (.single placement) previous fresh = some (.single placement) ↔
      ∃ authority, fresh.authority = some authority ∧
        Evaluator.JournalAuthority.valid authority ∧ authority ≠ previous := by
  unfold restartSchedule
  cases h : fresh.authority with
  | none => simp
  | some authority =>
    simp [guard]
    split <;> simp_all
    assumption

/-- A fresh scheduled evaluation needs a positively identified parent grant.
Read the retained enrollment and citations without consulting the old journal.
Only the new invocation can consume the new offer set. -/
def Gateway.restart (gateway : Gateway) (config : Config) (service : DurableService) :
    String → String → String → Restart → IO RestartResult :=
  service.restart fun parent fresh => do
    let some (grant, _) ← gateway.evaluation parent | return none
    let some schedule := restartSchedule config.evaluation grant.authority fresh | return none
    return some (NamedQueue.enroll { config with evaluation := schedule } service)

/-- Recover the offers for this registered trigger, independently of current policy. -/
def registeredOffers (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (config : Config) (run : DurableReceipt) : IO (Array EvaluationEnrollment.GrantOffer) := do
  let some registered ← registry.lookup (toJson run.scope).compress.toUTF8 run.triggerId.toUTF8
    | throw (IO.userError "missing scheduled evaluator enrollment")
  let json ← IO.ofExcept (parse registered.binding)
  let retained : LaunchBinding ← IO.ofExcept (fromJson? json)
  unless registered.attempt == run.attempt && registered.request == run.request &&
      retained == run.binding do
    throw (IO.userError "scheduled registration does not match this trigger")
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
  let reference ← (← parse intent.evidence).getObjVal? "headlessReport"
  let field := fun name => reference.getObjValAs? String name
  let name ← reference.getObjValAs? (List String) "name"
  let output ← field "output"
  unless intent.origin.attempt == run.attempt && attempt.invocation == run.attempt.invocation &&
      authority == (← field "authority") &&
      (← field "invocation") == toString run.attempt.invocation &&
      (← field "attempt") == toString attempt.number &&
      (← field "binding") == Sql.encodeBlob source &&
      (← field "operation") == toString operation && (← field "assignment") == toString assignment &&
      (← field "ordinal") == toString intent.ordinal && name == intent.origin.name &&
      output == intent.origin.selection && run.binding.selections.contains ⟨name, output⟩ do
    throw "scheduled realization does not cite this trigger's evaluation grant and selection"
  let outputs ← reference.getObjValAs? (Array (String × Option String)) "outputs"
  unless outputs.any (·.1 == output) do throw "the scheduled report lacks the selected output"
  return (← field "derivation", outputs)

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
private def openResults (sqlite database : System.FilePath) (store : ReservedStore)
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

/-- Sample all dimensions together through the scheduler's capacity reader.
Guard both original identities and the configured pool in that transaction.
An unavailable reading must never appear as a pool with no charges. -/
def readResources (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array PoolResource)) := do
  unless config.readCapacity do return none
  try
    let loads ← ResourceReservedSQLite.scopedCapacity sqlite config.ledger lineage identity config.pool
    let limits := config.resourceLimits.qsort (fun x y => x.name < y.name)
    unless loads.map (fun l => (l.name, l.limit)) == limits.map (fun l => (l.name, l.maximum)) do
      return none
    let mut result := #[]
    for row in loads do
      if h : row.held ≤ row.limit then
        result := result.push (⟨row.name, row.limit, row.held, h⟩ : PoolResource)
      else return none
    return some result
  catch _ => return none

/-- A disabled publication performs no capacity observation. -/
theorem readResources_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readCapacity = false) :
    readResources sqlite config lineage identity = pure none := by
  simp [readResources, disabled]

/-- A partial or reordered reading cannot supply zeros for missing routes. -/
def checkedHolds (routes : Array UInt64) (counts : Array (UInt64 × Nat)) :
    Option (Array RouteHold) :=
  let rows := counts.map fun (id, n) => RouteHold.mk id n
  if rows.map (·.claimant) = routes then some rows else none

theorem checkedHolds_exact {routes : Array UInt64} {counts : Array (UInt64 × Nat)}
    {rows : Array RouteHold} (read : checkedHolds routes counts = some rows) :
    rows.map (·.claimant) = routes ∧ rows.map (fun row => (row.claimant, row.held)) = counts := by
  simp only [checkedHolds] at read
  split at read
  · cases read
    exact ⟨by assumption, by simp [Array.map_map, Function.comp_def]⟩
  · contradiction

/-- Read the realization interval only. The grant remains counted until
release even when the work is terminal or a successor has taken over. -/
def readRouteHolds (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array RouteHold)) := do
  unless config.readRouteHolds do return none
  let some routes := config.realizationRoutes | return none
  let counts ← (ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity
    config.pool DurableQueue.firstRealization DurableQueue.lastRealization routes).toBaseIO
  return counts.toOption.bind (checkedHolds routes)

theorem readRouteHolds_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.readRouteHolds = false) :
    readRouteHolds sqlite config lineage identity = pure none := by
  simp [readRouteHolds, disabled]

/-- Check one scheduler route against the queue pins captured at open. -/
def checkRoute (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) : IO RouteObservation := do
  let timeout := min remaining (min 500 (worker.timeoutMs.getD 500))
  let answered ← Agent.Grpc.RouteCheck.client ⟨worker.host, worker.port.toUInt16, timeout⟩
    ⟨history, scope, worker.claimant⟩
  return ⟨worker.claimant, if answered then .answered else .unconfirmed⟩

/-- An affirmative observation uses this exact worker and both original pins. -/
theorem checkRoute_answered (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) {s t : ST.Internal.Void IO.RealWorld} {row : RouteObservation}
    (read : checkRoute history scope worker remaining s = .ok row t)
    (answer : row.response = .answered) :
    row.claimant = worker.claimant ∧
      Agent.Grpc.RouteCheck.client
        ⟨worker.host, worker.port.toUInt16, min remaining (min 500 (worker.timeoutMs.getD 500))⟩
        ⟨history, scope, worker.claimant⟩ s = .ok true t := by
  unfold checkRoute at read
  obtain ⟨reply, _, call, read⟩ := EST.bind_ok.mp read
  cases read
  cases reply
  · contradiction
  · exact ⟨rfl, call⟩

/-- Advance the starting point by one on each read so slow workers cannot
permanently exclude later routes. Report in the original roster order. -/
def readRouteChecks (config : Config) (history scope : String) (cursor : Std.Mutex Nat) :
    IO (Option (Array RouteObservation)) := do
  unless config.readRouteChecks do return none
  let some roster := config.schedulerRoster | return none
  let workers := roster.consumer.realizationWorkers
  let start ← cursor.atomically do
    let start ← get
    set ((start + 1) % workers.size)
    return start
  let deadline := (← IO.monoMsNow) + 1000
  let mut checks := workers.map fun w => (⟨w.claimant, .skipped⟩ : RouteObservation)
  for offset in [:min workers.size 16] do
    let i := (start + offset) % workers.size
    let some worker := workers[i]? | break
    let remaining := deadline - (← IO.monoMsNow)
    if remaining == 0 then break
    checks := checks.set! i (← checkRoute history scope worker remaining)
  return some checks

theorem readRouteChecks_disabled (config : Config) (history scope : String) (cursor : Std.Mutex Nat)
    (disabled : config.readRouteChecks = false) :
    readRouteChecks config history scope cursor = pure none := by
  simp [readRouteChecks, disabled]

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

def loadGuard (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO Unit :=
  discard <| ResourceReservedSQLite.scopedCapacity sqlite config.ledger lineage identity config.pool

def readMeter (source : RouteLoad.Source) := WarmPool.Pressure.readFile source.meter.sample

def readRouteLoads (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array RouteLoad)) := do
  let some manifest := config.routeLoads | return none
  let .ok () := config.checkLoads lineage.identity identity | return none
  return some (← RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
    RouteLoad.utcMs)

/-- Every enabled result has the ordered roster of the activation at open,
even if all meters were unavailable. Each successful cut checks that same
history, worker scope and pool after the samples. -/
theorem readRouteLoads_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteLoad}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : readRouteLoads sqlite config lineage identity s = .ok (some rows) t) :
    config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ∃ manifest, config.routeLoads = some manifest ∧ manifest.history = lineage.identity ∧
      manifest.scope = identity ∧
      RouteLoad.observe manifest.sources readMeter (loadGuard sqlite config lineage identity)
        RouteLoad.utcMs s = .ok rows t := by
  unfold readRouteLoads at ok
  cases disclosed : config.routeLoads <;> rw [disclosed] at ok
  case none => cases ok
  rename_i manifest
  dsimp only at ok
  cases valid : config.checkLoads lineage.identity identity <;> rw [valid] at ok
  case error => cases ok
  rename_i value
  cases value
  obtain ⟨_, _, measured, ok⟩ := EST.bind_ok.mp ok
  cases ok
  unfold Config.checkLoads at valid
  rw [disclosed] at valid
  dsimp only at valid
  cases roster : config.schedulerRoster <;> rw [roster] at valid
  case none => cases valid
  obtain ⟨history, scope, ordered⟩ := RouteLoad.Manifest.bound valid
  refine ⟨?_, manifest, rfl, history, scope, measured⟩
  have ids := congrArg (Array.map Prod.fst) ordered
  simp [Config.realizationRoutes, roster, (RouteLoad.observe_exact measured).1]
  simpa [Array.map_map, Function.comp_def, RouteLoad.address] using ids.symm

theorem readRouteLoads_disabled (sqlite : System.FilePath) (config : Config)
    (lineage : LedgerLineage) (identity : String) (disabled : config.routeLoads = none) :
    readRouteLoads sqlite config lineage identity = pure none := by
  simp [readRouteLoads, disabled]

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

/-- A reported count vector comes from the enabled reader, with exactly
the configured claimants and the complete provider response in order. -/
theorem readRouteHolds_exact {sqlite : System.FilePath} {config : Config}
    {lineage : LedgerLineage} {identity : String} {rows : Array RouteHold}
    {s t : ST.Internal.Void IO.RealWorld}
    (read : readRouteHolds sqlite config lineage identity s = .ok (some rows) t) :
    config.readRouteHolds = true ∧ config.realizationRoutes = some (rows.map (·.claimant)) ∧
    ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity config.pool
      DurableQueue.firstRealization DurableQueue.lastRealization (rows.map (·.claimant)) s =
        .ok (rows.map (fun row => (row.claimant, row.held))) t := by
  unfold readRouteHolds at read
  cases enabled : config.readRouteHolds with
  | false => rw [enabled] at read; cases read
  | true =>
    simp only [enabled, ↓reduceIte] at read
    cases roster : config.realizationRoutes with
    | none => rw [roster] at read; cases read
    | some routes =>
      rw [roster] at read
      let query := ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger lineage identity
        config.pool DurableQueue.firstRealization DurableQueue.lastRealization routes
      obtain ⟨answer, _, raw, done⟩ := EST.bind_ok.mp read
      change EST.Out.ok (query.toBaseIO s).val (query.toBaseIO s).state = _ at raw
      unfold EIO.toBaseIO at raw
      cases call : query s with
      | error => rw [call] at raw; cases raw; cases done
      | ok counts =>
        rw [call] at raw
        cases raw
        change EST.Out.ok (checkedHolds routes counts) _ = _ at done
        obtain ⟨ok, rfl⟩ := EST.Out.ok.inj done
        obtain ⟨ids, values⟩ := checkedHolds_exact ok
        rw [ids, values]
        exact ⟨rfl, rfl, call⟩

set_option maxRecDepth 2048 in
/-- Opening a named queue checks the roster and installs the hold and load readers
with the lineage and worker scope returned by this same open. -/
theorem openSQLiteWithIdentity_observations {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity ∧
    config.checkLoads lineage.identity identity = .ok () ∧
    gateway.routeLoads = readRouteLoads sqlite config lineage identity := by
  unfold openSQLiteWithIdentity at opened
  split at opened
  case isFalse => cases opened
  obtain ⟨_, _, valid, opened⟩ := EST.bind_ok.mp opened
  constructor
  · cases check : config.checkRoster database <;> rw [check] at valid; cases valid
  · dsimp only at opened
    iterate 6
      apply EST.bind_ok.mp at opened
      obtain ⟨_, _, _, opened⟩ := opened
    obtain ⟨store, _, _, opened⟩ := EST.bind_ok.mp opened
    iterate 6
      obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
    cases pin : store.authority.lineage <;> rw [pin] at opened
    case none => cases opened
    obtain ⟨_, _, checked, opened⟩ := EST.bind_ok.mp opened
    obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
    cases opened
    refine ⟨rfl, ?_, rfl⟩
    cases check : config.checkLoads lineage.identity identity <;> rw [check] at checked; cases checked

theorem openSQLiteWithIdentity_holds {sqlite database : System.FilePath} {config : Config}
    {registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {encode : String → Array (String × Option String) → ByteArray}
    {gateway : Gateway} {lineage : LedgerLineage} {identity : String}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openSQLiteWithIdentity sqlite database config registry encode s =
      .ok (gateway, lineage, identity) t) :
    config.checkRoster database = .ok () ∧
    gateway.routeHolds = readRouteHolds sqlite config lineage identity := by
  obtain ⟨roster, holds, _⟩ := openSQLiteWithIdentity_observations opened
  exact ⟨roster, holds⟩

end Hydra.Web.Jobsets.NamedQueue
