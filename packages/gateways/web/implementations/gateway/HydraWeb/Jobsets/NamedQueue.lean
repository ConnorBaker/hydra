module

public import HydraJobsetApi.Service
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.NamedObservation
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraNixApi.DerivationEvidence
public import HydraPlanning.Planning.Baseline.Json
public import HydraElasticity.WarmPool.Pressure
public import HydraElasticityFiles.WarmPool.Pressure
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueueSQLite.DurableQueue.Capacity
public import HydraQueueSQLite.DurableQueue.Identity
public import HydraQueueSQLite.DurableQueue.ProposalFile
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.Recovery.DirectObservation
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionSQLite.ResourceReserved
public import HydraAdmission.EvaluationEnrollment
public import HydraAdmission.EvaluationEnrollment.Selection
public import HydraAdmissionSQLite.GrantProposalJournal
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistrySQLite.RealizationRegistration
public import HydraSqlApi.Batch
public import HydraSqlSQLite.Client
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.SQLiteMode
public import HydraWeb.Jobsets.CatalogSql
public import HydraTransport.Grpc
public import Std.Time
import HydraFoundation.Config

/-! Read-only result observation, route load monitoring, scheduled queue
coordination, and descending SQLite catalog reads for scheduled jobsets. -/

section
@[expose] public section

namespace Hydra.Web.Jobsets.NamedResult

open Hydra.Jobset Hydra.Agent Hydra.Agent.Control Hydra.Completion

open Hydra.Controller.WorkerDispatch

/-- The checked citation plus the successful assignment of this generation. -/
structure Query where
  /-- The realization request and generation registered for this selection. -/
  key : Key
  /-- The assignment that won the successful terminal decision. -/
  assignment : Authorized.Assignment
  /-- The segmented job name and output selected for this invocation. -/
  selection : Selection
  /-- The derivation in the cited evaluator report. -/
  derivationPath : String
  /-- The reported output names and any paths known at evaluation time. -/
  outputs : Array (String × Option String)

/-- Require the unique selected report entry and the exact path restriction
of the original named grant. A floating entry allows a worker to resolve
the path within the selected store namespace. -/
def agrees (q : Query) (h : DispatchHandle) (ev : Evidence) : Bool :=
  match LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor with
  | .error _ => false
  | .ok (_, work) => match work.storeDir with
    | none => false
    | some dir =>
      decide (q.key = h.key) && q.assignment == h.dispatch.assignment &&
        q.derivationPath == work.derivationPath && q.selection.output == work.outputName &&
        q.outputs.filter (·.1 == work.outputName) == #[(work.outputName, work.outputPath)] &&
        ev.derivationPath == work.derivationPath && ev.outputName == work.outputName &&
        work.outputPath.all (· == ev.outputPath) && work.originStore.isSome && work.targetStore.isSome &&
        (Evaluator.DerivationEvidence.request dir
          ⟨ev.derivationPath, #[(ev.outputName, some ev.outputPath)]⟩ ev.outputName).isOk

/-- Evidence from one exact assignment. No retention or live-store claim. -/
structure Result (q : Query) where
  /-- The original dispatch supplied to the worker observation. -/
  handle : DispatchHandle
  /-- The named result returned by the worker for this dispatch. -/
  evidence : Evidence
  /-- The result agrees with the assignment, grant and selected report entry. -/
  accepted : agrees q handle evidence = true
  /-- Optional diagnostics for the same dispatch and observed result. -/
  activities : Option Agent.Grpc.Activities.Rows := none
  /-- The result came from the protected observation history. -/
  recorded : Bool := false

/-- A missing observation does not change completion or the cited report. -/
abbrev Reader := (q : Query) → IO (Option (Result q))

/-- Preserve the successful report and add a worker result only when observed. -/
def Query.build (q : Query) (result : Option (Result q)) : Build :=
  let build := Build.scheduled q.selection .succeeded q.derivationPath q.outputs none
  match result with
  | none => build
  | some r => { build with
      outputPath := some r.evidence.outputPath
      activities := r.activities
      worker := some s!"claimant {r.handle.dispatch.claimant}"
      message := some "Worker-observed result. Current availability and retention are unverified." }

/-- The live probe requires a positive worker observation. -/
def probe (q : Query) (scope : String) (h : DispatchHandle) (transport : ScopedTransport) :
    IO (Option (Result q)) := do
  match ← (transport.send scope h .observe).toIO with
  | .ok (.observation (some snap)) =>
    unless snap.replyFitsPhase do return none
    match snap.localReply with
    | some (.ok ev) =>
      if accepted : agrees q h ev = true then return some ⟨h, ev, accepted, none, false⟩
      else return none
    | _ => return none
  | _ => return none

/-- Ask about an already confirmed result without repeating the worker
control request. A failed read leaves the original observation intact. -/
def Result.withActivities {q : Query} (r : Result q) (scope : String)
    (route : Transport.Grpc.Endpoint) (deadline : Nat) : BaseIO (Result q) := do
  if r.recorded then return r
  let query := Agent.Grpc.Activities.Query.mk scope r.handle r.evidence
  let reply ← (Agent.Grpc.Activities.client route deadline query).toBaseIO
  return match reply with
    | .ok (some rows) => { r with activities := some rows }
    | _ => r

/-- The retained path must pass the same citation check as a fresh observation.
Preserve the trace exactly as disclosed, including absence. -/
def recorded (q : Query) (h : DispatchHandle) (ev : Evidence)
    (rows : Option Agent.Grpc.Activities.Rows) : Option (Result q) :=
  if accepted : agrees q h ev then some ⟨h, ev, accepted, rows, true⟩ else none

end Hydra.Web.Jobsets.NamedResult

namespace Hydra.Web.Jobsets.RouteLoad

open Lean Hydra.Jobset Hydra.Controller Hydra.Controller.Planning Hydra.Controller.WarmPool

/-- Private mapping supplied independently of the collector and its samples. -/
structure Source where
  route : NamedRealizationConsumer.Route
  population : String
  meter : Baseline.FilePolicy
  deriving FromJson

/-- The roster and the meter assignments belong to one activated worker ledger. -/
structure Manifest where
  history : String
  scope : String
  sources : Array Source
  deriving FromJson

def address (route : NamedRealizationConsumer.Route) :=
  (route.claimant, route.host, route.port)

def Manifest.validate (manifest : Manifest) (routes : Array NamedRealizationConsumer.Route)
    (history scope : String) : Except String Unit := do
  unless manifest.history == history && manifest.scope == scope &&
      manifest.sources.map (address ·.route) == routes.map address do
    throw "route loads require the pinned history, scope and ordered scheduler endpoints"
  for source in manifest.sources do
    let file := source.meter
    unless !source.population.trimAscii.isEmpty && file.sample.isAbsolute &&
        !file.sample.toString.contains '\x00' && Pressure.identified file.expected &&
        file.maxAgeUsec > 0 && file.persistUsec > 0 do
      throw "route loads require a public population, absolute path, identified meter and time budgets"

def memory (pair : Baseline.Pair) : Option LoadMemory := do
  let bytes ← pair.last.memoryBytes
  match ← pair.meter.scope.memoryBasis with
  | .charged => return .charged bytes
  | .physicalFootprint => return .physicalFootprint bytes

/-- CPU is mandatory for this display. A missing gauge remains absent. -/
def classify (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair) : LoadSample :=
  let elapsed := pair.last.clockUsec - pair.first.clockUsec
  let delay := (cut - pair.lastAtMs) * 1000
  if pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut then
    match pair.first.cpuUsec, pair.last.cpuUsec, Pressure.rate pair with
    | some a, some b, some rate =>
      if a ≤ b then
        if elapsed + delay ≤ policy.maxAgeUsec ∧ delay ≤ policy.persistUsec then
          .recent pair.lastAtMs elapsed (b - a) rate (memory pair)
        else .stale pair.lastAtMs
      else .rejected
    | _, _, _ => .rejected
  else .rejected

def row (source : Source) (pair : Option Baseline.Pair) (cut : Option Nat) : RouteLoad :=
  let policy := source.meter.toPolicy
  let domain : LoadDomain := match policy.expected.scope.domain with
    | .process => .process
    | .ownedProcesses => .ownedProcesses
    | .resourceGroup => .resourceGroup
  let sample := match pair, cut with
    | some p, some t => classify t policy p
    | _, _ => .unavailable
  ⟨source.route.claimant, source.population, domain, cut, sample⟩

def project (sources : Array Source) (samples : Array (Option Baseline.Pair)) (cut : Option Nat) :=
  sources.mapIdx fun i source => row source (samples[i]?.join) cut

def utcMs : IO (Option Nat) := do
  let .ok stamp ← Std.Time.Timestamp.now.toBaseIO | return none
  let .ofNat ms := stamp.toMillisecondsSinceUnixEpoch.val | return none
  return some ms

abbrev Reader := Source → IO (Option Baseline.Pair)

/-- Keep individual read failures local, including missing files. -/
def sample (read : Reader) (source : Source) : IO (Option Baseline.Pair) := do
  try read source catch _ => return none

/-- Verify the worker activation after reading the independent samples.
On lost activation or missing time, publish no measurements for this read. -/
def observe (sources : Array Source) (read : Reader) (verify : IO Unit)
    (clock : IO (Option Nat)) : IO (Array RouteLoad) := do
  let samples ← sources.mapM (sample read)
  let cut ← try verify; clock catch _ => pure none
  return project sources samples cut

end Hydra.Web.Jobsets.RouteLoad

end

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
  /-- Optional attempt override for successor assignments (`assignment > 0`).
  Assignment-zero runs leave this as `none` and use `receipt.attempt`. -/
  evaluationAttempt : DurableReceipt → IO (Option Evaluator.Journal.Attempt) := fun _ => pure none
  /-- Optional expected report source override for successor assignments (`assignment > 0`).
  Assignment-zero runs leave this as `none` and use `receipt.binding.producer.reportSource`. -/
  evaluationSource : DurableReceipt → IO (Option ByteArray) := fun _ => pure none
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

/-- Sample all dimensions together through the scheduler's capacity reader.
Guard both original identities and the configured pool in that transaction.
An unavailable reading must never appear as a pool with no charges. -/
def readResources (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array PoolResource)) := OptionT.run do
  guard config.readCapacity
  let .ok loads ← OptionT.lift <| (ResourceReservedSQLite.scopedCapacity sqlite config.ledger
    lineage identity config.pool).toBaseIO | failure
  let limits := config.resourceLimits.qsort (fun x y => x.name < y.name)
  guard (loads.map (fun l => (l.name, l.limit)) == limits.map (fun l => (l.name, l.maximum)))
  loads.mapM fun row =>
    if h : row.held ≤ row.limit then
      return (⟨row.name, row.limit, row.held, h⟩ : PoolResource)
    else failure

/-- A partial or reordered reading cannot supply zeros for missing routes. -/
def checkedHolds (routes : Array UInt64) (counts : Array (UInt64 × Nat)) :
    Option (Array RouteHold) :=
  let rows := counts.map fun (id, n) => RouteHold.mk id n
  if rows.map (·.claimant) = routes then some rows else none

/-- Read the realization interval only. The grant remains counted until
release even when the work is terminal or a successor has taken over. -/
def readRouteHolds (sqlite : System.FilePath) (config : Config) (lineage : LedgerLineage)
    (identity : String) : IO (Option (Array RouteHold)) := OptionT.run do
  guard config.readRouteHolds
  let routes ← OptionT.mk (pure config.realizationRoutes)
  let counts ← OptionT.lift <| (ResourceReservedSQLite.scopedHeldCounts sqlite config.ledger
    lineage identity config.pool DurableQueue.firstRealization
    DurableQueue.lastRealization routes).toBaseIO
  let raw ← OptionT.mk (pure counts.toOption)
  OptionT.mk (pure (checkedHolds routes raw))

/-- Check one scheduler route against the queue pins captured at open. -/
def checkRoute (history scope : String) (worker : NamedRealizationConsumer.Route)
    (remaining : Nat) : IO RouteObservation := do
  let timeout := min remaining (min 500 (worker.timeoutMs.getD 500))
  let answered ← Agent.Grpc.RouteCheck.client ⟨worker.host, worker.port.toUInt16, timeout⟩
    ⟨history, scope, worker.claimant⟩
  return ⟨worker.claimant, if answered then .answered else .unconfirmed⟩

/-- Advance the starting point by one on each read so slow workers cannot
permanently exclude later routes. Report in the original roster order. -/
def readRouteChecks (config : Config) (history scope : String) (cursor : Std.Mutex Nat) :
    IO (Option (Array RouteObservation)) := OptionT.run do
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
    (identity : String) : IO (Option (Array RouteLoad)) := OptionT.run do
  let manifest ← OptionT.mk (pure config.routeLoads)
  let .ok () := config.checkLoads lineage.identity identity | failure
  OptionT.lift <| RouteLoad.observe manifest.sources readMeter
    (loadGuard sqlite config lineage identity) RouteLoad.utcMs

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
  return ({
    enroll := enroll config
    evaluation
    progress := progress store.authority launches
    results
    activityRoute
    resources := readResources sqlite config lineage identity
    routeChecks := readRouteChecks config lineage.identity identity cursor
    routeHolds := readRouteHolds sqlite config lineage identity
    routeLoads := readRouteLoads sqlite config lineage identity }, lineage, identity)

/-- Open the scheduled observations without a batched reader. -/
def openSQLite (sqlite database : System.FilePath) (config : Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (encode : String → Array (String × Option String) → ByteArray) : IO Gateway := do
  return (← openSQLiteWithIdentity sqlite database config registry encode).1

end Hydra.Web.Jobsets.NamedQueue

/-! Read a page of configured registrations and their intents, then consult
the named ledger for just that page. These are two separate observations.
Neither reading can authorize or initiate execution. -/

namespace Hydra.Web.Jobsets.NamedCatalog

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment
open RealizationHandoff (SelectedIntent)

private structure Enrollment where
  run : DurableReceipt
  roster : Array GrantOffer
  intents : Array (SelectedIntent × Key)

private def Enrollment.key (e : Enrollment) : Key :=
  ⟨e.run.attempt.invocation, e.run.attempt.number⟩

private def invalid := IO.userError "inconsistent SQLite catalog observation"

-- Use configured scope bytes to select the page before joining intents.
-- Read one extra invocation to decide whether to issue a continuation.
private def pageQuery (scopes : Array ByteArray) (before : Option Nat) (limit : Nat) : String :=
  let values := scopes.mapIdx fun i scope =>
    s!"({i}, X'{RegistrationSql.encodeHex scope}')"
  let configured := if values.isEmpty then "SELECT 0, NULL WHERE 0"
    else "VALUES " ++ String.intercalate "," values.toList
  let upper := before.elim "" fun n => s!"WHERE invocation < {n}"
  s!"WITH configured(idx, scope) AS ({configured}), page AS (
    SELECT idx, invocation, trigger, submission, binding FROM configured
    CROSS JOIN hydra_jobset_runs INDEXED BY hydra_jobset_runs_scope_order USING (scope)
    {upper} ORDER BY invocation DESC LIMIT {limit + 1})"

private def runRows := "
    SELECT idx || '|' || lower(hex(trigger)) || ':' || invocation || ':' ||
      lower(hex(submission)) || ':' || lower(hex(binding))
      FROM page ORDER BY invocation DESC;"

private def decodePage (limit : Nat) (rows : List String)
    (decode : Nat → String → IO α) : IO (Array α × Bool) := do
  let runs ← (rows.take limit).toArray.mapM fun row => do
    let [idx, encoded] := row.splitOn "|" | throw invalid
    let some i := idx.toNat? | throw invalid
    decode i encoded
  return (runs, rows.length > limit)

/-- Read configured registrations in descending invocation order, retaining
the scope index for each receipt decoder. The caller bounds the page size. -/
private def registryPage (sqlite database : System.FilePath) (scopes : Array ByteArray)
    (before : Option Nat) (limit : Nat) (decode : Nat → String → IO α) :
    IO (Array α × Bool) := do
  let page := pageQuery scopes before limit
  let text ← Hydra.Sql.readOnlySQLite sqlite database s!"
    BEGIN;
    SELECT NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation);
    {page}
    {runRows}
    COMMIT;"
  let "1" :: rows := text.splitOn "\n" | throw invalid
  decodePage limit rows decode

/-- Read the configured page and its original intents in one snapshot.
Check the ledger pin before decoding any registration. The caller bounds the
page size and compares the returned binding at the separate ledger read. -/
def scheduledPage (sqlite database : System.FilePath) (identity : String)
    (scopes : Array ByteArray) (before : Option Nat) (limit : Nat)
    (decode : Nat → String → IO α) :
    IO (Array α × Bool × Array (SelectedIntent × Hydra.Completion.Key) × String) := do
  unless identity.utf8ByteSize == 64 && (Hydra.Sql.decodeBlob identity).isSome do
    throw invalid
  let page := pageQuery scopes before limit
  let text ← Hydra.Sql.SQLite.query sqlite database s!"
    BEGIN;
    SELECT COALESCE((SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_identity WHERE singleton = 1
      AND NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)
      AND EXISTS (SELECT 1 FROM hydra_queue_ledger_pin WHERE singleton = 1 AND identity = X'{identity}')), 'missing');
    {page}
    {runRows}
    SELECT '-';
    {page}
    {SQLiteRealizationRegistration.selectionColumns}
      FROM (SELECT CAST(invocation AS TEXT) AS wanted FROM page ORDER BY page.invocation DESC LIMIT {limit})
      CROSS JOIN hydra_realization_intents ON invocation = wanted
        AND attempt_number = '0' ORDER BY request_id;
    COMMIT;"
  let binding :: rows := text.splitOn "\n" | throw invalid
  if binding == "missing" then throw invalid
  let (runs, rest) := rows.span (· != "-")
  let "-" :: intentRows := rest | throw invalid
  let intents ← SQLiteRealizationRegistration.decodeSelections (String.intercalate "\n" intentRows)
  let (entries, more) ← decodePage limit runs decode
  return (entries, more, intents, binding)

private def registration (scopes : Array Scope) (idx : Nat) (row : String) :
    IO (DurableReceipt × ByteArray) := do
  let some scope := scopes[idx]? | throw invalid
  CatalogSql.parseRun scope row

private def enrollments (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (identity : String) (scopes : Array Scope) (before : Option Nat) (limit : Nat) :
    IO (Array Enrollment × Bool × String) := do
  let (runs, more, intents, binding) ← scheduledPage sqlite database
    identity (scopes.map fun s => (toJson s).compress.toUTF8) before limit (registration scopes)
  let entries ← runs.mapM fun (run, raw) => do
    let roster ← IO.ofExcept (NamedQueue.decodeOffers config raw run.attempt)
    return (⟨run, roster, intents.filter (·.1.origin.attempt == run.attempt)⟩ : Enrollment)
  return (entries, more, binding)

private def assignment : Authorized.Entry → Option Nat
  | .unknown => none
  | .pending current => current
  | .terminal n _ => some n

/-- Attribute the evaluation decision only to the original enrolled grant.
A successor may hold the same key with a different assignment. -/
def correlated (entry : Authorized.Entry) (reads : List GrantRead) :
    Except String (Option SelectedGrant) :=
  match selectGrant reads with
  | .error err => .error err
  | .ok grant =>
    if grant.map (·.2.2) == assignment entry then .ok grant
    else .error "scheduled evaluator assignment changed"

/-- Attach only the batch token and checked ordinal to an already visible
winning route. Registration, grant and proposal are independent observations. -/
private def annotate (batch : Option ProposalBatch.Batch) (scope : ProposalBatch.Scope)
    (evaluation : Bool) (key : Key) (work : Work)
    (enrolled : GrantObservation → IO Bool) : IO Work := do
  let some batch := batch | return work
  let some grant := work.grant | return work
  let row : ProposalBatch.Row :=
    ⟨evaluation, key.request, key.generation, grant.operation, grant.claimant⟩
  let some index := batch.index? scope row | return work
  unless (← (enrolled grant).toBaseIO).toOption == some true do return work
  return { work with proposal := some ⟨batch.token, index + 1⟩ }

/-- Reindex within one already filtered catalog page. Retain the order of
matching proposals without publishing how many other jobs came before them. -/
def visiblePositions (runs : Array CatalogRun) : Array CatalogRun :=
  let positions := runs.flatMap fun run =>
    (#[run.evaluation] ++ run.builds.map (·.work)).filterMap fun work =>
      work.proposal.map (·.position)
  let update := fun (work : Work) =>
    { work with proposal := work.proposal.map fun p =>
      { p with position := 1 + (positions.filter (· < p.position)).size } }
  runs.map fun run =>
    { run with
      evaluation := update run.evaluation
      builds := run.builds.map fun build => { build with work := update build.work } }

private def ledger (readGrants : Bool) (sqlite : System.FilePath) (config : NamedQueue.Config)
    (reader : Option ProposalBatch.Reader) (lineage : LedgerLineage)
    (identity binding : String) (entries : Array Enrollment) : IO (Array CatalogRun) := do
  let mut requests := #[]
  for e in entries do
    requests := requests.push (e.key, e.roster)
    for (_, key) in e.intents do
      requests := requests.push (key, #[])
  let mut rest ← ResourceReservedSQLite.decisionPage sqlite config.ledger lineage identity binding requests
    (if readGrants then some CatalogSql.observe else none)
  let scope : ProposalBatch.Scope := ⟨lineage.identity, identity, config.pool⟩
  let batch ← match readGrants, reader with
    | true, some read => do pure (← (read scope).toBaseIO).toOption.join
    | _, _ => pure none
  let mut runs := #[]
  for e in entries do
    let (key, entry, winner, reads) :: xs := rest | throw invalid
    unless key == e.key do throw invalid
    let evaluation ← annotate batch scope true key (winner.getD (CatalogSql.work key entry)) fun g =>
      pure (e.roster.any fun (_, op, call) => op == g.operation && call.claimant == g.claimant)
    rest := xs
    let grant ← IO.ofExcept (correlated entry reads)
    let mut builds := #[]
    for (intent, key) in e.intents do
      let some (authority, op, n) := grant | throw invalid
      discard <| IO.ofExcept (NamedQueue.citedReport e.run authority op n intent)
      let (actual, decision, winner, []) :: xs := rest | throw invalid
      unless actual == key do throw invalid
      let work ← annotate batch scope false key (winner.getD (CatalogSql.work key decision)) fun g => do
        let offers ← DurableQueue.placements (.named config.resourceLimits) intent.evidence (intent := some intent)
        return offers.any (fun offer => offer.operation == g.operation && offer.claimant == g.claimant)
      rest := xs
      builds := builds.push {
        selection := ⟨intent.origin.name, intent.origin.selection⟩,
        ordinal := some intent.ordinal, work : CatalogBuild }
    runs := runs.push {
      project := e.run.scope.1, name := e.run.scope.2,
      handle := DurableService.handle e.run, attempt := some e.run.attempt.number.toNat,
      evaluation, builds : CatalogRun }
  unless rest.isEmpty do throw invalid
  return if batch.isSome then visiblePositions runs else runs

private def checkedPage (source : CatalogSource) (token : String) (q : CatalogQuery)
    (runs : Array CatalogRun) (more : Bool) : IO CatalogResult := do
  let next : Option CatalogCursor := if more then runs.back?.map fun run => ⟨token, run.handle.id⟩ else none
  let page : Catalog := ⟨source, token, runs, next⟩
  unless page.valid q do throw invalid
  return .page page

private def validateCatalogQuery (targets : Array Jobset) (token : String) (q : CatalogQuery)
    (extraOk : Bool := true) : IO (Option (Array Scope)) := do
  unless q.valid && q.limit ≤ maxHistoryPageSize && extraOk do throw invalid
  if q.before.any (fun c => c.scope != token || c.id > 9223372036854775807) then return none
  return some (targets.map fun job => (job.project, job.name))

/-- The ordinary remote SQLite registry supplies registrations only.
Consult no evaluator, completion service or worker. -/
def readRegistry (sqlite database : System.FilePath) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) : IO CatalogResult := do
  let some scopes ← validateCatalogQuery targets token q | return .expired
  let (rows, more) ← registryPage sqlite database
    (scopes.map fun s => (toJson s).compress.toUTF8) (q.before.map (·.id)) q.limit (registration scopes)
  let runs := rows.map fun (run, _) =>
    { project := run.scope.1, name := run.scope.2, handle := DurableService.handle run,
             attempt := some run.attempt.number.toNat, evaluation := {}, builds := #[] : CatalogRun }
  checkedPage .registry token q runs more

/-- Page in descending admission order. The caller supplies the identities
from the same open gateway, its fixed visible targets and its lifetime token.
The grant lookup follows the registration cut and can observe later progress. -/
def read (sqlite database : System.FilePath) (config : NamedQueue.Config)
    (lineage : LedgerLineage) (identity : String) (targets : Array Jobset)
    (token : String) (q : CatalogQuery) (readGrants := false) : IO CatalogResult := do
  let some scopes ← validateCatalogQuery targets token q (Agent.ReservationScope.valid identity)
    | return .expired
  let (entries, more, binding) ← enrollments sqlite database config identity scopes
    (q.before.map (·.id)) q.limit
  let reader := config.proposalDirectory.map DurableQueue.ProposalFile.reader
  let runs ← ledger readGrants sqlite config reader lineage identity binding entries
  checkedPage .scheduled token q runs more

end Hydra.Web.Jobsets.NamedCatalog
