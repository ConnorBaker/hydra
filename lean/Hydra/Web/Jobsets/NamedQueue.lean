import Hydra.Agent.Recovery
import Hydra.Agent.ReservationScope
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Controller.DurableQueue
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.EvaluationEnrollment
import Hydra.Controller.EvaluationEnrollment.Selection
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Web.Jobsets.Durable
import Hydra.Web.Jobsets.SQLiteMode
import Hydra.Web.Jobsets.NamedResult
import Hydra.Controller.NamedRealizationConsumer.SQLite
import Hydra.Transport.Grpc

/-! In scheduled mode the gateway registers a trigger, reads the original
attributed evaluator journal and observes realization decisions. The queue
consumers alone initiate evaluation, register positive reports and execute
charged work. A launch claim records possible execution, never success. -/

namespace Hydra.Web.Jobsets.NamedQueue

open Lean Hydra.Jobset Hydra.Controller Hydra.Completion
open Hydra.Controller.RegistrationSql (SelectedIntent)

structure Config where
  ledger : System.FilePath
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  evaluation : EvaluationEnrollment.Schedule
  /-- Optional read-only routes for historical observations of successful realizations. -/
  resultWorkers : Option (Array NamedRealizationConsumer.Route) := none
  /-- Read optional diagnostics only after a checked worker output. -/
  readActivities : Bool := false

instance : FromJson Config where
  fromJson? json := do
    return {
      ledger := ← json.getObjValAs? System.FilePath "ledger"
      pool := ← json.getObjValAs? String "pool"
      resourceLimits := ← json.getObjValAs? (Array ResourceReservation.Limit) "resourceLimits"
      evaluation := ← EvaluationEnrollment.Schedule.decode json
      resultWorkers := ← json.getObjValAs? (Option (Array NamedRealizationConsumer.Route)) "resultWorkers"
      readActivities := ← fromJson? ((← json.getObj?).getD "readActivities" (toJson false)) }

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

/-- Check every offer at the largest possible invocation before registration. -/
def enroll (config : Config) (service : DurableService) : DurableService :=
  let (field, value) := config.evaluation.field
  service.withField field value fun json => do
    discard <| offers config json ⟨DurableQueue.firstRealization - 1, 0⟩

/-- Recover the offers for this registered trigger, independently of current policy. -/
def registeredOffers (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (config : Config) (run : DurableReceipt) : IO (Array EvaluationEnrollment.GrantOffer) := do
  let some registered ← registry.lookup (toJson run.scope).compress.toUTF8 run.triggerId.toUTF8
    | throw (IO.userError "missing scheduled evaluator enrollment")
  let json ← IO.ofExcept (parse registered.binding)
  let retained : LaunchBinding ← IO.ofExcept (fromJson? json)
  unless registered.attempt == run.attempt && registered.request == (toJson run.force).compress.toUTF8 &&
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

/-- Check the cited producer grant, report identity, selection and output
before using an intent as evidence for this registered invocation. -/
def citedReport (run : DurableReceipt) (authority : String) (operation : UInt64) (assignment : Nat)
    (intent : SelectedIntent) : Except String (String × Array (String × Option String)) := do
  let reference ← (← parse intent.evidence).getObjVal? "headlessReport"
  let field := fun name => reference.getObjValAs? String name
  let producer := run.binding.producer
  let name ← reference.getObjValAs? (List String) "name"
  let output ← field "output"
  unless intent.origin.attempt == run.attempt && authority == (← field "authority") &&
      (← field "invocation") == toString run.attempt.invocation &&
      (← field "attempt") == toString run.attempt.number &&
      (← field "binding") == Sql.encodeBlob producer.reportSource &&
      (← field "operation") == toString operation && (← field "assignment") == toString assignment &&
      (← field "ordinal") == toString intent.ordinal && name == intent.origin.name &&
      output == intent.origin.selection && run.binding.selections.contains ⟨name, output⟩ do
    throw "scheduled realization does not cite this trigger's evaluation grant and selection"
  let outputs ← reference.getObjValAs? (Array (String × Option String)) "outputs"
  unless outputs.any (·.1 == output) do throw "the scheduled report lacks the selected output"
  return (← field "derivation", outputs)

private def selected (sqlite database : System.FilePath)
    (encode : String → Array (String × Option String) → ByteArray) (run : DurableReceipt)
    (authority : String) (operation : UInt64) (assignment : Nat) :
    IO (Array (SelectedIntent × Key)) := do
  let rows ← SQLiteRealizationRegistration.byAttempt sqlite database run.attempt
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
Only the exact claimant can supply a positive observation. The gateway never
asks to bind, launch, settle or refresh a store path. -/
private def openResults (sqlite database : System.FilePath) (store : ReservedStore)
    (scope : String) (workers : Array NamedRealizationConsumer.Route) (activities : Bool) :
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
      let untilMs := min deadline (← route.deadline)
      NamedResult.probe q scope ⟨q.key, dispatch⟩ (WorkerDispatch.ScopedTransport.viaGrpc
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

/-- Open the queue's two protected histories and pin the registry to its
configured completion authority. Jobsets share this single named ledger.
Each deployment preserves both histories, including their identity binding. -/
def openSQLiteWithIdentity (sqlite database : System.FilePath) (config : Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (encode : String → Array (String × Option String) → ByteArray) : IO (Gateway × LedgerLineage × String) := do
  unless config.ledger.isAbsolute do throw (IO.userError "expected an absolute named queue ledger path")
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
    config.readActivities
  let evaluation := readAssignment registry config store.authority (selected sqlite database encode)
  let some lineage := store.authority.lineage | throw (IO.userError "missing named queue lineage")
  return (⟨enroll config, evaluation, progress store.authority launches, results, activityRoute⟩, lineage, identity)

/-- Open the scheduled observations without a batched reader. -/
def openSQLite (sqlite database : System.FilePath) (config : Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (encode : String → Array (String × Option String) → ByteArray) : IO Gateway := do
  return (← openSQLiteWithIdentity sqlite database config registry encode).1

end Hydra.Web.Jobsets.NamedQueue
