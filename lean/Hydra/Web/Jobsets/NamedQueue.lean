import Hydra.Agent.Recovery
import Hydra.Agent.ReservationScope
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Controller.DurableQueue
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.EvaluationEnrollment
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteJobsetRunRegistry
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
  evaluationPlacement : EvaluationEnrollment.Placement
  /-- Optional read-only routes for historical observations of successful realizations. -/
  resultWorkers : Option (Array NamedRealizationConsumer.Route) := none
  deriving FromJson

/-- The gateway receives just the registration and observation operations. -/
structure Gateway where
  enroll : DurableService → DurableService
  selected : DurableReceipt → IO (Array (SelectedIntent × Key))
  /-- Keep the winning assignment and outcome together in the authority's entry.
  The optional message describes launch progress while a decision is pending. -/
  progress : Key → IO (Authorized.Entry × Option String)
  results : Nat → NamedResult.Reader

private def parse (bytes : ByteArray) : Except String Json := do
  let some text := String.fromUTF8? bytes | throw "invalid scheduled work binding"
  Json.parse text

private def offer (config : Config) (json : Json) (attempt : Evaluator.Journal.Attempt) :
    Except String (UInt64 × GrantRecovery.Request UInt64 String) := do
  let expanded ← EvaluationEnrollment.expand json attempt
  let #[offer] ← expanded.getObjValAs? (Array Json) "placements"
    | throw "expected one scheduled evaluator"
  let descriptor ← (DurableQueue.Capacity.Mode.named config.resourceLimits).descriptor offer
  return (← offer.getObjValAs? UInt64 "operation",
    ⟨← offer.getObjValAs? UInt64 "claimant", none, descriptor⟩)

/-- Check the largest possible invocation before committing to a trigger. -/
def enroll (config : Config) (service : DurableService) : DurableService :=
  service.withField "evaluationPlacement" (toJson config.evaluationPlacement) fun json => do
    discard <| offer config json ⟨DurableQueue.firstRealization - 1, 0⟩

private def citation (run : DurableReceipt) (operation : UInt64) (assignment : Nat)
    (encode : String → Array (String × Option String) → ByteArray) (intent : SelectedIntent) :
    Except String SelectedIntent := do
  let reference ← (← parse intent.evidence).getObjVal? "headlessReport"
  let field := fun name => reference.getObjValAs? String name
  let producer := run.binding.producer
  let name ← reference.getObjValAs? (List String) "name"
  let output ← field "output"
  unless producer.authority == some (← field "authority") &&
      (← field "invocation") == toString run.attempt.invocation &&
      (← field "attempt") == toString run.attempt.number &&
      (← field "binding") == Sql.encodeBlob producer.reportSource &&
      (← field "operation") == toString operation && (← field "assignment") == toString assignment &&
      (← field "ordinal") == toString intent.ordinal && name == intent.origin.name &&
      output == intent.origin.selection && run.binding.selections.contains ⟨name, output⟩ do
    throw "scheduled realization does not cite this trigger's evaluation grant and selection"
  let outputs ← reference.getObjValAs? (Array (String × Option String)) "outputs"
  unless outputs.any (·.1 == output) do throw "the scheduled report lacks the selected output"
  return { intent with evidence := encode (← field "derivation") outputs }

private def selected (sqlite database : System.FilePath) (config : Config) (store : ReservedStore)
    (encode : String → Array (String × Option String) → ByteArray) (run : DurableReceipt) :
    IO (Array (SelectedIntent × Key)) := do
  let rows ← SQLiteRealizationRegistration.byAttempt sqlite database run.attempt
  if rows.isEmpty then return #[]
  let some (_, registered) ← SQLiteJobsetRunRegistry.byInvocation sqlite database run.attempt.invocation
    | throw (IO.userError "missing scheduled evaluator enrollment")
  let (operation, request) ← IO.ofExcept (do offer config (← parse registered.binding) run.attempt)
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let some (.recorded (.granted assignment)) ← store.lookupGrantReceipt key operation request
    | throw (IO.userError "missing original scheduled evaluator grant")
  rows.mapM fun (intent, key) => do
    return (← IO.ofExcept (citation run operation assignment encode intent), key)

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
    (scope : String) (workers : Array NamedRealizationConsumer.Route) :
    IO (Nat → NamedResult.Reader) := do
  let some lineage := store.lineage | throw (IO.userError "missing named result lineage")
  let mut routes : Std.HashMap UInt64 Transport.Grpc.Endpoint := {}
  for worker in workers do
    let timeout := worker.timeoutMs.getD 5000
    unless !worker.host.trimAscii.isEmpty && 0 < worker.port && worker.port < UInt16.size &&
        0 < timeout && !routes.contains worker.claimant do
      throw (IO.userError "expected distinct result claimants, host, port and positive timeout")
    routes := routes.insert worker.claimant ⟨worker.host, worker.port.toUInt16, timeout⟩
  return fun started q => do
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

/-- Open the queue's two protected histories and pin the registry to its
configured completion authority. Jobsets share this single named ledger.
Each deployment preserves both histories, including their identity binding. -/
def openSQLite (sqlite database : System.FilePath) (config : Config)
    (encode : String → Array (String × Option String) → ByteArray) : IO Gateway := do
  unless config.ledger.isAbsolute do throw (IO.userError "expected an absolute named queue ledger path")
  let mode := DurableQueue.Capacity.Mode.named config.resourceLimits
  IO.ofExcept (mode.validate config.pool)
  for charge in config.evaluationPlacement.demand do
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
  let results ← openResults sqlite config.ledger store.authority identity (config.resultWorkers.getD #[])
  return ⟨enroll config, selected sqlite database config store.authority encode,
    progress store.authority launches, results⟩

end Hydra.Web.Jobsets.NamedQueue
