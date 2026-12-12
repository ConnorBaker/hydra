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
  deriving FromJson

abbrev Triggers := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray

/-- The gateway receives just the registration and observation operations. -/
structure Gateway where
  enroll : Triggers → Triggers
  selected : DurableReceipt → IO (Array (SelectedIntent × Key))
  progress : Key → IO (Status × Option String)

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

private def enroll (config : Config) (registry : Triggers) : Triggers :=
  { registry with ensure := fun scope trigger request candidate => do
      let fields ← IO.ofExcept (parse candidate >>= Json.getObj?)
      let json := Json.obj (fields.insert "evaluationPlacement" (toJson config.evaluationPlacement))
      -- Check the largest possible invocation before committing to a trigger.
      discard <| IO.ofExcept (offer config json ⟨DurableQueue.firstRealization - 1, 0⟩)
      registry.ensure scope trigger request json.compress.toUTF8 }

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
    (key : Key) : IO (Status × Option String) := do
  match ← store.read key with
  | .terminal .succeeded => return (.succeeded, none)
  | .terminal _ => return (.failed, none)
  | _ =>
    if let some dispatch ← store.dispatch key then
      match ← launches.read key dispatch with
      | .claimed | .retiredClaimed => return (.pending, some "The worker claimed launch permission. Execution is unconfirmed.")
      | _ => return (.pending, some "The scheduler granted a realization")
    return (.pending, none)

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
  return ⟨enroll config, selected sqlite database config store.authority encode, progress store.authority launches⟩

end Hydra.Web.Jobsets.NamedQueue
