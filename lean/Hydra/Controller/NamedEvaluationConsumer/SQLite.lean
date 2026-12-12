module

public import Hydra.Controller.NamedEvaluationConsumer
public import Hydra.Controller.NamedEvaluationMaterialization
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Controller.DurableQueue.SQLiteCursor
import Hydra.Controller.RemoteEvaluationWork.Quiescence
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Evaluator.JournalAuthority
import Lean.Data.Json

/-! Consume existing named-capacity evaluator grants from a headless queue.
The hold inventory is a wake source. The exact grant and dispatch check
authorizes Start, and an independently observed seal can settle an older hold.
Report consumers can read the attributed journal throughout this process. -/

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Lean (FromJson Json fromJson?)

/-- A route to the trusted evaluator journal that owns an enrolled profile. -/
public structure Route where
  /-- Stable journal label retained in the evaluator descriptor. -/
  authority : String
  /-- The claimant admitted to this route. -/
  claimant : UInt64
  /-- IPv4 evaluator endpoint. -/
  host : String
  /-- Native evaluator port. -/
  port : Nat
  /-- Per-call deadline in milliseconds. -/
  timeoutMs : Option Nat := none
  /-- Explicit trust in successful exit of a direct, non-managed producer
  as whole-attempt evidence for this route. -/
  trustDirectSuccess : Option Bool := none
  /-- Permit atomic refusal of superseded unused attempts. Requires unique
  journal attempts across all grants and a matching evaluator authority. -/
  enablePrelaunch : Option Bool := none
  deriving FromJson

/-- Configuration for reading an existing named-capacity queue and routing
its granted evaluation work. -/
public structure Config where
  /-- SQLite executable, normally provided by the Nix app. -/
  sqlite : Option System.FilePath := none
  /-- Path of the queue's initialized named-capacity ledger. -/
  ledger : System.FilePath
  /-- Immutable scope name from the queue configuration. -/
  pool : String
  /-- The exact fixed limits of this queue. -/
  resourceLimits : Array Limit
  /-- Trusted route for each served evaluator authority. -/
  evaluators : Array Route
  /-- Original queue registration path, required for report selection. -/
  registrations : Option System.FilePath := none
  /-- Opt in to registering realization intents as positive reports arrive. -/
  materialization : Option NamedEvaluationMaterialization.Config := none
  /-- Maximum number of held attempts advanced concurrently in a pass. -/
  evaluationBatch : Option Nat := none
  /-- Poll interval in milliseconds. -/
  interval : Option Nat := none
  deriving FromJson

private def advanceHeld (store : ResourceReservation.Store)
    (routes : Std.HashMap String (Route × Endpoint StartFailure))
    (held : ResourceReservedSQLite.HeldGrant) : IO Unit := do
  let call := held.call
  let descriptor ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  let some (route, endpoint) := routes[descriptor.authority]?
    | throw (IO.userError "the granted evaluator authority has no configured route")
  advance store endpoint call held.assignment (·.quiescent (route.trustDirectSuccess.getD false))
    (route.enablePrelaunch.getD false)

private def routes (configured : Array Route) (endpointFor : Route → Except String (Endpoint StartFailure)) :
    IO (Std.HashMap String (Route × Endpoint StartFailure)) := do
  let mut routes := {}
  for route in configured do
    unless !route.authority.trimAscii.isEmpty && !route.host.trimAscii.isEmpty &&
        0 < route.port && route.port < UInt16.size && 0 < route.timeoutMs.getD 5000 do
      throw (IO.userError "configure a named evaluator with an IPv4 address, port, and positive deadline")
    if routes.contains route.authority then
      throw (IO.userError "configure each evaluator authority once")
    let endpoint ← IO.ofExcept (endpointFor route)
    unless endpoint.authority == route.authority && endpoint.claimant == route.claimant do
      throw (IO.userError "the evaluator adapter returned the wrong authority or claimant")
    match endpoint with
    | .legacy _ =>
      if route.enablePrelaunch.getD false || route.authority.startsWith JournalAuthority.marker then
        throw (IO.userError "a protected evaluator requires an authority-bound adapter")
    | .bound _ =>
      unless route.enablePrelaunch.getD false do
        throw (IO.userError "enable prelaunch for a protected evaluator")
    routes := routes.insert route.authority (route, endpoint)
  if routes.isEmpty then throw (IO.userError "configure at least one evaluator route")
  return routes

private def openQueue (config : Config) : IO (System.FilePath × ResourceReservation.Store) := do
  let some sqlite ← (match config.sqlite with
    | some file => pure (some file)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "set HYDRA_SCHEDULER_SQLITE or configure an absolute SQLite executable")
  unless sqlite.isAbsolute && config.ledger.isAbsolute do
    throw (IO.userError "configure absolute SQLite executable and ledger paths")
  let named ← SQLiteHistory.query sqlite config.ledger "
    SELECT EXISTS (SELECT 1 FROM hydra_queue_capacity_mode WHERE mode = 'named')
       AND EXISTS (SELECT 1 FROM hydra_queue_registration_binding WHERE singleton = 1);"
  unless named == "1" do
    throw (IO.userError "expected an initialized named-capacity queue ledger")
  let store ← ResourceReservedSQLite.openStore sqlite config.ledger config.pool config.resourceLimits
  return (sqlite, store)

/-- Advance a bounded page of held evaluations at each wake. Bounded reads
also find terminal or superseded assignments awaiting physical release.
Failures leave holds charged and other calls in the page can proceed. The
persisted scan position is a consideration hint, separate from authority. -/
public def run (config : Config) (maximumEvaluation : UInt64) (once : Bool)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Unit := do
  let batch := config.evaluationBatch.getD 8
  let interval := config.interval.getD 1000
  unless 0 < batch && batch ≤ 32 && 0 < interval && interval < UInt32.size do
    throw (IO.userError "configure an evaluation batch of 1 through 32 and a positive uint32 poll interval")
  let routes ← routes config.evaluators endpointFor
  let (sqlite, store) ← openQueue config
  let reports ← config.materialization.mapM fun policy => do
    let some registrations := config.registrations
      | throw (IO.userError "headless report materialization requires the queue registrations path")
    NamedEvaluationMaterialization.openSweep sqlite config.ledger registrations store config.resourceLimits
      maximumEvaluation batch policy (fun authority => routes[authority]?.map Prod.snd)
  let roster := config.evaluators.map fun route => (route.authority, toString route.claimant)
  let observe ← DurableQueue.SQLiteCursor.openEvaluationSweep sqlite config.ledger roster
  let page := fun after => ResourceReservedSQLite.heldPage sqlite config.ledger maximumEvaluation after batch
  repeat
    if ← IO.checkCanceled then return
    let reportTask ← reports.mapM fun sweep => IO.asTask (prio := .dedicated) sweep
    let result ← (do
      let cursor ← observe
      let rows ← page cursor.after
      let rows ← if rows.isEmpty && cursor.after.isSome then page none else pure rows
      let workers ← rows.mapM fun row => IO.asTask (prio := .dedicated) (advanceHeld store routes row)
      let mut failed := false
      for (row, worker) in rows.zip workers do
        if let .error cause ← IO.wait worker then
          failed := true
          IO.eprintln s!"hydra-scheduler: held evaluation {row.anchor}: {cause}"
      if let some last := rows.back? then discard <| cursor.advance last.anchor
      if failed && once then throw (IO.userError "the evaluation pass had unavailable observations")
      : IO Unit).toBaseIO
    let reportResult ← reportTask.mapM fun task => do
      return ← IO.wait task
    if let .error cause := result then
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: evaluation sweep: {cause}"
    if let some (.error cause) := reportResult then
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: report sweep: {cause}"
    if once && reportResult.any (fun observation => observation.toOption == some true) then
      throw (IO.userError "the report sweep had unavailable observations")
    if once then return
    IO.sleep interval.toUInt32

/-- Read the headless consumer configuration and run the configured queue. -/
public def runFile (file : System.FilePath) (maximumEvaluation : UInt64) (once : Bool)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Unit := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  run config maximumEvaluation once endpointFor

private structure Replacement where
  request : Nat
  generation : Nat
  operation : Nat
  claimant : Nat
  expected : Option Nat
  descriptor : String
  assignment : Nat
  nextAttempt : Nat
  nextOperation : Nat
  nextToken : Array Nat
  deriving FromJson

private def Replacement.original (intent : Replacement) (maximumEvaluation : UInt64) :
    Except String GrantCall := do
  unless intent.request ≤ maximumEvaluation.toNat &&
      [intent.generation, intent.operation, intent.claimant, intent.nextAttempt,
        intent.nextOperation].all (· < UInt64.size) && intent.nextToken.all (· < 256) do
    throw "invalid replacement request range, grant identifier, attempt or token"
  return ⟨⟨intent.request.toUInt64, intent.generation.toUInt64⟩, intent.operation.toUInt64,
    ⟨intent.claimant.toUInt64, intent.expected, intent.descriptor⟩⟩

-- Browser selections and citations remain tied to the original producer.
-- Check the bound enrollment even if this invocation omits materialization.
private def checkHeadless (config : Config) (sqlite : System.FilePath) (key : Key) : IO Unit := do
  let some registrations := config.registrations
    | throw (IO.userError "replacement requires the original queue registrations path")
  unless registrations.isAbsolute do throw (IO.userError "expected an absolute registrations path")
  DurableQueue.SQLiteIdentity.bind sqlite registrations config.ledger true
  let pinned ← SQLiteHistory.query sqlite registrations "SELECT EXISTS (SELECT 1 FROM hydra_queue_ledger_pin);"
  unless pinned == "0" do throw (IO.userError "cannot replace an evaluation in a pinned browser queue")
  if let some (_, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite registrations key.request then
    let some text := String.fromUTF8? run.binding
      | throw (IO.userError "invalid retained evaluation enrollment")
    let fields ← IO.ofExcept (Json.parse text >>= Json.getObj?)
    if fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" || fields.contains "selections" then
      throw (IO.userError "cannot replace an evaluation with retained browser selections")

/-- Authorize one fresh attempt on the linked headless ledger, or return
the prior assignment on exact replay. The normal sweep drives its Start.
Existing selections and reports remain attached to the original grant. -/
public def replaceFile (file request : System.FilePath) (maximumEvaluation : UInt64)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Authorized.Assignment := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let intent : Replacement ← IO.ofExcept (Json.parse (← IO.FS.readFile request) >>= fromJson?)
  let old ← IO.ofExcept (intent.original maximumEvaluation)
  let descriptor ← IO.ofExcept (NamedCapacity.interpret old.request.descriptor)
  let configured ← routes config.evaluators endpointFor
  let some (route, endpoint) := configured[descriptor.authority]?
    | throw (IO.userError "missing replacement evaluator route")
  unless route.enablePrelaunch.getD false do
    throw (IO.userError "replacement requires a protected evaluator route")
  let (sqlite, store) ← openQueue config
  checkHeadless config sqlite old.key
  let .bound protectedRoute := endpoint
    | throw (IO.userError "replacement requires the protected journal adapter")
  replace store protectedRoute old intent.assignment intent.nextAttempt.toUInt64 intent.nextOperation.toUInt64
    ⟨intent.nextToken.map UInt8.ofNat⟩

end Hydra.Controller.NamedEvaluationConsumer
