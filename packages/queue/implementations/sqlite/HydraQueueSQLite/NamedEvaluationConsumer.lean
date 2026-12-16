module

public import HydraQueue.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationConsumer.Route
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueueSQLite.NamedEvaluationMaterialization
public import HydraQueueSQLite.NamedEvaluationMaterialization.Joint
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.ResourceReserved.Turnover
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client
import HydraQueueSQLite.DurableQueue.HeldRound
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraQueueSQLite.DurableQueue.Identity
import HydraRegistrySQLite.JobsetRunRegistry
import HydraEvaluationApi.JournalAuthority
import HydraEvaluationSQLite.Journal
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
  materialization : Option NamedEvaluationMaterialization.SelectionConfig := none
  /-- Maximum number of held attempts advanced concurrently in a pass. -/
  evaluationBatch : Option Nat := none
  /-- Poll interval in milliseconds. -/
  interval : Option Nat := none
  deriving FromJson

-- Select local evidence only for a retained refusal of this exact request.
-- This endpoint cannot launch or create a fence. The normal settlement path
-- still checks the grant, successor, attributed seal and stale resolution.
private def recoveryEndpoint (sqlite : System.FilePath) (route : Route)
    (endpoint : Endpoint StartFailure) (work : Descriptor) : IO (Endpoint StartFailure) := do
  let some journal := route.prelaunchJournal | return endpoint
  let .bound (authority := id) remote := endpoint
    | throw (IO.userError "prelaunch journal requires a protected evaluator")
  let request : Prelaunch.Request := ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩
  let some receipt ← SQLiteJournal.readPrelaunch? sqlite journal id request | return endpoint
  let reader ← SQLiteJournal.openPrelaunchReader sqlite journal id request
  return .bound (authority := id) {
    claimant := remote.claimant
    reader
    start := fun _ _ _ => throw (IO.userError "cannot launch from a retained prelaunch receipt")
    prelaunch := fun asked => do
      unless asked == request do throw (IO.userError "unexpected prelaunch request")
      return .ok receipt }

private def advanceHeld (decode : ExecutionDecoder) (sqlite : System.FilePath)
    (store : ResourceReservation.Store)
    (routes : Std.HashMap String (Route × Endpoint StartFailure))
    (held : ResourceReservedSQLite.HeldGrant) : IO Unit := do
  let call := held.call
  let descriptor ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  let some (route, endpoint) := routes[descriptor.authority]?
    | throw (IO.userError "the granted evaluator authority has no configured route")
  let endpoint ← recoveryEndpoint sqlite route endpoint descriptor
  advance decode store endpoint call held.assignment (·.quiescent (route.trustDirectSuccess.getD false))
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
    if let some journal := route.prelaunchJournal then
      unless journal.isAbsolute && route.enablePrelaunch.getD false do
        throw (IO.userError "configure an absolute prelaunchJournal and enable prelaunch")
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

private def queueSQLite (config : Config) : IO System.FilePath := do
  let some sqlite ← (match config.sqlite with
    | some file => pure (some file)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "set HYDRA_SCHEDULER_SQLITE or configure an absolute SQLite executable")
  unless sqlite.isAbsolute && config.ledger.isAbsolute do
    throw (IO.userError "configure absolute SQLite executable and ledger paths")
  let named ← Hydra.Sql.SQLite.query sqlite config.ledger "
    SELECT EXISTS (SELECT 1 FROM hydra_queue_capacity_mode WHERE mode = 'named')
       AND EXISTS (SELECT 1 FROM hydra_queue_registration_binding WHERE singleton = 1);"
  unless named == "1" do
    throw (IO.userError "expected an initialized named-capacity queue ledger")
  return sqlite

private def openQueue (config : Config) : IO (System.FilePath × ResourceReservation.Store) := do
  let sqlite ← queueSQLite config
  let store ← ResourceReservedSQLite.openStore sqlite config.ledger config.pool config.resourceLimits
  return (sqlite, store)

/-- Advance a bounded page of held evaluations at each wake. Bounded reads
also find terminal or superseded assignments awaiting physical release.
Failures leave holds charged and other calls in the page can proceed. The
persisted scan position is a consideration hint, separate from authority. -/
public def run (decode : ExecutionDecoder) (config : Config) (maximumEvaluation : UInt64) (once : Bool)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Unit := do
  let batch := config.evaluationBatch.getD 8
  let defaultInterval := 1000
  let interval := config.interval.getD defaultInterval
  -- A long idle poll interval must not grant an equally long monopoly.
  let sliceMs := if once then 0 else min interval defaultInterval
  unless 0 < batch && batch ≤ 32 && 0 < interval && interval < UInt32.size do
    throw (IO.userError "configure an evaluation batch of 1 through 32 and a positive uint32 poll interval")
  let routes ← routes config.evaluators endpointFor
  let (sqlite, store) ← openQueue config
  let reports ← config.materialization.mapM fun policy => do
    let some registrations := config.registrations
      | throw (IO.userError "headless report materialization requires the queue registrations path")
    let resolve := fun authority => routes[authority]?.map Prod.snd
    match policy with
    | .scalar c =>
      NamedEvaluationMaterialization.openRounds sqlite config.ledger registrations config.pool store
        config.resourceLimits maximumEvaluation batch c resolve
    | .joint p width =>
      NamedEvaluationMaterialization.Joint.openRounds sqlite config.ledger registrations
        config.pool store config.resourceLimits maximumEvaluation batch p width resolve
  let roster := config.evaluators.map fun route => (route.authority, toString route.claimant)
  let some lineage := store.authority.lineage
    | throw (IO.userError "missing named evaluation ledger identity")
  let source ← DurableQueue.HeldRound.SQLite.openSource sqlite config.ledger
    (.evaluation maximumEvaluation roster) lineage batch
  repeat
    if ← IO.checkCanceled then return
    let reportTask ← reports.mapM fun sweep => IO.asTask (prio := .dedicated) (sweep sliceMs)
    let result ← (DurableQueue.HeldRound.run source
      (fun row => advanceHeld decode sqlite store routes ⟨row.call, row.assignment⟩)
      (pure ()) once).toBaseIO
    let reportResult ← reportTask.mapM fun task => do
      return ← IO.wait task
    if let .error cause := result then
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: evaluation sweep: {cause}"
    if let some (.error cause) := reportResult then
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: report sweep: {cause}"
    let round := reportResult.bind Except.toOption
    if once && round.any (·.failed) then
      throw (IO.userError "the report sweep had unavailable observations")
    if once then return
    -- Keep at least one poll interval between the starts of held rounds.
    -- Idle rounds and failed reads without progress retain the full delay.
    let delay := interval - round.elim 0 (·.busyMs)
    if delay > 0 then IO.sleep delay.toUInt32

/-- Read the headless consumer configuration and run the configured queue. -/
public def runFile (decode : ExecutionDecoder) (file : System.FilePath) (maximumEvaluation : UInt64) (once : Bool)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Unit := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  run decode config maximumEvaluation once endpointFor

-- An older command requires the numeric nextAttempt. Omitting it for a
-- transfer makes old parsers reject the request instead of ignoring a
-- destination field and reserving work at the original journal.
private structure Destination where
  authority : String
  attempt : Nat
  deriving FromJson

private structure Replacement where
  request : Nat
  generation : Nat
  operation : Nat
  claimant : Nat
  expected : Option Nat
  descriptor : String
  assignment : Nat
  nextAttempt : Option Nat := none
  nextAt : Option Destination := none
  nextOperation : Nat
  nextToken : Array Nat
  deriving FromJson

private def Replacement.original (intent : Replacement) (maximumEvaluation : UInt64) :
    Except String (GrantCall × UInt64 × Option String) := do
  let (attempt, authority) ← match intent.nextAttempt, intent.nextAt with
    | some attempt, none => pure (attempt, none)
    | none, some target => pure (target.attempt, some target.authority)
    | _, _ => throw "provide exactly one of nextAttempt or nextAt"
  unless intent.request ≤ maximumEvaluation.toNat &&
      [intent.generation, intent.operation, intent.claimant, attempt,
        intent.nextOperation].all (· < UInt64.size) && intent.nextToken.all (· < 256) do
    throw "invalid replacement request range, grant identifier, attempt or token"
  return (⟨⟨intent.request.toUInt64, intent.generation.toUInt64⟩, intent.operation.toUInt64,
    ⟨intent.claimant.toUInt64, intent.expected, intent.descriptor⟩⟩, attempt.toUInt64, authority)

-- Browser selections and citations remain tied to the original producer.
-- Check the bound enrollment even if this invocation omits materialization.
private def checkHeadless (config : Config) (sqlite : System.FilePath) (key : Key)
    (pin : Option LedgerLineage := none) : IO Unit := do
  let some registrations := config.registrations
    | throw (IO.userError "replacement requires the original queue registrations path")
  unless registrations.isAbsolute do throw (IO.userError "expected an absolute registrations path")
  match pin with
  | none => DurableQueue.SQLiteIdentity.bind sqlite registrations config.ledger true
  | some lineage =>
    let source ← DurableQueue.SQLiteIdentity.observe sqlite registrations
    let target ← DurableQueue.SQLiteIdentity.authorize sqlite config.ledger lineage true
    unless source.origin = target.origin ∧ source.required = none do
      throw (IO.userError "retry requires the original headless registration histories")
  let pinned ← Hydra.Sql.SQLite.query sqlite registrations "SELECT EXISTS (SELECT 1 FROM hydra_queue_ledger_pin);"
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
public def replaceFile (decode : ExecutionDecoder) (file request : System.FilePath) (maximumEvaluation : UInt64)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO Authorized.Assignment := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let intent : Replacement ← IO.ofExcept (Json.parse (← IO.FS.readFile request) >>= fromJson?)
  let (old, attempt, authority) ← IO.ofExcept (intent.original maximumEvaluation)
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
  let destination ← authority.mapM fun authority => do
    let some (_, candidate) := configured[authority]?
      | throw (IO.userError "missing successor evaluator route")
    let .bound (authority := id) target := candidate
      | throw (IO.userError "missing protected successor evaluator route")
    return (⟨id, target⟩ : (id : JournalAuthority.Id) × Protected StartFailure id)
  replace decode store protectedRoute old intent.assignment attempt intent.nextOperation.toUInt64
    ⟨intent.nextToken.map UInt8.ofNat⟩ destination

-- Nest the full replacement so the existing open-attempt command cannot
-- interpret a sealed-attempt retry. The authority retains only the exact
-- grant receipt. The operator retains the authenticated command and seal.
private structure Retry where
  ledgerIdentity : String
  replacement : Replacement
  unit : String
  reportCount : Nat
  exitCode : Nat
  stderr : String
  deriving FromJson

private def Retry.matchesSeal (command : Retry) (evidence : Seal) : Bool :=
  match evidence.joined, evidence.terminal.outcome with
  | some joined, .commandFailed code diagnostic =>
    joined.unit == command.unit && evidence.terminal.reportCount == command.reportCount &&
      code.toNat == command.exitCode && diagnostic == command.stderr
  | _, _ => false

-- The ledger retains grants after release. A proposal can own an attempt
-- before either grant or journal begin. Read both inventories in the
-- turnover transaction across all keys, claimants and proposal scopes.
-- Work descriptors for other roles need not be JSON. Canonical evaluator
-- descriptors encode UInt64 fields as decimal strings and tokens as arrays.
private def exclusiveRetry (next : GrantCall) (work : Descriptor) : String :=
  let authority := Sql.encodeBlob work.authority.toUTF8
  let token := (Lean.toJson (work.operation.data.map UInt8.toNat)).compress
  let conflict := JoinedRetry.collision
    (fun a b => s!"({a} AND {b})") (fun a b => s!"({a} OR {b})")
    s!"({SQLiteHistory.keyCondition next.key} AND operation = '{next.operation}')"
    s!"json_extract(body, '$.authority') = CAST(X'{authority}' AS TEXT)"
    s!"(json_extract(body, '$.invocation') = '{work.attempt.invocation}' AND
        json_extract(body, '$.attempt') = '{work.attempt.number}')"
    s!"json_extract(body, '$.operation') = '{token}'"
  s!"NOT EXISTS (
    WITH reservations AS (
      SELECT request_id, generation, operation, descriptor
      FROM hydra_resource_reserved_grants WHERE assignment IS NOT NULL
      UNION ALL
      SELECT request_id, generation, operation, descriptor
      FROM hydra_grant_proposals WHERE receipt IS NULL
    ), bindings AS (
      SELECT request_id, generation, operation,
        CASE WHEN json_valid(CAST(descriptor AS TEXT)) THEN
          json_extract(CAST(descriptor AS TEXT), '$.work') END AS payload FROM reservations
    ), claims AS (
      SELECT request_id, generation, operation,
        CASE WHEN json_valid(payload) THEN payload END AS body FROM bindings
    )
    SELECT 1 FROM claims WHERE {conflict})"

/-- Execute one explicit operator instruction on an initialized headless
queue. The protected journal must retain this exact failed managed command
and whole-unit join. The trusted caller authorizes abstention for that
occurrence and reserves the new identities across all writers. Comparing
the diagnostic checks identity only. Preserve the enrollment, operator
permission and a single protected history through the transaction.

A recorded grant is historical evidence only. A caller recovering a lost
reply must retain the original command, including the attestation. -/
public def retryFile (decode : ExecutionDecoder) (file request : System.FilePath) (maximumEvaluation : UInt64)
    (endpointFor : Route → Except String (Endpoint StartFailure)) : IO JoinedRetry.Result := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let command : Retry ← IO.ofExcept (Json.parse (← IO.FS.readFile request) >>= fromJson?)
  let replacement := command.replacement
  let (old, attempt, destination) ← IO.ofExcept (replacement.original maximumEvaluation)
  let descriptor ← IO.ofExcept (NamedCapacity.interpret old.request.descriptor)
  unless destination.isNone && descriptor.attempt.invocation == old.key.request do
    throw (IO.userError "retry requires the same journal and headless invocation")
  let configured ← routes config.evaluators endpointFor
  let some (_, .bound remote) := configured[descriptor.authority]?
    | throw (IO.userError "retry requires the original protected evaluator route")
  let sqlite ← queueSQLite config
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" command.ledgerIdentity sqlite config.ledger
  checkHeadless config sqlite old.key (some lineage)
  let store ← ResourceReservedSQLite.openPinnedStore sqlite config.ledger config.pool config.resourceLimits lineage
  let intent : JoinedRetry.Intent := ⟨old, replacement.assignment, attempt, replacement.nextOperation.toUInt64,
    ⟨replacement.nextToken.map UInt8.ofNat⟩⟩
  JoinedRetry.run decode store remote (·.quiescent false) intent (fun _ => command.matchesSeal)
    (fun previous assignment next => do
      checkHeadless config sqlite previous.key (some lineage)
      let work ← IO.ofExcept (NamedCapacity.interpret next.request.descriptor)
      ResourceReservedSQLite.turnoverWhen sqlite config.ledger lineage previous assignment next
        (exclusiveRetry next work))

end Hydra.Controller.NamedEvaluationConsumer
