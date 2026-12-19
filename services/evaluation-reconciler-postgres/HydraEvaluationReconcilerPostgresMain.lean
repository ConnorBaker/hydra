module

import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluationNixCache.ManagedIets.JoinReceipt
import HydraEvaluation.Profiles.LaunchBinding
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster.Group
import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.AutoRoute
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupPoll
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorker.ReservationScope.Core
import Std.Async.Signal
import Std.Async.Timer

private structure Route where
  host : String
  port : Nat
  deadlineMs : Option Nat
  reportReconstructionBytes : Option Nat
  deriving Lean.FromJson

private def Route.endpoint (r : Route) : IO (Hydra.Evaluator.Grpc.Endpoint × Nat) := do
  let deadline := r.deadlineMs.getD 10000
  unless Hydra.Transport.Grpc.validClientHost r.host && 0 < r.port && r.port < UInt16.size &&
      0 < deadline do throw (IO.userError "invalid evaluator route")
  return (⟨r.host, r.port.toUInt16, deadline⟩,
    r.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes)

/-! Explicit operator commands on one dedicated evaluator retry history.
Use the retained command and the protected producer's local archive. -/

namespace EvaluationRetry

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open NamedEvaluationConsumer NamedEvaluationConsumer.Postgres
open NamedEvaluationMaterialization.Postgres

inductive Action where
  | retry
  | visit
  | cancel

private def Action.field : Action → String
  | .retry => "retry"
  | .visit => "visit"
  | .cancel => "cancel"

private structure Config extends Route where
  evaluator : ScheduledConfig.History
  scope : String
  authority : String
  claimant : UInt64
  joinDirectory : System.FilePath
  deriving FromJson

private structure Instruction where
  action : String
  ledgerHistory : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  descriptor : String
  assignment : Nat
  nextAttempt : UInt64
  nextOperation : UInt64
  nextToken : Array Nat
  unit : String
  reportCount : Nat
  exitCode : Nat
  stderr : String
  deriving FromJson

private def readObject (file : System.FilePath) (fields : Array String) : IO Json :=
  Hydra.Cli.readJsonWith file fun json => Hydra.Config.decodeObj json fun object =>
    let check := object.foldl (init := .ok ()) fun acc key _ =>
      if fields.contains key then acc else acc *> .fail "unrecognized evaluator retry field"
    check *> .ok json

private def readConfig (file : System.FilePath) : IO Config :=
  readObject file #["evaluator", "scope", "authority", "claimant", "host", "port", "deadlineMs",
    "reportReconstructionBytes", "joinDirectory"] >>= fun json => IO.ofExcept (fromJson? json)

private def readInstruction (file : System.FilePath) : IO Instruction :=
  readObject file #["action", "ledgerHistory", "request", "generation", "operation", "claimant",
    "descriptor", "assignment", "nextAttempt", "nextOperation", "nextToken", "unit", "reportCount", "exitCode", "stderr"] >>=
    fun json => IO.ofExcept (fromJson? json)

private def Instruction.intent (command : Instruction) (config : Config) (action : Action) :
    Except String JoinedRetry.Intent := do
  unless command.action == action.field && command.ledgerHistory == config.evaluator.ledgerHistory &&
      command.claimant == config.claimant && 0 < command.request && command.request ≤ DurableQueue.lastEvaluation &&
      command.generation == 0 && command.assignment == 0 && command.nextAttempt > 0 &&
      command.nextToken.size == 32 && command.nextToken.all (· < 256) &&
      (IetsJournal.commandNonce? command.unit).isSome && 0 < command.exitCode && command.exitCode < UInt32.size do
    throw "invalid evaluator retry instruction or deployment pin"
  let original : GrantCall := ⟨⟨command.request, 0⟩, command.operation, ⟨command.claimant, none, command.descriptor⟩⟩
  let prior ← NamedCapacity.interpret original.request.descriptor
  unless prior.authority == config.authority && prior.attempt == ⟨command.request, 0⟩ && prior.requiresAuthority do
    throw "retry instruction does not match the selected protected evaluator"
  return ⟨original, command.assignment, command.nextAttempt, command.nextOperation,
    ⟨command.nextToken.map UInt8.ofNat⟩⟩

private def Instruction.matches (command : Instruction) (evidence : Seal) : Bool :=
  match evidence.terminal.outcome, evidence.joined with
  | .commandFailed code diagnostic, some joined =>
    code.toNat == command.exitCode && diagnostic == command.stderr &&
      evidence.terminal.reportCount == command.reportCount && joined.unit == command.unit
  | _, _ => false

private def provider (work : Descriptor) : Except String ManagedIets.Provider := do
  let profileJson ← Json.parse work.profileBinding
  let (executable, key) ← Hydra.Config.decodeObj profileJson fun fields =>
    Prod.mk <$> Hydra.Config.field fields "executable" <*> Hydra.Config.field fields "profile"
  let profile : Profiles.Profile ← fromJson? (profileJson.setObjVal! "key" (toJson key))
  unless key == work.profile && profile.binding executable == work.profileBinding.toUTF8 do
    throw "managed evaluator archive requires the exact original profile"
  profile.managedProvider executable

private def quiescence (directory : System.FilePath) (id : JournalAuthority.Id) (evidence : Seal) : IO Bool := do
  let confirmed ← OptionT.run do
    guard (evidence.descriptor.authority == id.val)
    let joined ← OptionT.mk (pure evidence.joined)
    let code ← OptionT.mk <| pure <| match evidence.terminal.outcome with
      | .completed => some (0 : UInt32)
      | .commandFailed code _ => some code
      | .prelaunchRejected _ => none
    let producer ← OptionT.lift <| IO.ofExcept (provider evidence.descriptor)
    let claim : ManagedIets.JoinReceipt.Claim := ⟨id, evidence.descriptor.attempt, evidence.descriptor.source,
      producer, joined.unit, evidence.terminal.reportCount, code⟩
    OptionT.lift <| claim.confirmed directory
  return confirmed.getD false

private structure RetryEnv where
  read : Hydra.Sql.Postgres.Transaction
  writer : Hydra.Sql.Postgres.Transaction
  ledgerConfig : DurableQueue.PostgresAdmission.Identity.Config
  routes : Array (Endpoint Evaluator.Grpc.Start.Error)
  joined : Seal → IO Bool
  instruction : Instruction

private def retainedM (intent : JoinedRetry.Intent) : ReaderT RetryEnv IO (Retry.Provenance intent) := fun env => do
  let some saved ← Retry.recover env.read env.writer env.ledgerConfig intent
    | throw (IO.userError "missing exact evaluator turnover receipt")
  unless env.instruction.matches saved.failure.failure.val do
    throw (IO.userError "retry instruction does not match the retained joined failure")
  return saved

def run (psql : System.FilePath) (file request : System.FilePath) (action : Action) : IO Unit := do
  let config ← readConfig file
  let instruction ← readInstruction request
  let intent ← IO.ofExcept (instruction.intent config action)
  let id ← IO.ofExcept (JournalAuthority.parse config.authority)
  unless !config.scope.trimAscii.isEmpty && config.joinDirectory.isAbsolute do
    throw (IO.userError "invalid dedicated evaluator scope or join directory")
  let (address, budget) ← config.toRoute.endpoint
  let route := Protected.grpc id config.claimant address budget
  let routes := #[Endpoint.bound route]
  let read := (config.evaluator.registry.connection psql).transaction
  let writer := Retry.dedicated (config.evaluator.ledger.connection psql).transaction
  unless (← writer "SELECT 'dedicated'" true) == "dedicated" do
    throw (IO.userError "unconfirmed dedicated evaluator retry history")
  let ledger ← config.evaluator.open psql #[config.scope] .ordinary
  let decode := IetsInventoryProfile.executionDecoder
  let env : RetryEnv := ⟨read, writer, ledger.config, routes, quiescence config.joinDirectory id,
    instruction⟩
  let runAction : ReaderT RetryEnv IO Unit := fun env => do
    match action with
    | .retry =>
      match ← Retry.run env.read env.writer env.ledgerConfig route decode env.joined intent
          (fun _ => env.instruction.matches) with
      | .refused => throw (IO.userError "evaluator retry refused")
      | .recorded assignment =>
        discard <| (retainedM intent).run env
        IO.println s!"recorded {assignment}"
      | .transferred assignment => IO.println s!"transferred {assignment}"
    | .visit =>
      let saved ← (retainedM intent).run env
      let ok ← Retry.Successor.visit env.read env.writer env.ledgerConfig env.routes decode env.joined intent
        ⟨saved.successor, intent.assignment.succ⟩
      unless ok do throw (IO.userError "evaluator successor visit refused")
      IO.println "visited"
    | .cancel =>
      let saved ← (retainedM intent).run env
      let permit := fun call assignment => pure (call == saved.successor && assignment == intent.assignment.succ)
      match ← Retry.Successor.Retirement.cancel env.read env.writer env.ledgerConfig env.routes decode env.joined
          permit intent ⟨saved.successor, intent.assignment.succ⟩ with
      | .refused => throw (IO.userError "evaluator successor cancellation refused")
      | .denied decision => throw (IO.userError s!"evaluator successor cancellation denied: {repr decision}")
      | .retired _ _ released => IO.println (if released then "cancelled and released" else "cancelled")
  runAction.run env

end EvaluationRetry

open Lean Hydra Hydra.Controller Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.NamedEvaluationMaterialization.Postgres

private structure Config where
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  trustDirectSuccess : Option Bool
  deriving FromJson

private def ledger (psql : System.FilePath) (h : ScheduledConfig.History)
    (scopes : Array String) (mode : Completion.ResourceReservedPostgres.Mode) :
    IO ManagedWarm.Ledger := do
  let observed ← h.open psql scopes mode
  return ⟨(h.registry.connection psql).transaction, (h.ledger.connection psql).transaction, observed.config⟩

namespace ManagedSuccessors

private inductive Delivery where
  | select
  | repair

private inductive Action where
  | delivery (action : Delivery) (token : String)
  | resumeGroup (token : String)
  | installSelection
  | install
  | reserve (file : System.FilePath)
  | visit (file : System.FilePath)
  | autoRoute (token : String)

private structure Destination extends Route where
  authority : String
  maxConcurrent : Nat
  deriving FromJson

private structure Entry where
  trigger : String
  request : UInt64
  generation : UInt64
  frontier : Nat
  nextAttempt : UInt64
  nextOperation : UInt64
  nextToken : Array Nat
  deriving FromJson, ToJson

private structure Requests where
  action : String
  project : String
  jobset : String
  evaluatorHistory : String
  destinationHistory : String
  originalAuthority : String
  successorAuthority : String
  claimant : UInt64
  operation : UInt64
  entries : Array Entry
  deriving FromJson, ToJson

-- Check the complete roster before starting any remote work. The command
-- supplies no address. The protected configuration selects the transport.
private def validate (cfg : Config) (destination : Destination) (action : String) (raw : Json) :
    Except String (Array Successor.Request) := do
  let requests : Requests ← fromJson? raw
  let c := cfg.managedWarmQueue
  let placement := c.evaluationPlacement
  unless toJson requests == raw && requests.action == action &&
      requests.project == cfg.project && requests.jobset == cfg.jobset &&
      requests.evaluatorHistory == c.evaluator.ledgerHistory &&
      requests.destinationHistory == c.destination.ledgerHistory &&
      requests.originalAuthority == c.rule.authority && requests.successorAuthority == destination.authority &&
      requests.claimant == placement.claimant && requests.operation == placement.operation do
    throw "invalid or crossed managed successor configuration"
  let entries := requests.entries
  unless !entries.isEmpty && entries.allDistinctBy (·.trigger) &&
      entries.allDistinctBy (·.request) && entries.allDistinctBy (·.nextToken) do
    throw "empty or duplicate managed successor instruction"
  entries.mapM fun entry => do
    unless !entry.trigger.isEmpty && 0 < entry.request && entry.request ≤ DurableQueue.lastEvaluation &&
        entry.generation == 0 && 0 < entry.frontier && entry.frontier ≤ 256 &&
        0 < entry.nextAttempt && entry.nextOperation != requests.operation &&
        entry.nextToken.size == 32 && entry.nextToken.all (· < 256) do
      throw "invalid managed successor instruction"
    return ⟨entry.trigger.toUTF8, entry.request, entry.generation, requests.operation, entry.frontier, entry.nextAttempt,
      entry.nextOperation, ⟨entry.nextToken.map UInt8.ofNat⟩⟩

private def endpoint (json : Json) (original : Evaluator.JournalAuthority.Id) :
    IO (Destination × Evaluator.JournalAuthority.Id × Evaluator.Grpc.Endpoint × Nat) := do
  let destination : Destination ← IO.ofExcept <| Hydra.Config.decodeObj json fun obj =>
    Hydra.Config.fieldWith obj "managedSuccessor" fun settings =>
      match settings.getObj? with
      | .error err => .fail err
      | .ok fields =>
        let allowed := #["authority", "host", "port", "deadlineMs",
          "reportReconstructionBytes", "maxConcurrent"]
        let check := fields.foldl (init := .ok ()) fun acc key _ =>
          if allowed.contains key then acc
          else acc *> .fail "unexpected managed successor route field"
        check *> Hydra.Config.Validate.ofExcept (fromJson? (α := Destination) settings)
  unless destination.authority != original.val && 0 < destination.maxConcurrent &&
      destination.maxConcurrent ≤ 256 do throw (IO.userError "invalid managed successor configuration")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse destination.authority)
  let (address, budget) ← destination.toRoute.endpoint
  return (destination, id, address, budget)

private def polling (json : Json) (original : Evaluator.JournalAuthority.Id) :
    IO (Option (Evaluator.JournalAuthority.Id × Bool × Evaluator.Grpc.Endpoint × Nat)) := OptionT.run do
  let mode ← OptionT.mk <| IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    .ok (fields.get? "managedSuccessorPolling")
  let repair ← OptionT.lift <| match mode with
    | .str "visit" => pure false
    | .str "visit-and-repair" => pure true
    | _ => throw (IO.userError "invalid managed successor polling mode")
  let (_, id, address, budget) ← OptionT.lift <| endpoint json original
  return (id, repair, address, budget)

private structure SuccessorEnv (grouped : Bool) where
  cfg : Config
  destination : Destination
  id : Evaluator.JournalAuthority.Id
  route : Protected Evaluator.Grpc.Start.Error id
  link : ManagedWarm.Transfer grouped
  scope : String
  placement : EvaluationEnrollment.Placement
  original : Evaluator.JournalAuthority.Id

private def readRequests (file : System.FilePath) (name : String) :
    ReaderT (SuccessorEnv grouped) IO (Array Successor.Request) :=
  fun env => do
    IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= validate env.cfg env.destination name)

private def runReserve (file : System.FilePath) : ReaderT (SuccessorEnv grouped) IO Unit := fun env => do
  -- Each grant compares the captured caller inventory. Process this
  -- list in order so an earlier grant is visible to the next snapshot.
  let requests ← readRequests file "reserve-managed-successors" env
  let mut failed := false
  for request in requests do
    let result ← (Successor.reserveScheduled env.link env.scope env.placement env.original env.route request).toBaseIO
    let status := if result.isOk then "recorded" else "unconfirmed"
    failed := failed || !result.isOk
    IO.println s!"invocation {request.request} {status}"
  if failed then throw (IO.userError "one or more managed successor reservations unconfirmed")

private def runVisitRequests (file : System.FilePath) : ReaderT (SuccessorEnv grouped) IO Unit := fun env => do
  let requests ← readRequests file "visit-managed-successors" env
  let visit := Successor.visitScheduled env.link env.scope env.placement env.original env.route
  let mut failed := false
  let width := env.destination.maxConcurrent
  for index in [:(requests.size + width - 1) / width] do
    let offset := index * width
    let batch := requests.extract offset (offset + width)
    let tasks ← batch.mapM fun request => IO.asTask (prio := .dedicated) (visit request)
    for (request, task) in batch.zip tasks do
      let (status, ok) := match ← IO.wait task with
        | .ok (.matched _) => ("matched", true)
        | .ok .deferred => ("deferred", true)
        | .ok .skipped => ("skipped", false)
        | .ok (.rejected _) => ("rejected", false)
        | .error _ => ("unconfirmed", false)
      failed := failed || !ok
      IO.println s!"invocation {request.request} {status}"
  if failed then throw (IO.userError "one or more managed successor visits failed")

private def run (cfg : Config) (json : Json) (action : Action) (link : ManagedWarm.Transfer grouped)
    (scope : String) (original : Evaluator.JournalAuthority.Id) : IO Unit := do
  let (destination, id, address, budget) ← endpoint json original
  let placement := cfg.managedWarmQueue.evaluationPlacement
  let route := Protected.grpc id placement.claimant address budget
  let env : SuccessorEnv grouped := ⟨cfg, destination, id, route, link, scope, placement, original⟩
  match action with
  | .installSelection =>
    Successor.Selection.install link
    IO.println "installed"
  | .delivery action token =>
    match grouped, link with
    | false, _ => throw (IO.userError "expected grouped recovery")
    | true, group =>
      let some d ← Successor.discover group scope placement original id token.toUTF8
        | return ← IO.println "missing"
      let render := NamedPlacement.encodeOffer group.destination.config.limits
      -- Check the selection tables before contacting a producer. A ticket
      -- hint alone cannot authorize delivery or stand in for acceptance.
      let selected ← Successor.ticket group true d.receipt
      match action with
      | .select =>
        let accepted ← Successor.selectGroup group render route d
        IO.println (if accepted then "accepted" else "pending")
      | .repair =>
        unless selected do
          unless d.active do throw (IO.userError "inactive grouped successor")
          return ← IO.println "pending"
        let (_, key) ← Successor.Selection.repairGroup group render d.intent id placement.claimant
        IO.println s!"repaired {key.request} {key.generation}"
  | .resumeGroup token =>
    match grouped, link with
    | false, _ => throw (IO.userError "expected grouped recovery")
    | true, group =>
      match ← Successor.resumeGroup group scope placement original route token.toUTF8 with
      | none => IO.println "missing"
      | some (.matched _) => IO.println "matched"
      | some .deferred => IO.println "deferred"
      | some .skipped => throw (IO.userError "inactive grouped successor")
      | some (.rejected _) => throw (IO.userError "grouped successor prefix rejected")
  | .install =>
    Successor.install link
    IO.println "installed"
  | .reserve file => (runReserve file).run env
  | .visit file => (runVisitRequests file).run env
  | .autoRoute token =>
    match ← Successor.AutoRoute.reserveInFlight link scope placement original route token.toUTF8 with
    | .existing _ => IO.println "existing"
    | .ineligible => IO.println "ineligible"
    | .reserved r =>
      IO.println (Json.mkObj [
        ("status", "reserved"),
        ("request", toJson (toString r.successor.key.request)),
        ("generation", toJson (toString r.successor.key.generation)),
        ("operation", toJson (toString r.successor.operation)),
        ("frontier", toJson r.retained.reports.size)
      ]).compress

end ManagedSuccessors

-- One poller holds no private position. Each attempt reopens the installed
-- cursor and rechecks the immutable transfer before moving the shared marker.
open Std.Async in
private def pollRoster (verify : IO Unit) (interval : Nat) (scan : IO Unit) : IO Unit := do
  unless 0 < interval && interval < UInt32.size do
    throw (IO.userError "expected a positive uint32 roster interval")
  verify
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let stop : Array (Selectable Bool) := #[
    .case terminate.selector fun () => pure true,
    .case interrupt.selector fun () => pure true]
  try
    discard terminate.wait
    discard interrupt.wait
    if ← IO.checkCanceled then return
    (do
      repeat
        if (← Selectable.tryOne stop).isSome then return
        try scan
        catch cause => IO.eprintln s!"hydra-evaluation-reconciler-postgres: roster visit: {cause}"
        let delay ← Selector.sleep (.ofNat interval)
        if ← Selectable.one (stop.push (.case delay fun () => pure false)) then return
      : Async Unit).block
  finally
    terminate.stop
    interrupt.stop

private inductive Visit where
  | poll
  | scan
  | exact (token : String)

private inductive Command where
  | visit (action : Visit)
  | install
  | recover (token : String)
  | successors (action : ManagedSuccessors.Action)

private def runVisit (json : Json) (action : Visit) (verify : IO Unit)
    (runOnce : IO (Option Roster.Result)) (exact : ByteArray → IO Bool) : IO Unit := do
  let report := fun (done : Bool) => IO.println (if done then "transferred" else "pending")
  let scan : IO Unit := do
    let some result ← runOnce | return ← IO.println "empty"
    let status := if result.advanced then "advanced" else "superseded"
    IO.println s!"invocation {result.invocation} {status}"
    match result.outcome with
    | .ok value => report value
    | .error cause => throw (IO.userError s!"visit failed ({status}): {cause}")
  match action with
  | .scan => scan
  | .poll =>
    let interval : Option Nat ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
      match fields.get? "interval" with
      | none => .ok none
      | some v => some <$> Hydra.Config.Validate.ofExcept (fromJson? v)
    pollRoster verify (interval.getD 1000) scan
  | .exact token => report (← exact token.toUTF8)

private def checkGroupedFields (fields : Hydra.Config.JsonObj) (names : Array String) :
    Hydra.Config.Validate String Unit :=
  fields.foldl (init := .ok ()) fun acc key _ =>
    if names.contains key then acc else acc *> .fail s!"unsupported grouped field: {key}"

private def checkGroupedJson (json : Json) (names : Array String) :
    Hydra.Config.Validate String Unit :=
  match json.getObj? with
  | .ok fields => checkGroupedFields fields names
  | .error err => .fail err

private def groupedConfig (command : _root_.Command) (json : Json) (c : ScheduledConfig.Config) : Except String Bool :=
  Hydra.Config.decodeObj json fun obj =>
    match obj.get? "groupedManaged" with
    | none => .ok false
    | some value =>
      (Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) value)).andThen fun isGrouped =>
        if !isGrouped then .ok false
        else
          let extraCheck : Hydra.Config.Validate String (Array String) := match command with
            | .successors _ => .ok #["managedSuccessor"]
            | .install | .visit .scan | .visit .poll =>
              match obj.get? "managedSuccessorPolling" with
              | none => .ok #[]
              | some (.str "select-group") | some (.str "auto-select-group") =>
                .ok #["managedSuccessorPolling", "managedSuccessor"]
              | _ => .fail "invalid grouped successor polling mode"
            | _ => .ok #[]
          extraCheck.andThen fun extra =>
            let topFields := checkGroupedFields obj (extra ++ #["project", "jobset", "host", "port",
              "deadlineMs", "reportReconstructionBytes", "interval", "trustDirectSuccess",
              "managedWarmQueue", "groupedManaged", "scalerElection", "controlledIntake",
              "reserveWhileCold"])
            let compatCheck := #["controlledIntake", "reserveWhileCold", "scalerElection"].foldl
              (init := .ok ()) fun acc key =>
                match obj.get? key with
                | none => acc
                | some v =>
                  acc *> (Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) v)).andThen fun b =>
                    if b && key == "controlledIntake" then .fail s!"incompatible grouped field: {key}"
                    else .ok ()
            let queueCheck := Hydra.Config.fieldWith obj "managedWarmQueue" fun queueJson =>
              match queueJson.getObj? with
              | .error err => .fail err
              | .ok queue =>
                let qFields := checkGroupedFields queue #["evaluator", "destination", "scope",
                  "wireHistory", "evaluationPlacement", "rule"]
                let histCheck := fun key =>
                  let extraHist := if key == "evaluator" then #["invocationRange"] else #[]
                  Hydra.Config.fieldWith queue key fun histJson =>
                    match histJson.getObj? with
                    | .error err => .fail err
                    | .ok hist =>
                      checkGroupedFields hist (extraHist ++ #["registry", "ledger",
                        "evaluationOrigin", "realizationOrigin", "ledgerHistory", "pool",
                        "resourceLimits"]) *>
                      Hydra.Config.fieldWith hist "registry" (checkGroupedJson · #["service", "serviceFile"]) *>
                      Hydra.Config.fieldWith hist "ledger" (checkGroupedJson · #["service", "serviceFile"])
                let canonCheck :=
                  ((fun r p => c.rule.placements.size > 1 &&
                      toJson c.destination.registry == toJson c.destination.ledger &&
                      r == toJson c.rule && p == toJson c.evaluationPlacement) <$>
                    Hydra.Config.field (α := Json) queue "rule" <*>
                    Hydra.Config.field (α := Json) queue "evaluationPlacement").andThen fun ok =>
                      Hydra.Config.Validate.guard ok
                        "expected a canonical grouped rule and co-located destination"
                qFields *> histCheck "evaluator" *> histCheck "destination" *> canonCheck
            topFields *> compatCheck *> queueCheck *> .ok true

private def usage := String.intercalate "\n" [
  "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --install-roster CONFIG | --visit-roster CONFIG",
  "       hydra-evaluation-reconciler-postgres --poll-roster CONFIG",
  "       hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID",
  "       hydra-evaluation-reconciler-postgres (--install-managed-successors | --install-managed-successor-selection) CONFIG",
  "       hydra-evaluation-reconciler-postgres --resume-grouped-successor CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--select-grouped-successor | --repair-grouped-successor) CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--reserve-managed-successors | --visit-managed-successors) CONFIG REQUESTS",
  "       hydra-evaluation-reconciler-postgres --auto-route-successor CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--retry-evaluation | --visit-retry-successor | --cancel-retry-successor) CONFIG REQUEST"]

private inductive ReconcilerCommand where
  | retry (psql config request : System.FilePath) (action : EvaluationRetry.Action)
  | reconcile (psql path : String) (command : _root_.Command)

private def parseArgs : List String → Except String ReconcilerCommand
  | [psql, "--retry-evaluation", config, request] => .ok (.retry psql config request .retry)
  | [psql, "--visit-retry-successor", config, request] => .ok (.retry psql config request .visit)
  | [psql, "--cancel-retry-successor", config, request] => .ok (.retry psql config request .cancel)
  | [psql, "--install-managed-successor-selection", path] =>
    .ok (.reconcile psql path (Command.successors .installSelection))
  | [psql, "--install-managed-successors", path] =>
    .ok (.reconcile psql path (Command.successors .install))
  | [psql, "--select-grouped-successor", path, token] =>
    if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.successors (.delivery .select token)))
  | [psql, "--repair-grouped-successor", path, token] =>
    if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.successors (.delivery .repair token)))
  | [psql, "--resume-grouped-successor", path, token] =>
    if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.successors (.resumeGroup token)))
  | [psql, "--reserve-managed-successors", path, requests] =>
    .ok (.reconcile psql path (Command.successors (.reserve requests)))
  | [psql, "--visit-managed-successors", path, requests] =>
    .ok (.reconcile psql path (Command.successors (.visit requests)))
  | [psql, "--auto-route-successor", path, token] =>
    if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.successors (.autoRoute token)))
  | [psql, "--recover-selection", path, token] =>
    if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.recover token))
  | [psql, "--install-roster", path] => .ok (.reconcile psql path Command.install)
  | [psql, "--poll-roster", path] => .ok (.reconcile psql path (Command.visit .poll))
  | [psql, "--visit-roster", path] => .ok (.reconcile psql path (Command.visit .scan))
  | [psql, path, token] =>
    if ["--resume-grouped-successor", "--select-grouped-successor", "--repair-grouped-successor",
        "--reserve-managed-successors", "--visit-managed-successors", "--auto-route-successor", "--recover-selection",
        "--retry-evaluation", "--visit-retry-successor", "--cancel-retry-successor"].contains path then
      Hydra.Cli.failUsage usage
    else if token.isEmpty then .error "missing scheduled trigger"
    else .ok (.reconcile psql path (Command.visit (.exact token)))
  | _ => Hydra.Cli.failUsage usage

private structure ReconcileEnv where
  json : Json
  cfg : Config
  scope : String
  id : Evaluator.JournalAuthority.Id
  e : ManagedWarm.Ledger
  d : ManagedWarm.Ledger
  trust : Bool

private def ReconcileEnv.render (env : ReconcileEnv) :=
  NamedPlacement.encodeOffer env.d.config.limits

private def ReconcileEnv.route (env : ReconcileEnv) : IO (Protected Evaluator.Grpc.Start.Error env.id) := do
  let endpoint : Route ← IO.ofExcept (fromJson? env.json)
  let (address, budget) ← endpoint.endpoint
  return Protected.grpc env.id env.cfg.managedWarmQueue.evaluationPlacement.claimant address budget

private def reconcileGrouped (command : _root_.Command) : ReaderT ReconcileEnv IO Unit := fun env => do
  let c := env.cfg.managedWarmQueue
  let link : ManagedWarm.GroupLink := ⟨env.e, env.d, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let roster : Roster.Group.Config := ⟨link, env.scope, c.evaluationPlacement, env.trust⟩
  if let some pollMode ← IO.ofExcept (Hydra.Config.decodeObj env.json
      (Hydra.Config.optField (α := String) · "managedSuccessorPolling")) then
    let (_, target, peer, limit) ← ManagedSuccessors.endpoint env.json env.id
    let policy : Successor.GroupPoll.Config := ⟨roster, target, pollMode == "auto-select-group"⟩
    match command with
    | .install => return ← Successor.GroupPoll.install policy
    | .visit action =>
      let original ← env.route
      let replacement := Protected.grpc target c.evaluationPlacement.claimant peer limit
      let scan := Successor.GroupPoll.runOnce policy env.render original replacement
        Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent env.trust)
      return ← runVisit env.json action (Successor.GroupPoll.reopen policy) scan
        (fun _ => throw (IO.userError "group successor selection requires the installed roster"))
    | _ => throw (IO.userError "unsupported grouped successor command")
  match command with
  | .successors action => ManagedSuccessors.run env.cfg env.json action link env.scope env.id
  | .recover token =>
    Reconcile.recoverGroup link env.render env.scope token.toUTF8 c.evaluationPlacement env.id
    IO.println "recovered"
  | .install => Roster.Group.install roster
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visitGroup link env.render env.scope bytes
      c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent env.trust)
    let verify := do
      Roster.Group.verify roster
      discard <| DurableQueue.PostgresCursor.observe env.e.writer (Roster.Group.cursor roster)
    runVisit env.json action verify (Roster.Group.runOnce roster visit) visit

private def reconcileSingle (command : _root_.Command) : ReaderT ReconcileEnv IO Unit := fun env => do
  let c := env.cfg.managedWarmQueue
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let link : ManagedWarm.Link := ⟨env.e, env.d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let successor ← match command with
    | .install | .visit .scan | .visit .poll => ManagedSuccessors.polling env.json env.id
    | _ => pure none
  let policy := successor.map fun (target, repair, _, _) => (target, repair)
  let roster : Roster.Config := ⟨link, env.scope, c.evaluationPlacement, env.trust, policy⟩
  match command with
  | .successors action => ManagedSuccessors.run env.cfg env.json action link env.scope env.id
  | .recover token =>
    Reconcile.recoverSelection link env.render env.scope token.toUTF8 c.evaluationPlacement env.id
    IO.println "recovered"
  | .install => Roster.install roster
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visit link env.render env.scope bytes
      c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent env.trust)
    let turn := fun token => do
      let some (target, _, endpoint, limit) := successor | return ← visit token
      let replacement := Protected.grpc target c.evaluationPlacement.claimant endpoint limit
      match ← Successor.poll roster env.render env.id replacement token with
      | .ordinary => visit token
      | .inactive => return false
      | .repaired => return true
      | .visited (.matched _) =>
        IO.println "successor prefix matched"
        return false
      | .visited .deferred | .visited .skipped => return false
      | .visited (.rejected _) => throw (IO.userError "successor prefix rejected")
    let verify := do
      Roster.verify roster
      discard <| DurableQueue.PostgresCursor.observe env.e.writer (Roster.cursor roster)
    runVisit env.json action verify (Roster.runOnce roster turn) visit

private def reconcile (psql path : String) (command : _root_.Command) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile path
  let cfg : Config ← IO.ofExcept (fromJson? json)
  let c := cfg.managedWarmQueue
  unless !cfg.project.isEmpty && !cfg.jobset.isEmpty &&
      Agent.ReservationScope.valid c.scope &&
      Agent.ReservationScope.valid c.wireHistory && c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid scheduled evaluator or route")
  let grouped ← IO.ofExcept (groupedConfig command json c)
  unless grouped do
    if let .successors (.delivery ..) := command then throw (IO.userError "expected grouped recovery")
    if let .successors (.resumeGroup _) := command then throw (IO.userError "expected grouped recovery")
    unless c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (cfg.project, cfg.jobset)).compress
  let e ← ledger psql c.evaluator #[scope] .ordinary
  let d ← ledger psql c.destination #[] .managedWarm
  let env : ReconcileEnv := ⟨json, cfg, scope, id, e, d, cfg.trustDirectSuccess.getD false⟩
  if grouped then (reconcileGrouped command).run env
  else (reconcileSingle command).run env


private def execute : ReconcilerCommand → IO Unit
  | .retry psql config request action => EvaluationRetry.run psql config request action
  | .reconcile psql path command => reconcile psql path command

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs execute
