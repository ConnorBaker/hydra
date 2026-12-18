import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.ManagedIets.JoinReceipt
import HydraEvaluation.Profiles.LaunchBinding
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

private def readObject (file : System.FilePath) (fields : List String) : IO Json := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let object ← IO.ofExcept json.getObj?
  unless object.toList.all (fun (key, _) => fields.contains key) do
    throw (IO.userError "unrecognized evaluator retry field")
  return json

private def readConfig (file : System.FilePath) : IO Config :=
  readObject file ["evaluator", "scope", "authority", "claimant", "host", "port", "deadlineMs",
    "reportReconstructionBytes", "joinDirectory"] >>= fun json => IO.ofExcept (fromJson? json)

private def readInstruction (file : System.FilePath) : IO Instruction :=
  readObject file ["action", "ledgerHistory", "request", "generation", "operation", "claimant",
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
  let executable ← profileJson.getObjValAs? String "executable"
  let key ← profileJson.getObjValAs? String "profile"
  let profile : Profiles.Profile ← fromJson? (profileJson.setObjVal! "key" (toJson key))
  unless key == work.profile && profile.binding executable == work.profileBinding.toUTF8 do
    throw "managed evaluator archive requires the exact original profile"
  profile.managedProvider executable

private def quiescence (directory : System.FilePath) (id : JournalAuthority.Id) (evidence : Seal) : IO Bool := do
  unless evidence.descriptor.authority == id.val do return false
  let some joined := evidence.joined | return false
  let code? : Option UInt32 := match evidence.terminal.outcome with
    | .completed => some 0
    | .commandFailed code _ => some code
    | .prelaunchRejected _ => none
  let some code := code? | return false
  let producer ← IO.ofExcept (provider evidence.descriptor)
  let claim : ManagedIets.JoinReceipt.Claim := ⟨id, evidence.descriptor.attempt, evidence.descriptor.source,
    producer, joined.unit, evidence.terminal.reportCount, code⟩
  claim.confirmed directory

private def retained (source writer : Hydra.Sql.Postgres.Transaction)
    (config : DurableQueue.PostgresAdmission.Identity.Config) (command : Instruction) (intent : JoinedRetry.Intent) :
    IO (Retry.Provenance intent) := do
  let some saved ← Retry.recover source writer config intent
    | throw (IO.userError "missing exact evaluator turnover receipt")
  unless command.matches saved.failure.failure.val do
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
  let joined := quiescence config.joinDirectory id
  match action with
  | .retry =>
    match ← Retry.run read writer ledger.config route decode joined intent (fun _ => instruction.matches) with
    | .refused => throw (IO.userError "evaluator retry refused")
    | .recorded assignment =>
      discard <| retained read writer ledger.config instruction intent
      IO.println s!"recorded {assignment}"
    | .transferred assignment => IO.println s!"transferred {assignment}"
  | .visit =>
    let saved ← retained read writer ledger.config instruction intent
    let ok ← Retry.Successor.visit read writer ledger.config routes decode joined intent
      ⟨saved.successor, intent.assignment.succ⟩
    unless ok do throw (IO.userError "evaluator successor visit refused")
    IO.println "visited"
  | .cancel =>
    let saved ← retained read writer ledger.config instruction intent
    let permit := fun call assignment => pure (call == saved.successor && assignment == intent.assignment.succ)
    match ← Retry.Successor.Retirement.cancel read writer ledger.config routes decode joined permit intent
      ⟨saved.successor, intent.assignment.succ⟩ with
    | .refused => throw (IO.userError "evaluator successor cancellation refused")
    | .denied decision => throw (IO.userError s!"evaluator successor cancellation denied: {repr decision}")
    | .retired _ _ released => IO.println (if released then "cancelled and released" else "cancelled")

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
  let unique := fun {α : Type} [BEq α] (keys : Array α) => keys.toList.eraseDups.length == keys.size
  unless !entries.isEmpty && unique (entries.map (·.trigger)) && unique (entries.map (·.request)) &&
      unique (entries.map (·.nextToken)) do throw "empty or duplicate managed successor instruction"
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
  let settings ← IO.ofExcept (json.getObjVal? "managedSuccessor")
  let fields ← IO.ofExcept settings.getObj?
  unless fields.toList.all (fun (key, _) => ["authority", "host", "port", "deadlineMs",
      "reportReconstructionBytes", "maxConcurrent"].contains key) do
    throw (IO.userError "unexpected managed successor route field")
  let destination : Destination ← IO.ofExcept (fromJson? settings)
  unless destination.authority != original.val && 0 < destination.maxConcurrent &&
      destination.maxConcurrent ≤ 256 do throw (IO.userError "invalid managed successor configuration")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse destination.authority)
  let (address, budget) ← destination.toRoute.endpoint
  return (destination, id, address, budget)

private def polling (json : Json) (original : Evaluator.JournalAuthority.Id) :
    IO (Option (Evaluator.JournalAuthority.Id × Bool × Evaluator.Grpc.Endpoint × Nat)) := do
  let fields ← IO.ofExcept json.getObj?
  let some mode := fields.get? "managedSuccessorPolling" | return none
  let repair ← match mode with
    | .str "visit" => pure false
    | .str "visit-and-repair" => pure true
    | _ => throw (IO.userError "invalid managed successor polling mode")
  let (_, id, address, budget) ← endpoint json original
  return some (id, repair, address, budget)

private def run (cfg : Config) (json : Json) (action : Action) (link : ManagedWarm.Transfer grouped)
    (scope : String) (original : Evaluator.JournalAuthority.Id) : IO Unit := do
  let (destination, id, address, budget) ← endpoint json original
  let placement := cfg.managedWarmQueue.evaluationPlacement
  let route := Protected.grpc id placement.claimant address budget
  let read := fun file name => do
    IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= validate cfg destination name)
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
  | .reserve file =>
    -- Each grant compares the captured caller inventory. Process this
    -- list in order so an earlier grant is visible to the next snapshot.
    let requests ← read file "reserve-managed-successors"
    let mut failed := false
    for request in requests do
      let result ← (Successor.reserveScheduled link scope placement original route request).toBaseIO
      let status := if result.isOk then "recorded" else "unconfirmed"
      failed := failed || !result.isOk
      IO.println s!"invocation {request.request} {status}"
    if failed then throw (IO.userError "one or more managed successor reservations unconfirmed")
  | .visit file =>
    let requests ← read file "visit-managed-successors"
    let visit := Successor.visitScheduled link scope placement original route
    let mut failed := false
    let width := destination.maxConcurrent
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
    repeat
      if (← IO.checkCanceled) || (← (Selectable.tryOne stop).block).isSome then return
      try scan
      catch cause => IO.eprintln s!"hydra-evaluation-reconciler-postgres: roster visit: {cause}"
      let delay ← (Selector.sleep (.ofNat interval)).block
      if ← (Selectable.one (stop.push (.case delay fun () => pure false))).block then return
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
    let fields ← IO.ofExcept json.getObj?
    let interval : Option Nat ← IO.ofExcept ((fields.get? "interval").mapM fromJson?)
    pollRoster verify (interval.getD 1000) scan
  | .exact token => report (← exact token.toUTF8)

private def fields (json : Json) (names : List String) : Except String Unit := do
  for (key, _) in (← json.getObj?).toList do
    unless names.contains key do throw s!"unsupported grouped field: {key}"

private def groupedConfig (command : _root_.Command) (json : Json) (c : ScheduledConfig.Config) : Except String Bool := do
  let obj ← json.getObj?
  let some value := obj.get? "groupedManaged" | return false
  unless ← fromJson? (α := Bool) value do return false
  let extra ← match command with
    | .successors _ => pure ["managedSuccessor"]
    | .install | .visit .scan | .visit .poll =>
      match obj.get? "managedSuccessorPolling" with
      | none => pure []
      | some (.str "select-group") | some (.str "auto-select-group") => pure ["managedSuccessorPolling", "managedSuccessor"]
      | _ => throw "invalid grouped successor polling mode"
    | _ => pure []
  fields json (extra ++ ["project", "jobset", "host", "port", "deadlineMs", "reportReconstructionBytes",
    "interval", "trustDirectSuccess", "managedWarmQueue", "groupedManaged", "scalerElection",
    "controlledIntake", "reserveWhileCold"])
  for key in ["controlledIntake", "reserveWhileCold", "scalerElection"] do
    if let some v := obj.get? key then
      if (← fromJson? (α := Bool) v) && key == "controlledIntake" then
        throw s!"incompatible grouped field: {key}"
  let queue ← json.getObjVal? "managedWarmQueue"
  fields queue ["evaluator", "destination", "scope", "wireHistory", "evaluationPlacement", "rule"]
  for key in ["evaluator", "destination"] do
    let history ← queue.getObjVal? key
    let extraHist := if key == "evaluator" then ["invocationRange"] else []
    fields history (extraHist ++ ["registry", "ledger", "evaluationOrigin", "realizationOrigin", "ledgerHistory",
      "pool", "resourceLimits"])
    for role in ["registry", "ledger"] do
      fields (← history.getObjVal? role) ["service", "serviceFile"]
  unless c.rule.placements.size > 1 && toJson c.destination.registry == toJson c.destination.ledger &&
      (← queue.getObjVal? "rule") == toJson c.rule &&
      (← queue.getObjVal? "evaluationPlacement") == toJson c.evaluationPlacement do
    throw "expected a canonical grouped rule and co-located destination"
  return true

private def reconcile (args : List String) : IO Unit := do
  let usage := String.intercalate "\n" [
    "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --install-roster CONFIG | --visit-roster CONFIG",
    "       hydra-evaluation-reconciler-postgres --poll-roster CONFIG",
    "       hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID",
    "       hydra-evaluation-reconciler-postgres (--install-managed-successors | --install-managed-successor-selection) CONFIG",
    "       hydra-evaluation-reconciler-postgres --resume-grouped-successor CONFIG TRIGGER",
    "       hydra-evaluation-reconciler-postgres (--select-grouped-successor | --repair-grouped-successor) CONFIG TRIGGER",
    "       hydra-evaluation-reconciler-postgres (--reserve-managed-successors | --visit-managed-successors) CONFIG REQUESTS",
    "       hydra-evaluation-reconciler-postgres --auto-route-successor CONFIG TRIGGER",
    "       hydra-evaluation-reconciler-postgres (--retry-evaluation | --visit-retry-successor | --cancel-retry-successor) CONFIG REQUEST"]
  let (psql, path, command) ← match args with
    | [psql, "--install-managed-successor-selection", path] =>
      pure (psql, path, Command.successors .installSelection)
    | [psql, "--install-managed-successors", path] => pure (psql, path, Command.successors .install)
    | [psql, "--select-grouped-successor", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.successors (.delivery .select token))
    | [psql, "--repair-grouped-successor", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.successors (.delivery .repair token))
    | [psql, "--resume-grouped-successor", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.successors (.resumeGroup token))
    | [psql, "--reserve-managed-successors", path, requests] =>
      pure (psql, path, Command.successors (.reserve requests))
    | [psql, "--visit-managed-successors", path, requests] =>
      pure (psql, path, Command.successors (.visit requests))
    | [psql, "--auto-route-successor", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.successors (.autoRoute token))
    | [psql, "--recover-selection", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.recover token)
    | [psql, "--install-roster", path] => pure (psql, path, Command.install)
    | [psql, "--poll-roster", path] => pure (psql, path, Command.visit .poll)
    | [psql, "--visit-roster", path] => pure (psql, path, Command.visit .scan)
    | [psql, path, token] =>
      if ["--resume-grouped-successor", "--select-grouped-successor", "--repair-grouped-successor",
          "--reserve-managed-successors", "--visit-managed-successors", "--auto-route-successor", "--recover-selection",
          "--retry-evaluation", "--visit-retry-successor", "--cancel-retry-successor"].contains path then
        throw (IO.userError usage)
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, Command.visit (.exact token))
    | _ => throw (IO.userError usage)
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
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
  let render := NamedPlacement.encodeOffer d.config.limits
  let trust := cfg.trustDirectSuccess.getD false
  if grouped then
    let link : ManagedWarm.GroupLink := ⟨e, d, ⟨c.wireHistory, c.scope⟩, c.rule⟩
    let roster : Roster.Group.Config := ⟨link, scope, c.evaluationPlacement, trust⟩
    if let .ok (.str pollMode) := json.getObjVal? "managedSuccessorPolling" then
      let (_, target, peer, limit) ← ManagedSuccessors.endpoint json id
      let policy : Successor.GroupPoll.Config := ⟨roster, target, pollMode == "auto-select-group"⟩
      match command with
      | .install => return ← Successor.GroupPoll.install policy
      | .visit action =>
        let endpoint : Route ← IO.ofExcept (fromJson? json)
        let (address, budget) ← endpoint.endpoint
        let original := Protected.grpc id c.evaluationPlacement.claimant address budget
        let replacement := Protected.grpc target c.evaluationPlacement.claimant peer limit
        let scan := Successor.GroupPoll.runOnce policy render original replacement
          Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent trust)
        return ← runVisit json action (Successor.GroupPoll.reopen policy) scan
          (fun _ => throw (IO.userError "group successor selection requires the installed roster"))
      | _ => throw (IO.userError "unsupported grouped successor command")
    match command with
    | .successors action => return ← ManagedSuccessors.run cfg json action link scope id
    | .recover token =>
      Reconcile.recoverGroup link render scope token.toUTF8 c.evaluationPlacement id
      return ← IO.println "recovered"
    | .install => return ← Roster.Group.install roster
    | .visit action =>
      let endpoint : Route ← IO.ofExcept (fromJson? json)
      let (address, budget) ← endpoint.endpoint
      let route := Protected.grpc id c.evaluationPlacement.claimant address budget
      let visit := fun bytes => Reconcile.visitGroup link render scope bytes
        c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent trust)
      let verify := do
        Roster.Group.verify roster
        discard <| DurableQueue.PostgresCursor.observe e.writer (Roster.Group.cursor roster)
      return ← runVisit json action verify (Roster.Group.runOnce roster visit) visit
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let link : ManagedWarm.Link := ⟨e, d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let successor ← match command with
    | .install | .visit .scan | .visit .poll => ManagedSuccessors.polling json id
    | _ => pure none
  let policy := successor.map fun (target, repair, _, _) => (target, repair)
  let roster : Roster.Config := ⟨link, scope, c.evaluationPlacement, trust, policy⟩
  match command with
  | .successors action => ManagedSuccessors.run cfg json action link scope id
  | .recover token =>
    Reconcile.recoverSelection link render scope token.toUTF8 c.evaluationPlacement id
    IO.println "recovered"
  | .install => Roster.install roster
  | .visit action =>
    let endpoint : Route ← IO.ofExcept (fromJson? json)
    let (address, budget) ← endpoint.endpoint
    let route := Protected.grpc id c.evaluationPlacement.claimant address budget
    let visit := fun bytes => Reconcile.visit link render scope bytes
      c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent trust)
    let turn := fun token => do
      let some (target, _, endpoint, limit) := successor | return ← visit token
      let replacement := Protected.grpc target c.evaluationPlacement.claimant endpoint limit
      match ← Successor.poll roster render id replacement token with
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
      discard <| DurableQueue.PostgresCursor.observe e.writer (Roster.cursor roster)
    runVisit json action verify (Roster.runOnce roster turn) visit


def main : List String → IO Unit
  | [psql, "--retry-evaluation", config, request] => EvaluationRetry.run psql config request .retry
  | [psql, "--visit-retry-successor", config, request] => EvaluationRetry.run psql config request .visit
  | [psql, "--cancel-retry-successor", config, request] => EvaluationRetry.run psql config request .cancel
  | args => reconcile args
