module

import HydraFoundation.Cli
import HydraPlacementRpc.Grpc
import HydraPlacementRpc.Grpc.Upload
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Pins
import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryScheduler.ExecutorDirectory.Command
import HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
import HydraQueueRpc.Planning.WorkerLocality
import HydraCompletionSQLite.History
import HydraElasticityScheduler.WarmPool.Command
import HydraElasticityScheduler.WarmPool.Config
import HydraElasticitySQLite.WarmPool
import HydraElasticitySQLite.WarmPool.Inspection
import HydraQueueSQLite.NamedEvaluationConsumer
import HydraEvaluation.IetsInventoryProfile
import HydraQueueSQLite.NamedRealizationConsumer
import HydraQueueSQLite.JointRealizationConsumer
import HydraWorkerRpc.Grpc.Joint
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraTransport.Grpc

namespace Hydra.Controller.WarmPool

private def Config.storage (config : Config) : IO Storage := do
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute && !sqlite.toString.contains '\x00' &&
      !config.ledger.toString.contains '\x00' do
    throw (IO.userError "expected absolute sqlite and ledger paths")
  let lineage := Completion.SQLiteHistory.atIdentity "hydra_resource_reserved" config.history sqlite config.ledger
  let claimants := config.settings.workers.map (·.claimant)
  return ⟨SQLite.openScaler sqlite config.ledger lineage config.scope claimants,
    SQLite.inspect sqlite config.ledger lineage config.scope claimants⟩

/-- Inspect the original SQLite configuration without acquiring an epoch. -/
private def inspectFile (file : System.FilePath) : IO UInt32 := do
  let config ← Hydra.Cli.readJsonWith file parseConfig
  inspectPrepared (← config.storage) config.settings config.history config.scope

/-- Run the warm-pool controller against the retained SQLite history. -/
private def runFile (file : System.FilePath) (once : Bool) : IO UInt32 := do
  let config ← Hydra.Cli.readJsonWith file parseConfig
  runPrepared (← config.storage) config.settings config.history config.scope once

end Hydra.Controller.WarmPool

open Hydra.Controller.DurableQueue (OpenRemotePlanner)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.Envelope (Limits)

private def openRemotePlanner : OpenRemotePlanner := fun remote windowBytes => do
  let endpoint ← IO.ofExcept (Hydra.Scheduler.Grpc.plannerEndpoint remote)
  -- The optional comparison adds forecast dimensions after window selection.
  -- Enforce the same payload budget on every call within the sweep.
  let limits ← IO.ofExcept (Limits.checked windowBytes remote.limits.replyBytes)
  return fun observeCursor => do
    let cursor ← observeCursor
    let deadline ← endpoint.deadline
    let sent ← IO.mkRef (none : Option (Std.HashSet String))
    return fun snapshot => do
      let id := s!"{snapshot.id}/remote-window"
      let planWindow := Hydra.Scheduler.Grpc.planWindowWith
        (fun window => Hydra.Scheduler.Grpc.planEndpointBefore endpoint deadline window limits) snapshot.id
      if let some selected ← sent.get then
        return ← planWindow { snapshot with id, requests := snapshot.requests.filter (selected.contains ·.id) }
      let .ok window := Hydra.Scheduler.Grpc.selectWindow snapshot id cursor.after windowBytes cursor.orderedPage
        | return .error "remote planner: scheduler snapshot metadata is too large"
      for oversized in window.oversized do
        IO.eprintln s!"hydra-scheduler: remote planner: generation {oversized} exceeds its {windowBytes}-byte planning window"
      let advice ← planWindow window.snapshot
      if let .ok _ := advice then
        if cursor.orderedPage || !window.snapshot.requests.isEmpty then
          if let some last := window.lastConsidered then
            discard <| cursor.advance last
        let ids := window.snapshot.requests.foldl (fun (ids : Std.HashSet String) request =>
          ids.insert request.id) {}
        sent.set (some ids)
      return advice

private def serve (address : String) (options : List String) : IO UInt32 := do
  let [host, portText] := address.splitOn ":" | throw (IO.userError "expected HOST:PORT")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  if host.trimAscii.isEmpty || port == 0 || port >= 65536 then
    throw (IO.userError "expected a host and a port in 1 through 65535")
  let (limits, remainder) ← IO.ofExcept (Limits.parseOptions options)
  let planner := Hydra.Scheduler.Grpc.firstFitPlanner
  let server := Hydra.Scheduler.Grpc.nativeServer planner limits
  let config : H2.ServerConfig := { host, port := port.toUInt16 }
  match remainder with
    | [] => Hydra.Scheduler.Grpc.serveH2c server config limits
    | ["--upload-bytes", value] => do
      let some retainedBytes := value.toNat?
        | throw (IO.userError "expected a decimal byte count after --upload-bytes")
      let server ← Hydra.Scheduler.Grpc.Upload.register server { retainedBytes } limits planner
      Hydra.Scheduler.Grpc.listenH2c config (Hydra.Scheduler.Grpc.Upload.handler server limits)
    | _ => throw (IO.userError s!"unexpected server options: {remainder}")
  return 0

private def usage :=
  "usage: hydra-scheduler HOST:PORT [--request-bytes N] [--reply-bytes N] [--upload-bytes N] | reconcile CONFIG [--once | --joint --once] | execute-evaluations CONFIG [--once] | replace-evaluation CONFIG REQUEST | retry-evaluation CONFIG REQUEST | execute-realizations CONFIG [--once | --joint --once] | named-pins QUEUE_JSON | warm-pool CONFIG [--once | --inspect] | directory QUEUE_JSON COMMAND | directory QUEUE_JSON refresh-kubernetes POOL_JSON CLAIMANT"

private def reconcile (file : String) (once : Bool) : IO UInt32 := do
  discard <| Hydra.Controller.DurableQueue.runFile file once (some openRemotePlanner)
    (observeWorker := some Hydra.Controller.Planning.WorkerLocality.Grpc.observe)
    (observeGroup := some Hydra.Controller.Planning.WorkerLocality.Grpc.observeGroup)
    (openDirectory := some Hydra.Controller.ExecutorDirectory.Admission.openDirectory)
  return 0

private def evaluatorEndpoint (route : Hydra.Controller.NamedEvaluationConsumer.Route) :
    Except String (Hydra.Controller.RemoteEvaluationWork.Endpoint Hydra.Evaluator.Grpc.Start.Error) := do
  unless (Hydra.Transport.Grpc.ipv4Address? route.host).isSome do
    throw "expected an IPv4 evaluator address"
  let transport : Hydra.Evaluator.Grpc.Endpoint := ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 5000⟩
  let budget := route.reportReconstructionBytes.getD Hydra.Evaluator.Grpc.maxReportBytes
  if route.enablePrelaunch.getD false then
    let id ← Hydra.Evaluator.JournalAuthority.parse route.authority
    return Hydra.Controller.RemoteEvaluationWork.Endpoint.grpcProtected id route.claimant transport budget
  return Hydra.Controller.RemoteEvaluationWork.Endpoint.grpc route.authority route.claimant transport budget

private def executeEvaluations (file : String) (once : Bool) : IO UInt32 := do
  Hydra.Controller.NamedEvaluationConsumer.runFile Hydra.Evaluator.IetsInventoryProfile.executionDecoder
    file Hydra.Controller.DurableQueue.lastEvaluation once
    evaluatorEndpoint
  return 0

private def executeRealizations (file : String) (once : Bool) : IO UInt32 := do
  Hydra.Controller.NamedRealizationConsumer.runFile file Hydra.Controller.DurableQueue.firstRealization
    Hydra.Controller.DurableQueue.lastRealization once fun route =>
      let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 5000⟩
      Hydra.Controller.WorkerDispatch.ScopedTransport.viaGrpc
        (Hydra.Controller.WorkerDispatch.ScopedTransport.endpointCall endpoint)
  return 0

private def jointVisit (file : String) (admit : Bool) : IO UInt32 := do
  let some config ← Hydra.Cli.readJsonWith file Hydra.Controller.JointRealizationConsumer.parse
    | throw (IO.userError "expected a jointRealization profile")
  unless (Hydra.Transport.Grpc.ipv4Address? config.host).isSome do
    throw (IO.userError "expected an IPv4 joint worker address")
  if admit then
    Hydra.Controller.JointRealizationConsumer.reconcile config
    return 0
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨config.host, config.port.toUInt16, 30000⟩
  let result ← Hydra.Controller.JointRealizationConsumer.execute config fun valid retained =>
    Hydra.Agent.Grpc.Joint.client endpoint ⟨valid, retained⟩
  match result with
  | .waiting => IO.println "waiting"
  | .refused => throw (IO.userError "joint visit refused")
  | .unobserved => throw (IO.userError "joint visit unobserved")
  | .settled .. => IO.println "settled"
  | .historical .. => IO.println "historical"
  return 0

private inductive SchedulerCommand where
  | directoryK8s (file pool owner : String)
  | directory (file : String) (args : List String)
  | namedPins (file : String)
  | warmPool (file : String) (once inspect : Bool)
  | jointVisit (file : String) (admit : Bool)
  | reconcile (file : String) (once : Bool)
  | executeEvaluations (file : String) (once : Bool)
  | replaceEvaluation (file request : String)
  | retryEvaluation (file request : String)
  | executeRealizations (file : String) (once : Bool)
  | serve (address : String) (options : List String)

private def parseArgs : List String → Except String SchedulerCommand
  | ["directory", file, "refresh-kubernetes", pool, owner] => .ok (.directoryK8s file pool owner)
  | "directory" :: file :: args => .ok (.directory file args)
  | "directory" :: _ => Hydra.Cli.failUsage usage
  | ["named-pins", file] => .ok (.namedPins file)
  | "named-pins" :: _ => Hydra.Cli.failUsage usage
  | ["warm-pool", file] => .ok (.warmPool file false false)
  | ["warm-pool", file, "--once"] => .ok (.warmPool file true false)
  | ["warm-pool", file, "--inspect"] => .ok (.warmPool file false true)
  | "warm-pool" :: _ => Hydra.Cli.failUsage usage
  | ["reconcile", file, "--joint", "--once"] => .ok (.jointVisit file true)
  | ["reconcile", file] => .ok (.reconcile file false)
  | ["reconcile", file, "--once"] => .ok (.reconcile file true)
  | "reconcile" :: _ => Hydra.Cli.failUsage usage
  | ["execute-evaluations", file] => .ok (.executeEvaluations file false)
  | ["execute-evaluations", file, "--once"] => .ok (.executeEvaluations file true)
  | "execute-evaluations" :: _ => Hydra.Cli.failUsage usage
  | ["replace-evaluation", file, request] => .ok (.replaceEvaluation file request)
  | "replace-evaluation" :: _ => Hydra.Cli.failUsage usage
  | ["retry-evaluation", file, request] => .ok (.retryEvaluation file request)
  | "retry-evaluation" :: _ => Hydra.Cli.failUsage usage
  | ["execute-realizations", file, "--joint", "--once"] => .ok (.jointVisit file false)
  | ["execute-realizations", file] => .ok (.executeRealizations file false)
  | ["execute-realizations", file, "--once"] => .ok (.executeRealizations file true)
  | "execute-realizations" :: _ => Hydra.Cli.failUsage usage
  | address :: options => .ok (.serve address options)
  | _ => Hydra.Cli.failUsage usage

private def execute : SchedulerCommand → IO UInt32
  | .directoryK8s file pool owner =>
    Hydra.Controller.ExecutorDirectory.Kubernetes.Command.runFile file pool owner
  | .directory file args => Hydra.Controller.ExecutorDirectory.Command.runFile file args
  | .namedPins file => Hydra.Controller.DurableQueue.Pins.runFile file
  | .warmPool file _ true => Hydra.Controller.WarmPool.inspectFile file
  | .warmPool file once false => Hydra.Controller.WarmPool.runFile file once
  | .jointVisit file admit => jointVisit file admit
  | .reconcile file once => reconcile file once
  | .executeEvaluations file once => executeEvaluations file once
  | .replaceEvaluation file request => do
    let assignment ← Hydra.Controller.NamedEvaluationConsumer.replaceFile
      Hydra.Evaluator.IetsInventoryProfile.executionDecoder file request
      Hydra.Controller.DurableQueue.lastEvaluation evaluatorEndpoint
    IO.println assignment
    return 0
  | .retryEvaluation file request => do
    match ← Hydra.Controller.NamedEvaluationConsumer.retryFile
        Hydra.Evaluator.IetsInventoryProfile.executionDecoder file request
        Hydra.Controller.DurableQueue.lastEvaluation evaluatorEndpoint with
    | .refused => throw (IO.userError "evaluation retry refused")
    | .recorded assignment => IO.println s!"recorded {assignment}"
    | .transferred assignment => IO.println s!"transferred {assignment}"
    return 0
  | .executeRealizations file once => executeRealizations file once
  | .serve address options => serve address options

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatch usage parseArgs execute
