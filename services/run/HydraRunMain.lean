module

import HydraFoundation.Cli
import HydraNixExecution.Agent
import HydraDirect.Controller
import HydraSqlSQLite.Client
import HydraStoreReplicaSQLite.Registry

open Lean
open Hydra

private structure Source where
  id : String
  effectiveInputs : Json
  provenance : Json
  deriving FromJson, ToJson

private def Source.observation (source : Source) : Evaluation.InputObservation String Json Json :=
  ⟨source.id, source.effectiveInputs, source.provenance⟩

private structure Selection where
  name : List String
  output : String
  deriving FromJson, ToJson

private def Selection.namedOutput (selection : Selection) : Scheduler.Selection :=
  ⟨selection.name, selection.output⟩

private structure Request where
  source : Source
  selection : Selection
  deriving FromJson

private structure Admission where
  source : Source
  selection : Selection
  report : Json
  deriving FromJson, ToJson

private abbrev JobAdmission := Scheduler.Admission String Json Json

private abbrev ReportTable :=
  Evaluator.Ingestion.ReportTable String Json Json Evaluator.Iets.Job Evaluator.Iets.Diagnostic Unit

private def Admission.ofJob (admission : JobAdmission) : Admission :=
  let source := admission.source
  let selection := admission.selection
  let job := admission.job
  ⟨⟨source.id, source.effectiveInputs, source.provenance⟩, ⟨selection.name, selection.output⟩,
    Json.mkObj [
      ("attrPath", toJson selection.name),
      ("drvPath", toJson job.drvPath),
      ("outputs", Json.mkObj (job.outputs.toList.map fun (name, path) => (name, toJson path)))
    ]⟩

private def acceptReports (source : Source) (reports : Array Json) : Except String ReportTable := do
  let mut table := Evaluator.Ingestion.ReportTable.initial source.observation
  for rawReport in reports do
    let report ← Evaluator.Iets.decodeReport rawReport
    let (disposition, accepted) := table.offer report.name report.result
    if disposition == .conflict then
      throw s!"conflicting reports for {toJson report.name |>.compress}"
    table := accepted
  return table

private def Admission.validate (admission : Admission) : Except String JobAdmission := do
  let table ← acceptReports admission.source #[admission.report]
  let some job := Scheduler.admit admission.selection.namedOutput table
    | throw "the admission report does not establish the selected named output"
  return job

private def readRequest : IO Json := do
  let input ← (← IO.getStdin).readToEnd
  IO.ofExcept (Json.parse input)

private def reply (value : Json) (status : UInt32 := 0) : IO UInt32 := do
  IO.println value.compress
  return status

private def failure (kind message : String) (details : List (String × Json) := []) : Json :=
  Json.mkObj ([("status", toJson "failed"), ("kind", toJson kind), ("message", toJson message)] ++
    details)

private def evaluationResult : Except Evaluator.Iets.RunError Unit → Json
  | .ok () => Json.mkObj [("status", toJson "finished")]
  | .error (.prelaunchRejected cause) => failure "prelaunch" (toString cause)
  | .error (.processFailed cause) => failure "process" (toString cause)
  | .error (.commandFailed code stderr) =>
    failure "exit" stderr [("exitCode", toJson code.toNat)]
  | .error (.invalidReport line message) =>
    failure "report" message [("line", toJson line)]
  | .error (.callbackFailed cause) => failure "consumer" (toString cause)

private structure Worker where
  nix : System.FilePath
  client : Store.Nix.Client
  storeDir : System.FilePath

private def Worker.realize (worker : Worker) (job : JobAdmission) :
    IO Store.Realization.Bundle :=
  Agent.realize worker.nix worker.client worker.storeDir job.job job.selection.output

private def realizationResult : Except IO.Error Store.Realization.Bundle → Json
  | .error cause => failure "realization" (toString cause)
  | .ok bundle => Json.mkObj [
      ("status", toJson "realized"),
      ("drvPath", toJson bundle.derivationPath),
      ("outputs", Json.mkObj (bundle.outputs.toList.map fun (name, path) => (name, toJson path))),
      ("store", toJson bundle.client.store),
      ("storeDir", toJson bundle.storeDir.toString)
    ]

private def workResult
    (work : Option (JobAdmission × Except IO.Error Store.Realization.Bundle)) : Json :=
  match work with
  | none => .null
  | some (admission, result) => Json.mkObj [
      ("admission", toJson (Admission.ofJob admission)),
      ("realization", realizationResult result)
    ]

private def schedule : IO UInt32 := do
  let input ← readRequest
  let (request, reports) ← IO.ofExcept do
    let request : Request ← fromJson? input
    let reports ← Hydra.Config.decodeObj input fun obj =>
      Hydra.Config.field (α := Array Json) obj "reports"
    pure (request, reports)
  let table ← IO.ofExcept (acceptReports request.source reports)
  let admission := (Scheduler.admit request.selection.namedOutput table).map Admission.ofJob
  reply (Json.mkObj [("admission", toJson admission)])

private def readAdmission : IO (Option Admission) := do
  let input ← readRequest
  IO.ofExcept (Hydra.Config.decodeObj input fun obj =>
    Hydra.Config.field (α := Option Admission) obj "admission")

private def agent (realize : Admission → JobAdmission → IO Store.Realization.Bundle) : IO UInt32 := do
  let admission ← readAdmission
  let some admission := admission | reply (Json.mkObj [("work", .null)])
  let accepted ← IO.ofExcept admission.validate
  let outcome ← try
    pure (.ok (← realize admission accepted))
  catch cause =>
    pure (.error cause)
  reply (Json.mkObj [("work", workResult (some (accepted, outcome)))])
    (if outcome.isOk then 0 else 1)

private structure ReplicaAuthority where
  sqlite : System.FilePath
  database : System.FilePath
  key : String
  primary : String

private def ReplicaAuthority.endpoint (authority : ReplicaAuthority) (worker : Worker)
    (name selector : String) : Store.DerivationReplica.Endpoint :=
  ⟨⟨worker.client.executable, selector⟩, ⟨name, authority.key, worker.storeDir⟩⟩

private def ReplicaAuthority.openRegistry (authority : ReplicaAuthority) (worker : Worker)
    (provision := false) : IO Store.DerivationReplica.SQLite.Registry :=
  Store.DerivationReplica.SQLite.openRegistry authority.sqlite authority.database
    (authority.endpoint worker "primary" authority.primary) provision

private def Worker.select (worker : Worker) (accepted : JobAdmission) :
    IO (Evaluator.DerivationEvidence.Request worker.storeDir accepted.job accepted.selection.output) :=
  IO.ofExcept ((Evaluator.DerivationEvidence.request worker.storeDir accepted.job accepted.selection.output)
    |>.mapError IO.userError)

private def recordOrigin (worker : Worker) (authority : ReplicaAuthority) : IO UInt32 := do
  let some admission ← readAdmission | throw (IO.userError "record-origin requires an accepted admission")
  let accepted ← IO.ofExcept admission.validate
  let selected ← worker.select accepted
  let registry ← authority.openRegistry worker (provision := true)
  let witness ← registry.record authority.key (toJson admission).compress.toUTF8 worker.nix selected
  reply (Json.mkObj [("status", toJson "recorded"), ("drvPath", toJson witness.root.path)])

private def replicaAgent (worker : Worker) (authority : ReplicaAuthority)
    (replicas : List String) : IO UInt32 :=
  agent fun admission accepted => do
    let selected ← worker.select accepted
    let registry ← authority.openRegistry worker
    let some witness ← registry.load authority.key (toJson admission).compress.toUTF8 selected
      | throw (IO.userError "no verified origin witness was recorded for this admission")
    let sources := if replicas.isEmpty then
      #[authority.endpoint worker "primary" authority.primary]
    else
      replicas.toArray.mapIdx fun index store =>
        authority.endpoint worker s!"replica {index + 1}" store
    let destination := authority.endpoint worker "worker" worker.client.store
    match ← Agent.realizeFromReplicas worker.nix selected witness sources destination with
    | .ok (_, _, bundle) => return bundle
    | .error attempts =>
      throw (IO.userError s!"no provisioned store supplied the verified derivation closure ({attempts.size} attempts)")

private def controller (evaluator : String) (worker : Worker) (args : List String) : IO UInt32 := do
  let request : Request ← IO.ofExcept (fromJson? (← readRequest))
  let outcome ← Controller.runOne evaluator args.toArray request.source.observation
    request.selection.namedOutput worker.realize
  let workFailed := outcome.work.any fun (_, result) => !result.isOk
  reply (Json.mkObj [
    ("invocation", Json.mkObj [("executable", toJson evaluator),
      ("arguments", toJson ("eval-jobs" :: args))]),
    ("evaluation", evaluationResult outcome.evaluation),
    ("work", workResult outcome.work)
  ]) (if outcome.evaluation.isOk && !workFailed then 0 else 1)

private def usage : String := r#"
Usage:
  hydra-run schedule
  hydra-run agent NIX NIX-STORE STORE STORE-DIR
  hydra-run agent record-origin NIX NIX-STORE ORIGIN STORE-DIR SQLITE DATABASE KEY
  hydra-run agent from-replicas NIX NIX-STORE WORKER STORE-DIR SQLITE DATABASE KEY ORIGIN [REPLICA ...]
  hydra-run controller IETS NIX NIX-STORE STORE STORE-DIR -- IETS-ARG ...

Each subcommand reads one JSON object on stdin and writes one on stdout.
The schedule and controller request fields are:
  {"source":{"id":"run-1","effectiveInputs":{},"provenance":{}},
   "selection":{"name":["ci","job"],"output":"out"}}
The source is the caller's attribution. The controller reports the actual executable and arguments.
For schedule, add "reports" with an array of native Iets reports for the source invocation.
Pipe the schedule response to agent. A null admission means no eligible job in the supplied reports.
The agent observes one named output at STORE. The controller reports evaluation and work separately.
The replica commands both consume the same schedule response. Record at the provisioned
origin while it is available. Recover using the same database, key, and origin with
operator-provisioned replica selectors. Protect the database and retain the store closure.
Exit status 1 indicates an execution failure. Exit status 2 indicates a command or input error.
"#

private inductive RunCommand where
  | schedule
  | agent (nix nixStore store storeDir : String)
  | recordOrigin (nix nixStore origin storeDir sqlite database key : String)
  | fromReplicas (nix nixStore worker storeDir sqlite database key origin : String) (replicas : List String)
  | controller (evaluator nix nixStore store storeDir : String) (evalArgs : List String)

private def parseArgs : List String → Except String RunCommand
  | ["schedule"] => .ok .schedule
  | ["agent", nix, nixStore, store, storeDir] =>
    .ok (.agent nix nixStore store storeDir)
  | ["agent", "record-origin", nix, nixStore, origin, storeDir, sqlite, database, key] =>
    .ok (.recordOrigin nix nixStore origin storeDir sqlite database key)
  | "agent" :: "from-replicas" :: nix :: nixStore :: worker :: storeDir :: sqlite :: database ::
      key :: origin :: replicas =>
    .ok (.fromReplicas nix nixStore worker storeDir sqlite database key origin replicas)
  | "controller" :: evaluator :: nix :: nixStore :: store :: storeDir :: "--" :: evalArgs =>
    .ok (.controller evaluator nix nixStore store storeDir evalArgs)
  | _ => Hydra.Cli.failUsage usage

private def execute : RunCommand → IO UInt32
  | .schedule => schedule
  | .agent nix nixStore store storeDir =>
    agent fun _ accepted => (Worker.mk nix ⟨nixStore, store⟩ storeDir).realize accepted
  | .recordOrigin nix nixStore origin storeDir sqlite database key =>
    recordOrigin ⟨nix, ⟨nixStore, origin⟩, storeDir⟩ ⟨sqlite, database, key, origin⟩
  | .fromReplicas nix nixStore worker storeDir sqlite database key origin replicas =>
    replicaAgent ⟨nix, ⟨nixStore, worker⟩, storeDir⟩ ⟨sqlite, database, key, origin⟩ replicas
  | .controller evaluator nix nixStore store storeDir evalArgs =>
    controller evaluator ⟨nix, ⟨nixStore, store⟩, storeDir⟩ evalArgs

public def main (args : List String) : IO UInt32 := do
  try
    match Hydra.Cli.parseWithHelp usage parseArgs args with
    | .ok (.help text) => IO.println text *> pure 0
    | .ok (.parsed cmd) => execute cmd
    | .error err =>
      IO.eprintln err
      reply (failure "usage" "invalid command arguments") 2
  catch cause =>
    reply (failure "input" (toString cause)) 2
  finally
    Hydra.Sql.SQLite.closePool
