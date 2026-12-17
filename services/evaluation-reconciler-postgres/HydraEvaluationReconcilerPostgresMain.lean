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
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorker.ReservationScope.Core

private structure Route where
  host : String
  port : Nat
  deadlineMs : Option Nat
  reportReconstructionBytes : Option Nat
  deriving Lean.FromJson

private def Route.endpoint (r : Route) : IO (Hydra.Evaluator.Grpc.Endpoint × Nat) := do
  let deadline := r.deadlineMs.getD 10000
  unless (Hydra.Transport.Grpc.ipv4Address? r.host).isSome && 0 < r.port && r.port < UInt16.size &&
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

private inductive Visit where
  | scan
  | exact (token : String)

private def reconcile (args : List String) : IO Unit := do
  let usage := String.intercalate "\n" [
    "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --install-roster CONFIG | --visit-roster CONFIG",
    "       hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID",
    "       hydra-evaluation-reconciler-postgres (--retry-evaluation | --visit-retry-successor | --cancel-retry-successor) CONFIG REQUEST"]
  let (psql, path, command, recovery) ← match args with
    | [psql, "--recover-selection", path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, none, some token)
    | [psql, "--install-roster", path] => pure (psql, path, none, none)
    | [psql, "--visit-roster", path] => pure (psql, path, some Visit.scan, none)
    | [psql, path, token] =>
      if ["--recover-selection", "--retry-evaluation", "--visit-retry-successor", "--cancel-retry-successor"].contains path then
        throw (IO.userError usage)
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, some (Visit.exact token), none)
    | _ => throw (IO.userError usage)
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Config ← IO.ofExcept (fromJson? json)
  let visit? ← command.mapM fun action => do
    let route : Route ← IO.ofExcept (fromJson? json)
    return (action, ← route.endpoint)
  let c := cfg.managedWarmQueue
  unless !cfg.project.isEmpty && !cfg.jobset.isEmpty &&
      Agent.ReservationScope.valid c.scope &&
      Agent.ReservationScope.valid c.wireHistory && c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid scheduled evaluator or route")
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (cfg.project, cfg.jobset)).compress
  let e ← ledger psql c.evaluator #[scope] .ordinary
  let d ← ledger psql c.destination #[] .managedWarm
  let link : ManagedWarm.Link := ⟨e, d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let render := NamedPlacement.encodeOffer d.config.limits
  if let some token := recovery then
    Reconcile.recoverSelection link render scope token.toUTF8 c.evaluationPlacement id
    return ← IO.println "recovered"
  let trust := cfg.trustDirectSuccess.getD false
  let roster : Roster.Config := ⟨link, scope, c.evaluationPlacement, trust⟩
  let some (action, address, budget) := visit? | return ← Roster.install roster
  let route := Protected.grpc id c.evaluationPlacement.claimant address budget
  let visit := fun bytes => Reconcile.runOnce link render scope bytes
    c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent trust)
  let report := fun (done : Bool) => IO.println (if done then "transferred" else "pending")
  match action with
  | .scan =>
    let some result ← Roster.runOnce roster visit | return ← IO.println "empty"
    let status := if result.advanced then "advanced" else "superseded"
    IO.println s!"invocation {result.invocation} {status}"
    match result.outcome with
    | .ok value => report value
    | .error cause => throw (IO.userError s!"visit failed ({status}): {cause}")
  | .exact token => report (← visit token.toUTF8)


def main : List String → IO Unit
  | [psql, "--retry-evaluation", config, request] => EvaluationRetry.run psql config request .retry
  | [psql, "--visit-retry-successor", config, request] => EvaluationRetry.run psql config request .visit
  | [psql, "--cancel-retry-successor", config, request] => EvaluationRetry.run psql config request .cancel
  | args => reconcile args
