module

import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.Profiles.LaunchBinding
import HydraEvaluationNixCache.ManagedIets.JoinReceipt
import HydraFoundation.Cli
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.Reconciler.Runner
import HydraTransport.Grpc

/-! Thin CLI entrypoint for `hydra-evaluation-reconciler-postgres`. -/

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler

private def retryProvider (work : Descriptor) : Except String ManagedIets.Provider := do
  let profileJson ← Json.parse work.profileBinding
  let (executable, key) ← Hydra.Config.decodeObj profileJson fun fields =>
    Prod.mk <$> Hydra.Config.field fields "executable" <*> Hydra.Config.field fields "profile"
  let profile : Profiles.Profile ← fromJson? (profileJson.setObjVal! "key" (toJson key))
  unless key == work.profile && profile.binding executable == work.profileBinding.toUTF8 do
    throw "managed evaluator archive requires the exact original profile"
  profile.managedProvider executable

private def retryQuiescence (directory : System.FilePath) (id : JournalAuthority.Id) (evidence : Seal) : IO Bool := do
  let confirmed ← OptionT.run do
    guard (evidence.descriptor.authority == id.val)
    let joined ← OptionT.mk (pure evidence.joined)
    let code ← OptionT.mk <| pure <| match evidence.terminal.outcome with
      | .completed => some (0 : UInt32) | .commandFailed code _ => some code | .prelaunchRejected _ => none
    let claim : ManagedIets.JoinReceipt.Claim := ⟨id, evidence.descriptor.attempt, evidence.descriptor.source,
      ← OptionT.lift (IO.ofExcept (retryProvider evidence.descriptor)), joined.unit, evidence.terminal.reportCount, code⟩
    OptionT.lift <| claim.confirmed directory
  return confirmed.getD false

private def hooks : RunnerHooks Hydra.Transport.Grpc.CallError where
  validHost := Hydra.Transport.Grpc.validClientHost
  defaultMaxBytes := Hydra.Evaluator.Grpc.maxReportBytes
  executionDecoder := IetsInventoryProfile.executionDecoder
  sealQuiescent := RemoteEvaluationWork.Seal.quiescent
  makeProtected := fun id claimant host port deadline budget => Protected.grpc id claimant ⟨host, port, deadline⟩ budget
  makeBoundEndpoint := fun id claimant host port deadline budget => Endpoint.bound (Protected.grpc id claimant ⟨host, port, deadline⟩ budget)
  retryQuiescence := retryQuiescence
  encodeOffer := NamedPlacement.encodeOffer

private def usage := String.intercalate "\n" [
  "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --validate-route CONFIG | --validate-roster CONFIG | --install-roster CONFIG | --visit-roster CONFIG | --poll-roster CONFIG",
  "       hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID",
  "       hydra-evaluation-reconciler-postgres (--install-managed-successors | --install-managed-successor-selection | --install-predecessor-retirements) CONFIG",
  "       hydra-evaluation-reconciler-postgres (--resume-grouped-successor | --select-grouped-successor | --repair-grouped-successor | --auto-route-successor | --settle-grouped-successor) CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--reserve-managed-successors | --visit-managed-successors) CONFIG REQUESTS",
  "       hydra-evaluation-reconciler-postgres (--retire-grouped-predecessor | --dispose-abandoned-evaluation | --takeover-grouped-evaluation) CONFIG TRIGGER (--predecessor-quiescent | --journal-fenced | --host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW)",
  "       hydra-evaluation-reconciler-postgres --revoke-successor-lease CONFIG TRIGGER SUCCESSOR STAGE_TOKEN",
  "       hydra-evaluation-reconciler-postgres --upgrade-group-budget CONFIG --writers-drained",
  "       hydra-evaluation-reconciler-postgres --inspect-group-evaluation-budget CONFIG [PEER_CONFIG ...]",
  "       hydra-evaluation-reconciler-postgres (--retry-evaluation | --visit-retry-successor | --cancel-retry-successor) CONFIG REQUEST"]

private def parseEvidence (flag : String) : List String → Except String (Option Hydra.Agent.TerminationEvidence.Spec)
  | [f] => if f == flag then .ok none else Hydra.Cli.failUsage usage
  | ["--host-termination", p, i, pr] => .ok (some (.host p i pr))
  | ["--termination-evidence", raw] => .ok (some (.raw raw))
  | _ => Hydra.Cli.failUsage usage

private def singleArg : List String → Except String String
  | [arg] => .ok arg
  | _ => Hydra.Cli.failUsage usage

private def trigger (token : String) : Except String String :=
  if token.isEmpty then .error "missing scheduled trigger" else .ok token

private def parseArgs : List String → Except String (IO Unit)
  | psql :: flag :: path :: rest =>
    let run (command : Reconciler.Command) := runReconcile hooks psql path command
    let withToken (mk : String → Reconciler.Command) : Except String (IO Unit) := do
      let token ← singleArg rest >>= trigger
      return run (mk token)
    let withEvidence (expected : String)
        (mk : String → Option Hydra.Agent.TerminationEvidence.Spec → SuccessorAction) := do
      let token :: evidence := rest | Hydra.Cli.failUsage usage
      let ev ← parseEvidence expected evidence
      return run (.successors (mk (← trigger token) ev))
    -- A recognized option consumes its arguments or fails; only an unrecognized
    -- word in the two-positional form names a configuration file.
    match flag, rest with
    | "--retry-evaluation", _ => do return runRetryCommand hooks psql path (← singleArg rest) .retry
    | "--visit-retry-successor", _ => do return runRetryCommand hooks psql path (← singleArg rest) .visit
    | "--cancel-retry-successor", _ => do return runRetryCommand hooks psql path (← singleArg rest) .cancel
    | "--install-managed-successor-selection", [] => .ok (run (.successors .installSelection))
    | "--install-managed-successors", [] => .ok (run (.successors .install))
    | "--install-predecessor-retirements", [] => .ok (run (.successors .installRetirement))
    | "--select-grouped-successor", _ => withToken (.successors <| .delivery .select ·)
    | "--repair-grouped-successor", _ => withToken (.successors <| .delivery .repair ·)
    | "--resume-grouped-successor", _ => withToken (.successors <| .resumeGroup ·)
    | "--reserve-managed-successors", _ => do return run (.successors (.reserve (← singleArg rest)))
    | "--visit-managed-successors", _ => do return run (.successors (.visit (← singleArg rest)))
    | "--auto-route-successor", _ => withToken (.successors <| .autoRoute ·)
    | "--settle-grouped-successor", _ => withToken (.successors <| .settleGroup ·)
    | "--retire-grouped-predecessor", _ => withEvidence "--predecessor-quiescent" .retirePredecessor
    | "--dispose-abandoned-evaluation", _ => withEvidence "--journal-fenced" .disposeAbandoned
    | "--takeover-grouped-evaluation", _ => withEvidence "--journal-fenced" .takeoverGroup
    | "--revoke-successor-lease", _ => do
      let [token, operation, lease] := rest | Hydra.Cli.failUsage usage
      let some op := Sql.parseCanonicalUInt64 operation | Hydra.Cli.failUsage usage
      if lease.trimAscii.isEmpty then Hydra.Cli.failUsage usage
      return run (.successors (.revokeLease (← trigger token) op lease))
    | "--upgrade-group-budget", _ => do
      let ["--writers-drained"] := rest | Hydra.Cli.failUsage usage
      return run (.successors .upgradeDrained)
    | "--recover-selection", _ => withToken .recover
    | "--inspect-group-evaluation-budget", _ => .ok (inspectGroupBudget psql path rest)
    | "--validate-route", [] => .ok (validateRoute hooks path)
    | "--validate-roster", [] => .ok (runReconcile hooks psql path .install (validateOnly := true))
    | "--install-roster", [] => .ok (run .install)
    | "--poll-roster", [] => .ok (run (.visit .poll))
    | "--visit-roster", [] => .ok (run (.visit .scan))
    | file, [] => do return runReconcile hooks psql file (.visit (.exact (← trigger path)))
    | _, _ => Hydra.Cli.failUsage usage
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs fun action =>
    try action finally Hydra.Sql.Postgres.closePool
