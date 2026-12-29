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

private def parseArgs (args : List String) : Except String ReconcilerCommand :=
  let withToken (psql path token : String) (mk : String → Reconciler.Command) : Except String ReconcilerCommand :=
    if token.isEmpty then .error "missing scheduled trigger" else .ok (.reconcile psql path (mk token))
  let knownFlags := ["--validate-route", "--validate-roster", "--resume-grouped-successor", "--select-grouped-successor", "--repair-grouped-successor",
    "--reserve-managed-successors", "--visit-managed-successors", "--auto-route-successor",
    "--settle-grouped-successor", "--retire-grouped-predecessor", "--dispose-abandoned-evaluation",
    "--revoke-successor-lease", "--upgrade-group-budget", "--takeover-grouped-evaluation", "--recover-selection", "--inspect-group-evaluation-budget",
    "--retry-evaluation", "--visit-retry-successor", "--cancel-retry-successor"]
  match args with
  | [psql, "--retry-evaluation", config, request] => .ok (.retry psql config request .retry)
  | [psql, "--visit-retry-successor", config, request] => .ok (.retry psql config request .visit)
  | [psql, "--cancel-retry-successor", config, request] => .ok (.retry psql config request .cancel)
  | [psql, "--install-managed-successor-selection", path] => .ok (.reconcile psql path (.successors .installSelection))
  | [psql, "--install-managed-successors", path] => .ok (.reconcile psql path (.successors .install))
  | [psql, "--install-predecessor-retirements", path] => .ok (.reconcile psql path (.successors .installRetirement))
  | [psql, "--select-grouped-successor", path, token] => withToken psql path token (.successors <| .delivery .select ·)
  | [psql, "--repair-grouped-successor", path, token] => withToken psql path token (.successors <| .delivery .repair ·)
  | [psql, "--resume-grouped-successor", path, token] => withToken psql path token (.successors <| .resumeGroup ·)
  | [psql, "--reserve-managed-successors", path, requests] => .ok (.reconcile psql path (.successors (.reserve requests)))
  | [psql, "--visit-managed-successors", path, requests] => .ok (.reconcile psql path (.successors (.visit requests)))
  | [psql, "--auto-route-successor", path, token] => withToken psql path token (.successors <| .autoRoute ·)
  | [psql, "--settle-grouped-successor", path, token] => withToken psql path token (.successors <| .settleGroup ·)
  | psql :: "--retire-grouped-predecessor" :: path :: token :: rest =>
    parseEvidence "--predecessor-quiescent" rest >>= fun ev => withToken psql path token (.successors <| .retirePredecessor · ev)
  | psql :: "--dispose-abandoned-evaluation" :: path :: token :: rest =>
    parseEvidence "--journal-fenced" rest >>= fun ev => withToken psql path token (.successors <| .disposeAbandoned · ev)
  | psql :: "--takeover-grouped-evaluation" :: path :: token :: rest =>
    parseEvidence "--journal-fenced" rest >>= fun ev => withToken psql path token (.successors <| .takeoverGroup · ev)
  | [psql, "--revoke-successor-lease", path, trigger, operation, lease] => do
    let some op := Sql.parseCanonicalUInt64 operation | Hydra.Cli.failUsage usage
    if lease.trimAscii.isEmpty then Hydra.Cli.failUsage usage
    withToken psql path trigger (fun t => .successors (.revokeLease t op lease))
  | [psql, "--upgrade-group-budget", path, "--writers-drained"] => .ok (.reconcile psql path (.successors .upgradeDrained))
  | [psql, "--recover-selection", path, token] => withToken psql path token .recover
  | psql :: "--inspect-group-evaluation-budget" :: path :: peerPaths => .ok (.inspectGroupBudget psql path peerPaths)
  | [_, "--validate-route", path] => .ok (.validateRoute path)
  | [psql, "--validate-roster", path] => .ok (.validateRoster psql path)
  | [psql, "--install-roster", path] => .ok (.reconcile psql path .install)
  | [psql, "--poll-roster", path] => .ok (.reconcile psql path (.visit .poll))
  | [psql, "--visit-roster", path] => .ok (.reconcile psql path (.visit .scan))
  | [psql, path, token] =>
    if knownFlags.contains path then Hydra.Cli.failUsage usage else withToken psql path token (.visit <| .exact ·)
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO Unit :=
  runMainWith hooks usage parseArgs args
