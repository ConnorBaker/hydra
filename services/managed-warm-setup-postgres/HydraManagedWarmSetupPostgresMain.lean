module

import HydraAdmission.EvaluationEnrollment
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed.Intake
import HydraFoundation.Cli
import HydraJobsetApi.Service.Types
import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.Setup
import HydraTransport.Grpc

/-! Thin CLI entrypoint for `hydra-managed-warm-setup-postgres`. Preserves the
unwrapped positional `psql` argument contract for `hydra-examples` compatibility. -/

open Lean (toJson)
open Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup
open RemoteEvaluationWork

private def toWarmConfig (f : FleetHandle) : WarmPool.Postgres.Config :=
  ⟨f.history, f.wireHistory, f.pool, f.limits, f.scope, f.claimants⟩

private def ofWarmConfig (c : WarmPool.Postgres.Config) : FleetHandle :=
  ⟨c.history, c.wireHistory, c.scope, c.pool, c.limits, c.claimants⟩

private def hooks : SetupHooks Hydra.Transport.Grpc.CallError
    WarmPool.Postgres.Managed.Intake.Lease.Issue WarmPool.Postgres.Managed.Intake.Lease.Term where
  issueValid := (·.valid)
  validJobName := Hydra.Jobset.validJob
  validOutputName := Hydra.Jobset.validOutput
  validHost := Hydra.Transport.Grpc.validClientHost
  encodeOffer := NamedPlacement.encodeOffer
  provisionManagedAdmission := RealizationEligibility.provisionManaged
  evaluatorRoutes := fun authority claimant host port => do
    let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse authority)
    return #[Endpoint.bound (Protected.grpc id claimant ⟨host, port, 10000⟩)]
  verifyLiveJournal := fun host port authority => do
    let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨host, port, 5000⟩
    match ← ((Hydra.Evaluator.Grpc.readerAtAuthority endpoint authority).reader.readPage ⟨0, 0⟩ 0 1).toBaseIO with
    | .ok _ => pure ()
    | .error err => throw (IO.userError s!"evaluator journal verification failed for {host}:{port}: {err}")
  hasActivationBarrierRo := WarmPool.Postgres.Managed.hasActivationBarrierRo
  reopenFleet := fun tx f who => do
    let pool ← WarmPool.Postgres.Managed.reopen tx (toWarmConfig f) who
    return (pool.store.lineage, (·.isEmpty) <$> pool.store.held)
  provisionElastic := fun tx f election wb => do
    let cfg := toWarmConfig f
    let out ← if election then WarmPool.Postgres.Managed.Election.provisionWith tx cfg wb
      else WarmPool.Postgres.Managed.provision tx cfg
    return ofWarmConfig out
  provisionControlled := fun tx f issue? => do
    let cfg := toWarmConfig f
    match issue? with
    | none => return (ofWarmConfig (← WarmPool.Postgres.Managed.Intake.provision tx cfg), none)
    | some i =>
      let (out, t) ← WarmPool.Postgres.Managed.Intake.Lease.provision tx cfg i.installation i.holder
      return (ofWarmConfig out, some t)
  verifyControlledClosed := fun tx f who term => do
    let cfg := toWarmConfig f
    let owner ← match term with
      | none => WarmPool.Postgres.Managed.Intake.acquire tx cfg
      | some t => WarmPool.Postgres.Managed.Intake.Lease.acquire tx cfg t
    let demand ← owner.ledger.observe who
    unless !demand.charged && !demand.openForLaunch && (← owner.read who) == ⟨0, none⟩ do
      throw (IO.userError "expected a closed, suspended and uncharged worker")
  fleetAdmittedNone := fun tx f cl => (·.isNone) <$> WarmPool.Postgres.Managed.admitted tx (toWarmConfig f) cl
  encodeTerm := toJson
  pinMatchSql := fun domain wireHistory scope => ExecutorDirectory.Postgres.pinMatchSql ⟨domain, wireHistory, scope⟩
  provisionDirectory := fun tx domain wireHistory scope => ExecutorDirectory.Postgres.provision tx ⟨domain, wireHistory, scope⟩
  verifyDirectoryEmpty := fun tx domain wireHistory scope claimants => do
    let view ← (← ExecutorDirectory.Postgres.openWith tx ⟨domain, wireHistory, scope⟩).read
    for cl in claimants do
      unless view.revision (.realization cl) == 0 && (view.lookup (.realization cl)).isNone do
        throw (IO.userError "expected an unregistered worker")
  verifyDirectoryReadable := fun tx domain wireHistory scope => do
    discard <| (← ExecutorDirectory.Postgres.openWith tx ⟨domain, wireHistory, scope⟩).read

private def usage :=
  "usage: hydra-managed-warm-setup-postgres [--attach-group | (--recover-receipt | --recover-attach-receipt | --inspect-installation | --inspect-attach-installation | --continue-setup | --continue-attach-group)] [--verify-journal] CONFIG | --expand-group [--allow-new-resource-names] CONFIG | --inspect-fleet SERVICE_FILE | (--validate-setup | --validate-attach-group) CONFIG"

private def isFlag (s : String) : Bool :=
  ["--validate-setup", "--validate-attach-group", "--inspect-fleet", "--attach-group", "--expand-group", "--recover-receipt", "--recover-attach-receipt",
   "--inspect-installation", "--inspect-attach-installation", "--continue-setup",
   "--continue-attach-group", "--verify-journal", "--allow-new-resource-names"].contains s

private def parseWithJournal (mk : System.FilePath → Bool → SetupCommand) :
    List String → Except String SetupCommand
  | [path] => if isFlag path then Hydra.Cli.failUsage usage else .ok (mk path false)
  | [path, "--verify-journal"] | ["--verify-journal", path] =>
    if isFlag path then Hydra.Cli.failUsage usage else .ok (mk path true)
  | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String SetupCommand
  | [psql, "--validate-setup", path] => if isFlag path then Hydra.Cli.failUsage usage else .ok (.validate psql path .setup)
  | [psql, "--validate-attach-group", path] => if isFlag path then Hydra.Cli.failUsage usage else .ok (.validate psql path .attachGroup)
  | [psql, "--inspect-fleet", file] => if isFlag file then Hydra.Cli.failUsage usage else .ok (.inspectFleet psql file)
  | psql :: "--attach-group" :: rest => parseWithJournal (.attachGroup psql) rest
  | psql :: "--recover-receipt" :: rest => parseWithJournal (fun p v => .recoverReceipt psql p "setup" v) rest
  | psql :: "--recover-attach-receipt" :: rest => parseWithJournal (fun p v => .recoverReceipt psql p "attach-group" v) rest
  | psql :: "--inspect-installation" :: rest => parseWithJournal (fun p v => .inspectInstallation psql p .setup v) rest
  | psql :: "--inspect-attach-installation" :: rest => parseWithJournal (fun p v => .inspectInstallation psql p .attachGroup v) rest
  | psql :: "--continue-setup" :: rest => parseWithJournal (fun p v => .continueSetup psql p .setup v) rest
  | psql :: "--continue-attach-group" :: rest => parseWithJournal (fun p v => .continueSetup psql p .attachGroup v) rest
  | [psql, "--expand-group", "--allow-new-resource-names", path]
  | [psql, "--expand-group", path, "--allow-new-resource-names"] =>
    if isFlag path then Hydra.Cli.failUsage usage else .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path] =>
    if path == "--allow-new-resource-names" then Hydra.Cli.failUsage usage else .ok (.expandGroup psql path false)
  | psql :: rest => parseWithJournal (.setup psql) rest
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO Unit :=
  runMainWith hooks usage parseArgs args
