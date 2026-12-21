import HydraWorkerRecovery.TerminationEvidence
import HydraElasticityPostgres.Managed
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWeb.Jobsets.Remote
import HydraWorkerLaws.TerminationEvidence
import HydraElasticityPostgresLaws.Managed.RosterExpansion
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraWebGatewayLaws.Jobsets.SuccessorEvaluation

open Hydra.Agent
open Hydra.Completion
open Hydra.Controller
open Hydra.Evaluator
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Web.Jobsets
open Lean (toJson)

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def reject (act : IO α) (msg : String) : IO Unit := do
  match ← act.toBaseIO with
  | .ok _ => throw (IO.userError s!"expected failure: {msg}")
  | .error _ => pure ()

private def testTerminationEvidence : IO Unit := do
  let actorA ← IO.ofExcept (WorkerInstance.parse "worker-a")
  let actorB ← IO.ofExcept (WorkerInstance.parse "worker-b")
  let pod := TerminationEvidence.podTerminated actorA
  require (pod.render == "pod-terminated:worker-a") "pod render"
  let parsedPod ← IO.ofExcept (TerminationEvidence.parseFor actorA pod.render)
  require (parsedPod == pod && parsedPod.boundActor == actorA) "pod roundtrip"
  let hostEv ← IO.ofExcept (TerminationEvidence.parseFor actorA
    "host-terminated:aws-ec2:i-0123456789abcdef0:worker-a:ec2-terminated")
  require (hostEv.boundActor == actorA) "host boundActor"
  require (TerminationEvidence.parse hostEv.render == .ok hostEv) "host roundtrip"
  for bad in [
    "",
    "timeout",
    "timeout:worker-a",
    "healthcheck:worker-a",
    "unreachable:worker-a",
    "host-terminated:aws-ec2:i-1:worker-a:timeout",
    "host-terminated:aws-ec2:i-1:worker-a:health-check",
    "host-terminated:aws-ec2:i-1:worker-a:unreachable"
  ] do
    require (TerminationEvidence.parse bad |>.toOption.isNone) s!"should reject {bad}"
  require ((TerminationEvidence.parseFor actorB hostEv.render).toOption.isNone) "should reject wrong actor"

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]

private def testExpandAndHostGroup (psql serviceFile : System.FilePath) (pgDbPlain pgDbElected : String) :
    IO Unit := do
  let scopeHex := String.ofList (List.replicate 64 'b')
  let wireHex := String.ofList (List.replicate 64 'c')
  let txPlain : Transaction := transactionOn { cmd := psql.toString, args := #["-d", pgDbPlain] }
  let dirId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", wireHex, scopeHex⟩
  ExecutorDirectory.Postgres.provision txPlain dirId
  let cfgPlain ← WarmPool.Postgres.Managed.provision txPlain ⟨"", wireHex, "fleet", limits, scopeHex, #[19, 20]⟩
  let poolPlain ← WarmPool.Postgres.Managed.reopen txPlain cfgPlain 19
  let ledger0 ← WarmPool.Postgres.Managed.openLedger txPlain cfgPlain
  let w19 ← IO.ofExcept (WorkerInstance.parse "host-19")
  let w21 ← IO.ofExcept (WorkerInstance.parse "host-21")
  ledger0.reopen 19 w19
  let key : Key := ⟨7, 0⟩
  poolPlain.store.reserve key
  let desc ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"work", #[⟨"cpu", 1⟩]⟩)
  let .grant (.recorded (.granted 0)) ← poolPlain.store.grant key 1 ⟨19, none, desc⟩
    | throw (IO.userError "failed grant on claimant 19")
  let expandedPlain ← WarmPool.Postgres.Managed.expandRoster txPlain cfgPlain #[22, 21]
  require (expandedPlain.claimants == #[19, 20, 21, 22]) "sorted expanded claimants"
  reject (ledger0.observe 19) "old epoch ledger fenced after expandRoster"
  reject (WarmPool.Postgres.Managed.expandRoster txPlain expandedPlain #[20]) "overlap rejected"
  reject (WarmPool.Postgres.Managed.expandRoster txPlain expandedPlain #[23, 23]) "duplicate rejected"
  reject (WarmPool.Postgres.Managed.expandRoster txPlain expandedPlain #[]) "empty additions rejected"
  let ledger1 ← WarmPool.Postgres.Managed.openLedger txPlain expandedPlain
  let d19 ← ledger1.observe 19
  let d21 ← ledger1.observe 21
  require (d19.charged && d19.admitted == some w19 && !d21.charged && d21.admitted.isNone)
    "preserved held 19 and closed 21"
  ledger1.reopen 21 w21
  require ((← ledger1.observe 21).admitted == some w21) "new claimant 21 can reopen"

  -- Elected pool roster expansion + PostgresHostGroup election test
  let txEl : Transaction := transactionOn { cmd := psql.toString, args := #["-d", pgDbElected] }
  ExecutorDirectory.Postgres.provision txEl dirId
  let cfgEl ← WarmPool.Postgres.Managed.Election.provision txEl ⟨"", wireHex, "fleet", limits, scopeHex, #[19, 20]⟩
  let poolEl ← WarmPool.Postgres.Managed.reopen txEl cfgEl 19
  let some scaler0 ← WarmPool.Postgres.Managed.Election.acquire txEl cfgEl 5
    | throw (IO.userError "initial election failed")
  scaler0.ledger.reopen 19 w19
  scaler0.ledger.reopen 20 w21
  poolEl.store.reserve key
  let .grant (.recorded (.granted 0)) ← poolEl.store.grant key 1 ⟨19, none, desc⟩
    | throw (IO.userError "failed grant on elected claimant 19")
  let expandedEl ← WarmPool.Postgres.Managed.expandRoster txEl cfgEl #[21]
  require (expandedEl.claimants == #[19, 20, 21]) "elected expanded claimants"
  reject (scaler0.ledger.observe 19) "old elected scaler fenced after expandRoster"
  let groupCfg : SchedulerPostgresHost.Group.GroupHostConfig := {
    postgres := ⟨pgDbElected, serviceFile⟩
    history := expandedEl.history
    wireHistory := wireHex
    scope := scopeHex
    pool := "fleet"
    resourceLimits := limits
    claimants := expandedEl.claimants
    members := #[
      { claimant := 19, host := "127.0.0.1", port := 65501, timeoutMs := some 50, drainRequested := true },
      { claimant := 20, host := "127.0.0.1", port := 65502, timeoutMs := some 50, drainRequested := true }
    ]
    quietMs := 5
    allowDrain := true
    allowReopen := true
  }
  IO.ofExcept groupCfg.validate
  let some scaler1 ← WarmPool.Postgres.Managed.Election.acquire txEl expandedEl 5
    | throw (IO.userError "post-expansion election failed")
  let _report ← SchedulerPostgresHost.Group.reconcileGroupWith txEl groupCfg scaler1
  let post19 ← scaler1.ledger.observe 19
  let post20 ← scaler1.ledger.observe 20
  require (post19.charged && post19.admitted == some w19) "held claimant 19 never closed by drain"
  require (!post20.charged && post20.admitted.isNone) "unheld claimant 20 closed on explicit drain"

private def testSuccessorEvaluation : IO Unit := do
  let auth1 := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')
  let auth2 := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'b')
  require (IetsDurableEvaluator.acceptsSuccessor auth2 (some auth2) (some auth1))
    "successor authority accepted"
  require (!IetsDurableEvaluator.acceptsSuccessor auth1 (some auth1) (some auth1))
    "same authority rejected as successor"
  require (!IetsDurableEvaluator.acceptsSuccessor auth2 (some auth1) (some auth1))
    "mismatched winner rejected"
  let attempt : Journal.Attempt := ⟨1, 42⟩
  let binding : LaunchBinding := {
    source := "src"
    arguments := #[]
    selections := #[]
    producer := {
      profile := "eval"
      journalSource := "jsrc".toUTF8
      authority := some auth1
      operation := some (ByteArray.mk (Array.replicate 32 1))
    }
  }
  let rawRun : JobsetRunRegistry.Run ByteArray ByteArray :=
    ⟨(toJson false).compress.toUTF8, (toJson binding).compress.toUTF8, ⟨0, 0⟩⟩
  let some run ← DurableReceipt.lookup (fun _ _ => pure (some rawRun)) ⟨"p", "j"⟩ "t1"
    | throw (IO.userError "missing DurableReceipt lookup")
  let r1 : RemoteEvaluator := ⟨auth1, "127.0.0.1", 65501, none⟩
  let r2 : RemoteEvaluator := ⟨auth2, "127.0.0.1", 65502, none⟩
  let routes := #[r1, r2]
  let assign : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Array (RealizationHandoff.SelectedIntent × Key))) :=
    fun _ => pure (some (⟨auth2, 9, 1⟩, #[]))
  let obs := IetsDurableEvaluator.observerAt r2.authority ⟨r2.host, r2.port.toUInt16, 50⟩
    auth2 (some attempt) (some "succ-src".toUTF8) true (fun _ _ => .empty)
  require (obs.available run) "successor observer should be available for distinct valid authority"
  let obsOld := IetsDurableEvaluator.observer r1.authority ⟨r1.host, r1.port.toUInt16, 50⟩
    auth2 (fun _ _ => .empty)
  require (!obsOld.available run) "original observer should NOT match successor grant"
  let res ← RemoteEvaluator.inspectAttempt routes assign (fun _ => pure (some attempt)) run
    (producerSource := fun _ => pure (some "succ-src".toUTF8))
  let some (grant, _, readRes) := res | throw (IO.userError "missing inspectAttempt result")
  require (grant.authority == auth2 && grant.assignment == 1) "grant preserved"
  match readRes with
  | .error e =>
    let msg := toString e
    if msg.contains "Expected exactly one owner" then
      throw (IO.userError s!"successor routing failed: {msg}")
  | .ok _ => pure ()

def main (args : List String) : IO Unit := do
  let [psql, serviceFile, dbPlain, dbElected] := args
    | throw (IO.userError "usage: Milestone2Fleet PSQL PG_SERVICE_FILE DB_PLAIN DB_ELECTED")
  testTerminationEvidence
  testExpandAndHostGroup psql serviceFile dbPlain dbElected
  testSuccessorEvaluation
  IO.println "MILESTONE2_FLEET_TESTS_PASSED=1"
