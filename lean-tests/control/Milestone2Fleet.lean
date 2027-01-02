import HydraWorkerRecovery.TerminationEvidence
import HydraElasticityPostgres.Managed
import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWeb.Jobsets.Remote
import HydraWorkerLaws.TerminationEvidence
import HydraElasticityPostgresLaws.Managed.RosterExpansion
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraWebGatewayLaws.Jobsets.ScheduledRead
import HydraTestSupport.Assertions

open Hydra.Agent
open Hydra.Completion
open Hydra.Controller
open Hydra.Evaluator
open Hydra.Sql.Postgres (Transaction transactionOn)
open Hydra.Web.Jobsets
open Lean (toJson)
open Hydra.TestSupport (require)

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
  let expandedClaimants ← IO.ofExcept (WarmPool.Postgres.expandClaimants #[19, 20] #[22, 21])
  require (expandedClaimants == #[19, 20, 21, 22]) "sorted expanded claimants"
  require (WarmPool.Postgres.expandClaimants expandedClaimants #[20] |>.toOption.isNone) "overlap rejected"
  require (WarmPool.Postgres.expandClaimants expandedClaimants #[23, 23] |>.toOption.isNone) "duplicate rejected"
  require (WarmPool.Postgres.expandClaimants expandedClaimants #[] |>.toOption.isNone) "empty additions rejected"
  require (WarmPool.Postgres.expandClaimants #[] #[21] |>.toOption.isNone) "empty existing rejected"
  let cfgPlain ← WarmPool.Postgres.Managed.provision txPlain ⟨"", wireHex, "fleet", limits, scopeHex, expandedClaimants⟩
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
  let ledger1 ← WarmPool.Postgres.Managed.openLedger txPlain cfgPlain
  reject (ledger0.observe 19) "old epoch ledger fenced after new epoch"
  let d19 ← ledger1.observe 19
  let d21 ← ledger1.observe 21
  require (d19.charged && d19.admitted == some w19 && !d21.charged && d21.admitted.isNone)
    "preserved held 19 and closed 21"
  ledger1.reopen 21 w21
  require ((← ledger1.observe 21).admitted == some w21) "new claimant 21 can reopen"

  -- Elected pool + PostgresHostGroup election test
  let txEl : Transaction := transactionOn { cmd := psql.toString, args := #["-d", pgDbElected] }
  ExecutorDirectory.Postgres.provision txEl dirId
  let cfgEl ← WarmPool.Postgres.Managed.Election.provision txEl ⟨"", wireHex, "fleet", limits, scopeHex, #[19, 20, 21]⟩
  let poolEl ← WarmPool.Postgres.Managed.reopen txEl cfgEl 19
  let some scaler0 ← WarmPool.Postgres.Managed.Election.acquire txEl cfgEl 5
    | throw (IO.userError "initial election failed")
  scaler0.ledger.reopen 19 w19
  scaler0.ledger.reopen 20 w21
  poolEl.store.reserve key
  let .grant (.recorded (.granted 0)) ← poolEl.store.grant key 1 ⟨19, none, desc⟩
    | throw (IO.userError "failed grant on elected claimant 19")
  let some scaler1 ← WarmPool.Postgres.Managed.Election.acquire txEl cfgEl 5
    | throw (IO.userError "second election failed")
  reject (scaler0.ledger.observe 19) "old elected scaler fenced after new election"
  let groupCfg : SchedulerPostgresHost.Group.GroupHostConfig := {
    postgres := ⟨pgDbElected, serviceFile⟩
    history := cfgEl.history
    wireHistory := wireHex
    scope := scopeHex
    pool := "fleet"
    resourceLimits := limits
    claimants := cfgEl.claimants
    members := #[
      { claimant := 19, host := "127.0.0.1", port := 65501, timeoutMs := some 50, drainRequested := true },
      { claimant := 20, host := "127.0.0.1", port := 65502, timeoutMs := some 50, drainRequested := true }
    ]
    quietMs := 5
    allowDrain := true
    allowReopen := true
  }
  IO.ofExcept groupCfg.validate
  let _report ← SchedulerPostgresHost.Group.reconcileGroupWith txEl groupCfg scaler1
  let post19 ← scaler1.ledger.observe 19
  let post20 ← scaler1.ledger.observe 20
  require (post19.charged && post19.admitted == some w19) "held claimant 19 never closed by drain"
  require (!post20.charged && post20.admitted.isNone) "unheld claimant 20 closed on explicit drain"

private def testSuccessorEvaluation : IO Unit := do
  let auth1 := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')
  let auth2 := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 'b')
  require (IetsDurableEvaluator.accepts auth2 (some auth2) (some auth1) true)
    "successor authority accepted"
  require (!IetsDurableEvaluator.accepts auth1 (some auth1) (some auth1) true)
    "same authority rejected as successor"
  require (!IetsDurableEvaluator.accepts auth2 (some auth1) (some auth1) true)
    "mismatched winner rejected"
  let attempt : Journal.Attempt := ⟨1, 42⟩
  let profile : Profiles.Profile := { key := "eval", source := "src" }
  let journalSource ← IetsDurableEvaluator.binding profile "/unused/iets"
  let binding : LaunchBinding := {
    source := profile.source
    arguments := #[profile.source]
    selections := #[]
    producer := {
      profile := profile.key
      journalSource
      authority := some auth1
      operation := some (ByteArray.mk (Array.replicate 32 1))
    }
  }
  let receipt (retained : LaunchBinding) : IO DurableReceipt := do
    let raw : JobsetRunRegistry.Run ByteArray ByteArray :=
      ⟨(toJson false).compress.toUTF8, (toJson retained).compress.toUTF8, ⟨attempt.invocation, 0⟩⟩
    let some run ← DurableReceipt.lookup (fun _ _ => pure (some raw)) ⟨"p", "j"⟩ "t1"
      | throw (IO.userError "missing DurableReceipt lookup")
    return run
  let run ← receipt binding
  let r1 : RemoteEvaluator := ⟨auth1, "127.0.0.1", 65501, none⟩
  let r2 : RemoteEvaluator := ⟨auth2, "127.0.0.1", 65502, none⟩
  let routes := #[r1, r2]
  let source := Profiles.journalBinding journalSource (some ⟨Array.replicate 32 2⟩)
  let obs := IetsDurableEvaluator.observer auth2 r2.endpoint auth2 (fun _ _ => .empty)
    Grpc.maxReportBytes (some attempt) (some source) true
  require (obs.available run) "successor observer should be available for distinct valid authority"
  let obsOld := IetsDurableEvaluator.observer auth1 r1.endpoint auth2 (fun _ _ => .empty)
  require (!obsOld.available run) "original observer should NOT match successor grant"

  -- Establish a real attachment without pulling a page from the listener.
  let session ← RemoteEvaluator.openObserver routes auth2 run (some attempt) (some source) true
    Grpc.maxReportBytes (some source)
  require (session.receipt == run && session.source == source) "successor attachment changed receipt or source"
  let inspect (roster : Array RemoteEvaluator) (run : DurableReceipt) (authority : String) (allowSuccessor : Bool) :=
    RemoteEvaluator.inspectAttempt roster (fun _ => pure (some (⟨authority, 9, 1⟩, #[])))
      (fun _ => pure (some attempt)) run (producerSource := fun _ => pure (some source))
      (allowSuccessor := allowSuccessor)
  -- A unique successor must reach the profile check, not just report unavailability.
  let crossed ← receipt { binding with arguments := #["other"] }
  let some (grant, _, .error (.userError "The retained run does not match its original evaluator profile")) ←
      inspect routes crossed auth2 true
    | throw (IO.userError "successor inspection did not check the retained profile")
  require (grant == ⟨auth2, 9, 1⟩) "grant preserved"
  let some (_, _, .error (.userError "The retained evaluator authority is unavailable")) ←
      inspect (routes.push { r2 with port := 65503 }) run auth2 true
    | throw (IO.userError "ambiguous successor routes must refuse before observation")
  -- Disabling the attachment overrides must not disable the independent source check.
  let some (_, _, .error (.userError "The evaluator session differs from the retained receipt or input")) ←
      inspect routes run auth1 false
    | throw (IO.userError "disabled successor routing discarded the expected source")

def main (args : List String) : IO Unit := do
  let [psql, serviceFile, dbPlain, dbElected] := args
    | throw (IO.userError "usage: Milestone2Fleet PSQL PG_SERVICE_FILE DB_PLAIN DB_ELECTED")
  testTerminationEvidence
  testExpandAndHostGroup psql serviceFile dbPlain dbElected
  testSuccessorEvaluation
  IO.println "MILESTONE2_FLEET_TESTS_PASSED=1"
