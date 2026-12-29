import HydraQueue.ReportMaterialization
import HydraWeb.Jobsets.DurableEvaluator
import HydraAdmissionPostgres.GrantProposalJournal
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraWeb.Jobsets.NativeAdmission
import HydraTestSupport.Assertions

open Hydra.Agent Hydra.Controller Hydra.Completion Hydra.Web.Jobsets
open Hydra.Scheduler (Snapshot)
open Hydra.TestSupport (require)

private def drv := "/nix/store/00000000000000000000000000000000-job.drv"
private def out := "/nix/store/11111111111111111111111111111111-job"
private def profile : NativeWorker.Profile :=
  { key := "one", derivationPath := drv, outputName := "out", outputPath := out }
private def config : NativeWorker.Config :=
  { name := "server", host := "127.0.0.1", port := 20070, scope := .staticProfiles #[profile] }
private def tools : Tools := ⟨"unused", "/unused", "/unused", "daemon", "/nix/store"⟩
private def pool := "shared"
private def scope : Scope := ("project", "main")
private def name := ["lib", "x"]
private def evidence := WorkEvidence.encode drv #[("out", some out)]

private def registration (durable : DurableService) (identity : String)
    (jobset : Scope := scope) : IO DurableReceipt := do
  let .accepted run false ← durable.register jobset identity false
    | throw (IO.userError "expected a new run")
  return run

private def closeUnused (store : ReservedStore)
    (launches : Hydra.Agent.Recovery.Journal UInt64 UInt64 String) (key : Key) : IO Unit := do
  let some dispatch ← store.dispatch key | throw (IO.userError "missing worker dispatch")
  let .committed ← store.resolve key 0 0 .cancelled | throw (IO.userError "resolution failed")
  require ((← store.held) == #[(key, 0)]) "logical cancellation released the slot"
  let .unused ← launches.retire ⟨key, dispatch⟩ | throw (IO.userError "unexpected launch")
  require (← store.release key 0) "unused dispatch did not release capacity"

-- Each caller has observed the same vacant slot before either may submit.
private def contested (arrivals : Std.Mutex Nat) (key : Key) (snapshot : Snapshot) :
    IO (Except String Snapshot.Plan) := do
  let requests := snapshot.requests.filter (·.id == Planning.requestId key)
  require (requests.size == 1 && snapshot.requests.size == 2) "unexpected contest inventory"
  arrivals.atomically (modify (· + 1))
  for _ in [:4000] do
    if (← arrivals.atomically get) == 2 then return { snapshot with requests }.plan
    IO.sleep 5
  throw (IO.userError "missing peer planner")

-- Two real registrations retain the same derivation and output. Crossing
-- the producer binding or attempt must stop before creating any intent.
private def observed (intents : DurableEvaluator.Register ByteArray)
    (run other : DurableReceipt) : IO Key := do
  let job : Hydra.Evaluator.Iets.Job := ⟨drv, #[("out", some out)]⟩
  let calls ← IO.mkRef 0
  let counted := { intents with
    ensure := fun item => do calls.modify (· + 1); intents.ensure item
    ensureBatch? := some fun items => do calls.modify (· + 1); intents.ensureBatch items }
  let receipts ← IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Key))
  let apply := fun attempt source => do
    let opening ← IO.mkRef true
    let evaluator : DurableEvaluator (Hydra.Evaluator.Iets.Report × String) Hydra.Evaluator.Iets.Job
        Hydra.Evaluator.Iets.Diagnostic Hydra.Evaluator.Iets.Job ByteArray := {
      source := run.binding.producer.reportSource
      reader := ⟨fun _ _ _ => do
        -- Pass the opening check. Cross only the page that supplies work.
        if ← opening.modifyGet (fun first => (first, false)) then
          return .page ⟨run.attempt, run.binding.producer.reportSource, 0, #[], none⟩
        return .page ⟨attempt, source, 0, #[⟨0, (⟨name, .ok job⟩, "row")⟩], some ⟨1, .succeeded⟩⟩⟩
      interpret := fun pair => (pair.1.name, pair.1.result)
      observeJob := ReportMaterialization.observeJob
      outputs := fun selected => selected.outputs.map Prod.fst
      evidence := fun c _ => WorkEvidence.encode c.job.drvPath c.job.outputs
      start := pure () }
    (DurableEvaluator.session run evaluator).coordinate counted 1 {maxIdlePolls := 0, wait := pure ()}
      (fun item key => receipts.modify (·.push (item, key)))
  let .error (.materialization (.remote .wrongSource)) ← apply run.attempt other.binding.producer.reportSource
    | throw (IO.userError "another producer supplied the same job for this attempt")
  let .error (.materialization (.remote .wrongAttempt)) ← apply other.attempt run.binding.producer.reportSource
    | throw (IO.userError "another attempt supplied this job")
  require ((← calls.get) == 0) "crossed evidence reached registration"
  let .ok ⟨1, .succeeded⟩ ← apply run.attempt run.binding.producer.reportSource
    | throw (IO.userError "the attributed job did not reach registration")
  require ((← calls.get) == 1) "expected one registration call"
  let #[(item, key)] ← receipts.get | throw (IO.userError "expected one selected intent")
  let work ← WorkEvidence.decode item
  require (item.origin == ⟨run.attempt, name, "out"⟩ && item.ordinal == 0 && item.evidence == evidence &&
    work.derivationPath == drv && work.outputs == job.outputs) "the selected job changed on replay"
  return key

private def exercise
    (openPool : IO (ReservedStore × Hydra.Agent.Recovery.Journal UInt64 UInt64 String))
    (openJournal : IO (GrantProposalJournal.Journal UInt64 UInt64 String))
    (triggers : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (intents : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray) :
    IO Unit := do
  let (store, launches) ← openPool
  let journal ← openJournal
  let jobset : Jobset := {project := scope.1, name := scope.2, source := "/repo", selections := #[⟨name, "out"⟩]}
  let durable ← openDurable #[jobset, {jobset with name := "other"}] triggers fun _ => do
    return {
      profile := "eval", journalSource := "source".toUTF8, authority := some "group"
      operation := some (← IO.getRandomBytes 32) }
  let add := fun (run : DurableReceipt) (path : List String) (selection : String) (bytes : ByteArray) => do
    let .registered key ← intents.ensure ⟨⟨run.attempt, path, selection⟩, 0, bytes⟩
      | throw (IO.userError "expected a new intent")
    pure key
  let valid := fun id => do add (← registration durable id) name "out" evidence
  let first ← registration durable "a"
  let second ← registration durable "b"
  let a ← observed intents first second
  let b ← observed intents second first
  require (a != b) "the same derivation and output merged distinct producer assignments"
  let c ← valid "c"
  discard <| add (← registration durable "d" ("project", "other")) name "out" evidence
  discard <| add (← registration durable "e") ["lib.x"] "out" evidence
  discard <| add (← registration durable "f") name "dev" evidence
  discard <| add (← registration durable "g") name "out"
    (WorkEvidence.encode drv #[("out", some out), ("out", some "wrong")])
  discard <| add (← registration durable "h") name "out" "invalid".toUTF8
  let original ← registration durable "i"
  let stale := {original.attempt with number := original.attempt.number + 1}
  let .registered _ ← intents.ensure ⟨⟨stale, name, "out"⟩, 0, evidence⟩
    | throw (IO.userError "expected a separate attempt")
  let worker ← NativeWorker.openWith store config tools
  let run := fun (owner : NativeWorker.Pool) planner available => do
    let controller ← NativeAdmission.openWith (← openJournal) pool 1 owner planner
    controller.run durable #[scope] intents available
  let all := fun (_ : DurableReceipt) => true
  let empty := fun (s : Snapshot) => pure (.ok ⟨s.id, #[]⟩ : Except String Snapshot.Plan)
  run worker (fun snapshot => do
    require (snapshot.requests.map (·.id) == #[a,b,c].map Planning.requestId)
      "planner received foreign, malformed or unselected work"
    empty snapshot) all
  let .error _ ← (run worker (fun _ => pure (.ok ⟨"foreign", #[]⟩)) all).toBaseIO
    | throw (IO.userError "accepted an uncorrelated plan")
  let .error _ ← (run worker (fun _ => pure (.error "no advice")) all).toBaseIO
    | throw (IO.userError "ignored a planner failure")
  require ((← journal.pending).isEmpty && (← store.held).isEmpty) "fresh work bypassed planning"
  for key in #[a, b, c] do
    let .unknown ← store.authority key | throw (IO.userError "reserved without approval")

  -- An approved proposal survived its preparer. A temporarily unavailable
  -- run cannot be submitted, even if the proposal is present at startup.
  let offer ← IO.ofExcept (worker.offer ⟨drv, #[("out", some out)]⟩ "out")
  let prepared := offer.firstCall a
  let .pending ← journal.prepare prepared | throw (IO.userError "missing preparation")
  run worker empty (fun receipt => receipt.triggerId != "a")
  require (decide ((← store.authority a) = .unknown ∧ (← journal.pending) = #[prepared]))
    "retried an unavailable proposal"

  -- A planner error cannot withdraw prior approval or select fresh work.
  let lost := { store with grant := fun key op request => do
    discard <| store.grant key op request
    throw (IO.userError "grant response lost") }
  let interrupted ← NativeWorker.openWith lost config tools
  let failed ← IO.mkRef false
  let .error _ ← (run interrupted (fun _ => do
    failed.set true
    return .error "planner unavailable") all).toBaseIO
    | throw (IO.userError "planner failure was hidden")
  require ((← failed.get) && (← store.held) == #[(a, 0)] && decide ((← journal.pending) = #[prepared]))
    "lost prior grant or prepared fresh work after failed planning"
  run worker empty all
  let .settled recovered (.granted 0) ← journal.lookup a 0
    | throw (IO.userError "missing receipt after reconciliation")
  require (decide (recovered = prepared)) "recovered a different proposal"
  closeUnused store launches a

  let arrivals ← Std.Mutex.new 0
  let submit (key : Key) := do
    let (peer, _) ← openPool
    run (← NativeWorker.openWith peer config tools) (contested arrivals key) all
  let left ← IO.asTask (prio := .dedicated) (submit b)
  let right ← IO.asTask (prio := .dedicated) (submit c)
  let one ← IO.wait left
  let two ← IO.wait right
  IO.ofExcept one
  IO.ofExcept two
  let #[(winner, 0)] ← store.held | throw (IO.userError "expected one held assignment")
  let loser := if winner == b then c else b
  require ((winner == b || winner == c) && decide ((← journal.pending) = #[offer.firstCall loser]))
    "contention changed the pending proposal"
  closeUnused store launches winner
  run worker empty all
  require ((← store.held) == #[(loser, 0)] && (← journal.pending).isEmpty)
    "failed to recover the approved capacity refusal after settlement"
  closeUnused store launches loser
  -- The same key can still carry a stale prepared descriptor. The
  -- retry must not substitute it for the retained profile.
  let fresh ← valid "next"
  let staleCall := { (offer.firstCall fresh) with request.descriptor := "wrong profile" }
  let .pending ← journal.prepare staleCall | throw (IO.userError "missing stale control")
  run worker empty all
  require (decide ((← journal.pending) = #[staleCall] ∧ (← store.authority fresh) = .unknown))
    "pending retry bypassed the exact worker binding"
  IO.println "Independent controllers recovered prepared calls and contended for one native slot"

private def journalScope := "native-realization/" ++ pool

def main : List String → IO Unit
  | ["postgres", psql] => do
    let client : IO.Process.SpawnArgs := {cmd := psql}
    let tx := Hydra.Sql.Postgres.transactionOn client
    let authority := RecoveryPostgres.LaunchAuthority.fixedTransaction tx
    exercise (RecoveryPostgres.openWith authority pool 1)
      (PostgresGrantProposalJournal.openWith tx journalScope)
      (← PostgresJobsetRunRegistry.openWith tx)
      (← PostgresRealizationRegistration.openWith tx 0 99)
  | ["sqlite", sqlite] => IO.FS.withTempDir fun directory => do
    let database := directory / "native.sqlite"
    exercise (do return (← ReservedSQLite.openStore sqlite database pool 1, ← Recovery.openSQLite sqlite database))
      (SQLiteGrantProposalJournal.openJournal sqlite database journalScope)
      (← SQLiteJobsetRunRegistry.openRegistry sqlite database)
      (← SQLiteRealizationRegistration.openRegistration sqlite database 0 99)
  | _ => throw (IO.userError "expected postgres PSQL or sqlite SQLITE")
