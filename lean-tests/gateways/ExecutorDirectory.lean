import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraQueueSQLite.DurableQueue
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraAdmissionSQLite.GrantProposalJournal
import HydraWorker.LaunchDescriptor.Core
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved
import HydraDirectoryLaws.Protocol.ExecutorRegistration

open Hydra.Controller Hydra.Controller.ExecutorDirectory
open Hydra.Completion Hydra.Agent

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

open Lean (Json fromJson? toJson)

-- A builder disappears between selection and authorization. The same
-- claimant's evaluation role stays active on an independent resource.
private def changeBuilder (sqlite file : System.FilePath) (full : Json) : IO Unit := do
  let config ← IO.ofExcept (fromJson? (α := DurableQueue.Config) full)
  let some limits := config.resourceLimits | throw (IO.userError "expected named resources")
  let id ← DurableQueue.Pins.read config
  let provider ← Provider.localMemory (Snapshot.empty (Route := Address) id)
  let first ← IO.ofExcept (WorkerInstance.parse "first")
  let second ← IO.ofExcept (WorkerInstance.parse "second")
  let eval := Role.evaluation 7 "journal"
  let build := Role.realization 7
  let spare := Role.realization 8
  expect (← provider.update id eval 0 (.register first ⟨"127.0.0.1", 1024⟩)) "missing evaluator"
  expect (← provider.update id build 0 (.register first ⟨"worker", 1025⟩)) "missing builder"
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite config.registrations
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite config.registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let profile : Hydra.Evaluator.Profiles.Profile := { key := "ci", source := "default.nix" }
  let source := profile.binding "evaluator"
  let token : ByteArray := ⟨Array.replicate 32 1⟩
  let demand (name : String) : Array ResourceReservation.Charge := #[⟨name, 1⟩]
  let binding := Json.mkObj [
    ("evaluationPlacement", Json.mkObj [("worker", toJson "eval"), ("operation", toJson "10"),
      ("claimant", toJson "7"), ("demand", toJson (demand "evaluate"))]),
    ("producer", Json.mkObj [("authority", toJson "journal"), ("profile", toJson "ci"),
      ("journalSource", toJson (source.data.map UInt8.toNat)),
      ("operation", toJson (token.data.map UInt8.toNat))])]
  let .accepted run ← registry.ensure "ci".toUTF8 "mixed".toUTF8 ByteArray.empty binding.compress.toUTF8
    | throw (IO.userError "missing evaluation registration")
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let launch ← IO.ofExcept (LaunchDescriptor.encode
    { profile := "ci", derivationPath := "/nix/store/test.drv", outputName := "out" })
  let offer (worker op claimant : String) := Json.mkObj [
    ("id", toJson worker), ("worker", toJson worker), ("operation", toJson op),
    ("claimant", toJson claimant), ("demand", toJson (demand "build")), ("descriptor", toJson launch)]
  let offers := Json.mkObj [("placements", toJson #[offer "worker" "20" "7", offer "spare" "21" "8"])]
  let .registered job ← jobs.ensure ⟨⟨run.attempt, ["job"], "out"⟩, 0, offers.compress.toUTF8⟩
    | throw (IO.userError "missing realization registration")
  let trace ← IO.mkRef (#[] : Array Hydra.Scheduler.Snapshot)
  let plan : DurableQueue.Planner := fun snapshot => do
    let choice ← IO.ofExcept snapshot.plan
    if (← trace.get).isEmpty then
      expect (choice.selected.size == 2) "expected both roles in the first plan"
      expect (← provider.update id build 1 .drain) "builder drain failed"
      expect (← provider.update id spare 0 (.register second ⟨"spare", 1026⟩)) "spare did not join"
    trace.modify (·.push snapshot)
    return .ok choice
  let fields := full.setObjVal! "remotePlanner" (Json.mkObj [
    ("host", toJson "localhost"), ("port", toJson (1 : Nat))])
  IO.FS.writeFile file fields.compress
  let sweep := DurableQueue.runFile file true (some fun _ _ => pure fun _ => pure plan)
    (openDirectory := some fun json current => do
      let fixed ← IO.ofExcept (Admission.roster json)
      let pin ← DurableQueue.Pins.read current
      return ⟨pin, observe provider.read pin (Admission.approves fixed)⟩)
  discard <| sweep
  let #[before, after] ← trace.get | throw (IO.userError "expected one replan")
  expect (before.resources == #[⟨"build", 1, 0⟩, ⟨"evaluate", 1, 0⟩] &&
    before.requests == #[
      ⟨Planning.requestId key, .evaluation, #[⟨"eval", "eval", #[0, 1]⟩]⟩,
      ⟨Planning.requestId job, .realization, #[⟨"worker", "worker", #[1, 0]⟩]⟩] &&
    before.id != after.id && after.resources == #[⟨"build", 1, 0⟩, ⟨"evaluate", 1, 1⟩] &&
    after.requests == #[⟨Planning.requestId job, .realization, #[⟨"spare", "spare", #[1, 0]⟩]⟩])
    "replan changed the evaluator charge or selected an unavailable builder"
  let store ← ResourceReservedSQLite.openStore sqlite config.ledger config.pool limits
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite config.ledger config.pool
  let .unprepared ← journal.lookup job 20 | throw (IO.userError "prepared a drained offer")
  let descriptor ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create run.attempt "journal" "ci" source token)
  let bind (work resource : String) := IO.ofExcept (ResourceReservation.Binding.encode ⟨work, demand resource⟩)
  let evaluation : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨10, 7, 0, ← bind descriptor.encode "evaluate"⟩
  let realization : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨21, 8, 0, ← bind launch "build"⟩
  let check := do
    let held ← store.authority.held
    expect ((← store.authority.dispatch key) == some evaluation &&
      (← store.authority.dispatch job) == some realization &&
      held.size == 2 && held.contains (key, 0) && held.contains (job, 0) &&
      (← store.capacity).map (·.held) == #[1, 1]) "lost an independent grant"
  check
  expect (← provider.update id spare 1 .withdraw) "spare withdrawal failed"
  discard <| sweep
  check

private def directoryConfig (sqlite dir : System.FilePath) : IO Unit := do
  let registrations := dir / "registry.sqlite"
  let ledger := dir / "queue.sqlite"
  let file := dir / "queue.json"
  let limits : Array ResourceReservation.Limit := #[⟨"evaluate", 1⟩, ⟨"build", 1⟩]
  let fields := [("sqlite", toJson sqlite), ("registrations", toJson registrations),
    ("ledger", toJson ledger), ("pool", toJson "queue"), ("resourceLimits", toJson limits),
    ("evaluationScopes", toJson #["ci"])]
  let base := Json.mkObj fields
  let eval ← IO.ofExcept (Json.parse
    r#"{"authority":"journal","claimant":"7","host":"127.0.0.1","port":1024}"#)
  let worker ← IO.ofExcept (Json.parse r#"{"claimant":"7","host":"worker","port":1025}"#)
  let builders := ("realizationWorkers", toJson #[worker])
  let evaluators := ("evaluators", toJson #[eval])
  let directory := ("executorDirectory", Json.mkObj [("psql", toJson "/bin/psql")])
  let full := Json.mkObj (directory :: builders :: evaluators :: fields)
  let fixed ← IO.ofExcept (Admission.roster full)
  let instanceId ← IO.ofExcept (WorkerInstance.parse "node")
  let entry : Entry Address := ⟨instanceId, ⟨"worker", 1025⟩, false⟩
  expect (Admission.approves fixed (.realization 7) entry) "missing builder"
  expect (!Admission.approves fixed (.evaluation 7 "journal") entry &&
    !Admission.approves fixed (.realization 7) { entry with route := ⟨"worker", 1024⟩ })
    "crossed role or port"
  for family in [builders, evaluators] do
    let partialRoster ← IO.ofExcept (Admission.roster (Json.mkObj [family]))
    expect (partialRoster.size == 1) "missing single-family roster"
  expect ((Admission.roster (Json.mkObj [("evaluators", toJson #[eval, eval])])).isOk == false)
    "duplicate authority"
  expect ((Admission.psql base).toOption == some none &&
    !(Admission.psql (Json.mkObj [("executorDirectory", .null)])).isOk) "directory opt-in"
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  IO.FS.writeFile file base.compress
  discard <| DurableQueue.runFile file true
  let config ← IO.ofExcept (fromJson? (α := DurableQueue.Config) full)
  let identity ← DurableQueue.Pins.read config
  IO.FS.writeFile file full.compress
  let .error _ ← (DurableQueue.runFile file true).toBaseIO
    | throw (IO.userError "configured directory ignored")
  let reads ← IO.mkRef 0
  let pinned : DurableQueue.PinnedRoutes := ⟨identity, do
    reads.modify (· + 1)
    return fun _ => true⟩
  for stale in [{ identity with history := "other" }, { identity with scope := "other" }] do
    let .error _ ← (DurableQueue.run config true (directory := some { pinned with identity := stale })).toBaseIO
      | throw (IO.userError "mismatched directory accepted")
  expect ((← reads.get) == 0) "queried a mismatched directory"
  discard <| DurableQueue.runFile file true (openDirectory := some fun _ _ => pure pinned)
  expect ((← reads.get) > 0) "configured reader skipped"
  let spare ← IO.ofExcept (Json.parse r#"{"claimant":"8","host":"spare","port":1026}"#)
  changeBuilder sqlite file (full.setObjVal! "realizationWorkers" (toJson #[worker, spare]))

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected pinned SQLite executable")
  IO.FS.withTempDir fun dir => do
    directoryConfig sqlite dir
    let ledger := dir / "ledger.sqlite"
    let store ← ResourceReservedSQLite.openStore sqlite ledger "shared" #[⟨"cpu", 1⟩]
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "local"
    ReservationScope.openNamedSQLite sqlite ledger
    let (history, some scope) ← ReservationScope.observeSQLite sqlite ledger .named
      | throw (IO.userError "missing activation")
    let id : Identity := ⟨"hydra_resource_reserved", history, scope⟩
    let provider ← Provider.localMemory (Snapshot.empty (Route := String) id)
    let worker ← IO.ofExcept (WorkerInstance.parse "node-1")
    let eval := Role.evaluation 7 "journal"
    let build := Role.realization 7
    let approve := fun (role : Role) (entry : Entry String) =>
      entry.worker == worker && ((role == eval && entry.route == "eval") ||
        (role == build && entry.route == "build"))
    let routes := observe provider.read id approve
    expect (← provider.update id eval 0 (.register worker "eval")) "missing evaluation role"
    let profile : Hydra.Evaluator.Profiles.Profile := { key := "ci", source := "default.nix" }
    let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create ⟨1, 1⟩ "journal" "ci"
      (profile.binding "evaluator") ⟨Array.replicate 32 1⟩)
    let launch ← IO.ofExcept (LaunchDescriptor.encode
      { profile := "ci", derivationPath := "/nix/store/test.drv", outputName := "out" })
    let bind (payload : String) := IO.ofExcept (ResourceReservation.Binding.encode ⟨payload, #[⟨"cpu", 1⟩]⟩)
    let a : LiveAdmission.Work UInt64 UInt64 String :=
      ⟨⟨1, 1⟩, .evaluation, #[⟨"a", "node", 1, 7, ← bind work.encode⟩]⟩
    let b : LiveAdmission.Work UInt64 UInt64 String :=
      ⟨⟨DurableQueue.firstRealization, 0⟩, .realization, #[⟨"b", "node", 2, 7, ← bind launch⟩]⟩
    let #[pa] := a.placements | throw (IO.userError "missing evaluation")
    let evalCall := pa.firstCall a.key
    let #[pb] := b.placements | throw (IO.userError "missing build")
    let buildCall := pb.firstCall b.key
    -- The same claimant serves both roles. A descriptor from the other
    -- namespace must fail even at the two adjacent request identifiers.
    let low : Key := ⟨9223372036854775807, 0⟩
    let high : Key := ⟨9223372036854775808, 0⟩
    expect (Role.ofCall (pa.firstCall low) == some eval && Role.ofCall (pb.firstCall low) == none)
      "last evaluation request crossed into the realization namespace"
    expect (Role.ofCall (pb.firstCall high) == some build && Role.ofCall (pa.firstCall high) == none)
      "first realization request crossed into the evaluation namespace"
    expect (← provider.update id (.evaluation 8 "journal") 0 (.register worker "eval"))
      "could not set up conflicting claimant"
    let initial ← provider.read
    let ready ← observe (pure initial) id approve
    expect (!ready ({ pa with claimant := (8 : UInt64) }.firstCall a.key)) "other claimant passed the roster"
    expect (ready evalCall && !ready buildCall) "one claimant accidentally supplied both roles"
    expect (!initial.routes { id with history := "other" } approve evalCall) "crossed histories"
    expect (← provider.update id build 0 (.register worker "build")) "missing realization role"
    let plan (snapshot : Hydra.Scheduler.Snapshot) := do
      if snapshot.requests.size == 2 then
        expect (← provider.update id eval 1 .drain) "could not drain before submission"
      return snapshot.plan
    let .stopped ← LiveAdmission.runUsing journal store.authority (DurableQueue.Capacity.observeNamed store)
        (pure ⟨"both", #[a, b]⟩) plan (fun _ submit => some <$> submit)
        (pure .stop) (fun _ => pure ()) (routes := routes)
      | throw (IO.userError "admission did not finish")
    expect ((← store.authority.dispatch a.key).isNone && (← store.authority.dispatch b.key).isSome)
      "drain failed to withhold evaluation or blocked the other role"
    expect (← provider.update id build 1 .withdraw) "could not withdraw"
    expect (!(← routes) buildCall && (← store.capacity).map (·.held) == #[1])
      "withdrawal retained the route or freed the held slot"
    let newer ← IO.ofExcept (WorkerInstance.parse "node-2")
    expect (← provider.update id build 2 (.register newer "build")) "could not replace worker"
    expect (!(← provider.update id build 1 .withdraw) && !(← routes) buildCall)
      "stale withdrawal succeeded or old policy approved replacement"
    expect ((← provider.read).lookup build |>.any (·.worker == newer)) "lost replacement"

    -- A fixed destination can serve more than one lifetime.
    let endpoint : Address := ⟨"worker", 1025⟩
    let roster : Std.HashMap Role Address := ({} : Std.HashMap Role Address).insert build endpoint
    let address := Admission.approves roster
    let original := fun role entry => address role entry && entry.worker == worker
    let fresh := Provider.localMemory (Snapshot.empty (Route := Address) id)
    let first ← fresh
    let register := fun p => Hydra.Protocol.ExecutorRegistration.submit (fun _ => true) p
      ⟨id, build, 0, .register worker endpoint⟩
    expect (← register first) "first route missing"
    expect (!(← register first)) "exact retry reused a consumed revision"
    expect (← register (← fresh)) "independent provider shared the consumed revision"
    let before ← first.read
    expect (← first.update id eval 0 (.register newer endpoint)) "evaluator registration failed"
    let concurrent ← first.read
    expect (concurrent.revision build == before.revision build &&
      concurrent.routes id original buildCall && !concurrent.routes id address evalCall)
      "an evaluator registration changed the builder or crossed roles"
    expect (← first.update id build 1 (.register newer endpoint)) "replacement missing"
    let after ← first.read
    expect (before.routes id original buildCall && after.routes id address buildCall &&
      !after.routes id original buildCall && !(← first.update id build 1 .drain))
      "address approval confused with lifetime or stale update"

    -- Resetting the provider under the same pin breaks revision continuity.
    let reset ← fresh
    expect (← reset.update id build 0 (.register newer endpoint)) "reset registration failed"
    let fork ← reset.read
    let revision := before.revision build
    expect (decide (before.identity = fork.identity) && revision == fork.revision build &&
      fork.routes id address buildCall && !fork.routes id original buildCall &&
      (← reset.update id build revision .drain))
      "an old comparison should match across a deliberately reused pin and revision"
