import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraQueueSQLite.DurableQueue
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraAdmissionSQLite.GrantProposalJournal
import HydraWorker.LaunchDescriptor.Core
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved

open Hydra.Controller Hydra.Controller.ExecutorDirectory
open Hydra.Completion Hydra.Agent

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

open Lean (Json fromJson? toJson)

private def directoryConfig (sqlite dir : System.FilePath) : IO Unit := do
  let registrations := dir / "registry.sqlite"
  let ledger := dir / "queue.sqlite"
  let file := dir / "queue.json"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]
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
