import Hydra.Controller.ExecutorDirectory.Named
import Hydra.Controller.DurableQueue
import Hydra.Controller.RemoteEvaluationWork.Descriptor
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Agent.LaunchDescriptor.Core
import Hydra.Agent.ReservationScope
import Hydra.Completion.ResourceReservedSQLite

open Hydra.Controller Hydra.Controller.ExecutorDirectory
open Hydra.Completion Hydra.Agent

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected pinned SQLite executable")
  IO.FS.withTempDir fun dir => do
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
