import HydraWeb.Jobsets.PostgresCatalog
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraCompletionPostgres.Reserved

open Hydra.Agent Hydra.Controller Hydra.Completion Hydra.Web.Jobsets Hydra.Jobset

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def reject (action : IO CatalogResult) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "catalog accepted mismatched evidence")

private def drv := "/nix/store/00000000000000000000000000000000-job.drv"
private def out := "/nix/store/11111111111111111111111111111111-job"
private def config : NativeWorker.Config := {
  name := "server", host := "127.0.0.1", port := 20070
  profiles := #[{key := "one", derivationPath := drv, outputName := "out", outputPath := out}] }
private def tools : Tools := ⟨"unused", "/unused", "/unused", "daemon", "/nix/store"⟩

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected PSQL")
  let client : IO.Process.SpawnArgs := {cmd := psql}
  let tx := Hydra.Sql.Postgres.transactionOn client
  let authority := RecoveryPostgres.LaunchAuthority.fixedTransaction tx
  let (store, _) ← RecoveryPostgres.openWith authority "builds" 2
  let triggers ← PostgresJobsetRunRegistry.openWith tx
  let intents ← PostgresRealizationRegistration.openWith tx 0 99
  discard <| Postgres.openGuardedWith tx
  let binding := config.binding tools
  let policy ← IO.ofExcept <| EvaluationAdmission.postgresPolicy (some (⟨"eval", 1⟩, #["producer"]))
  let some pool := policy.poolBinding | throw (IO.userError "missing evaluator policy")
  discard <| EvaluationAdmission.openPostgres tx policy (PostgresMode.statement (some binding) none (some pool))
  let some poolName := String.fromUTF8? pool | throw (IO.userError "invalid evaluator policy")
  let evaluations ← ReservedPostgres.openEvaluationWith tx poolName 1 ""
  let worker ← NativeWorker.openWith store config tools
  let job : Jobset := {
    project := "p'|", name := "main", source := "/repo"
    selections := #[⟨["a.b"], "out"⟩, ⟨["a", "b"], "out"⟩] }
  let read := PostgresCatalog.read tx worker binding none (some pool)
  let page := read "builds" 2 #[job] "101"
  let first : CatalogQuery := ⟨none, 1⟩
  let .page empty ← page first | throw (IO.userError "missing empty catalog")
  require empty.runs.isEmpty "expected empty catalog"
  reject (read "other" 2 #[job] "101" first)
  reject (read "builds" 1 #[job] "101" first)
  reject (page ⟨none, 0⟩)
  let source := Hydra.Evaluator.Profiles.Profile.binding ⟨"fixture", "/repo", #[], none⟩ "/unused"
  let token : ByteArray := ⟨Array.replicate 32 17⟩
  let durable ← openDurable #[job, {job with name := "hidden"}] triggers fun _ =>
    pure ⟨"fixture", source, some "producer", some token, none, some "201"⟩
  let register := fun scope id => durable.register scope id false
  let scope := (job.project, job.name)
  discard <| register scope "first"
  discard <| register (job.project, "hidden") "middle"
  let .accepted run false ← register scope "last" | throw (IO.userError "missing last run")
  let attempt := run.attempt
  let evalKey : Key := ⟨attempt.invocation, attempt.number⟩
  let descriptor ← IO.ofExcept <| RemoteEvaluationWork.Descriptor.create attempt "producer" "fixture" source token
  let evidence := WorkEvidence.encode drv #[("out", some out)]
  let .registered key ← intents.ensure ⟨⟨attempt, ["a.b"], "out"⟩, 4, evidence⟩
    | throw (IO.userError "missing intent")
  discard <| intents.ensure ⟨⟨{attempt with number := 1}, ["a.b"], "out"⟩, 5, evidence⟩
  store.reserve {key with generation := 1}
  evaluations.reserve evalKey
  let .page initial ← page first | throw (IO.userError "missing catalog")
  let (#[row], some next) := (initial.runs, initial.next) | throw (IO.userError "missing continuation")
  let #[build] := row.builds | throw (IO.userError "crossed attempt boundary")
  require (row.handle.id == 3 && row.handle.epoch == some "201" && row.attempt == some 0 &&
    row.evaluation.status == some .pending && row.evaluation.assigned == some false &&
    build.selection.name == ["a.b"] && build.ordinal == some 4 && build.work.status.isNone &&
    build.work.request.any fun k => k.request == 0 && k.generation == 0) "registration or authority mismatch"
  let .expired ← page ⟨some {next with scope := "102"}, 1⟩ | throw (IO.userError "accepted stale cursor")
  let .page tail ← page ⟨some next, 1⟩ | throw (IO.userError "missing continuation")
  require (tail.next.isNone && tail.runs.map (·.handle.id) == #[1]) "scope or ordering mismatch"
  let offer ← IO.ofExcept (worker.offer ⟨drv, #[("out", some out)]⟩ "out")
  store.reserve key
  discard <| store.grant key 0 (offer.firstCall key).request
  discard <| evaluations.grant evalKey 0 ⟨0, none, descriptor.encode⟩
  let .page assigned ← page first | throw (IO.userError "missing pending decisions")
  require (assigned.runs.any fun r => r.evaluation.assigned == some true &&
    r.builds.any (·.work.assigned == some true)) "operation zero did not assign work"
  let winners := fun held => do
    let .page row ← PostgresCatalog.read tx worker binding none (some pool) "builds" 2 #[job] "101" first true
      | throw (IO.userError "missing grant page")
    require (row.runs.any fun r => r.evaluation.grant == some ⟨0, 0, 0, held⟩ &&
      r.builds.any (·.work.grant == some ⟨0, 0, 0, true⟩)) "wrong grant or reservation"
  winners true
  discard <| store.resolve key 0 0 .cancelled
  discard <| evaluations.resolve evalKey 0 0 .succeeded
  let .page settled ← page first | throw (IO.userError "missing terminal decisions")
  require (!(← store.held).isEmpty && settled.runs.any fun r =>
    r.evaluation.status == some .succeeded && r.evaluation.assigned.isNone &&
    r.builds.any fun b => b.work.status == some .cancelled && b.work.assigned.isNone)
    "slot charge was confused with pending work"
  winners true
  require (← evaluations.release evalKey 0) "could not settle evaluation grant"
  winners false
  let .registered wrong ← intents.ensure ⟨⟨attempt, ["a", "b"], "out"⟩, 7, evidence⟩
    | throw (IO.userError "missing nested intent")
  store.reserve wrong
  discard <| store.grant wrong 0 ⟨0, none, "wrong descriptor"⟩
  reject (page first)
  IO.println "PostgreSQL catalog checked scoped registrations, pending assignments and retained decisions"
