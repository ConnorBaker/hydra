import HydraNotificationsJson.BuildDecisions
import HydraWeb.Jobsets.Remote
import HydraWeb.Jobsets.Notifications
import HydraWeb.Jobsets.PostgresMode
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraCompletionPostgres.Store
import HydraWebGatewayLaws.Jobsets.Remote
import HydraCompletionPostgresLaws.Store
import HydraTestSupport.Assertions

open Lean Hydra.Web.Jobsets Hydra.Controller Hydra.Controller.Notifications
open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.BuildDecisions.V1 (inboxScope outboxScope)
open Hydra.Completion (GuardedStore Key)
open Hydra.TestSupport (require)

private def scope : Scope := ("project", "main")
private def subscriber : Subscriber := ⟨"audit", 3⟩

private def reject (operation : IO α) : IO Unit := do
  let .error _ ← operation.toBaseIO | throw (IO.userError "expected publisher refusal")

private def seed (access : BuildNotifications.PostgresAccess)
    (policy : EvaluationAdmission.PostgresPolicy) : IO GuardedStore := do
  let execute := access.publisher.transaction
  let runs ← PostgresJobsetRunRegistry.openWith execute
  let intents ← PostgresRealizationRegistration.openWith execute 0 (UInt64.ofNat (UInt64.size - 1))
  let completion ← Hydra.Completion.Postgres.openGuardedWith execute
  discard <| EvaluationAdmission.openPostgres execute policy (PostgresMode.statement none)
  let selections := (Array.range 33).map fun n => (⟨[toString n], "out"⟩ : Hydra.Jobset.Selection)
  let binding : LaunchBinding :=
    ⟨"source", #[], selections, {profile := "jobs", journalSource := "source".toUTF8}⟩
  let register := fun (trigger : String) (launch : LaunchBinding) =>
    runs.ensure (toJson scope).compress.toUTF8 trigger.toUTF8 "false".toUTF8 (toJson launch).compress.toUTF8
  let .accepted run ← register "first" binding | throw (IO.userError "registration")
  for n in [:33] do
    let .registered key ← intents.ensure ⟨⟨run.attempt, [toString n], "out"⟩, n, "drv".toUTF8⟩
      | throw (IO.userError "intent registration")
    require (key.request.toNat == n && key.generation == 0) "unexpected registration key"
    if n == 0 || n == 32 then
      completion.reserve key
      require ((← completion.assign key none) == some 0) "expected matching assignment"
  let .accepted _ ← register "newer" {binding with selections := #[]}
    | throw (IO.userError "superseding trigger")
  return completion

private def retained (sender inbox : SQLite.History) (history : String)
    (request : Nat) (decision : String) : IO Bool := do
  let event : Event := {
    history, project := scope.1, jobset := scope.2, invocation := 1, attempt := 0, request, generation := 0 }
  let row := Subscribers.occurrence event subscriber ⟨[toString request], "out", decision⟩
  let sent := sender.publisher (outboxScope history subscriber)
  let receiver := BuildDecisions.receiver history subscriber (inbox.publisher inboxScope)
  BuildDecisions.retained sent receiver row

private def waitFor (check : IO Bool) : IO Unit := do
  for _ in [:150] do
    if ← check then return
    IO.sleep 100
  throw (IO.userError "missing exact receipt")

def main (args : List String) : IO Unit := do
  let [mode, psql, sqlite, dir] := args | throw (IO.userError "expected mode psql sqlite directory")
  let root := System.FilePath.mk dir
  let file := root / "source.conf"
  let target : Hydra.Sql.Postgres.ServiceTarget := ⟨"publisher", file⟩
  let service := target.connection psql
  let original ← IO.FS.readFile file
  let foreign := original.replace "dbname=publisher_a" "dbname=publisher_b"
  let historyFile := root / "source.identity"
  let journal := fun (name : String) => do
    let path := root / name
    let pin := root / (name ++ ".identity")
    if mode == "seed" then IO.FS.writeFile pin (← SQLite.provision sqlite path).identity
    return SQLite.BuildDecisions.Journal.mk path (← IO.FS.readFile pin)
  let sender ← journal "sender"
  let inbox ← journal "inbox"
  let cfg : BuildNotifications.Config := {
    sender := .sqlite sender, subscribers := #[⟨subscriber, .sqlite inbox⟩] }
  let gateway : Hydra.Web.Jobsets.Config :=
    {tools := ⟨"/iets", "/nix", "/nix-store", "daemon", "/nix/store"⟩, jobsets := #[]}
  let remote : RemoteConfig := {
    registry := .postgres (some psql) (.target target)
    mode := .ordinary (.single none) (.ordinary (some cfg)) }
  let policy ← IO.ofExcept (EvaluationAdmission.postgresPolicy none)
  let zero : Key := ⟨0, 0⟩
  let tail : Key := ⟨32, 0⟩
  match mode with
  | "seed" =>
    reject <| IO.ofExcept <| fromJson? (α := RemoteConfig) (Json.mkObj [
      ("registry", Json.mkObj [("backend", toJson "postgres"),
        ("postgres", Json.mkObj [("service", toJson target.service), ("serviceFile", toJson target.serviceFile)])]),
      ("notifications", Json.mkObj [
        ("sender", Json.mkObj [("database", toJson sender.database), ("identity", toJson sender.identity)]),
        ("subscribers", Json.arr #[])]),
      ("headlessReconciliation", toJson true)])
    reject (withRemoteService gateway remote fun _ => pure ())
    let first ← remote.provisionNotificationSource
    IO.FS.writeFile historyFile first
    let config := {cfg with sourceIdentity := some first}
    let a ← config.postgres service
    let store ← seed a policy
    reject ({config with subscribers := #[⟨{subscriber with generation := 4}, .sqlite inbox⟩]}.postgres service)
    IO.FS.writeFile file foreign
    let second ← remote.provisionNotificationSource
    let b ← {cfg with sourceIdentity := some second}.postgres service
    reject (withRemoteService gateway {remote with mode := .ordinary (.single none) (.ordinary (some config))} fun _ => pure ())
    reject (PostgresJobsetRunRegistry.openWith a.publisher.transaction)
    require ((← b.publisher.transaction
      "SELECT to_regclass('hydra_jobset_run_registry.runs') IS NULL" true) == "t") "foreign bootstrap"
    let other ← seed b policy
    reject (store.resolve zero 0 .succeeded)
    let .pending ← other.read zero | throw (IO.userError "crossed completion write")
    let .committed ← other.resolve zero 0 .succeeded | throw (IO.userError "foreign success")
    IO.FS.writeFile file original
    let .pending ← store.read zero | throw (IO.userError "unexpected local resolution")
    let .committed ← store.resolve tail 0 .cancelled | throw (IO.userError "tail cancellation")
  | "recover" =>
    let first ← IO.FS.readFile historyFile
    let config := {cfg with sourceIdentity := some first}
    let access ← config.postgres service
    let source := BuildNotifications.postgresSource access.publisher policy
    require ((← source.lastRequest) == some 32) "incorrect upper bound"
    let page ← source.page none 32
    let some (intent, key) := page[0]? | throw (IO.userError "missing request zero")
    require (page.size == 32 && key == zero) "wrong first page"
    -- Redirect only the completion read. The original lookup and every
    -- other operation would still hit A even without an identity check.
    let switched := {source with completion := fun k => do
      IO.FS.writeFile file foreign
      try source.completion k finally IO.FS.writeFile file original}
    let .error reason ← (switched.project #[scope] intent key).toBaseIO
      | throw (IO.userError "accepted foreign completion")
    require (reason.toString.contains "notification publisher or roster differs") "wrong source error"
    IO.FS.writeFile file foreign
    reject source.lastRequest
    reject (source.page none 32)
    reject (source.byInvocation 1)
    IO.FS.writeFile file original
    let .none ← source.project #[scope] intent key | throw (IO.userError "pending decision projected")
    let sent ← sender.resume sqlite
    let received ← inbox.resume sqlite
    let store ← Hydra.Completion.Postgres.openGuardedWith access.publisher.transaction
    access.withPolling policy #[scope] do
      waitFor (retained sent received first 32 "cancelled")
      let outbox : Ledger := sent.publisher (outboxScope first subscriber)
      let .none ← outbox.lookup (⟨first, scope.1, scope.2, 1, 0, 0, 0, "build-decision"⟩, subscriber)
        | throw (IO.userError "foreign outcome reached outbox")
      let .committed ← store.resolve zero 0 .failed | throw (IO.userError "local failure")
      waitFor (retained sent received first 0 "failure")
    let .unknown ← source.completion ⟨0, 1⟩ | throw (IO.userError "generation mismatch")
    withRemoteService gateway {remote with mode := .ordinary (.single none) (.ordinary (some config))} fun _ => do
      require (← retained sent received first 0 "failure") "gateway lost the retained decision"
  | _ => throw (IO.userError "expected seed or recover")
