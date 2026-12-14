import HydraNotificationsPostgres.Postgres
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraWeb.Jobsets.Notifications

open Lean Hydra.Web.Jobsets Hydra.Controller Hydra.Controller.Notifications
open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.SQLite.BuildDecisions (Pin bindSource outboxScope inboxScope)

private def scope : Scope := ("demo", "main")
private def subscriber : Subscriber := ⟨"audit", 3⟩

private def publish (sqlite database : System.FilePath) (history : String) : IO Row := do
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 17 18
  let binding : LaunchBinding :=
    ⟨"source", #[], #[⟨["job"], "out"⟩], {profile := "jobs", journalSource := "source".toUTF8}⟩
  let .accepted run ← runs.ensure (toJson scope).compress.toUTF8 "trigger".toUTF8
      "false".toUTF8 (toJson binding).compress.toUTF8 | throw (IO.userError "registration")
  let .registered key ← intents.ensure ⟨⟨run.attempt, ["job"], "out"⟩, 0, "drv".toUTF8⟩
    | throw (IO.userError "registration of intent")
  let store ← Hydra.Completion.SQLite.openGuardedStore sqlite database
  store.reserve key
  let some assignment ← store.assign key none | throw (IO.userError "assignment")
  let .committed ← store.resolve key assignment .succeeded | throw (IO.userError "completion")
  let event : Event := {
    history, project := scope.1, jobset := scope.2
    invocation := run.attempt.invocation.toNat, attempt := run.attempt.number.toNat,
    request := key.request.toNat, generation := key.generation.toNat}
  return Subscribers.occurrence event subscriber ⟨["job"], "out", "success"⟩

private def waitFor (check : IO Bool) : IO Unit := do
  for _ in [:100] do
    if ← check then return
    IO.sleep 100
  throw (IO.userError "notification polling did not recover the terminal decision")

private def exercise (sqlite : System.FilePath) (root : System.FilePath)
    (pg : Postgres.History) (target : Json) (remoteSender : Bool) : IO Unit := do
  let db := root / "publisher"
  let path := root / "journal"
  let journal ← SQLite.provision sqlite path
  let localPin := Pin.sqlite path journal.identity
  let pgPin := Pin.remote "postgres" pg.identity
  let localConfig := Json.mkObj [("database", toJson path), ("identity", toJson journal.identity)]
  let remote := (target.setObjVal! "backend" (toJson "postgres")).setObjVal! "identity" (toJson pg.identity)
  let (sender, inbox, src, dst) := if remoteSender then (pgPin, localPin, remote, localConfig)
    else (localPin, pgPin, localConfig, remote)
  let config := fun (a b : Json) => Json.mkObj [("sender", a), ("wakeOnChange", toJson true),
    ("subscribers", .arr #[(toJson subscriber).setObjVal! "inbox" b])]
  for invalid in [localConfig.setObjVal! "backend" (toJson "postgres"),
      remote.setObjVal! "database" (toJson path), localConfig.setObjVal! "backend" .null,
      localConfig.setObjVal! "backend" (toJson "unknown")] do
    for wrong in [config invalid dst, config src invalid] do
      let .error _ := fromJson? (α := BuildNotifications.Config) wrong
        | throw (IO.userError "ambiguous backend accepted")
  let cfg : BuildNotifications.Config ← IO.ofExcept (fromJson? (config src dst))
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite db
  let history ← bindSource sqlite db sender #[(subscriber, inbox)]
  let row ← publish sqlite db history
  let scopeName := outboxScope history subscriber
  let sent : Ledger := if remoteSender then pg.publisher scopeName else journal.publisher scopeName
  let delivered : Ledger := if remoteSender then journal.publisher inboxScope else pg.publisher inboxScope
  let check := BuildDecisions.retained sent (BuildDecisions.receiver history subscriber delivered) row
  if remoteSender then
    -- One unavailable subscriber cannot prevent projection. Reopening must
    -- recover the pending row after that same subscriber returns.
    IO.FS.rename path (root / "offline")
    cfg.withPolling sqlite db #[scope] (waitFor do return (← sent.pending) == [row])
    IO.FS.rename (root / "offline") path
  cfg.withPolling sqlite db #[scope] (waitFor check)
  unless (← sent.pending).isEmpty && (← delivered.pending).contains row do
    throw (IO.userError "lost the verified admission")
  let wrong := remote.setObjVal! "identity" (toJson journal.identity)
  let swapped : BuildNotifications.Config ← IO.ofExcept <| fromJson? <|
    if remoteSender then config src wrong else config wrong dst
  let .error _ ← (swapped.withPolling sqlite db #[scope] (pure ())).toBaseIO
    | throw (IO.userError "changed the pinned journal provider")

def main (args : List String) : IO Unit := do
  let [sqlite, dir] := args | throw (IO.userError "expected sqlite and the provisioned journals directory")
  let target : Hydra.Sql.Postgres.ServiceTarget := ⟨"notifications", dir ++ "/service.conf"⟩
  let service ← BuildNotifications.postgresService target
  let pg ← Postgres.resume service (← IO.FS.readFile (dir ++ "/postgres.identity"))
  for remoteSender in [true, false] do
    IO.FS.withTempDir fun root => exercise sqlite root pg (toJson target) remoteSender
  IO.println "Replayed configured SQLite and PostgreSQL build notifications in both directions."
