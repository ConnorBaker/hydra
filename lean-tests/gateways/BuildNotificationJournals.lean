import HydraNotificationsJson.BuildDecisions
import HydraNotificationsPostgres.Postgres
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraWeb.Jobsets.Notifications
import HydraWebGatewayLaws.Jobsets.Notifications

open Lean Hydra.Web.Jobsets Hydra.Controller Hydra.Controller.Notifications
open Hydra.Controller.Notifications.BuildDecisions
open Hydra.Controller.Notifications.BuildDecisions.V1 (Pin outboxScope inboxScope)
open Hydra.Controller.Notifications.SQLite.BuildDecisions (bindSource)

private def scope : Scope := ("demo", "main")
private def subscriber : Subscriber := ⟨"audit", 3⟩

private def binding : LaunchBinding :=
  ⟨"source", #[], #[⟨["job"], "out"⟩], {profile := "jobs", journalSource := "source".toUTF8}⟩

-- Pending and unknown requests do not read registrations. A foreign scope
-- skips a malformed launch, but an in-scope launch must decode before the
-- selected attempt and output are checked.
private def projectionOrder : IO Unit := do
  let key : Hydra.Completion.Key := ⟨9, 4⟩
  let intent : RealizationHandoff.SelectedIntent := ⟨⟨⟨2, 3⟩, ["job"], "out"⟩, 0, "drv".toUTF8⟩
  let source : BuildNotifications.Source := {
    history := "filter"
    lastRequest := pure (some key.request)
    page := fun _ _ => pure #[(intent, key)]
    completion := fun _ => pure (.terminal .cancelled)
    byInvocation := BuildNotifications.decodeRegistration fun _ =>
      pure (some ((toJson scope).compress.toUTF8, ⟨ByteArray.empty, ⟨#[255]⟩, ⟨2, 4⟩⟩)) }
  for status in ([.pending, .unknown] : List (Hydra.Completion.Observation Hydra.Completion.Outcome)) do
    let waiting : BuildNotifications.Source := {source with
      completion := fun _ => pure status
      byInvocation := fun _ => throw (IO.userError "read registration before terminal completion")}
    let .none ← waiting.project #[scope] intent key | throw (IO.userError "projected unfinished build")
    pure ()
  let .none ← source.project #[("demo", "other")] intent key
    | throw (IO.userError "projected foreign scope")
  let .error e ← (source.project #[scope] intent key).toBaseIO
    | throw (IO.userError "ignored invalid launch")
  unless e.toString == "invalid retained jobset bytes" do throw e

-- Each copy starts with the same pending assignment. Keep the publisher,
-- selected intent and registration fixed while projecting both decisions.
private def copiedAssignment : IO Unit := do
  let key : Hydra.Completion.Key := ⟨0, 0⟩
  let pending : Hydra.Completion.Authorized.State :=
    ((Hydra.Completion.Authorized.State.empty.reserve key).assign key none).2
  let intent : RealizationHandoff.SelectedIntent := ⟨⟨⟨2, 3⟩, ["job"], "out"⟩, 0, "drv".toUTF8⟩
  let run : JobsetRunRegistry.Run ByteArray ByteArray :=
    ⟨"false".toUTF8, (toJson binding).compress.toUTF8, intent.origin.attempt⟩
  let project := fun (outcome : Hydra.Completion.Outcome) => do
    let (.committed, state) := pending.resolve key 0 outcome
      | throw (IO.userError "copied assignment did not commit")
    let source : BuildNotifications.Source := {
      history := "copied"
      lastRequest := pure (some key.request)
      page := fun _ _ => pure #[(intent, key)]
      completion := fun k => pure (state.read k)
      byInvocation := BuildNotifications.decodeRegistration fun i => pure (if i == run.attempt.invocation then
        some ((toJson scope).compress.toUTF8, run) else none) }
    let some row ← source.project #[scope] intent key
      | throw (IO.userError "missing projected decision")
    return row.toV1
  let (first, failed) ← project .failed
  let (second, succeeded) ← project .succeeded
  let expected : Event := ⟨"copied", scope.1, scope.2, 2, 3, 0, 0, "build-decision"⟩
  unless first == expected && second == expected && failed == ⟨["job"], "out", "failure"⟩ &&
      succeeded == ⟨["job"], "out", "success"⟩ do
    throw (IO.userError "expected the same event with opposite decisions")

private def publish (sqlite database : System.FilePath) (history : String) : IO Row := do
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 17 18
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

-- A quiescent copy preserves the sender identity and source roster.
-- Both files can report a first acknowledgement of the same occurrence.
private def copiedSender (sqlite root : System.FilePath) : IO Unit := do
  let db := root / "source"
  let original := root / "sender"
  let copy := root / "copy"
  let fresh := root / "fresh"
  let inbox := root / "inbox"
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite db
  let sender ← SQLite.provision sqlite original
  let recipient ← SQLite.provision sqlite inbox
  let roster := #[(subscriber, Pin.sqlite inbox recipient.identity)]
  let history ← bindSource sqlite db (.sqlite original sender.identity) roster
  let row ← publish sqlite db history
  let sent : Ledger := sender.publisher (outboxScope history subscriber)
  let received : Ledger := recipient.publisher inboxScope
  let .recorded ← sent.record row | throw (IO.userError "expected fresh publication")
  IO.FS.writeBinFile copy (← IO.FS.readBinFile original)
  let unrelated ← SQLite.provision sqlite fresh
  let .error _ ← (SQLite.resume sqlite fresh sender.identity).toBaseIO
    | throw (IO.userError "new sender resumed under an old identity")
  let .error _ ← (bindSource sqlite db (.sqlite fresh unrelated.identity) roster).toBaseIO
    | throw (IO.userError "new sender replaced the original roster")
  let processed := {row with binding := {row.binding with
    payload := {row.binding.payload with decision := "processed"}}}
  for (path, expected) in
      [(original, Hydra.Semantics.TwoStageLedger.Keyed.WriteResult.recorded), (copy, .replayed)] do
    let config : BuildNotifications.Config := {
      sender := .sqlite ⟨path, sender.identity⟩
      subscribers := #[⟨subscriber, .sqlite ⟨inbox, recipient.identity⟩⟩] }
    let (journal, #[route]) ← config.journals (some sqlite)
      | throw (IO.userError "wrong subscriber roster")
    unless (← bindSource sqlite db journal.pin #[(route.subscriber, route.inbox.pin)]) == history do
      throw (IO.userError "copy changed the publisher namespace")
    let ledger := (← journal.resume journal.pin.identity) (outboxScope history subscriber)
    unless (← ledger.pending) == [row] do throw (IO.userError "lost the copied sender obligation")
    let calls ← IO.mkRef #[]
    let observed := {route with inbox := {route.inbox with resume := fun identity => do
      let openLedger ← route.inbox.resume identity
      return fun scope =>
        let target := openLedger scope
        {target with record := fun item => do
          let result ← target.record item
          calls.modify (·.push (item, result))
          return result}}}
    let [(key, .ok (.acknowledgement .recorded))] ← observed.sweep journal history
      | throw (IO.userError "expected a first sender receipt on each branch")
    unless key == row.id && (← calls.get) == #[(row, expected)] do
      throw (IO.userError "unexpected inbox admission on copied sender")
    if path == original then
      let .recorded ← received.acknowledge row processed
        | throw (IO.userError "missing consumer receipt")
    unless (← received.lookup row.id) == some ⟨row.binding, some processed⟩ &&
        (← ledger.lookup row.id) == some ⟨row.binding, some row⟩ &&
        (← sent.lookup row.id) == some ⟨row.binding, some row⟩ do
      throw (IO.userError "different retained receipts")
    let [] ← route.sweep journal history | throw (IO.userError "settled branch retried")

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
  projectionOrder
  copiedAssignment
  let [sqlite, dir] := args | throw (IO.userError "expected sqlite and the provisioned journals directory")
  IO.FS.withTempDir fun root => copiedSender sqlite root
  let target : Hydra.Sql.Postgres.ServiceTarget := ⟨"notifications", dir ++ "/service.conf"⟩
  let service ← BuildNotifications.postgresService target
  let pg ← Postgres.resume service (← IO.FS.readFile (dir ++ "/postgres.identity"))
  for remoteSender in [true, false] do
    IO.FS.withTempDir fun root => exercise sqlite root pg (toJson target) remoteSender
  IO.println "Replayed configured SQLite and PostgreSQL build notifications in both directions."
