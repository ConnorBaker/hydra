import HydraNotifications.Notifications.Inbox
import HydraNotificationsPostgres.Postgres
import HydraNotificationsSQLite.SQLite

open Hydra.Controller.Notifications

private abbrev Row := Occurrence String String String
private abbrev Sender := Store String String String Row
private abbrev InboxStore := Store String String String String

private def first : Row := ⟨"a", "left", "λ'|\x00\n"⟩
private def second : Row := ⟨"b", "right", ""⟩
private def fresh : Row := ⟨"c", "left", "next"⟩

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def reject (action : IO Unit) : IO Unit := do
  try action catch _ => return
  throw (IO.userError "expected the notification operation to fail closed")

-- Exercise each provider as both sender and recipient. No hints survive.
private def seed (sender : Sender) (inbox : InboxStore) : IO Unit := do
  require ((← inbox.acknowledge first "") == .unknown) "acknowledged missing occurrence"
  for row in [second, first] do
    require ((← sender.record row) == .recorded) "expected a new sender occurrence"
  require ((← sender.pending) == [first, second]) "sender inventory changed"
  let deposit := {inbox with record := fun row => do
    let result ← inbox.record row
    require (result == .recorded) "expected initial deposit"
    if row == first then throw (IO.userError "lost deposit reply")
    return result}
  let ack := {sender with acknowledge := fun row receipt => do
    require (row == second && receipt == second) "unexpected acknowledgement"
    require ((← sender.acknowledge row receipt) == .recorded) "missing acknowledgement"
    throw (IO.userError "lost acknowledgement reply")}
  let .ok [(a, .error e₁), (b, .error e₂)] ← reconcile ack (Inbox.receiver deposit) []
    | throw (IO.userError "expected two lost replies")
  require (a == first.id && b == second.id && e₁.toString == "lost deposit reply" &&
    e₂.toString == "lost acknowledgement reply") "unexpected interruption"
  require ((← inbox.pending) == [first, second]) "incomplete admissions"
  require ((← inbox.acknowledge first "receipt") == .recorded) "missing recipient receipt"

private def recover (sender : Sender) (inbox : InboxStore) : IO Unit := do
  require ((← sender.pending) == [first] && (← inbox.pending) == [second]) "wrong retained inventory"
  require ((← sender.lookup first.id) == some ⟨first.binding, none⟩) "changed pending binding"
  let trace := {inbox with record := fun row => do
    let result ← inbox.record row
    require (row == first && result == .replayed) "unexpected second admission"
    return result}
  let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile sender (Inbox.receiver trace) []
    | throw (IO.userError "expected one exact replay")
  require (id == first.id && (← sender.pending) == []) "incorrect pending retry"
  for row in [first, second] do
    require ((← sender.lookup row.id) == some ⟨row.binding, some row⟩) "changed sender receipt"
  for changed in [⟨first.id, second.binding.destination, first.binding.payload⟩,
      ⟨first.id, first.binding.destination, second.binding.payload⟩] do
    require ((← inbox.record changed) == .conflict) "changed binding replayed"
    require ((← inbox.acknowledge changed "receipt") == .conflict) "changed binding acknowledged"
  require ((← inbox.acknowledge first "different") == .conflict) "accepted another receipt"
  require ((← inbox.acknowledge first "receipt") == .replayed) "first receipt lost"
  require ((← inbox.lookup first.id) == some ⟨first.binding, some "receipt"⟩) "changed admission"
  require ((← sender.record fresh) == .recorded) "replacement cannot publish"
  let .ok [("c", .ok (.acknowledgement .recorded))] ← reconcile sender (Inbox.receiver inbox) []
    | throw (IO.userError "replacement cannot deliver")
  require ((← inbox.pending) == [second, fresh]) "replay reopened completed work"

def main (args : List String) : IO Unit := do
  let [mode, psql, sqlite, dir] := args | throw (IO.userError "expected mode psql sqlite directory")
  let service : Hydra.Sql.Postgres.Service := ⟨psql, dir ++ "/service.conf", "notifications"⟩
  let database := dir ++ "/notifications.sqlite"
  let pgFile := dir ++ "/postgres.identity"
  let localFile := dir ++ "/sqlite.identity"
  let outbox := "journal"
  let inbox := "journal\x00'λ"
  match mode with
  | "seed" =>
    let pg ← Postgres.provision service
    let localDB ← SQLite.provision sqlite database
    IO.FS.writeFile pgFile pg.identity
    IO.FS.writeFile localFile localDB.identity
    seed (pg.publisher outbox) (localDB.store inbox)
    seed (localDB.publisher outbox) (pg.store inbox)
  | "recover" =>
    let identity ← IO.FS.readFile pgFile
    let pg ← Postgres.resume service identity
    let localDB ← SQLite.resume sqlite database (← IO.FS.readFile localFile)
    let recipient : InboxStore := pg.store inbox
    recover (pg.publisher outbox) (localDB.store inbox)
    recover (localDB.publisher outbox) recipient
    reject (discard <| Postgres.resume service localDB.identity)
    discard <| service.transaction "UPDATE hydra_notifications.lineage SET identity =
      uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid())" false
    reject (discard <| recipient.pending)
    reject (discard <| recipient.record first)
    reject (discard <| Postgres.resume service identity)
  | _ => throw (IO.userError "expected seed or recover")
