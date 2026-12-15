import HydraNotifications.Notifications.Inbox
import HydraNotificationsPostgres.Postgres
import HydraNotificationsSQLite.SQLite
import HydraWeb.Jobsets.Notifications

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

namespace Gateway

open Hydra.Web.Jobsets.BuildNotifications
open BuildDecisions (Event Subscriber Ledger)
open BuildDecisions.V1 (outboxScope inboxScope)

-- The same sender error occurs before one write and after the other.
-- This log models an independent effect with no deduplication of its own.
private def exercise (mode dir history : String) (sender inbox : JournalAccess) : IO Unit := do
  let subscriber : Subscriber := ⟨"audit", 1⟩
  let row := fun (request : Nat) =>
    let event : Event := ⟨history, "project", "jobset", 1, 0, request, 0, "build-decision"⟩
    Subscribers.occurrence event subscriber (⟨["job"], "out", "success"⟩ : BuildDecisions.Payload)
  let a := row 0
  let b := row 1
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history subscriber)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let log := dir ++ "/" ++ history ++ ".effects"
  let calls ← IO.mkRef (#[] : Array (Nat × WriteResult))
  let observed := {inbox with resume := fun identity => do
    let openLedger ← inbox.resume identity
    return fun scope =>
      let ledger := openLedger scope
      {ledger with record := fun item => do
        let reply ← ledger.record item
        let number := item.id.1.request
        calls.modify (·.push (number, reply))
        if reply == .recorded || reply == .replayed then
          IO.FS.withFile log .append fun handle => handle.putStrLn (toString number)
        return reply}}
  let route : Subscription := ⟨subscriber, observed⟩
  if mode == "seed" then
    for item in [a, b] do
      require ((← outbox.record item) == .recorded) "missing publication"
    let forwarded ← IO.mkRef (#[] : Array BuildDecisions.Row)
    let cut := {sender with resume := fun identity => do
      let openLedger ← sender.resume identity
      return fun scope =>
        let ledger := openLedger scope
        {ledger with acknowledge := fun item receipt => do
          require (item == receipt) "submitted a different receipt"
          forwarded.modify (·.push item)
          if item == b then
            require ((← ledger.acknowledge item receipt) == .recorded) "second write did not commit"
          throw (IO.userError "uncertain acknowledgement")}}
    let [(x, .error left), (y, .error right)] ← route.sweep cut history
      | throw (IO.userError "expected two indistinguishable write errors")
    require (x == a.id && y == b.id && left.toString == "uncertain acknowledgement" &&
      right.toString == left.toString && (← forwarded.get) == #[a, b]) "wrong sender calls"
    require ((← calls.get) == #[(0, .recorded), (1, .recorded)]) "missing initial admissions"
    require ((← target.acknowledge a a) == .recorded) "downstream acknowledgement failed"
  else
    require ((← outbox.pending) == [a]) "unexpected replacement inventory"
    let [(key, .ok (.acknowledgement .recorded))] ← route.sweep sender history
      | throw (IO.userError "expected one confirmed retry")
    require (key == a.id && (← calls.get) == #[(0, .replayed)]) "retry repeated an admission"
    let receiver ← route.receiver history
    for item in [a, b] do
      require (← BuildDecisions.retained outbox receiver item) "missing retained receipt"
    require ((← target.lookup a.id) == some ⟨a.binding, some a⟩) "changed recipient receipt"
    let [] ← route.sweep sender history | throw (IO.userError "retried a settled occurrence")
    require ((← IO.FS.readFile log) == "0\n1\n0\n") "independent effect did not repeat on replay"

def run (mode dir sqlite : String) (service : Hydra.Sql.Postgres.Service)
    (pg : Postgres.History) (db : SQLite.History) : IO Unit := do
  let path := dir ++ "/notifications.sqlite"
  let localAccess : JournalAccess := ⟨.sqlite path db.identity, fun pin => do
    let resumed ← SQLite.resume sqlite path pin
    return fun scope => resumed.publisher scope⟩
  let remote : JournalAccess := ⟨.remote "postgres" pg.identity, fun pin => do
    let resumed ← Postgres.resume service pin
    return fun scope => resumed.publisher scope⟩
  exercise mode dir "from-postgres" remote localAccess
  exercise mode dir "from-sqlite" localAccess remote

end Gateway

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
    Gateway.run mode dir sqlite service pg localDB
    seed (pg.publisher outbox) (localDB.store inbox)
    seed (localDB.publisher outbox) (pg.store inbox)
  | "recover" =>
    let identity ← IO.FS.readFile pgFile
    let pg ← Postgres.resume service identity
    let localDB ← SQLite.resume sqlite database (← IO.FS.readFile localFile)
    Gateway.run mode dir sqlite service pg localDB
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
