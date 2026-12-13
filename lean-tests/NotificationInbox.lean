import Mathlib.Data.Nat.Pairing
import HydraNotifications.Notifications.Subscribers

open Hydra.Controller.Notifications

private abbrev Row := Occurrence (Nat × Nat) Nat Nat
private abbrev Journal := Store (Nat × Nat) Nat Nat Row

private def db (sqlite file sql : String) : IO String := do
  let output ← IO.Process.run {cmd := sqlite, args := #["-batch", "-bail", file, sql]}
  return output.trimAscii.toString

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"expected a numeric inbox field, got {s}")
  return n

private def parse (s : String) : IO (Row × Bool) := do
  let [event, sub, dest, body, seen] := s.splitOn "|"
    | throw (IO.userError s!"unexpected notification entry {s}")
  unless seen == "0" || seen == "1" do throw (IO.userError s!"invalid acknowledgement flag {seen}")
  return (⟨(← number event, ← number sub), ← number dest, ← number body⟩, seen == "1")

-- Canonical decimal text keeps the entire Nat key. In this fixture the
-- only valid receipt is the occurrence itself, so one flag suffices.
private def key (id : Nat × Nat) := s!"event='{id.1}' AND subscriber='{id.2}'"

private def openDB (sqlite path : String) : IO Journal := do
  let run := db sqlite path
  discard <| run "
    CREATE TABLE IF NOT EXISTS events(
      event TEXT, subscriber TEXT, dest TEXT, body TEXT, seen INTEGER DEFAULT 0,
      PRIMARY KEY(event, subscriber));
    CREATE TABLE IF NOT EXISTS admissions(event TEXT, subscriber TEXT);
    CREATE TRIGGER IF NOT EXISTS deposit AFTER INSERT ON events
      BEGIN INSERT INTO admissions VALUES(NEW.event, NEW.subscriber); END;"
  let criteria := fun (r : Row) =>
    s!"{key r.id} AND dest='{r.binding.destination}' AND body='{r.binding.payload}'"
  let write := fun (sql : String) (r : Row) => do
    match ← run s!"BEGIN IMMEDIATE; {sql};
      SELECT CASE WHEN changes()=1 THEN 'recorded'
      WHEN EXISTS(SELECT * FROM events WHERE {criteria r}) THEN 'replayed'
      WHEN EXISTS(SELECT * FROM events WHERE {key r.id}) THEN 'conflict'
      ELSE 'unknown' END; COMMIT;" with
    | "recorded" => pure WriteResult.recorded
    | "replayed" => pure .replayed
    | "conflict" => pure .conflict
    | "unknown" => pure .unknown
    | answer => throw (IO.userError s!"unexpected write result for {r.id} in {path}: {answer}")
  return {
    record := fun r =>
      write s!"INSERT OR IGNORE INTO events(event,subscriber,dest,body)
        VALUES('{r.id.1}','{r.id.2}','{r.binding.destination}','{r.binding.payload}')" r
    acknowledge := fun r receipt =>
      if r = receipt then write s!"UPDATE events SET seen=1 WHERE {criteria r} AND seen=0" r
      else pure .conflict
    lookup := fun id => do
      let result ← run s!"SELECT * FROM events WHERE {key id};"
      if result.isEmpty then return none
      let (r, seen) ← parse result
      return some ⟨r.binding, if seen then some r else none⟩
    pending := do
      let rows ← run "SELECT * FROM events WHERE seen=0 ORDER BY event,subscriber;"
      if rows.isEmpty then return []
      (rows.splitOn "\n").mapM fun s => do return (← parse s).1
  }

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def exercise (sqlite dir : String) : IO Unit := do
  let src := dir ++ "/sender"
  let dst := dir ++ "/inbox"
  let row := Subscribers.occurrence 5 17 42
  let other := Subscribers.occurrence 7 17 43
  let sender ← openDB sqlite src
  let inbox ← openDB sqlite dst
  let interrupted := {inbox with record := fun r => do
    let written ← inbox.record r
    if r.id = row.id then throw (IO.userError "lost after commit")
    return written}
  require ((← sender.record row) == .recorded) "first sender occurrence was not fresh"
  require ((← sender.record other) == .recorded) "second sender occurrence was not fresh"
  let .ok [((5, 17), .error err), ((7, 17), .ok (.acknowledgement .recorded))] ←
      reconcile sender (Inbox.receiver interrupted) [row.id]
    | throw (IO.userError "expected a lost reply followed by a successful delivery")
  require (err.toString == "lost after commit") s!"unexpected deposit failure {err}"
  require ((← sender.pending) == [row]) "expected only the interrupted occurrence pending at sender"
  require ((← inbox.pending) == [row, other]) "recipient did not receive both occurrences"
  require ((← inbox.acknowledge row row) == .recorded) "recipient acknowledgement was not recorded"
  let sender' ← openDB sqlite src
  let replacement ← openDB sqlite dst
  let recover := Inbox.receiver replacement
  let .ok [((5, 17), .ok (.acknowledgement .recorded))] ←
      reconcile sender' recover [other.id, (99, 17), other.id]
    | throw (IO.userError "expected exact interrupted occurrence despite irrelevant repeated hints")
  require ((← sender'.lookup row.id) == some ⟨row.binding, some row⟩)
    "sender receipt missing or changed"
  require ((← replacement.lookup row.id) == some ⟨row.binding, some row⟩)
    "recipient lost its receipt"
  let count := s!"SELECT count(*) FROM admissions WHERE {key row.id};"
  require ((← db sqlite dst count) == "1") "the same inbox admitted a duplicate"
  let .ok [] ← reconcile sender' recover [row.id]
    | throw (IO.userError "sender attempted an acknowledged occurrence again")
  let wrong := Subscribers.occurrence 5 17 99
  require ((← recover.deliver wrong) == none) "recipient accepted a changed payload"
  require (!(← recover.verify wrong wrong)) "changed payload verified against the original binding"
  require (!(← recover.verify row other)) "a different occurrence verified as a receipt"
  let unrelated ← openDB sqlite (dir ++ "/different")
  let fresh := Inbox.receiver unrelated
  require (!(← fresh.verify row row)) "an empty replacement verified the original receipt"
  require ((← fresh.deliver row) == some row) "fresh inbox refused a new admission"
  require ((← db sqlite (dir ++ "/different") count) == "1")
    "fresh inbox did not admit its own copy"
  IO.println "Recovered the lost reply without erasing a recipient acknowledgement."

-- No hints at any point. Both attempted calls fail after committing at
-- different stores. Only one of the two subscriber keys remains pending.
private def subscribers (sqlite dir : String) : IO Unit := do
  let src := dir ++ "/publisher"
  let left := dir ++ "/left"
  let right := dir ++ "/right"
  let event := 2 ^ 65 + 1
  let a := Subscribers.occurrence event 11 47
  let b := Subscribers.occurrence event 12 47
  let publisher ← openDB sqlite src
  let first ← openDB sqlite left
  let second ← openDB sqlite right
  for row in [a, b] do
    require ((← publisher.record row) == .recorded)
      s!"subscriber {row.id.2} lost its independent slot"
  let lostDeposit := {first with record := fun row => do
    require ((← first.record row) == .recorded) "expected first admission to the left inbox"
    throw (IO.userError "left deposit reply lost")}
  let lostAck := {publisher with acknowledge := fun row receipt => do
    require (row == b && receipt == b) "acknowledged the wrong subscriber"
    require ((← publisher.acknowledge row receipt) == .recorded) "right receipt did not commit"
    throw (IO.userError "right acknowledgement reply lost")}
  let receivers := Subscribers.receiver (fun sub => if sub = 11 then lostDeposit else second)
  let .ok [(idA, .error ea), (idB, .error eb)] ← reconcile lostAck receivers []
    | throw (IO.userError "expected an uncertain result for each subscriber")
  require (idA == a.id && ea.toString == "left deposit reply lost")
    s!"unexpected left result {idA} {ea}"
  require (idB == b.id && eb.toString == "right acknowledgement reply lost")
    s!"unexpected right result {idB} {eb}"
  require ((← publisher.pending) == [a]) "uncertain replies incorrectly decided pending status"
  require ((← first.pending) == [a]) "left inbox received the wrong subscriber"
  require ((← second.pending) == [b]) "right inbox received the wrong subscriber"
  require ((← first.acknowledge a a) == .recorded) "could not acknowledge left downstream"
  let sender ← openDB sqlite src
  let retry ← openDB sqlite left
  let skipped ← openDB sqlite right
  let calls ← IO.mkRef ([] : List ((Nat × Nat) × WriteResult))
  let trace := fun (target : Journal) => {target with record := fun row => do
    let result ← target.record row
    calls.modify ((row.id, result) :: ·)
    return result}
  let replacement := Subscribers.receiver (fun sub => trace (if sub = 11 then retry else skipped))
  let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile sender replacement []
    | throw (IO.userError "replacement failed to acknowledge the pending subscriber")
  require (id == a.id) "replacement retried the wrong subscriber"
  for row in [a, b] do
    require ((← sender.lookup row.id) == some ⟨row.binding, some row⟩)
      s!"sender lost the receipt for subscriber {row.id.2}"
  require ((← retry.lookup a.id) == some ⟨a.binding, some a⟩)
    "left downstream acknowledgement changed"
  require ((← skipped.pending) == [b]) "right downstream state changed"
  let .ok [] ← reconcile sender replacement []
    | throw (IO.userError "acknowledged subscribers returned to the pending inventory")
  let inconsistent : Row := ⟨(event, 11), 12, 47⟩
  require ((← replacement.deliver inconsistent) == none) "inconsistent destination admitted"
  require (!(← replacement.verify a b)) "cross-subscriber receipt accepted"
  require ((← calls.get) == [(a.id, .replayed)])
    "expected exactly one attempted deposit, a left replay"
  for path in [left, right] do
    require ((← db sqlite path "SELECT count(*) FROM admissions;") == "1")
      s!"duplicate admission at {path}"
  IO.println "Recovered separate subscriber receipts after both replies and all hints were lost."

-- Both senders own local event 5 and owe the same subscriber the same
-- payload. Reopen both journals after interruption before the sender write.
private def publishers (sqlite dir : String) (withOrigin : Bool) : IO Unit := do
  let basePath := dir ++ (if withOrigin then "/scoped-" else "/unscoped-")
  let path := basePath ++ "shared"
  for origin in [11, 12] do
    let event := if withOrigin then Nat.pair origin 5 else 5
    let row := Subscribers.occurrence event 17 42
    let file := basePath ++ toString origin
    let sender ← openDB sqlite file
    let inbox ← openDB sqlite path
    require ((← sender.record row) == .recorded) "expected an independent publication"
    let cut := {sender with acknowledge := fun _ _ => throw (IO.userError "interrupted")}
    let .ok [(_, .error cause)] ← reconcile cut (Subscribers.receiver fun _ => inbox) []
      | throw (IO.userError "expected an interrupted sender write")
    require (cause.toString == "interrupted" && (← sender.pending) == [row])
      "the sender lost its pending publication"
    let retry ← openDB sqlite file
    let shared ← openDB sqlite path
    let .ok [(id, .ok (.acknowledgement .recorded))] ←
        reconcile retry (Subscribers.receiver fun _ => shared) []
      | throw (IO.userError "expected a verified inbox admission")
    require (id == row.id && (← retry.lookup id) == some ⟨row.binding, some row⟩)
      "the sender did not retain its exact receipt"
  let admissions ← db sqlite path "SELECT count(*) FROM admissions;"
  require (admissions == (if withOrigin then "2" else "1")) "unexpected number of shared inbox admissions"
  let key := if withOrigin then "publisher and event" else "local event alone"
  IO.println s!"Using {key}, two publishers acknowledged {admissions} inbox admission(s)."

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected the SQLite executable")
  IO.FS.withTempDir fun root => do
    exercise sqlite root.toString
    subscribers sqlite root.toString
    publishers sqlite root.toString false
    publishers sqlite root.toString true
