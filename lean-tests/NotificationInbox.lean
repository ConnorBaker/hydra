import Hydra.Controller.Notifications.Inbox

open Hydra.Controller.Notifications

private abbrev Row := Occurrence Nat Nat Nat
private abbrev Journal := Store Nat Nat Nat Row

private def db (sqlite file sql : String) : IO String := do
  return (← IO.Process.run {cmd := sqlite, args := #["-batch", "-bail", file, sql]}).trimAscii.toString

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"expected a numeric inbox field, got {s}")
  return n

private def parse (s : String) : IO (Row × Bool) := do
  let [id, dest, body, seen] := s.splitOn "|" | throw (IO.userError "invalid entry")
  return (⟨← number id, ← number dest, ← number body⟩, seen == "1")

private def openDB (sqlite path : String) : IO Journal := do
  let run := db sqlite path
  discard <| run "CREATE TABLE IF NOT EXISTS events(id INTEGER PRIMARY KEY,dest INTEGER,body INTEGER,seen INTEGER DEFAULT 0);
    CREATE TABLE IF NOT EXISTS admissions(key INTEGER);
    CREATE TRIGGER IF NOT EXISTS deposit AFTER INSERT ON events BEGIN INSERT INTO admissions VALUES(NEW.id); END;"
  let criteria := fun (r : Row) =>
    s!"id={r.id} AND dest={r.binding.destination} AND body={r.binding.payload}"
  let write := fun (sql : String) (r : Row) => do
    match ← run s!"BEGIN IMMEDIATE; {sql};
      SELECT CASE WHEN changes()=1 THEN 'recorded'
      WHEN EXISTS(SELECT * FROM events WHERE {criteria r}) THEN 'replayed'
      WHEN EXISTS(SELECT * FROM events WHERE id={r.id}) THEN 'conflict'
      ELSE 'unknown' END; COMMIT;" with
    | "recorded" => pure WriteResult.recorded
    | "replayed" => pure .replayed
    | "conflict" => pure .conflict
    | "unknown" => pure .unknown
    | _ => throw (IO.userError "bad write")
  return {
    record := fun r =>
      write s!"INSERT OR IGNORE INTO events(id,dest,body) VALUES({r.id},{r.binding.destination},{r.binding.payload})" r
    acknowledge := fun r receipt =>
      if r = receipt then write s!"UPDATE events SET seen=1 WHERE {criteria r} AND seen=0" r
      else pure .conflict
    lookup := fun id => do
      let result ← run s!"SELECT * FROM events WHERE id={id};"
      if result.isEmpty then return none
      let (r, seen) ← parse result
      return some ⟨r.binding, if seen then some r else none⟩
    pending := do
      let rows ← run "SELECT * FROM events WHERE seen=0 ORDER BY id;"
      if rows.isEmpty then return []
      (rows.splitOn "\n").mapM fun s => do return (← parse s).1
  }

private def require (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

private def exercise (sqlite dir : String) : IO Unit := do
  let src := dir ++ "/sender"
  let dst := dir ++ "/inbox"
  let row : Row := ⟨5, 17, 42⟩
  let other : Row := ⟨7, 17, 43⟩
  let sender ← openDB sqlite src
  let inbox ← openDB sqlite dst
  let interrupted := {inbox with record := fun r => do
    let written ← inbox.record r
    if r.id = row.id then throw (IO.userError "lost after commit")
    return written}
  require ((← sender.record row) == .recorded && (← sender.record other) == .recorded) "init"
  let .ok [(5,.error err),(7,.ok (.acknowledgement .recorded))] ← reconcile sender (Inbox.receiver interrupted) [5]
    | throw (IO.userError "sweep")
  require (err.toString == "lost after commit") "unexpected error"
  require ((← sender.pending) == [row]) "source pending after loss"
  require ((← inbox.pending) == [row,other]) "deposited independently"
  require ((← inbox.acknowledge row row) == .recorded) "recipient acted"
  let sender' ← openDB sqlite src
  let replacement ← openDB sqlite dst
  let recover := Inbox.receiver replacement
  let .ok [(5,.ok (.acknowledgement .recorded))] ← reconcile sender' recover [7,99,7]
    | throw (IO.userError "replay")
  require ((← sender'.lookup 5) == some ⟨row.binding, some row⟩) "sender receipt"
  require ((← replacement.lookup 5) == some ⟨row.binding, some row⟩) "erased downstream ack"
  require ((← db sqlite dst "SELECT count(*) FROM admissions WHERE key=5;") == "1") "readmitted"
  let .ok [] ← reconcile sender' recover [5] | throw (IO.userError "duplicate")
  let wrong : Row := ⟨5,17,99⟩
  require ((← recover.deliver wrong) == none) "conflict"
  require (!(← recover.verify wrong wrong)) "conflicting read"
  require (!(← recover.verify row other)) "forged"
  let unrelated ← openDB sqlite (dir ++ "/different")
  let fresh := Inbox.receiver unrelated
  require (!(← fresh.verify row row)) "empty read"
  require ((← fresh.deliver row) == some row) "different admission"
  require ((← db sqlite (dir ++ "/different") "SELECT count(*) FROM admissions WHERE key=5;") == "1") "control"
  IO.println "Lost deposit reply, later row completed, replacement recovered exactly one deposit with downstream ack intact. Fresh inbox created a second deposit."

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected the SQLite executable")
  IO.FS.withTempDir fun root => exercise sqlite root.toString
