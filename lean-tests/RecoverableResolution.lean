import HydraCompletionPostgres.Store
import HydraCompletionSQLite.History
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Store

open Hydra.Completion

private def key : Key := ⟨18446744073709551615, 4294967297⟩
private def adjacent : Key := ⟨key.request, key.generation + 1⟩

private def prepare (store : RecoverableStore) : IO Unit := do
  for k in [key, adjacent] do
    let .unknown ← store.resolve k 7 1 .succeeded | throw (IO.userError "missing generation")
    store.reserve k
    let .stale ← store.resolve k 7 1 .succeeded | throw (IO.userError "unassigned generation")
    let .recorded (.granted 0) ← store.grant k 1 ⟨7, none, "build"⟩ | throw (IO.userError "grant")
    let .recorded (.granted 1) ← store.grant k 2 ⟨7, some 0, "build"⟩ | throw (IO.userError "replace")
    let .stale ← store.resolve k 7 0 .succeeded | throw (IO.userError "old assignment")
    let .stale ← store.resolve k 8 1 .succeeded | throw (IO.userError "wrong claimant")

private def race (one two : RecoverableStore) : IO Unit := do
  let start ← IO.Promise.new (α := Unit)
  let attempt := fun (store : RecoverableStore) => IO.asTask (prio := .dedicated) do
    IO.wait start.result!
    let reply ← store.resolve key 7 1 .succeeded
    if reply == .committed then throw (IO.userError "lost committed reply")
    return reply
  let left ← attempt one
  let right ← attempt two
  start.resolve ()
  match ← IO.wait left, ← IO.wait right with
  | .error (.userError "lost committed reply"), .ok .alreadyCommitted
  | .ok .alreadyCommitted, .error (.userError "lost committed reply") => pure ()
  | _, _ => throw (IO.userError "expected one lost commit and one exact replay")

private def recover (store : RecoverableStore) : IO Unit := do
  let .terminal .succeeded ← store.read key | throw (IO.userError "lost decision")
  let .pending ← store.read adjacent | throw (IO.userError "changed adjacent generation")
  let .stale ← store.resolve key 7 0 .succeeded | throw (IO.userError "replayed superseded grant")
  let .alreadyCommitted ← store.resolve key 7 1 .succeeded | throw (IO.userError "lost replay")
  let .conflict ← store.resolve key 7 1 .cancelled | throw (IO.userError "changed outcome")
  let .committed ← store.resolve adjacent 7 1 .cancelled | throw (IO.userError "adjacent decision")
  let .terminal .succeeded ← store.read key | throw (IO.userError "decision overwritten")

private def checkSQLite (exe db : String) (store : RecoverableStore) : IO Unit := do
  let sql := fun statement => discard (SQLiteHistory.query exe db statement)
  let table := "hydra_recoverable_requests"
  for trigger in [
      s!"BEFORE UPDATE OF state ON {table} BEGIN SELECT RAISE(IGNORE); END",
      s!"AFTER UPDATE OF state ON {table} BEGIN UPDATE {table} SET state = 'failed'; END",
      s!"AFTER UPDATE OF state ON {table} BEGIN
           UPDATE hydra_recoverable_grants SET operation = '3' WHERE operation = '2';
           UPDATE {table} SET winning_operation = '3'; END"] do
    sql s!"CREATE TRIGGER alter_resolution {trigger};"
    let .error _ ← (store.resolve key 7 1 .succeeded).toBaseIO
      | throw (IO.userError "accepted suppressed or substituted SQLite resolution")
    sql "DROP TRIGGER alter_resolution;"
    for k in [key, adjacent] do
      let some ⟨2, 7, 1, "build"⟩ ← store.dispatch k | throw (IO.userError "failed rollback")
  let pool ← ReservedSQLite.openEvidenceStore exe db "receipt" 1
  pool.reserve key
  let .grant (.recorded (.granted 0)) ← pool.grant key 1 ⟨7, none, "build"⟩
    | throw (IO.userError "reserved grant")
  let ref := ByteArray.mk (Array.replicate 16384 255)
  let resolve := pool.resolve key 7 0 (.succeeded ref)
  sql "CREATE TRIGGER alter_reference AFTER UPDATE OF state ON hydra_reserved_evidenced_requests
       BEGIN UPDATE hydra_reserved_evidenced_requests SET success_reference = X''; END;"
  let .error _ ← resolve.toBaseIO | throw (IO.userError "accepted substituted reference")
  sql "DROP TRIGGER alter_reference;"
  let .pending ← pool.read key | throw (IO.userError "evidence update did not roll back")
  let .committed ← resolve | throw (IO.userError "evidenced commit")
  unless (← pool.read key) = .terminal (.succeeded ref) do throw (IO.userError "evidence readback")
  let .alreadyCommitted ← resolve | throw (IO.userError "evidenced replay")
  let .conflict ← pool.resolve key 7 0 (.succeeded ByteArray.empty)
    | throw (IO.userError "changed evidence")
  unless (← pool.held) == #[(key, 0)] do throw (IO.userError "lost hold")

def main (args : List String) : IO Unit := do
  let [phase, psql, exe, db] := args | throw (IO.userError "expected phase psql sqlite file")
  let sqlite := SQLite.openRecoverableStore exe db
  let postgres := Postgres.openRecoverableStore psql
  match phase with
  | "seed" =>
    let localStore ← sqlite
    prepare localStore
    checkSQLite exe db localStore
    race localStore (← sqlite)
    let remote ← postgres
    prepare remote
    race remote (← postgres)
  | "recover" =>
    recover (← sqlite)
    recover (← postgres)
  | _ => throw (IO.userError "expected seed or recover")
