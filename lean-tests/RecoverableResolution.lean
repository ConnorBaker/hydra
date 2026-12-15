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

-- Both coordinators legitimately saw no assignment. The requests differ
-- only in operation. Keep each observed winner outside the tested histories.
private def contested : Key := ⟨key.request, adjacent.generation + 1⟩
private def offer : GrantRecovery.Request UInt64 String := ⟨7, none, "build"⟩

private def compete (one two : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  one.reserve contested
  for store in [one, two] do
    let .none ← store.dispatch contested | throw (IO.userError "expected an unassigned generation")
  let start ← IO.Promise.new (α := Unit)
  let attempt := fun (store : RecoverableStore) (op : UInt64) => IO.asTask (prio := .dedicated) do
    IO.wait start.result!
    store.grant contested op offer
  let left ← attempt one 3
  let right ← attempt two 4
  start.resolve ()
  let winner ← match ← IO.wait left, ← IO.wait right with
    | .ok (.recorded (.granted 0)), .ok (.recorded .rejected) => pure 3
    | .ok (.recorded .rejected), .ok (.recorded (.granted 0)) => pure 4
    | _, _ => throw (IO.userError "expected one grant and one recorded refusal")
  let some dispatch ← two.dispatch contested | throw (IO.userError "no winning dispatch")
  unless dispatch = ⟨winner, offer.claimant, 0, offer.descriptor⟩ do
    throw (IO.userError "dispatch did not identify the winning operation")
  let .committed ← one.resolve contested offer.claimant 0 .failed
    | throw (IO.userError "winning assignment could not commit")
  IO.FS.writeFile observed (toString winner)

-- Copy the closed rollback-journal database before either operation has
-- run. Each branch keeps a legitimate local history with its own winner.
private def earlyFork (exe db : String) : IO Unit := do
  let original ← SQLite.openRecoverableStore exe (db ++ ".original")
  original.reserve contested
  IO.FS.writeBinFile (db ++ ".copy") (← IO.FS.readBinFile (db ++ ".original"))
  let copy ← SQLite.openRecoverableStore exe (db ++ ".copy")
  let choose := fun (store : RecoverableStore) (first second : UInt64) => do
    let .recorded (.granted 0) ← store.grant contested first offer
      | throw (IO.userError "first operation was refused")
    let .recorded .rejected ← store.grant contested second offer
      | throw (IO.userError "second operation won")
    let some dispatch ← store.dispatch contested | throw (IO.userError "missing dispatch")
    unless dispatch = ⟨first, 7, 0, "build"⟩ do throw (IO.userError "wrong winning operation")
  choose original 3 4
  choose copy 4 3
  let resolve := fun (store : RecoverableStore) => store.resolve contested 7 0 .failed
  let .committed ← resolve original | throw (IO.userError "original commit")
  let .alreadyCommitted ← resolve original | throw (IO.userError "original replay")
  let .committed ← resolve copy | throw (IO.userError "copy reused the original decision")
  for branch in [original, copy] do
    let .terminal .failed ← branch.read contested | throw (IO.userError "terminal mismatch")
    let .alreadyCommitted ← resolve branch | throw (IO.userError "local replay")
    let .stale ← branch.resolve contested 7 1 .failed | throw (IO.userError "changed assignment")
  let .recorded (.granted 0) ← original.grant contested 3 offer
    | throw (IO.userError "original lost first grant")
  let .conflict ← copy.grant contested 3 { offer with descriptor := "other" }
    | throw (IO.userError "copy forgot the rejected operation")
  let .recorded .rejected ← copy.grant contested 3 offer
    | throw (IO.userError "copy lost competing grant")

private def checkCompetition (store : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  let (winner, loser) ← match ← IO.FS.readFile observed with
    | "3" => pure (3, 4)
    | "4" => pure (4, 3)
    | _ => throw (IO.userError "invalid saved operation")
  let .terminal .failed ← store.read contested | throw (IO.userError "lost competing grant decision")
  -- An exact retry alone could recreate a missing rejection on a terminal
  -- generation. A changed request must conflict before any exact replay.
  let .conflict ← store.grant contested loser { offer with descriptor := "other" }
    | throw (IO.userError "losing operation did not retain its original comparison")
  let .recorded .rejected ← store.grant contested loser offer
    | throw (IO.userError "losing receipt changed")
  let .recorded (.granted 0) ← store.grant contested winner offer
    | throw (IO.userError "winning receipt changed")
  let .alreadyCommitted ← store.resolve contested offer.claimant 0 .failed
    | throw (IO.userError "winning decision did not replay")
  let .none ← store.dispatch contested | throw (IO.userError "grant replay revived terminal work")

private def recover (store : RecoverableStore) (observed : System.FilePath) : IO Unit := do
  checkCompetition store observed
  let .terminal .succeeded ← store.read key | throw (IO.userError "lost decision")
  let .pending ← store.read adjacent | throw (IO.userError "changed adjacent generation")
  let .stale ← store.resolve key 7 0 .succeeded | throw (IO.userError "replayed superseded grant")
  let .alreadyCommitted ← store.resolve key 7 1 .succeeded | throw (IO.userError "lost replay")
  let .stale ← store.resolve key 8 1 .succeeded | throw (IO.userError "changed claimant")
  let .stale ← store.resolve key 8 1 .cancelled | throw (IO.userError "changed claimant and decision")
  let .stale ← store.resolve key 7 0 .cancelled | throw (IO.userError "changed assignment and decision")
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
    earlyFork exe db
    prepare localStore
    checkSQLite exe db localStore
    compete localStore (← sqlite) (db ++ ".sqlite-winner")
    race localStore (← sqlite)
    let remote ← postgres
    prepare remote
    compete remote (← postgres) (db ++ ".postgres-winner")
    race remote (← postgres)
  | "recover" =>
    recover (← sqlite) (db ++ ".sqlite-winner")
    recover (← postgres) (db ++ ".postgres-winner")
  | _ => throw (IO.userError "expected seed or recover")
