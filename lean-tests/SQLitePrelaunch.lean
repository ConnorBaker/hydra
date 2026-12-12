import Hydra.Evaluator.SQLiteJournal

open Hydra.Evaluator Hydra.Evaluator.Journal

private abbrev JournalStore := Store ByteArray ByteArray ByteArray
private abbrev Reject := Prelaunch ByteArray ByteArray
private def binding : ByteArray := ⟨#[0, 255, 39, 0]⟩
private def outcome : ByteArray := ⟨#[0, 254, 39, 0]⟩

private def ensure (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def inspect (store : JournalStore) (attempt : Attempt) (source : ByteArray)
    (reports : Array ByteArray) (terminal : Option ByteArray) : IO Unit := do
  let .page page ← store.reader.readPage attempt 0 2
    | throw (IO.userError "missing committed attempt")
  ensure (page.attempt == attempt && page.source == source && page.start == 0 &&
    page.reports.map (·.report) == reports &&
    page.terminal == terminal.map (fun bytes => ⟨reports.size, bytes⟩))
    "unexpected source, reports or terminal after prelaunch"

private def prelaunchFirst (sqlite database : System.FilePath) : IO Unit := do
  let attempt : Attempt := ⟨18446744073709551615, 1⟩
  let loseReply : Reject := fun attempt source bytes => do
    discard <| SQLiteJournal.prelaunch sqlite database attempt source bytes
    throw (IO.userError "lost committed prelaunch reply")
  let .error _ ← (loseReply attempt binding outcome).toBaseIO
    | throw (IO.userError "unexpected receipt at injected cut")
  -- Each operation spawns a fresh SQLite process. Reopen the journal too.
  let store ← SQLiteJournal.openJournal sqlite database
  let reject := SQLiteJournal.prelaunch sqlite database
  inspect store attempt binding #[] (some outcome)
  ensure ((← reject attempt binding outcome) == .replayed) "failed to replay the lost receipt"
  ensure ((← reject attempt binding .empty) == .conflict) "changed outcome replayed"
  ensure ((← reject attempt .empty outcome) == .conflict) "changed source replayed"
  ensure ((← store.begin attempt binding) == .replayed) "ordinary begin won after prelaunch"
  ensure ((← store.begin attempt .empty) == .conflict) "begin changed the binding"
  ensure ((← store.append attempt 0 binding) == .closed) "producer appended after prelaunch"
  ensure ((← store.seal attempt ⟨0, .empty⟩) == .conflict) "ordinary seal replaced the outcome"
  inspect store attempt binding #[] (some outcome)

private def ordinaryFirst (store : JournalStore) (reject : Reject) : IO Unit := do
  let zero : Attempt := ⟨1, 0⟩
  ensure ((← store.begin zero binding) == .created) "ordinary begin failed"
  ensure ((← reject zero binding outcome) == .occupied) "claimed an empty running attempt"
  ensure ((← reject zero .empty outcome) == .conflict) "occupied attempt accepted a changed source"
  inspect store zero binding #[] none
  ensure ((← store.seal zero ⟨0, outcome⟩) == .sealed) "ordinary seal failed"
  ensure ((← reject zero binding outcome) == .occupied) "inferred prelaunch from equal terminal bytes"
  ensure ((← reject zero binding .empty) == .occupied) "mistook an ordinary seal for a prelaunch conflict"
  inspect store zero binding #[] (some outcome)
  let live : Attempt := ⟨1, 1⟩
  ensure ((← store.begin live .empty) == .created) "second attempt failed to start"
  ensure ((← store.append live 0 binding) == .appended) "running attempt could not append"
  ensure ((← reject live .empty outcome) == .occupied) "claimed an active producer"
  inspect store live .empty #[binding] none
  ensure ((← store.seal live ⟨1, .empty⟩) == .sealed) "nonempty producer could not seal"
  ensure ((← reject live .empty outcome) == .occupied) "claimed a sealed attempt"
  inspect store live .empty #[binding] (some .empty)

private def concurrent {α β : Type} (left : IO α) (right : IO β) : IO (α × β) := do
  let gate ← IO.Promise.new (α := Unit)
  let first ← IO.asTask (prio := .dedicated) do
    discard <| IO.wait gate.result?
    left
  let second ← IO.asTask (prio := .dedicated) do
    discard <| IO.wait gate.result?
    right
  gate.resolve ()
  let a ← IO.wait first
  let b ← IO.wait second
  return (← IO.ofExcept a, ← IO.ofExcept b)

private def competingRejections (store : JournalStore) (reject : Reject) : IO Unit := do
  for (i, source, terminal, expected) in
      ([(0, binding, outcome, .replayed), (1, binding, .empty, .conflict),
        (2, .empty, outcome, .conflict)] : List (UInt64 × ByteArray × ByteArray × PrelaunchResult)) do
    let attempt : Attempt := ⟨4, i⟩
    let left := reject attempt binding outcome
    let right := reject attempt source terminal
    let (a, b) ← concurrent left right
    if a == .created then
      ensure (b == expected) "second rejection had an unexpected result"
      inspect store attempt binding #[] (some outcome)
    else
      ensure (b == .created && a == expected) "concurrent rejections did not choose a single winner"
      inspect store attempt source #[] (some terminal)

private def race (store : JournalStore) (reject : Reject) (attempt : Attempt) : IO Unit := do
  match ← concurrent (store.begin attempt binding) (reject attempt binding outcome) with
  | (.created, .occupied) =>
    inspect store attempt binding #[] none
    ensure ((← store.append attempt 0 outcome) == .appended) "winner lost its right to append"
  | (.replayed, .created) =>
    inspect store attempt binding #[] (some outcome)
    ensure ((← reject attempt binding outcome) == .replayed) "winner lost its prelaunch receipt"
  | _ => throw (IO.userError "concurrent begin and prelaunch did not choose a single winner")

private def rollback (sqlite database : System.FilePath) (store : JournalStore) (reject : Reject) : IO Unit := do
  let execute := fun sql => IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", database.toString, sql] }
  discard <| execute "CREATE TRIGGER cut BEFORE INSERT ON hydra_eval_prelaunch
    BEGIN SELECT RAISE(ABORT, 'injected provenance failure'); END;"
  let attempt : Attempt := ⟨2, 0⟩
  let .error failure ← (reject attempt .empty .empty).toBaseIO
    | throw (IO.userError "provenance failure returned a receipt")
  ensure (failure.toString.contains "injected provenance failure") "failed before the injected cut"
  discard <| execute "DROP TRIGGER cut;"
  let .unknown ← store.reader.readPage attempt 0 1
    | throw (IO.userError "partial binding survived an interrupted prelaunch transaction")
  ensure ((← reject attempt .empty .empty) == .created) "retry could not claim rolled back attempt"
  inspect store attempt .empty #[] (some .empty)

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLITE DATABASE")
  let sqlite := System.FilePath.mk sqlite
  let database := System.FilePath.mk database
  let store ← SQLiteJournal.openJournal sqlite database
  let reject := SQLiteJournal.prelaunch sqlite database
  rollback sqlite database store reject
  ordinaryFirst store reject
  prelaunchFirst sqlite database
  competingRejections store reject
  for index in [:8] do race store reject ⟨3, index.toUInt64⟩
  IO.println "SQLite prelaunch rollback, exact replay, ordinary provenance and concurrent begin passed"
