import Hydra.Evaluator.SQLiteJournal
import Hydra.Evaluator.JournalAuthority.SQLite

open Hydra.Evaluator Hydra.Evaluator.Journal

private def denied {α : Type} (op : IO α) : IO Unit := do
  let .error cause ← op.toBaseIO | throw (IO.userError "wrong journal accepted")
  unless cause.toString.contains "journal_authority_mismatch" do throw cause

-- Force dirty pages to disk before killing the writer with its transaction open.
private def interrupt (sqlite database : System.FilePath) : IO Unit := do
  let writer ← IO.Process.spawn {
    cmd := sqlite.toString, args := #["-batch", "-bail", "-ifexists", database.toString]
    stdin := .piped, stdout := .piped }
  try
    writer.stdin.putStr "PRAGMA cache_size=1;
      BEGIN IMMEDIATE;
      INSERT INTO hydra_eval_attempts(invocation,number,source) VALUES ('7','1',randomblob(1000000));
      SELECT 'ready';\n"
    writer.stdin.flush
    unless (← writer.stdout.getLine).trimAscii == "ready".toSlice do
      throw (IO.userError "writer failed before interruption")
  finally
    writer.kill
    discard writer.wait

private def rollback (sqlite path : System.FilePath) (id : JournalAuthority.Id) : IO Unit := do
  let handle ← SQLiteJournal.openProtected sqlite path id
  let observe ← SQLiteJournal.openReader sqlite path id
  let a : Attempt := ⟨7, 0⟩
  let .created ← handle.store.begin a "source".toUTF8 | throw (IO.userError "begin failed")
  let .appended ← handle.store.append a 0 "actual".toUTF8 | throw (IO.userError "append failed")
  interrupt sqlite path
  if (← (observe.reader.readPage ⟨7, 1⟩ 0 1).toBaseIO).isOk then
    throw (IO.userError "read-only repair recovered a hot journal")
  let .unknown ← handle.store.reader.readPage ⟨7, 1⟩ 0 1 | throw (IO.userError "uncommitted row")
  let .page page ← observe.reader.readPage a 0 1 | throw (IO.userError "missing row")
  unless page.reports.map (·.report) == #["actual".toUTF8] do throw (IO.userError "lost commit")
  interrupt sqlite path
  let .chunk c ← handle.reportChunks a 0 0 16 100 | throw (IO.userError "missing chunk")
  unless c.bytes == "actual".toUTF8 do throw (IO.userError "wrong chunk")
  interrupt sqlite path
  discard <| SQLiteJournal.openProtected sqlite path id
  let .unknown ← observe.reader.readPage ⟨7, 1⟩ 0 1 | throw (IO.userError "restart missed rollback")

def main (args : List String) : IO Unit := do
  let [sqlite, directory] := args | throw (IO.userError "expected SQLITE DIRECTORY")
  let dir : System.FilePath := ⟨directory⟩
  IO.FS.createDirAll dir
  let first := dir / "first"
  let second := dir / "second"
  let one ← JournalAuthority.SQLite.provision sqlite first
  let two ← JournalAuthority.SQLite.provision sqlite second
  rollback sqlite first one
  denied (SQLiteJournal.openJournal sqlite first)
  denied (SQLiteJournal.openProtected sqlite first two)
  let handle ← SQLiteJournal.openProtected sqlite first one
  let repair ← SQLiteJournal.openReader sqlite first one
  let other ← SQLiteJournal.openProtected sqlite second two
  let a : Attempt := ⟨7, 0⟩
  let .created ← other.store.begin a .empty | throw (IO.userError "begin failed")
  IO.FS.rename second first
  denied (handle.store.begin ⟨9, 9⟩ .empty)
  denied (handle.store.append a 0 .empty)
  denied (handle.store.seal a ⟨0, .empty⟩)
  denied (handle.store.reader.readPage a 0 1)
  denied (repair.reader.readPage a 0 1)
  denied (handle.reportChunks a 0 0 1 8)
  denied (handle.prelaunch ⟨8, 1⟩ .empty .empty)
  let live := (← SQLiteJournal.openProtected sqlite first two).store
  let .unknown ← live.reader.readPage ⟨9, 9⟩ 0 1 | throw (IO.userError "stray begin")
  let .unknown ← live.reader.readPage ⟨8, 1⟩ 0 1 | throw (IO.userError "stray prelaunch")
  let .page page ← live.reader.readPage a 0 1 | throw (IO.userError "missing original")
  unless page.terminal.isNone && page.reports.isEmpty do throw (IO.userError "altered original")
