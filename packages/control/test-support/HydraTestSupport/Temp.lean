module

/-! Temporary directory and database lifecycle helpers for standalone Hydra Lean tests. -/

public section

namespace Hydra.TestSupport

/-- Remove `path` if it exists, ignoring cleanup errors. -/
def removeIfExists (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then
    try IO.FS.removeFile path catch _ => pure ()

/-- Run `action` with a fresh temporary directory under `TMPDIR` (or the OS temp directory if unset),
removing it on exit. -/
def withTempDir {α : Type} (action : System.FilePath → IO α) : IO α :=
  IO.FS.withTempDir action

/-- Run `action` with a fresh SQLite database file inside a temporary directory,
removing sidecar files (`-journal`, `-wal`, `-shm`) and the directory on exit. -/
def withTempDb {α : Type} (action : System.FilePath → IO α) (name : String := "test.sqlite") :
    IO α :=
  IO.FS.withTempDir fun dir => do
    let db := dir / name
    try
      action db
    finally
      for suffix in ["", "-journal", "-wal", "-shm"] do
        removeIfExists ⟨db.toString ++ suffix⟩

end Hydra.TestSupport
