module

/-! Filesystem helpers for absence checks, regular-file guards, advisory file
locks, atomic rename writes, and create-once hard-link publication. JSON-free. -/

namespace Hydra.Fs

/-- Return `none` when `action` fails with `noFileOrDirectory`, rethrowing all
other I/O errors unchanged. -/
public def absentOr {α : Type} (action : IO α) : IO (Option α) := do
  try return some (← action)
  catch error =>
    match error with
    | .noFileOrDirectory .. => return none
    | _ => throw error

/-- Return `true` if `path` exists as a regular file (never following symlinks),
`false` if absent, and throw `errorMessage` for symlinks or non-regular entries. -/
public def regularFile? (path : System.FilePath)
    (errorMessage : String := "expected a regular file") : IO Bool := do
  let some info ← absentOr path.symlinkMetadata | return false
  unless info.type == .file do
    throw (IO.userError errorMessage)
  return true

/-- Run `action` while holding an advisory lock on `path`.
When `blocking` is `false`, throws `busyMessage` immediately if the lock is held. -/
public def withFileLock {α : Type} (path : System.FilePath) (action : IO α)
    (exclusive : Bool := true) (blocking : Bool := true)
    (busyMessage : String := "file lock is already held")
    (validateLock : System.FilePath → IO Unit := fun _ => pure ()) : IO α := do
  validateLock path
  IO.FS.withFile path .append fun handle => do
    if blocking then
      handle.lock exclusive
    else
      unless ← handle.tryLock exclusive do
        throw (IO.userError busyMessage)
    try
      action
    finally
      handle.unlock

/-- Stage raw bytes at `staging` (flushing before rename) and atomically rename
into place at `path`. Runs `validateStaging` before opening the staging file. -/
public def writeAtomicBytes (path : System.FilePath) (contents : ByteArray)
    (staging : System.FilePath := System.FilePath.mk (path.toString ++ ".new"))
    (validateStaging : System.FilePath → IO Unit := fun _ => pure ())
    (mode : IO.FS.Mode := .write) : IO Unit := do
  validateStaging staging
  IO.FS.withFile staging mode fun file => do
    file.write contents
    file.flush
  IO.FS.rename staging path

/-- Stage UTF-8 text at `staging` (flushing before rename) and atomically rename
into place at `path`. Runs `validateStaging` before opening the staging file. -/
public def writeAtomic (path : System.FilePath) (contents : String)
    (staging : System.FilePath := System.FilePath.mk (path.toString ++ ".new"))
    (validateStaging : System.FilePath → IO Unit := fun _ => pure ())
    (mode : IO.FS.Mode := .write) : IO Unit := do
  validateStaging staging
  IO.FS.withFile staging mode fun file => do
    file.putStr contents
    file.flush
  IO.FS.rename staging path

/-- Create `staging` exclusively (`writeNew`), write and flush `contents`,
hard-link it into `target` so an existing destination is never overwritten, and
always remove `staging` on exit.

Returns `true` if this call published `target`, or `false` if `target` already
existed and `onExists` completed without throwing. -/
public def publishOnce (staging target : System.FilePath) (contents : ByteArray)
    (validateStaging : System.FilePath → IO Unit := fun _ => pure ())
    (onExists : System.FilePath → IO Unit := fun _ => pure ()) : IO Bool := do
  validateStaging staging
  let handle ← IO.FS.Handle.mk staging .writeNew
  try
    handle.write contents
    handle.flush
    let published ←
      try
        IO.FS.hardLink staging target
        pure true
      catch error =>
        match error with
        | .alreadyExists .. =>
          onExists target
          pure false
        | _ => throw error
    return published
  finally
    discard <| (IO.FS.removeFile staging).toBaseIO

end Hydra.Fs