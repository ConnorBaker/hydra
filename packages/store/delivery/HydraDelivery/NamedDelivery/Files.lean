module

public import Lean.Data.Json

/-! Delivery orders and sender state use the same protected filesystem
convention. The operator reserves the companion .new and .lock paths
and provides atomic same-directory rename. -/

namespace Hydra.Controller.NamedDelivery.Command

open Lean

/-- Read a delivery document without silently dropping extra fields. -/
public def readExact [FromJson α] [ToJson α] (path : System.FilePath) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let value : α ← IO.ofExcept (fromJson? json)
  unless json == toJson value do throw (IO.userError "unexpected named delivery fields")
  return value

/-- Missing is distinct from an inaccessible path or a symlink. -/
public def regular (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return false
  | .error error => throw error
  | .ok info =>
    unless info.type == .file do throw (IO.userError "expected a regular named delivery file")
    return true

/-- Publish a complete JSON value by same-directory rename under the caller’s lock. -/
public def save [ToJson α] (path : System.FilePath) (value : α) : IO Unit := do
  let staging := System.FilePath.mk (path.toString ++ ".new")
  discard <| regular staging
  IO.FS.withFile staging .write fun file => do
    file.putStr (toJson value).compress
    file.flush
  IO.FS.rename staging path

/-- Cooperating local writers reserve one companion lock per protected file. -/
public def withLock (path : System.FilePath) (action : IO α) : IO α := do
  let lock := System.FilePath.mk (path.toString ++ ".lock")
  discard <| regular lock
  IO.FS.withFile lock .append fun handle => do
    unless ← handle.tryLock do throw (IO.userError "named delivery is in progress")
    try
      action
    finally handle.unlock

end Hydra.Controller.NamedDelivery.Command
