module

public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNix.Nix

/-!
A fresh directory under the protected execution authority belongs to one
admission. Nix installs its own indirect root there as part of the build.
After the build joins, only handover to verified durable retention may
remove that root. The directory remains reserved even after release.
-/

namespace Hydra.Agent.NixExecutionBoundary.OutputRoot

private def location (directory : System.FilePath) (identity : Recovery.ExecutionIdentity) :
    IO System.FilePath := do
  let boundary ← ExecutionBoundary.Boundary.reopen directory
  let parts := identity.occurrence.splitOn "-"
  unless boundary.name == identity.boundary && parts.length == 3 &&
      parts.all (fun p => p.toNat?.any (fun n => toString n == p)) do
    throw (IO.userError "invalid output root occurrence or execution boundary")
  let parent ← IO.FS.realPath directory
  if parent.toString.contains '\n' || parent.toString.contains '\r' then
    throw (IO.userError "invalid output root directory")
  return parent / s!"output-{identity.occurrence}"

/-- Reserve once, after the admission decision. The returned path is the
base given to Nix, before its output name suffix. -/
public def reserve (directory : System.FilePath) (identity : Recovery.ExecutionIdentity) :
    IO System.FilePath := do
  let parent ← location directory identity
  IO.FS.createDir parent
  return parent / "result"

private def link (directory : System.FilePath) (identity : Recovery.ExecutionIdentity)
    (output : String) : IO System.FilePath := do
  let parent ← location directory identity
  let .dir := (← parent.symlinkMetadata).type
    | throw (IO.userError "expected a reserved output root directory")
  unless !output.isEmpty && output.toList.all (fun c =>
      c.isAlphanum || "+-._?=".contains c) do
    throw (IO.userError "invalid output root name")
  return parent / (if output == "out" then "result" else "result-" ++ output)

private def isLink (file : System.FilePath) : IO Bool := do
  try
    let .symlink := (← file.symlinkMetadata).type
      | throw (IO.userError "unexpected file at managed output root")
    return true
  catch error =>
    match error with
    | .noFileOrDirectory .. => return false
    | _ => throw error

/-- Observe this exact registration. A missing link can also mean that a
concurrent handover already removed it. A different target is an error. -/
public def present (directory : System.FilePath) (identity : Recovery.ExecutionIdentity)
    (output path : String) (client : Store.Nix.Client) : IO Bool := do
  let file ← link directory identity output
  unless ← isLink file do return false
  unless client.executable.isAbsolute && (System.FilePath.mk path).isAbsolute &&
      !path.contains '\n' && !path.contains '\r' && !path.contains '\x00' do
    throw (IO.userError "invalid output root query")
  let result ← IO.Process.output {
    cmd := client.executable.toString
    args := #["--store", client.store, "--query", "--roots", "--", path] }
  unless result.exitCode == 0 do throw (IO.userError "managed output root lookup failed")
  if (result.stdout.splitOn "\n").contains s!"{file} -> {path}" then return true
  if ← isLink file then throw (IO.userError "managed output root registration mismatch")
  return false

/-- A protected success requires the exact selected path as a registered root. -/
public def check (directory : System.FilePath) (identity : Recovery.ExecutionIdentity)
    (output path : String) (client : Store.Nix.Client) : IO Unit := do
  unless ← present directory identity output path client do
    throw (IO.userError "managed output root missing")

/-- Called only after a checked joined result and verified successor root.
The protected occurrence cannot be launched again. Concurrent removals of
this same link are harmless. -/
public def release (directory : System.FilePath) (identity : Recovery.ExecutionIdentity)
    (output path : String) (client : Store.Nix.Client) : IO Unit := do
  if ← present directory identity output path client then
    let file ← link directory identity output
    try IO.FS.removeFile file
    catch error =>
      match error with
      | .noFileOrDirectory .. => pure ()
      | _ => throw error

end Hydra.Agent.NixExecutionBoundary.OutputRoot
