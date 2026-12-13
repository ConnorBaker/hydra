import Lean
import Lake.Load.Toml

/-! Regenerate the direct imports used by Nix source filters with
`python3 scripts/check-lean.py --update-imports`.
The tool reads Lake's configuration and parses headers without building
the modules, loading their dependencies or evaluating their commands. -/

open Lean System

private abbrev Sources := Std.TreeMap String Name

-- Tests are script roots. Two scripts called WorkerRecovery occur in
-- different directories, so it is the source path that identifies a row.
private def sources (root : FilePath) (cfg : Lake.LakefileConfig) : IO Sources := do
  let mut files : Sources := ∅
  for dir in ["lean", "nixos-tests", "lean-tests", "docs/manual"] do
    let base := root / dir
    for file in ← base.walkDir do
      if file.extension != some "lean" then continue
      let path := (file.toString.dropPrefix (base.toString ++ "/")).toString
      files := files.insert (dir ++ "/" ++ path) (← moduleNameOfFileName file (some base))
  for target in cfg.targetDecls do
    if let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind then
      let path := modToFilePath exe.srcDir exe.root "lean"
      files := files.insert path.toString exe.root
  return files.insert "HydraDocsMain.lean" `HydraDocsMain

-- Resolve imports through declared libraries. A missing Hydra source
-- must not turn into an apparent dependency on an external package.
private def localFile (cfg : Lake.LakefileConfig) (name : Name) : IO (Option String) := do
  let mut path := none
  for target in cfg.targetDecls do
    if let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind then
      if lib.isLocalModule name then
        if path.isSome then throw (IO.userError s!"ambiguous local module {name}")
        path := some (modToFilePath lib.srcDir name "lean").toString
  return path

private def row (root : FilePath) (cfg : Lake.LakefileConfig) (files : Sources)
    (key : String) (name : Name) : IO String := do
  let text ← IO.FS.readFile (root / key)
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext text key)
  if messages.hasErrors then
    let lines ← messages.toList.mapM fun msg => msg.toString
    throw (IO.userError (String.join lines))
  let mut paths := #[]
  let mut external := #[]
  for imp in Elab.headerToImports header do
    if let some path ← localFile cfg imp.module then
      unless files.get? path == some imp.module do
        throw (IO.userError s!"{key}: missing local import {imp.module} at {path}")
      paths := paths.push path
    else
      external := external.push imp.module.toString
  let sorted := fun xs : Array String => toJson (xs.toList.eraseDups.mergeSort)
  let value := Json.mkObj [("module", toJson name.toString), ("local", sorted paths),
    ("external", sorted external)]
  return "  " ++ (toJson key).compress ++ ":" ++ value.compress

def main (args : List String) : IO Unit := do
  let root ← match args with
    | [] => IO.currentDir
    | [dir] => IO.FS.realPath dir
    | _ => throw (IO.userError "usage: lean --run packaging/LeanImports.lean [root]")
  let some cfg ← (Lake.loadTomlConfig {
      lakeEnv := default, wsDir := root, relConfigFile := "lakefile.toml" }).toBaseIO
    | throw (IO.userError "could not load lakefile.toml")
  let files ← sources root cfg
  let lines ← files.toList.mapM fun (key, name) => row root cfg files key name
  IO.println ("{\n" ++ String.intercalate ",\n" lines ++ "\n}")
