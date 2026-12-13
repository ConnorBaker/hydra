import Lean
import Lake.Load.Toml

/-! Regenerate the direct imports used by Nix source filters with
`python3 scripts/check-lean.py --update-imports`.
Read Lake configurations and parse headers without building modules,
loading their dependencies or evaluating their commands. -/

open Lean System
open Lake (LakefileConfig)

private def load (dir : FilePath) : IO LakefileConfig := do
  let some cfg ← (Lake.loadTomlConfig {
      lakeEnv := default, wsDir := dir, relConfigFile := "lakefile.toml" }).toBaseIO
    | throw (IO.userError s!"could not load {dir}/lakefile.toml")
  unless (cfg.depConfigs.map (·.name)).allDiff do
    throw (IO.userError s!"duplicate requirement in {dir}/lakefile.toml")
  return cfg

private structure Workspace where
  root : LakefileConfig
  core : LakefileConfig
  services : Std.TreeMap String LakefileConfig

private def workspace (root : FilePath) : IO Workspace := do
  let cfg ← load root
  let mut core := none
  let mut services : Std.TreeMap String LakefileConfig := ∅
  let mut targets := cfg.targetDecls.map (·.name)
  for dep in cfg.depConfigs do
    let some (.path dir _) := dep.src? | continue
    unless dir == "lean" || dir.parent == some "services" do
      throw (IO.userError s!"unexpected local package path {dir}")
    let child ← load (root / dir)
    unless child.pkgDecl.baseName == dep.name do
      throw (IO.userError s!"package name mismatch at {dir}")
    let paths := child.depConfigs.filterMap fun req =>
      match req.src? with
      | some (.path path _) => some (req.name, path)
      | _ => none
    let required : Array (Name × FilePath) :=
      if dir == "lean" then #[] else #[(`«hydra-core», "../../lean")]
    unless paths == required do throw (IO.userError s!"invalid package dependencies at {dir}")
    let expected := if dir == "lean" then `Hydra else dep.name
    unless child.defaultTargets == #[expected] && child.targetDecls.map (·.name) == #[expected] do
      throw (IO.userError s!"expected one default target {expected} at {dir}")
    targets := targets.push expected
    if dir == "lean" then
      let some (lib : Lake.LeanLibConfig `Hydra) :=
          child.targetDeclMap.get? `Hydra |>.bind (·.config? Lake.LeanLib.configKind)
        | throw (IO.userError "expected Hydra library")
      unless dep.name == `«hydra-core» && lib.srcDir == "." do
        throw (IO.userError "expected hydra-core in lean/")
      core := some child
    else
      services := services.insert dir.toString child
  let some library := core | throw (IO.userError "missing lean package")
  unless targets.allDiff do throw (IO.userError "duplicate workspace target")
  return ⟨cfg, library, services⟩

-- Two script roots called WorkerRecovery occur in different directories,
-- so it is the source path that identifies a row.
private abbrev Sources := Std.TreeMap String Name

private def sources (root : FilePath) (ws : Workspace) : IO Sources := do
  let mut files : Sources := {("HydraDocsMain.lean", `HydraDocsMain)}
  for dir in ["lean", "nixos-tests", "lean-tests", "docs/manual"] do
    let base := root / dir
    for file in ← base.walkDir (fun p => pure (p.fileName != some ".lake")) do
      if file.extension != some "lean" then continue
      let path := (file.toString.dropPrefix (base.toString ++ "/")).toString
      files := files.insert (dir ++ "/" ++ path) (← moduleNameOfFileName file (some base))
  for target in ws.root.targetDecls do
    if let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind then
      files := files.insert (modToFilePath exe.srcDir exe.root "lean").toString exe.root
  for (dir, cfg) in ws.services do
    for target in cfg.targetDecls do
      let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind
        | throw (IO.userError s!"expected executable at {dir}")
      -- A service must not take a module prefix already owned by another package.
      unless exe.srcDir == "." && !files.values.any (·.getRoot == exe.root.getRoot) do
        throw (IO.userError s!"expected a unique executable root at {dir}")
      files := files.insert (modToFilePath dir exe.root "lean").toString exe.root
  for file in ← (root / "services").walkDir (fun p => pure (p.fileName != some ".lake")) do
    let path := (file.toString.dropPrefix (root.toString ++ "/")).toString
    if file.fileName == some "lakefile.toml" then
      unless ws.services.contains (path.dropSuffix "/lakefile.toml").toString do
        throw (IO.userError s!"undeclared service package {path}")
    if file.extension == some "lean" && !files.contains path then
      throw (IO.userError s!"undeclared service source {path}")
  return files

-- A missing local module must not appear to come from an external package.
private def localFile (ws : Workspace) (name : Name) : IO (Option String) := do
  let mut path := none
  for cfg in [ws.root, ws.core] do
    for target in cfg.targetDecls do
      if let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind then
        if lib.isLocalModule name then
          if path.isSome then throw (IO.userError s!"ambiguous local module {name}")
          let dir : FilePath := if cfg.pkgDecl.baseName == ws.core.pkgDecl.baseName then "lean" else lib.srcDir
          path := some (modToFilePath dir name "lean").toString
  return path

-- The flat Nix build must not let one component borrow another's direct
-- dependencies. Extend this ownership table when adding library families.
private def externalPackage (module : Name) : IO (Option Name) := do
  match module.getRoot with
  | `Init | `Std | `Lean | `Lake => return none
  | `Mathlib => return some `mathlib
  | `Cslib => return some `cslib
  | `Batteries => return some `batteries
  | `Vir => return some `lean_vir
  | `Proto | `Grpc | `H2 | `Hpack | `Bytes => return some `«lean-grpc»
  | _ => throw (IO.userError s!"unknown external import {module} in local package")

private def row (root : FilePath) (ws : Workspace) (files : Sources) (services : NameSet)
    (key : String) (name : Name) : IO String := do
  let text ← IO.FS.readFile (root / key)
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext text key)
  if messages.hasErrors then
    let lines ← messages.toList.mapM fun msg => msg.toString
    throw (IO.userError (String.join lines))
  let owner := if key.startsWith "lean/" then some ws.core else
    ws.services.toList.findSome? fun (dir, cfg) => if key.startsWith (dir ++ "/") then some cfg else none
  let mut paths := #[]
  let mut external := #[]
  for imp in Elab.headerToImports header do
    if services.contains imp.module.getRoot then
      throw (IO.userError s!"{key}: cannot import service entry point {imp.module}")
    if let some path ← localFile ws imp.module then
      unless files.get? path == some imp.module do
        throw (IO.userError s!"{key}: missing local import {imp.module} at {path}")
      if owner.isSome && !path.startsWith "lean/" then
        throw (IO.userError s!"{key}: reverse dependency on {path}")
      paths := paths.push path
    else
      if let some cfg := owner then
        if let some pkg ← externalPackage imp.module then
          unless cfg.depConfigs.any (·.name == pkg) do
            throw (IO.userError s!"{key}: {imp.module} requires a direct dependency on {pkg}")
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
  let ws ← workspace root
  let files ← sources root ws
  let services := files.foldl (init := (∅ : NameSet)) fun names key name =>
    if key.startsWith "services/" then names.insert name.getRoot else names
  let lines ← files.toList.mapM fun (key, name) => row root ws files services key name
  IO.println ("{\n" ++ String.intercalate ",\n" lines ++ "\n}")
