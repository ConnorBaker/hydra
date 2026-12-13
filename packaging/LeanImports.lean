import Lean
import Lake.Load.Toml

/-! Regenerate the direct imports used by Nix source filters with
`python3 scripts/check-lean.py --update-imports`.
Read Lake configurations and parse headers without building modules,
loading their dependencies or evaluating their commands. After a Lake
build, `--check-visibility` reads the resulting .ilean files. -/

open Lean System
open Lake (LakefileConfig)

private def load (dir : FilePath) : IO LakefileConfig := do
  let some cfg ← (Lake.loadTomlConfig {
      lakeEnv := default, wsDir := dir, relConfigFile := "lakefile.toml" }).toBaseIO
    | throw (IO.userError s!"could not load {dir}/lakefile.toml")
  unless (cfg.depConfigs.map (·.name)).allDiff do
    throw (IO.userError s!"duplicate requirement in {dir}/lakefile.toml")
  return cfg

-- A flattened search path would allow these dependencies to be borrowed
-- transitively. Check ownership against each package's own requirements.
private def externalPackage (module : Name) : IO (Option Name) := do
  match module.getRoot with
  | `Init | `Std | `Lean | `Lake => return none
  | `Mathlib => return some `mathlib
  | `Cslib => return some `cslib
  | `Batteries => return some `batteries
  | `Vir => return some `lean_vir
  | `Proto | `Grpc | `H2 | `Hpack | `Bytes => return some `«lean-grpc»
  | _ => throw (IO.userError s!"unknown external import {module} in local package")

private structure Package where
  name : Name
  dir : String
  moduleRoot : Name
  service : Bool
  deps : Array Lake.Dependency

private structure Workspace where
  root : LakefileConfig
  packages : Std.TreeMap String Package
  owners : NameMap Package

-- Only the umbrella and executable targets have a source at the root.
private def expectedGlob (root : Name) (service : Bool) : Lake.Glob :=
  if service || root == `Hydra then .one root else .submodules root

private def packageAt (root dir : FilePath) (name : Name) : IO Package := do
  let [kind, key] := dir.components | throw (IO.userError s!"unexpected package path {dir}")
  unless ["packages", "services"].contains kind && ![".", "..", ""].contains key &&
      dir.toString == kind ++ "/" ++ key do throw (IO.userError s!"unexpected package path {dir}")
  let cfg ← load (root / dir)
  unless cfg.pkgDecl.baseName == name && cfg.pkgDecl.config.srcDir == "." do
    throw (IO.userError s!"package name or source directory mismatch at {dir}")
  let #[target] := cfg.targetDecls | throw (IO.userError s!"expected one target at {dir}")
  unless cfg.defaultTargets == #[target.name] do throw (IO.userError s!"wrong default target at {dir}")
  let service := kind == "services"
  let moduleRoot ← if service then do
    let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind
      | throw (IO.userError s!"expected an executable at {dir}")
    unless exe.srcDir == "." && target.name == name do throw (IO.userError s!"wrong executable at {dir}")
    pure exe.root
  else do
    let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind
      | throw (IO.userError s!"expected a library at {dir}")
    let expected := expectedGlob target.name service
    unless lib.srcDir == "." && lib.roots == #[target.name] && lib.globs == #[expected] do
      throw (IO.userError s!"expected one owned library root at {dir}")
    pure target.name
  unless moduleRoot.isAtomic && moduleRoot.toString.startsWith "Hydra" do
    throw (IO.userError s!"invalid module root {moduleRoot} at {dir}")
  return ⟨name, dir.toString, moduleRoot, service, cfg.depConfigs⟩

private def checkDependencies (packages : Std.TreeMap String Package) : IO Unit := do
  let mut remaining : Array (Name × Array Name) := #[]
  for (_, pkg) in packages do
    let mut deps := #[]
    for dep in pkg.deps do
      let provider := packages.values.find? (·.name == dep.name)
      let some (.path dir _) := dep.src? | do
        if provider.isSome then throw (IO.userError s!"{pkg.dir}: {dep.name} requires a local path")
        continue
      let some provider := provider | throw (IO.userError s!"{pkg.dir}: undeclared package {dep.name}")
      let base := if pkg.service then "../../packages/" else "../"
      unless !provider.service && dir.toString == base ++ (provider.dir.dropPrefix "packages/").toString do
        throw (IO.userError s!"{pkg.dir}: wrong path {dir} for {dep.name}")
      deps := deps.push dep.name
    remaining := remaining.push (pkg.name, deps)
  -- Even an acyclic module graph can give a cycle between packages.
  for _ in [:remaining.size] do
    if remaining.isEmpty then break
    let next := remaining.filter fun (_, deps) => deps.any fun dep => remaining.any (·.1 == dep)
    if next.size == remaining.size then
      throw (IO.userError s!"package dependency cycle among {remaining.map Prod.fst}")
    remaining := next

private def workspace (root : FilePath) : IO Workspace := do
  let cfg ← load root
  let mut packages : Std.TreeMap String Package := ∅
  let mut owners : NameMap Package := ∅
  let mut targets := cfg.targetDecls.map (·.name)
  for dep in cfg.depConfigs do
    let some (.path dir _) := dep.src? | continue
    let pkg ← packageAt root dir dep.name
    if owners.contains pkg.moduleRoot then throw (IO.userError s!"duplicate root {pkg.moduleRoot}")
    packages := packages.insert pkg.dir pkg
    owners := owners.insert pkg.moduleRoot pkg
    targets := targets.push (if pkg.service then pkg.name else pkg.moduleRoot)
  unless (owners.find? `Hydra).any (·.dir == "packages/umbrella") do
    throw (IO.userError "expected the Hydra umbrella package")
  unless targets.allDiff do throw (IO.userError "duplicate workspace target")
  checkDependencies packages
  return ⟨cfg, packages, owners⟩

-- Two script roots called WorkerRecovery occur in different directories,
-- so it is the source path that identifies a row.
private abbrev Sources := Std.TreeMap String (Name × Option Package)

private def sources (root : FilePath) (ws : Workspace) : IO Sources := do
  let mut files : Sources := {("HydraDocsMain.lean", (`HydraDocsMain, none))}
  for dir in ["nixos-tests", "lean-tests", "docs/manual", "packages", "services"] do
    let base := root / dir
    for file in ← base.walkDir (fun p => pure (p.fileName != some ".lake")) do
      let path := (file.toString.dropPrefix (root.toString ++ "/")).toString
      let mut owner := none
      if dir == "packages" || dir == "services" then
        if file.fileName == some "lakefile.toml" &&
            !ws.packages.contains (path.dropSuffix "/lakefile.toml").toString then
          throw (IO.userError s!"undeclared local package {path}")
        if file.extension != some "lean" then continue
        let _ :: key :: _ := (FilePath.mk path).components | throw (IO.userError s!"unexpected source {path}")
        let some pkg := ws.packages.get? (dir ++ "/" ++ key) | throw (IO.userError s!"unowned source {path}")
        owner := some pkg
      if file.extension != some "lean" then continue
      let name ← moduleNameOfFileName file (some (owner.elim base fun p => root / p.dir))
      if let some pkg := owner then
        for target in ws.root.targetDecls do
          if let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind then
            if lib.isLocalModule name then
              throw (IO.userError s!"{name} overlaps {target.name}")
        unless (expectedGlob pkg.moduleRoot pkg.service).matches name &&
            (modToFilePath pkg.dir name "lean").toString == path do
          throw (IO.userError s!"{path} is outside {pkg.moduleRoot}")
      files := files.insert path (name, owner)
  for target in ws.root.targetDecls do
    if let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind then
      files := files.insert (modToFilePath exe.srcDir exe.root "lean").toString (exe.root, none)
  for (path, name, pkg) in files do
    if pkg.isNone && ws.owners.contains name.getRoot then
      throw (IO.userError s!"{path} shadows a local package")
  return files

-- Do not silently classify a missing local module as an external import.
private def localFile (ws : Workspace) (name : Name) : IO (Option String) := do
  if let some pkg := ws.owners.find? name.getRoot then
    if pkg.service then throw (IO.userError s!"cannot import service entry point {name}")
    return some (modToFilePath pkg.dir name "lean").toString
  for target in ws.root.targetDecls do
    if let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind then
      if lib.isLocalModule name then return some (modToFilePath lib.srcDir name "lean").toString
  if name.getRoot.toString.startsWith "Hydra" then throw (IO.userError s!"unowned module {name}")
  return none

private def row (root : FilePath) (ws : Workspace) (files : Sources)
    (key : String) (name : Name) (owner : Option Package) : IO (String × Array Name) := do
  let text ← IO.FS.readFile (root / key)
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext text key)
  if messages.hasErrors then
    let lines ← messages.toList.mapM fun msg => msg.toString
    throw (IO.userError (String.join lines))
  let mut paths := #[]
  let mut external := #[]
  let mut requires := #[]
  for imp in Elab.headerToImports header do
    if let some path ← localFile ws imp.module then
      let some (actual, provider) := files.get? path | throw (IO.userError s!"{key}: missing import {path}")
      unless actual == imp.module do throw (IO.userError s!"{key}: ambiguous import {path}")
      if let some pkg := owner then
        let some dep := provider | throw (IO.userError s!"{key}: reverse dependency on {path}")
        if dep.moduleRoot == `Hydra then
          throw (IO.userError s!"{key}: the Hydra umbrella adds unrelated dependencies. Import specific library modules.")
        if pkg.name != dep.name then requires := requires.push dep.name
      paths := paths.push path
    else
      if owner.isSome then
        if let some dep ← externalPackage imp.module then requires := requires.push dep
      external := external.push imp.module.toString
  let sorted := fun xs : Array String => toJson (xs.toList.eraseDups.mergeSort)
  let value := Json.mkObj [("module", toJson name.toString), ("local", sorted paths),
    ("external", sorted external)]
  return ("  " ++ (toJson key).compress ++ ":" ++ value.compress, requires)

-- Batteries records the names opened by explicit open/export private
-- commands in Lean's reference index, even when the aliases are unused.
-- Check indexed command-level references across local package boundaries
-- in the service closure. This excludes references inside declarations
-- (including uses through import all) and generated names without locations.
private def checkVisibility (root : FilePath) (ws : Workspace) : IO Unit := do
  let mut todo := (ws.packages.values.filter (·.service)).map (·.moduleRoot)
  let mut seen : NameSet := ∅
  let mut errors := #[]
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some pkg := ws.owners.find? name.getRoot | continue
    let path := modToFilePath (root / pkg.dir / ".lake/build/lib/lean") name "ilean"
    let refs ← Server.Ilean.load path
    unless refs.module == name do throw (IO.userError s!"wrong module in {path}")
    for imp in refs.directImports do
      todo := imp.module.toName :: todo
    for (key, info) in refs.references do
      let .const provider decl := key | continue
      let some dep := ws.owners.find? provider.toName.getRoot | continue
      if pkg.name == dep.name || !isPrivateName decl.toName then continue
      if let some pos := info.usages.find? (·.parentDecl.isEmpty) then
        let src := modToFilePath pkg.dir name "lean"
        let loc := s!"{src}:{pos.startPosLine + 1}:{pos.startPosCharacter + 1}"
        errors := errors.push s!"{loc}: command references private {decl} from {dep.name}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors.toList))

def main (args : List String) : IO Unit := do
  let visibility := args.head? == some "--check-visibility"
  let root ← match (if visibility then args.drop 1 else args) with
    | [] => IO.currentDir
    | [dir] => IO.FS.realPath dir
    | _ => throw (IO.userError "usage: lean --run packaging/LeanImports.lean [--check-visibility] [root]")
  let ws ← workspace root
  if visibility then return ← checkVisibility root ws
  let files ← sources root ws
  let mut used : NameMap (Array Name) := ∅
  let mut lines := #[]
  for (key, name, owner) in files do
    let (line, requires) ← row root ws files key name owner
    lines := lines.push line
    if let some pkg := owner then
      let mut deps := (used.find? pkg.name).getD #[]
      for dep in requires do
        unless pkg.deps.any (·.name == dep) do
          throw (IO.userError s!"{key} requires a direct dependency on {dep}")
        if !deps.contains dep then deps := deps.push dep
      used := used.insert pkg.name deps
  for (_, pkg) in ws.packages do
    let some deps := used.find? pkg.name | throw (IO.userError s!"empty package {pkg.dir}")
    for dep in pkg.deps do
      unless deps.contains dep.name do throw (IO.userError s!"{pkg.dir}: unused dependency {dep.name}")
  IO.println ("{\n" ++ String.intercalate ",\n" lines.toList ++ "\n}")
