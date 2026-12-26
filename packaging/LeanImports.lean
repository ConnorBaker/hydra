import Lean
import Lake.Load.Toml

/-! Regenerate the direct imports used by Nix source filters with
`lean --run packaging/LeanImports.lean --update-imports`.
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
  | `Aesop => return some `aesop
  | `Cli => return some `Cli
  | `Qq => return some `Qq
  | `Plausible => return some `plausible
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

-- Only executable targets have a source at the root.
private def expectedGlob (root : Name) (service : Bool) : Lake.Glob :=
  if service then .one root else .submodules root

private def validKey (key : String) : Bool :=
  !key.isEmpty && key.toList.all fun c => c.isLower || c.isDigit || c == '-'

private def packageAt (root dir : FilePath) (name : Name) : IO Package := do
  let kind :: keys := dir.components | throw (IO.userError s!"unexpected package path {dir}")
  unless ((kind == "packages" && !keys.isEmpty) || (kind == "services" && keys.length == 1)) &&
      keys.all validKey && dir.toString == String.intercalate "/" (kind :: keys) do
    throw (IO.userError s!"unexpected package path {dir}")
  let service := kind == "services"
  let validName := match kind, keys, name with
    | "services", [key], .str .anonymous s => s == "hydra-" ++ key
    | "packages", _, .str .anonymous s =>
      s.startsWith "hydra-lib-" && validKey (s.dropPrefix "hydra-lib-").toString
    | _, _, _ => false
  unless validName do throw (IO.userError s!"invalid package name {name} at {dir}")
  let cfg ← load (root / dir)
  unless cfg.pkgDecl.baseName == name && cfg.pkgDecl.config.srcDir == "." do
    throw (IO.userError s!"package name or source directory mismatch at {dir}")
  let #[target] := cfg.targetDecls | throw (IO.userError s!"expected one target at {dir}")
  unless cfg.defaultTargets == #[target.name] do throw (IO.userError s!"wrong default target at {dir}")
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

private def dependencyPath (consumer provider : Package) : String :=
  let src := (FilePath.mk consumer.dir).components
  let dst := (FilePath.mk provider.dir).components
  let common := ((src.zip dst).takeWhile fun (a, b) => a == b).length
  String.intercalate "/" (List.replicate (src.length - common) ".." ++ dst.drop common)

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
      unless !provider.service && dir.toString == dependencyPath pkg provider do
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

private def planeRank : String → Except String Nat
  | "foundation" => pure 0
  | "substrates" => pure 1
  | "storage" => pure 2
  | "compute" => pure 3
  | "control" => pure 4
  | "gateways" => pure 5
  | "services" => pure 6
  | other => throw s!"unknown plane {other}"

private structure Arch where
  plane : String
  rank : Nat
  leaf : String
  isRuntime : Bool

private def classifyPackage (pkg : Package) : IO Arch := do
  let parts := pkg.dir.splitOn "/"
  if pkg.service then
    return ⟨"services", 6, "service", true⟩
  match parts with
  | ["packages", "foundation", sub] =>
    match sub with
    | "semantics" => return ⟨"foundation", 0, "semantics", false⟩
    | "proof" => return ⟨"foundation", 0, "proof", false⟩
    | _ =>
      if sub == "core" || sub.startsWith "core-" then
        return ⟨"foundation", 0, "core", true⟩
      else
        throw (IO.userError s!"{pkg.dir}: invalid foundation leaf {sub}")
  | ["packages", "control", "system-laws"] =>
    return ⟨"control", 4, "system-laws", false⟩
  | ["packages", "control", "test-support"] =>
    return ⟨"control", 4, "test-support", false⟩
  | ["packages", plane, _, leaf] =>
    let .ok r := planeRank plane | throw (IO.userError s!"{pkg.dir}: unknown plane {plane}")
    unless plane != "foundation" do throw (IO.userError s!"{pkg.dir}: invalid foundation layout")
    if leaf.startsWith "api" then return ⟨plane, r, "api", true⟩
    if leaf.startsWith "core" then return ⟨plane, r, "core", true⟩
    if leaf == "session" || leaf == "sessions" then return ⟨plane, r, "session", false⟩
    if leaf == "laws" then return ⟨plane, r, "laws", false⟩
    throw (IO.userError s!"{pkg.dir}: invalid abstract leaf {leaf}")
  | ["packages", plane, _, "implementations", tech] =>
    let .ok r := planeRank plane | throw (IO.userError s!"{pkg.dir}: unknown plane {plane}")
    unless plane != "foundation" do throw (IO.userError s!"{pkg.dir}: invalid foundation layout")
    if tech.endsWith "-laws" then return ⟨plane, r, "impl-laws", false⟩
    return ⟨plane, r, "impl", true⟩
  | _ => throw (IO.userError s!"{pkg.dir}: violates 6-plane / 7-layer layout")

private def leafAllows (srcLeaf dstLeaf : String) (dstIsFoundationCore : Bool) : Bool :=
  if dstIsFoundationCore then true
  else match srcLeaf with
  | "api" => dstLeaf == "api"
  | "core" => dstLeaf == "api" || dstLeaf == "core"
  | "semantics" => ["api", "core", "semantics"].contains dstLeaf
  | "proof" => ["api", "core", "semantics", "proof"].contains dstLeaf
  | "session" => ["api", "core", "semantics", "session"].contains dstLeaf
  | "laws" => ["api", "core", "semantics", "proof", "session", "laws"].contains dstLeaf
  | "impl" => ["api", "core", "impl"].contains dstLeaf
  | "impl-laws" =>
    ["api", "core", "semantics", "proof", "session", "laws", "impl", "impl-laws"].contains dstLeaf
  | "system-laws" => dstLeaf != "service" && dstLeaf != "test-support"
  | "test-support" => dstLeaf != "service"
  | "service" => ["api", "core", "impl"].contains dstLeaf
  | _ => false

private def checkArchitecture (key : String) (pkg : Package) (dep : Option Package) (imp : Import) : IO Unit := do
  let srcArch ← classifyPackage pkg
  match dep with
  | none =>
    if srcArch.isRuntime &&
        (imp.module.getRoot == `Cslib || imp.module.getRoot == `Aesop || imp.module.getRoot == `Qq) then
      throw (IO.userError s!"{key}: runtime package {pkg.dir} ({srcArch.leaf}) cannot import {imp.module}")
    if srcArch.isRuntime && imp.importAll &&
        (imp.module.getRoot == `Init || imp.module.getRoot == `Std || imp.module.getRoot == `Lean) then
      throw (IO.userError s!"{key}: runtime package {pkg.dir} ({srcArch.leaf}) cannot `import all` {imp.module}")
  | some dst =>
    let dstArch ← classifyPackage dst
    if pkg.name != dst.name then
      if imp.importAll && srcArch.isRuntime then
        throw (IO.userError s!"{key}: runtime package {pkg.dir} ({srcArch.leaf}) cannot `import all` cross-package {imp.module} ({dst.dir})")
      unless leafAllows srcArch.leaf dstArch.leaf (dstArch.plane == "foundation" && dstArch.leaf == "core") do
        throw (IO.userError s!"{key}: layer violation {pkg.dir} ({srcArch.leaf}) -> {dst.dir} ({dstArch.leaf})")
      if srcArch.isRuntime && dst.dir == "packages/foundation/proof" then
        throw (IO.userError s!"{key}: runtime package {pkg.dir} cannot import foundation/proof ({imp.module})")
      if srcArch.leaf != "system-laws" && dstArch.rank > srcArch.rank then
        throw (IO.userError s!"{key}: upward plane import {pkg.dir} ({srcArch.plane}) -> {dst.dir} ({dstArch.plane})")

private def workspace (root : FilePath) : IO Workspace := do
  let cfg ← load root
  let mut packages : Std.TreeMap String Package := ∅
  let mut owners : NameMap Package := ∅
  let mut targets := cfg.targetDecls.map (·.name)
  for dep in cfg.depConfigs do
    let some (.path dir _) := dep.src? | continue
    let pkg ← packageAt root dir dep.name
    if owners.contains pkg.moduleRoot then throw (IO.userError s!"duplicate root {pkg.moduleRoot}")
    if let some other := packages.values.find? fun p =>
        pkg.dir.startsWith (p.dir ++ "/") || p.dir.startsWith (pkg.dir ++ "/") then
      throw (IO.userError s!"overlapping package directories {pkg.dir} and {other.dir}")
    let _ ← classifyPackage pkg
    packages := packages.insert pkg.dir pkg
    owners := owners.insert pkg.moduleRoot pkg
    targets := targets.push (if pkg.service then pkg.name else pkg.moduleRoot)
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
        let some pkg := ws.packages.values.find? (fun p => path.startsWith (p.dir ++ "/"))
          | throw (IO.userError s!"unowned source {path}")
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
  let mut seen : Array Import := #[]
  let mut pubImports : NameSet := ∅
  let mut plainImports : NameSet := ∅
  for imp in Elab.headerToImports header do
    if seen.any (fun prev =>
        prev.module == imp.module && prev.importAll == imp.importAll &&
        prev.isExported == imp.isExported && prev.isMeta == imp.isMeta) then
      throw (IO.userError s!"{key}: duplicate import {imp.module}")
    seen := seen.push imp
    if !imp.importAll && !imp.isMeta then
      if imp.isExported then
        if plainImports.contains imp.module then
          throw (IO.userError s!"{key}: redundant import {imp.module} alongside public import")
        pubImports := pubImports.insert imp.module
      else
        if pubImports.contains imp.module then
          throw (IO.userError s!"{key}: redundant import {imp.module} alongside public import")
        plainImports := plainImports.insert imp.module
    if let some path ← localFile ws imp.module then
      let some (actual, provider) := files.get? path | throw (IO.userError s!"{key}: missing import {path}")
      unless actual == imp.module do throw (IO.userError s!"{key}: ambiguous import {path}")
      if let some pkg := owner then
        let some dep := provider | throw (IO.userError s!"{key}: reverse dependency on {path}")
        checkArchitecture key pkg (some dep) imp
        if pkg.name != dep.name then requires := requires.push dep.name
      paths := paths.push path
    else
      if let some pkg := owner then
        checkArchitecture key pkg none imp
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

private def importGraph (root : FilePath) (ws : Workspace) (files : Sources) : IO String := do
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
  return "{\n" ++ String.intercalate ",\n" lines.toList ++ "\n}\n"

-- The isolation check compares these Lake targets with actual Nix inputs.
private structure Targets where
  roots : Std.TreeMap String String
  libraries : Std.TreeMap String String
  deriving ToJson

private def targets (ws : Workspace) : IO Targets := do
  let mut roots : Std.TreeMap String String := ∅
  let mut libraries : Std.TreeMap String String := ∅
  for (_, pkg) in ws.packages do
    if pkg.service then
      roots := roots.insert (pkg.name.toString false) (modToFilePath pkg.dir pkg.moduleRoot "lean").toString
    else
      libraries := libraries.insert (pkg.name.toString false) pkg.dir
  for target in ws.root.targetDecls do
    let name := target.name.toString false
    if let some (exe : Lake.LeanExeConfig target.name) := target.config? Lake.LeanExe.configKind then
      if roots.contains name then throw (IO.userError s!"duplicate Lake executable name {name}")
      roots := roots.insert name (modToFilePath exe.srcDir exe.root "lean").toString
    if let some (lib : Lake.LeanLibConfig target.name) := target.config? Lake.LeanLib.configKind then
      if lib.srcDir == "nixos-tests" then libraries := libraries.insert name lib.srcDir.toString
  return ⟨roots, libraries⟩

private def lake (root : FilePath) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd := "lake", args, cwd := some root }
  unless (← child.wait) == 0 do throw (IO.userError s!"lake {args[0]!} failed")

private def stripLeanCommentsAndStrings (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let mut out := ""
  let mut i := 0
  let mut blockDepth := 0
  let mut inLine := false
  let mut inStr := false
  while h : i < cs.size do
    let c := cs[i]
    let next? := cs[i + 1]?
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      i := i + 1
    else if inStr then
      if c == '\\' then
        i := i + 2
      else
        if c == '"' then inStr := false
        i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else
      if c == '-' && next? == some '-' then
        inLine := true
        i := i + 2
      else if c == '/' && next? == some '-' then
        blockDepth := 1
        i := i + 2
      else if c == '"' then
        inStr := true
        i := i + 1
      else
        out := out.push c
        i := i + 1
  return out

private def lineHasTheoremDecl (line : String) : Bool :=
  let tokens := (line.replace "\t" " ").splitOn " " |>.filter (!·.isEmpty)
  let rec skipModifiers : List String → Bool
    | [] => false
    | tok :: rest =>
      if tok == "theorem" || tok == "lemma" then !rest.isEmpty
      else if tok == "public" || tok == "private" || tok == "protected" ||
              tok == "noncomputable" || tok == "meta" || tok == "unsafe" ||
              tok.startsWith "@[" || tok.endsWith "]" then
        skipModifiers rest
      else false
  skipModifiers tokens

private def checkNonEmptyLaws (root : FilePath) (ws : Workspace) (files : Sources) : IO Unit := do
  for (_, pkg) in ws.packages do
    let arch ← classifyPackage pkg
    if arch.leaf == "laws" || arch.leaf == "impl-laws" || arch.leaf == "system-laws" then
      let mut hasTheorem := false
      for (path, _, owner) in files do
        if owner.any (·.name == pkg.name) then
          let stripped := stripLeanCommentsAndStrings (← IO.FS.readFile (root / path))
          if (stripped.splitOn "\n").any lineHasTheoremDecl then
            hasTheorem := true
            break
        if hasTheorem then break
      unless hasTheorem do
        throw (IO.userError s!"hollow laws package {pkg.dir} ({pkg.name}): contains zero theorem/lemma declarations")

private def check (root : FilePath) (ws : Workspace) (files : Sources) : IO Unit := do
  -- Each local package has exactly one default target. Only the workspace
  -- root needs explicit target names because it defaults to the manual.
  let mut build := #["build"]
  for target in ws.root.targetDecls do
    build := build.push ("@/" ++ target.name.toString false)
  for (_, pkg) in ws.packages do
    build := build.push ("@" ++ pkg.name.toString false)
  -- Lake's compiler children inherit the source roots needed by Blueprint.
  lake root (#["env", "lake"] ++ build)
  checkVisibility root ws
  let built := (← targets ws).roots.values
  for (path, name, _) in files do
    let some dir := (FilePath.mk path).parent | continue
    if (dir != "nixos-tests" && !path.startsWith "lean-tests/") || built.contains path then continue
    if path == "nixos-tests/lean-denotation.lean" then
      IO.println s!"Deferred to the Linux VM check for SQLite: {path}"
    else if !(ws.root.targetDecls.any fun target =>
        (target.config? Lake.LeanLib.configKind).any fun (lib : Lake.LeanLibConfig target.name) =>
          lib.srcDir == dir && lib.isLocalModule name) then
      IO.println s!"Checking {path}"
      lake root #["lean", path, "--", "-DwarningAsError=true"]

def main (args : List String) : IO Unit := do
  let (mode, dirs) := match args with
    | flag :: rest => if flag.startsWith "--" then (flag, rest) else ("", args)
    | [] => ("", [])
  let root ← match dirs with
    | [] => IO.currentDir
    | [dir] => IO.FS.realPath dir
    | _ => throw (IO.userError "expected at most one workspace directory")
  let ws ← workspace root
  if mode == "--check-visibility" then return ← checkVisibility root ws
  let files ← sources root ws
  let graph ← importGraph root ws files
  let manifest := root / "packaging/lean-imports.json"
  match mode with
  | "" => IO.print graph
  | "--update-imports" => IO.FS.writeFile manifest graph
  | "--check-imports" | "--check" | "--targets" =>
    let current ← if ← manifest.pathExists then IO.FS.readFile manifest else pure ""
    unless current == graph do
      throw (IO.userError "Stale imports. Run lean --run packaging/LeanImports.lean --update-imports.")
    checkNonEmptyLaws root ws files
    if mode == "--check" then check root ws files
    if mode == "--targets" then IO.println (toJson (← targets ws)).compress
  | _ => throw (IO.userError s!"unknown option {mode}")
