module

public import Lean.Data.Json
public import Init.System.IO

/-! An opt-in context for raw, immutable Iets input. The launch descriptor
commits to the local Nix verification tool and expected store contents. The
worker checks them before spawning with a fixed client configuration. -/

namespace Hydra.Evaluator.IetsContext

open Lean

/-- Verify the source and evaluator with the deployment's pinned Nix tool. -/
public structure Contract where
  /-- Absolute pinned `nix-store` path in the local Nix store. -/
  nixStore : String
  /-- The expected `nix-store --query --hash` of the source store root. -/
  sourceNarHash : String
  /-- The expected `nix-store --query --hash` of the evaluator package root. -/
  evaluatorNarHash : String
  deriving FromJson, ToJson

private def contextNamespace : String := "hydra.iets.verified-raw."

private def marker : String := contextNamespace ++ "v1:"

/-- The exact launch context recorded in the attributed v2 descriptor. -/
public def Contract.context (contract : Contract) : ByteArray :=
  (marker ++ (toJson contract).compress).toUTF8

/-- The v2 snapshot names the NAR expected at the source root. -/
public def Contract.snapshot (contract : Contract) : ByteArray :=
  contract.sourceNarHash.toUTF8

/-- Fixed caller options for the controlled self-contained traversal. -/
public def rawArgs : Array String := #["--force-recurse", "--eval-store", "daemon", "--workers", "1"]

private def storeRoot (path : String) : Option String := do
  let "" :: "nix" :: "store" :: root :: rest := path.splitOn "/" | none
  let hash := root.toList.take 32
  if root.length > 33 && root.toList[32]? == some '-' &&
      hash.all ("0123456789abcdfghijklmnpqrsvwxyz".contains ·) &&
      !(path.contains '#' || path.contains '?' || path.contains '%') &&
      rest.all (fun segment => !segment.isEmpty && segment != "." && segment != "..") then
    some ("/nix/store/" ++ root)
  else none

private structure GeometryDescriptor where
  version : Nat
  chunk : Nat
  count : Nat
  depth : Nat
  deriving FromJson

private structure BranchInventoryVersion where
  version : Nat
  deriving FromJson

private def bytesOf (descriptor : Json) (key : String) : Except String ByteArray := do
  let bytes ← descriptor.getObjValAs? (Array Nat) key
  unless bytes.all (· < 256) do throw "invalid byte in Iets launch descriptor"
  return ⟨bytes.map UInt8.ofNat⟩

/-- A checked controlled launch derived from the exact attributed profile.
The worker scratch location affects storage of private temporary files. -/
public structure Launch where
  private mk ::
  private contract : Contract
  private source : String
  private sourceRoot : String
  /-- The bound evaluator executable. -/
  executable : String
  private executableRoot : String
  /-- The complete bound arguments following `eval-jobs`. -/
  arguments : Array String
  private noConfig : String
  private scratch : System.FilePath

private def parseVerifiedLaunch (descriptor : Json) (obj : Std.TreeMap.Raw String Json compare)
    (source executable : String) (args : Array String) (scratch : Option System.FilePath) :
    Except String Launch := do
  let context ← bytesOf descriptor "context"
  let some text := String.fromUTF8? context | throw "verified Iets context must be UTF-8"
  unless text.startsWith marker do throw "unsupported verified Iets context version"
  let contract : Contract ← (Json.parse (text.drop marker.length).toString).bind fromJson?
  let some scratch := scratch | throw "verified Iets profiles require a worker scratch directory"
  unless scratch.isAbsolute do throw "verified Iets profiles require an absolute scratch directory"
  let geom : GeometryDescriptor ← fromJson? descriptor
  unless context == contract.context && geom.version == 2 &&
      (← bytesOf descriptor "snapshot") == contract.snapshot do
    throw "verified Iets context differs from the v2 launch descriptor"
  let some sourceRoot := storeRoot source | throw "verified Iets source must be an exact local Nix store path"
  let some executableRoot := storeRoot executable | throw "verified Iets requires a pinned evaluator package"
  unless (storeRoot contract.nixStore).isSome && contract.nixStore.endsWith "/bin/nix-store" do
    throw "verified Iets requires a pinned nix-store executable"
  unless geom.chunk < geom.count && geom.count < UInt32.size && geom.depth < UInt32.size do
    throw "invalid verified Iets geometry"
  let common := rawArgs ++ #["--pure-eval", "--option", "allow-import-from-derivation", "false",
    "--max-jobs", "0"]
  let partition := #["--chunks", toString geom.count, "--chunk", toString geom.chunk, "--chunk-depth", toString geom.depth]
  -- Mixed profiles put the partition in the descriptor. The collector prepends
  -- it once, while ordinary profiles carry it in their evaluation arguments.
  let command ← match obj.get? "branchInventory" with
    | some inventory => do
      let invVer : BranchInventoryVersion ← fromJson? inventory
      unless invVer.version == 1 && args == common do
        throw "unsupported options for verified Iets inventory"
      pure (#["--emit-branch-inventory"] ++ partition ++ common)
    | none => do
      unless args == common ++ partition do throw "unsupported options for verified Iets evaluation"
      pure args
  return ⟨contract, source, sourceRoot, executable, executableRoot, command.push source,
    executable ++ ".hydra-no-config", scratch⟩

private def fromDescriptorM (descriptor : Option Json) (source executable : String)
    (args : Array String) (scratch : Option System.FilePath) : OptionT (Except String) Launch := do
  let descriptor ← OptionT.mk (pure descriptor)
  let obj ← OptionT.mk (pure descriptor.getObj?.toOption)
  let raw ← OptionT.mk (pure (obj.get? "context"))
  let .arr raw := raw | do
    if let .str text := raw then
      if text.startsWith contextNamespace then
        OptionT.lift (throw "verified Iets context must use the v2 byte-array encoding")
    failure
  let reservedPrefix := contextNamespace.toUTF8.data.map (toJson ∘ UInt8.toNat)
  guard (raw.extract 0 reservedPrefix.size == reservedPrefix)
  OptionT.lift (parseVerifiedLaunch descriptor obj source executable args scratch)

/-- Recognize the reserved context and check it against the complete v2
descriptor and exact launch arguments. An ordinary profile has no opt-in. -/
public def fromDescriptor (descriptor : Option Json) (source executable : String) (args : Array String)
    (scratch : Option System.FilePath) : Except String (Option Launch) :=
  (fromDescriptorM descriptor source executable args scratch).run

/-- Compare the complete command reaching the process boundary with the bound launch. -/
public def Launch.matches (launch : Launch) (executable : String) (arguments : Array String) : Bool :=
  executable == launch.executable && arguments == launch.arguments

/-- Process settings checked by the opt-in. Launch with no inherited variables
and a fixed working directory. The same Nix daemon is used to instantiate. -/
public def Launch.environment (launch : Launch) : Array (String × Option String) :=
  #[("HOME", some launch.noConfig), ("XDG_CONFIG_HOME", some launch.noConfig),
    ("NIX_CONF_DIR", some launch.noConfig), ("NIX_USER_CONF_FILES", some ""),
    ("NIX_CONFIG", some "restrict-eval = true\nallowed-uris ="),
    ("IETS_NIX_FALLBACK", some "never"), ("IETS_OFFLINE", some "1"),
    ("IETS_CACHE", some "false"), ("IETS_PROGRESS", some "false"),
    ("TMPDIR", some launch.scratch.toString), ("XDG_CACHE_HOME", some launch.scratch.toString),
    ("LANG", some "C")]

private def Launch.nixStore (launch : Launch) (args : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := launch.contract.nixStore
    args := #["--store", "daemon"] ++ args
    env := launch.environment
    cwd := some ⟨"/"⟩
    inheritEnv := false }
  unless result.exitCode == 0 do throw (IO.userError s!"Nix store verification failed: {result.stderr.trimAscii}")
  return result.stdout.trimAscii.toString

/-- Check actual source and executable NAR contents before a fresh process.
The raw source root is self-contained. The deployment keeps the pinned tools
and source in a trusted immutable Nix store throughout the launch. -/
public def Launch.verify (launch : Launch) : IO Unit := do
  unless (← IO.FS.realPath ⟨launch.source⟩).toString == launch.source &&
      (← IO.FS.realPath ⟨launch.executable⟩).toString == launch.executable do
    throw (IO.userError "verified Iets paths must resolve to their bound store entries")
  if ← (System.FilePath.mk launch.noConfig).pathExists then
    throw (IO.userError "verified Iets configuration location must be empty")
  unless ← launch.scratch.isDir do throw (IO.userError "verified Iets scratch directory does not exist")
  let sourceHash ← launch.nixStore #["--query", "--hash", launch.sourceRoot]
  let evaluatorHash ← launch.nixStore #["--query", "--hash", launch.executableRoot]
  unless sourceHash == launch.contract.sourceNarHash && evaluatorHash == launch.contract.evaluatorNarHash do
    throw (IO.userError "verified Iets NAR hash differs from the retained context")
  unless (← launch.nixStore #["--query", "--references", launch.sourceRoot]).isEmpty do
    throw (IO.userError "verified Iets raw source must be self-contained")
  discard <| launch.nixStore #["--verify-path", launch.sourceRoot, launch.executableRoot]

/-- Read the exact source into `--expr` after NAR verification. Pinned Iets
disallows file access when purity and URI restriction are combined. Supplying
the expression preserves both restrictions. The byte bound fits one argument. -/
public def Launch.prepare (launch : Launch) : IO (Array String) := do
  launch.verify
  let limit := 64 * 1024
  let source : System.FilePath := ⟨launch.source⟩
  let metadata ← source.metadata
  let .file := metadata.type | throw (IO.userError "verified Iets source must be a regular file")
  unless metadata.byteSize.toNat ≤ limit do
    throw (IO.userError "verified Iets expression exceeds its argument bound")
  let found ← IO.FS.readBinFile source
  let some expression := String.fromUTF8? found | throw (IO.userError "verified Iets source must be UTF-8")
  unless found.size == metadata.byteSize.toNat && !expression.contains '\x00' do
    throw (IO.userError "verified Iets expression changed size or contains NUL")
  return launch.arguments.pop ++ #["--expr", expression]

end Hydra.Evaluator.IetsContext
