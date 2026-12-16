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

/-- Recognize the reserved context and check it against the complete v2
descriptor and exact launch arguments. An ordinary profile has no opt-in. -/
public def fromDescriptor (descriptor : Option Json) (source executable : String) (args : Array String)
    (scratch : Option System.FilePath) : Except String (Option Launch) := do
  let some descriptor := descriptor | return none
  let .ok raw := descriptor.getObjVal? "context" | return none
  let .arr raw := raw | do
    if let .str text := raw then
      if text.startsWith contextNamespace then throw "verified Iets context must use the v2 byte-array encoding"
    return none
  let reservedPrefix := contextNamespace.toUTF8.data.map (toJson ∘ UInt8.toNat)
  unless raw.extract 0 reservedPrefix.size == reservedPrefix do return none
  let context ← bytesOf descriptor "context"
  let some text := String.fromUTF8? context | throw "verified Iets context must be UTF-8"
  unless text.startsWith marker do throw "unsupported verified Iets context version"
  let contract : Contract ← (Json.parse (text.drop marker.length).toString).bind fromJson?
  let some scratch := scratch | throw "verified Iets profiles require a worker scratch directory"
  unless scratch.isAbsolute do throw "verified Iets profiles require an absolute scratch directory"
  unless context == contract.context && (← descriptor.getObjValAs? Nat "version") == 2 &&
      (← bytesOf descriptor "snapshot") == contract.snapshot do
    throw "verified Iets context differs from the v2 launch descriptor"
  let some sourceRoot := storeRoot source | throw "verified Iets source must be an exact local Nix store path"
  let some executableRoot := storeRoot executable | throw "verified Iets requires a pinned evaluator package"
  unless (storeRoot contract.nixStore).isSome && contract.nixStore.endsWith "/bin/nix-store" do
    throw "verified Iets requires a pinned nix-store executable"
  let chunk ← descriptor.getObjValAs? Nat "chunk"
  let count ← descriptor.getObjValAs? Nat "count"
  let depth ← descriptor.getObjValAs? Nat "depth"
  unless chunk < count && count < UInt32.size && depth < UInt32.size do throw "invalid verified Iets geometry"
  let common := rawArgs ++ #["--pure-eval", "--option", "allow-import-from-derivation", "false",
    "--max-jobs", "0"]
  let partition := #["--chunks", toString count, "--chunk", toString chunk, "--chunk-depth", toString depth]
  -- Mixed profiles put the partition in the descriptor. The collector prepends
  -- it once, while ordinary profiles carry it in their evaluation arguments.
  let command ← match descriptor.getObjVal? "branchInventory" with
    | .ok inventory => do
      unless (← inventory.getObjValAs? Nat "version") == 1 && args == common do
        throw "unsupported options for verified Iets inventory"
      pure (#["--emit-branch-inventory"] ++ partition ++ common)
    | .error _ => do
      unless args == common ++ partition do throw "unsupported options for verified Iets evaluation"
      pure args
  return some ⟨contract, source, sourceRoot, executable, executableRoot, command.push source,
    executable ++ ".hydra-no-config", scratch⟩

/-- Compare the complete command reaching the process boundary with the bound launch. -/
public def Launch.matches (launch : Launch) (executable : String) (arguments : Array String) : Bool :=
  executable == launch.executable && arguments == launch.arguments

/-- A matching invocation has the exact checked executable and argument sequence. -/
public theorem Launch.matches_exact {launch : Launch} {executable : String} {arguments : Array String}
    (matched : launch.matches executable arguments) :
    executable = launch.executable ∧ arguments = launch.arguments := by
  have fields := Bool.and_eq_true_iff.mp matched
  exact ⟨beq_iff_eq.mp fields.1, beq_iff_eq.mp fields.2⟩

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
