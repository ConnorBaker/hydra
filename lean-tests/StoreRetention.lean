import HydraStore.Retention

open Hydra.Store
open Hydra.Store.PublicationEvidence
open Hydra.Store.Retention

private def require (condition : Bool) (failure : String) : IO Unit := do
  unless condition do throw (IO.userError failure)

private def operation := "tested-retention"

private def scope (tag : String) : Scope :=
  ⟨"private-local", tag, "/nix/store"⟩

private def pins (directory : System.FilePath) : System.FilePath :=
  directory / "pins"

private def store (directory : System.FilePath) : String :=
  "local?root=" ++ (directory / "store").toString

private def run (executable : System.FilePath) (directory : System.FilePath) (args : Array String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := executable.toString
    args := #["--store", store directory, "--option", "plugin-files", "", "--option", "substitute", "false"] ++ args
  }

private def checked (executable : System.FilePath) (directory : System.FilePath)
    (args : Array String) : IO String := do
  let result ← run executable directory args
  require (result.exitCode == 0) result.stderr
  return result.stdout

private def artifact (nix : System.FilePath) (directory : System.FilePath) (expression : String) :
    IO String :=
  checked nix directory #["--extra-experimental-features", "nix-command", "eval", "--raw", "--expr",
    expression]

private def info (nix : System.FilePath) (directory : System.FilePath) (path : String) :
    IO IO.Process.Output :=
  run nix directory #["--extra-experimental-features", "nix-command", "path-info",
    "--recursive", "--json", "--json-format", "2", "--", path]

private def evidence (nix : System.FilePath) (directory : System.FilePath) (path tag : String)
    (reverseReferences := false) : IO Receipt := do
  let observed ← info nix directory path
  require (observed.exitCode == 0) observed.stderr
  let table ← IO.ofExcept (readMetadata (scope tag).storeDir observed.stdout)
  let some root := resolve table path | throw (IO.userError "the fixture did not create the root")
  let table := if reverseReferences then
      table.map fun _ row => { row with references := row.references.reverse }
    else table
  capture nix ⟨directory / "unused", store directory⟩ (scope tag) #[root] (some table)

private def rejects (act : IO α) (report : String) : IO Unit := do
  let rejected ← try
    let _ ← act
    pure false
  catch _ => pure true
  require rejected report

private def rootExpression :=
  "let a = builtins.toFile \"a\" \"a\"; b = builtins.toFile \"b\" \"b\"; in builtins.toFile \"root\" \"${a} ${b}\""

private def prepare (nix : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← artifact nix directory rootExpression
  -- Prepare a historical binding with a different enumeration of the same references.
  let original ← evidence nix directory path "prepare" (reverseReferences := true)
  require (original.table.size == 3) "the test requires two direct dependencies"
  let (registry, _) ← openLocal nix ⟨directory / "missing-nix-store", store directory⟩
    (pins directory) (scope "prepare").destination (scope "prepare").storeDir
  rejects (registry.ensure operation original) "a missing root command unexpectedly installed a pin"
  let some reference ← registry.lookupReference operation |
    throw (IO.userError "the failed install should leave an immutable preparation")
  let .pending ← registry.observeReference reference "prepare-after-error" |
    throw (IO.userError "an installed manifest alone should not count as live retention")
  IO.FS.writeBinFile (directory / "reference") reference
  IO.FS.writeFile (directory / "root") path

-- A second retained output depends on the first. Its recursive query sees
-- the first root as a dependency, including both of its outgoing edges.
private def joint (nix : System.FilePath) (directory : System.FilePath)
    (registry : Registry) (authority : ReleaseAuthority) (first : Retained) : IO Unit := do
  let path ← artifact nix directory
    ("let root = (" ++ rootExpression ++ "); in builtins.toFile \"dev\" (toString root)")
  let second ← evidence nix directory path "second"
  let #[dependency] := first.observation.roots | throw (IO.userError "expected one retained root")
  let some row := second.table[dependency.path]? | throw (IO.userError "missing shared dependency")
  require (row.references.size == 2 && second.table.size == 4) "expected the nested reference graph"
  let changed := second.table.insert dependency.path { row with references := row.references.pop }
  require (checkClosure changed second.roots) "the shortened graph should still be internally closed"
  let mismatch ← try
    let _ ← capture nix registry.client second.scope second.roots (some changed)
    pure false
  catch e => pure (e.toString == "Nix publication metadata differs from the expected exact closure")
  require mismatch "the first recursive query did not reject a changed dependency edge"
  let other ← registry.ensure "second" second (some "dev")
  let handles := #[first.handle, other.handle]
  let some (receipt, attachments) ← registry.observeSelectedWithAttachments handles "joint" |
    throw (IO.userError "expected a joint capture from two live bindings")
  require (receipt.roots == first.observation.roots ++ second.roots &&
    attachments == #[none, some "dev"] && sameObservation receipt.table second.table &&
    receipt.table[dependency.path]? == first.original[dependency.path]? &&
    !sameMetadata receipt.table second.table) "joint capture lost selection order or historical rows"
  require (← authority.release other.handle) "could not release the second binding"
  require (← registry.observeSelected handles "retired").isNone "a retired selection still passed"

private def recover (nix nixStore : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← IO.FS.readFile (directory / "root")
  let reference ← IO.FS.readBinFile (directory / "reference")
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "recover").destination (scope "recover").storeDir
  let .retained got ← registry.resumeReference reference "recover" |
    throw (IO.userError "expected to resume an exact durable preparation in a fresh process")
  require (got.handle.reference == reference && got.observation.roots.size == 1 &&
    got.observation.table.size == 3) "resuming changed the identity or the verified closure"
  let original ← evidence nix directory path "retry"
  require (!sameMetadata original.table got.original && sameObservation original.table got.original)
    "recovery must preserve the historical reference order"
  let again ← registry.ensure operation original
  require (sameMetadata got.original again.observation.table) "retry rewrote the original representation"
  rejects (registry.ensure operation original (some "changed")) "retry changed the attachment"
  require (again.handle.reference == reference) "retry changed the durable reference"
  joint nix directory registry authority got
  let unrelated ← artifact nix directory "builtins.toFile \"unrelated-retention-fixture\" \"no root\""
  rejects (registry.ensure operation (← evidence nix directory unrelated "conflict"))
    "a retry rebound the operation to a different closure"
  let _ ← checked nixStore directory #["--gc"]
  let missing ← info nix directory unrelated
  require (missing.exitCode != 0) "the private GC fixture did not remove an unpinned object"
  let .retained live ← registry.observeReference reference "after-gc" |
    throw (IO.userError "the registered root should protect the transitive closure during GC")
  require (sameMetadata got.observation.table live.observation.table)
    "the transitive closure changed across private GC"

private def release (nix nixStore : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← IO.FS.readFile (directory / "root")
  let reference ← IO.FS.readBinFile (directory / "reference")
  let original ← evidence nix directory path "before-release"
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "release").destination (scope "release").storeDir
  let handle ← IO.ofExcept (Handle.decodeReference reference)
  require (← authority.release handle) "release lost the durable binding"
  require (← authority.release handle) "release should accept an exact retry"
  let late ← run nixStore directory #["--realise", "--add-root",
    (pins directory / (operation ++ ".root-0")).toString, "--indirect", "--", path]
  require (late.exitCode != 0) "a delayed Nix effect revived a physically released root"
  let .released ← registry.observeReference reference "after-release" |
    throw (IO.userError "observe must report the permanent release")
  let .released ← registry.resumeReference reference "after-release" |
    throw (IO.userError "resume must respect the permanent release")
  rejects (registry.ensure operation original) "exact retries must respect the permanent release"
  let _ ← checked nixStore directory #["--gc"]
  let missing ← info nix directory path
  require (missing.exitCode != 0) "the release failed to make its artifact collectable"

-- A cooperating release uses the same lock file. Replacing its directory
-- mid-handoff deliberately breaks that assumption, even at the same path.
private def handoffs (nix nixStore : System.FilePath) (directory : System.FilePath)
    (registry : Registry) (current : Retained) : IO Unit := do
  let client := registry.client
  let (source, dropSource) ← openLocal nix client (directory / "source")
    registry.destination registry.storeDir
  let first ← source.ensure "first" current.observation
  registry.withRetained operation current do
    let other ← IO.FS.Handle.mk (pins directory / ".lock") .append
    require (!(← other.tryLock)) "a second exclusive lock succeeded during handoff"
    require (← dropSource.release first.handle) "source handoff failed"
  let _ ← checked nixStore directory #["--gc"]
  let .retained live ← registry.observe current.handle "after-handoff" |
    throw (IO.userError "destination lost the handed-off closure")
  require (sameMetadata live.original current.original) "handoff changed the destination"

  let second ← source.ensure "second" current.observation
  registry.withRetained operation current do
    let replacement ← IO.asTask (prio := .dedicated) do
      IO.FS.rename (pins directory) (directory / "displaced-pins")
      let (next, dropNext) ← openLocal nix client (pins directory)
        registry.destination registry.storeDir
      let fresh ← next.ensure operation current.observation
      require (fresh.handle != current.handle && sameMetadata fresh.original current.original &&
        fresh.observation.roots == current.observation.roots) "expected a new binding for identical content"
      require (!(← dropNext.release current.handle)) "a stale release retired the replacement"
      let refused ← try
        next.withRetained operation current (pure ())
        pure false
      catch e => pure (e.toString == "missing exact retention binding")
      require refused "handoff did not reject the displaced binding"
      let .retained _ ← next.observe fresh.handle "after-stale" |
        throw (IO.userError "stale calls damaged the new binding")
      require (← dropNext.release fresh.handle) "could not retire the replacement"
      let .released ← next.observe fresh.handle "retired" |
        throw (IO.userError "the replacement remained live")
    IO.ofExcept (← IO.wait replacement)
    let .retained _ ← source.observe second.handle "before-drop" |
      throw (IO.userError "the second source lost its pin before handoff")
    require (← dropSource.release second.handle) "second source handoff failed"
  let .missing ← registry.observe current.handle "displaced" |
    throw (IO.userError "the displaced binding survived by name")
  let _ ← checked nixStore directory #["--gc"]
  let #[root] := current.observation.roots | throw (IO.userError "expected one root")
  let invalid ← checked nixStore directory #["--check-validity", "--print-invalid", "--", root.path]
  require (invalid.trimAscii == root.path.toSlice)
    "the displaced registry still protected the handed-off path"

private def replace (nix nixStore : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let oldReference ← IO.FS.readBinFile (directory / "reference")
  IO.FS.rename (pins directory) (directory / "archived-pins")
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "replace").destination (scope "replace").storeDir
  let path ← artifact nix directory "builtins.toFile \"replacement-retention-fixture\" \"different closure\""
  let current ← registry.ensure operation (← evidence nix directory path "replace")
  require (current.handle.reference != oldReference)
    "a replacement registry reused the identity of an old preparation"
  let .missing ← registry.observeReference oldReference "old-reference" |
    throw (IO.userError "an old handle observed a different binding under the reused key")
  let .missing ← registry.resumeReference oldReference "old-reference" |
    throw (IO.userError "an old handle resumed a different binding under the reused key")
  let stale ← IO.ofExcept (Handle.decodeReference oldReference)
  require (!(← authority.release stale)) "an old handle released another operation's binding"
  handoffs nix nixStore directory registry current

def main (args : List String) : IO Unit := do
  let [mode, nix, nixStore, directory] := args |
    throw (IO.userError "expected PHASE NIX NIX-STORE PRIVATE-DIRECTORY")
  let directory := System.FilePath.mk directory
  require (directory.isAbsolute && directory.toString.toList.all fun c =>
    c.isAlphanum || "/_.-".contains c) "expected a simple absolute private store directory"
  let nix := System.FilePath.mk nix
  let nixStore := System.FilePath.mk nixStore
  match mode with
  | "prepare" => prepare nix directory
  | "recover" => recover nix nixStore directory
  | "release" => release nix nixStore directory
  | "replace" => replace nix nixStore directory
  | _ => throw (IO.userError "expected prepare, recover, release, or replace")
