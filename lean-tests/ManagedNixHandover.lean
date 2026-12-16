import HydraNixExecution.NixExecutionBoundary
import HydraNixExecution.NixExecutionBoundary.OutputRoot
import HydraStore.Retention

open Lean Hydra.Agent Hydra.Agent.ExecutionBoundary Hydra.Agent.NixExecutionBoundary
open Hydra.Store Hydra.Store.PublicationEvidence

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def rejects (action : IO α) (message : String) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError message)

private def checked (cmd : System.FilePath) (store : String) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := cmd.toString, args := #["--store", store] ++ args }
  require (result.exitCode == 0) result.stderr
  return result.stdout

-- Keep runBuildCommand's build arguments, including its actual link mode.
-- Replace the guest-specific store and isolation options for this test
-- running under the outer sandbox. This fixture never contacts a daemon.
private def launcher (root : System.FilePath) (nix bash store : String) : IO System.FilePath := do
  let tool := root / "private-nix"
  -- runBuildCommand retains the exit code and stdout. Save stderr for
  -- just this invocation so the control build cannot mask a later failure.
  IO.FS.writeFile tool <| s!"#!{bash}\nexec 2>\"$0.stderr\"\nset -eu\n" ++
    "test \"$1\" = --store && test \"$2\" = local || exit 2\n" ++
    "shift 2\nwhile test \"$1\" = --option; do shift 3; done\n" ++
    "test \"$1\" = build\n" ++ s!"exec '{nix}' --store '{store}' \"$@\"\n"
  IO.setAccessRights tool { user := { read := true, write := true, execution := true } }
  return tool

private def build (nix tool : System.FilePath) (store bash system : String)
    (link : Option System.FilePath) : IO String := do
  let expr := r#"let job = derivation {
    name = "handover"; builder = "BASH"; system = "SYSTEM";
    outputs = [ "out" "dev" ]; __contentAddressed = true;
    child = builtins.toFile "handover-input" "content";
    args = [ "-ec" ''echo other > "$out"; echo "$child" > "$dev"'' ];
  }; in job.drvPath"#
  let drv ← checked nix store #["eval", "--eval-store", store, "--raw", "--expr",
    (expr.replace "BASH" bash).replace "SYSTEM" system]
  let result ← IO.ofExcept <| Json.parse (← runBuildCommand tool "test.service" (drv ++ "^dev") .floating link)
  let code ← IO.ofExcept (result.getObjValAs? Nat "exitCode")
  unless code == 0 do
    let mode := if link.isSome then "--out-link" else "--no-link"
    let diagnostics ← IO.FS.readFile (tool.addExtension "stderr")
    throw (IO.userError s!"private Nix build {mode} {drv}^dev exited with code {code}\n{diagnostics}")
  let report ← IO.ofExcept (result.getObjValAs? String "report")
  let #[row] ← IO.ofExcept ((Json.parse report).bind Json.getArr?)
    | throw (IO.userError "expected one realized derivation")
  require ((← IO.ofExcept (row.getObjValAs? String "drvPath")) == drv) "different derivation"
  let outputs ← IO.ofExcept (row.getObjVal? "outputs")
  IO.ofExcept (outputs.getObjValAs? String "dev")

private def collect (client : Nix.Client) : IO Unit := do
  discard <| checked client.executable client.store #["--gc"]

-- A successful helper can return while the child command’s
-- descendants can still act. This control deliberately omits the manager.
private def delayedChild (root : System.FilePath) (bash : String) (falseJoin : Bool) : IO Unit := do
  IO.FS.createDirAll root
  let boundary ← Boundary.openNew (root / "unjoined")
  let binding : Binding := ⟨⟨1, 2⟩, ⟨4, 7, 3, "unjoined"⟩⟩
  let tool := root / "delayed-nix"
  let resume := tool.addExtension "resume"
  let marker := tool.addExtension "later"
  IO.FS.writeFile tool <| s!"#!{bash}\n" ++ r#"
set -eu
(
  for ((i=0; i<1000; i++)); do
    if [[ -e "$0.resume" ]]; then
      printf late > "$0.later"
      exit 0
    fi
    sleep 0.02
  done
  exit 1
) </dev/null >/dev/null 2>&1 &
printf '[]'
"# ++ if falseJoin then "exit 19\n" else ""
  IO.setAccessRights tool { user := { read := true, write := true, execution := true } }
  let attempt : IO (Except IO.Error String × Option String) := do
    let reply ← buildCommand tool (buildUnitName (boundary.identity binding)) "example.drv^out"
    require (reply.exitCode == (if falseJoin then 19 else 0) && reply.report == "[]")
      "unexpected child status"
    require (!(← marker.pathExists)) "the delayed child ran before its signal"
    require ((← boundary.retire binding).isNone) "child exit supplied a join"
    -- A dishonest adapter reports a joined failure despite surviving work.
    if falseJoin then return (.error (IO.userError "child failed"), some "exit 19")
    throw (IO.userError "no manager join")
  try
    match ← (boundary.runRetaining binding attempt).toBaseIO with
    | .error (.userError "no manager join") => require (!falseJoin) "missing failure value"
    | .error error => throw error
    | .ok (some (.error (.userError "child failed"))) => require falseJoin "false interruption"
    | .ok _ => throw (IO.userError "unexpected admission result")
    let reopened ← Boundary.reopen (root / "unjoined")
    let receipt ← reopened.retire binding
    require (receipt.isSome == falseJoin) "wrong retirement evidence"
    if let some q := receipt then
      require (q.identity == boundary.identity binding && q.evidence == "whole-action-joined")
        "wrong join receipt"
    let expected := if falseJoin then some "exit 19" else none
    require ((← reopened.recoverResult binding) == expected) "wrong retained result"
    require ((← reopened.run binding (throw (IO.userError "second launch") : IO Unit)).isNone)
      "admission allowed another launch"
    require (!(← marker.pathExists)) "descendant acted before the retirement read"
    IO.FS.writeFile resume ""
    for _ in [:1000] do
      if ← marker.pathExists then break
      IO.sleep 20
    require (← marker.pathExists) "no descendant acted after the retirement read"
  finally
    IO.FS.writeFile resume ""

def main (args : List String) : IO Unit := do
  let [nixPath, nixStore, bash, system, directory] := args
    | throw (IO.userError "expected NIX NIX-STORE BASH SYSTEM PRIVATE-DIRECTORY")
  for path in [nixPath, nixStore, bash, directory] do
    require (path.startsWith "/" && path.toList.all fun c => c.isAlphanum || "/_.-".contains c)
      "expected simple absolute fixture paths"
  let root := System.FilePath.mk directory
  delayedChild (root / "interrupted") bash false
  delayedChild (root / "false-join") bash true
  let nix := System.FilePath.mk nixPath
  let storeDir := root / "store"
  let store := s!"local?store={storeDir}&state={root / "state"}&log={root / "log"}"
  let client : Nix.Client := ⟨nixStore, store⟩
  let tool ← launcher root nixPath bash store
  let baseline ← build nix tool store bash system none
  require (← System.FilePath.pathExists baseline) "control build did not produce dev"
  collect client
  require (!(← System.FilePath.pathExists baseline)) "GC spared an unprotected result"

  let directory := root / "executor"
  let boundary ← Boundary.openNew directory
  let other ← Boundary.openNew (root / "another")
  let binding : Binding := ⟨⟨1, 2⟩, ⟨4, 7, 3, "handover"⟩⟩
  let identity := boundary.identity binding
  let foreign := other.identity binding
  rejects (OutputRoot.reserve directory foreign) "wrong authority reserved this occurrence"
  let link ← OutputRoot.reserve directory identity
  let output ← build nix tool store bash system (some link)
  collect client
  require (output == baseline && (← System.FilePath.pathExists output))
    "GC lost the selected result before the first executor check"
  OutputRoot.check directory identity "dev" output client
  rejects (OutputRoot.reserve directory identity) "reused a launch root"
  rejects (OutputRoot.release directory foreign "dev" output client) "wrong boundary released a launch root"
  let child := (← IO.FS.readFile output).trimAscii.toString
  require (child != output && (← System.FilePath.pathExists child)) "expected a distinct retained child"
  rejects (OutputRoot.release directory identity "dev" child client)
    "a different target released a launch root"
  rejects (OutputRoot.check directory identity "out" output client) "selected a different output"
  OutputRoot.check directory identity "dev" output client

  let info ← checked nix store #["path-info", "--recursive", "--json", "--json-format", "2", "--", output]
  let table ← IO.ofExcept (readMetadata storeDir info)
  let some artifact := resolve table output | throw (IO.userError "selected path missing from closure")
  require (table.size == 2) "expected dev and its input"
  let evidence ← capture nix client ⟨"local-fixture", "before", storeDir⟩ #[artifact] (some table)
  let (registry, authority) ← Retention.openLocal nix client (root / "pins") "local-fixture" storeDir
  let pin ← registry.ensure "handover" evidence
  OutputRoot.release directory identity "dev" output client
  OutputRoot.release directory identity "dev" output client
  rejects (OutputRoot.reserve directory identity) "re-reserved a released occurrence"
  rejects (OutputRoot.check directory identity "dev" output client)
    "the permanent root stood in for the released execution root"
  collect client
  let .retained live ← registry.observe pin.handle "after"
    | throw (IO.userError "the permanent root did not protect the handover")
  require (sameMetadata table live.observation.table) "the closure changed during handover"
  require (← authority.release pin.handle) "could not release the permanent root"
  collect client
  require (!(← System.FilePath.pathExists output) && !(← System.FilePath.pathExists child))
    "an unexpected root still protects part of the closure"
  IO.println "The selected floating closure survived GC before and after handover, then became collectible."
