import Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def derivation := r#"{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"expected"}},"inputs":{"drvs":{},"srcs":[]}}}}"#

private def report := r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/expected"}}]"#

private def work : Json := .mkObj [
  ("originStore", .str "local"), ("targetStore", .str "local"), ("storeDir", .str "/nix/store"),
  ("derivationPath", .str "/nix/store/selected.drv"), ("output", .str "out"),
  ("expectedPath", .str "/nix/store/expected")]

private def transcript (selected : Json) (build : String) : String :=
  (Json.mkObj [("work", selected), ("derivation", .str derivation), ("report", .str build)]).compress

private def handle : Handle UInt64 UInt64 String := ⟨⟨1, 0⟩, ⟨4, 7, 0, "fixture-profile"⟩⟩

private def binding : Binding := ⟨handle.key, handle.dispatch⟩

private def openReplay (directory : System.FilePath) :
    IO (ManagedExecution UInt64 UInt64 String Hydra.Store.Realization.Bundle) := do
  -- Use an externally fenced ledger here. Historical replay uses only the
  -- transcript and the retained boundary binding, never the configured tools.
  let unused : System.FilePath := directory / "must-not-be-executed"
  let client : Hydra.Store.Nix.Client := ⟨unused, "local"⟩
  let adapter ← NixExecutionBoundary.openExecution {
    directory, nix := unused, systemdRun := unused, worker := unused,
    launches := .postgres ⟨unused, unused, "fixture"⟩ "pool" 1 } fun _ =>
    pure ⟨client, client, "/nix/store", ⟨"/nix/store/selected.drv", #[("out", some "/nix/store/expected")]⟩, "out"⟩
  adapter.pinLedger none
  return adapter

private def exercise (root : System.FilePath) : IO Unit := do
  let directory := root / "nix-result"
  let boundary ← Boundary.openNew directory
  boundary.pinLedger none
  let some () ← boundary.runRetaining binding (pure ((), some (transcript work report)))
    | throw (IO.userError "could not record the fixture's joined result")
  let adapter ← openReplay directory
  let some recover := adapter.recoverResult | throw (IO.userError "expected managed replay")
  let some recoverFailure := adapter.recoverJoinedFailure | throw (IO.userError "expected failed-command replay")
  let identity := adapter.identity handle
  let some result ← recover identity handle | throw (IO.userError "the exact result could not be recovered")
  require (result.derivationPath == "/nix/store/selected.drv" && result.output? "out" == some "/nix/store/expected")
    "replay lost the exact selected output"
  require (!(← recoverFailure identity handle)) "a successful result supplied a failed-command observation"
  require ((← recover { identity with occurrence := "another-occurrence" } handle).isNone)
    "an unrelated execution occurrence recovered the retained result"
  let otherClaimant := { handle with dispatch := { handle.dispatch with claimant := 8 } }
  require (adapter.identity otherClaimant == identity) "different claimant did not exercise the same occurrence key"
  require ((← recover identity otherClaimant).isNone) "a different claimant recovered the retained result"

  let terminal := directory / s!"{binding.occurrence}.quiescence"
  let exact ← IO.FS.readFile terminal
  let receipt ← IO.ofExcept (Json.parse exact)
  let failure := (Json.mkObj [("version", toJson (1 : Nat)), ("work", work), ("exitCode", toJson (9 : Nat))]).compress
  IO.FS.writeFile terminal (receipt.setObjVal! "result" (.str failure)).compress
  require (← recoverFailure identity handle) "the exact joined command failure could not be recovered"
  require ((← recover identity handle).isNone) "a joined command failure supplied a successful output"

  let success ← IO.ofExcept (Json.parse (transcript work report))
  let mixed := ((success.setObjVal! "version" (toJson (1 : Nat))).setObjVal! "exitCode" (toJson (9 : Nat))).compress
  for (label, payload) in [
    ("another origin store", transcript (work.setObjVal! "originStore" (.str "daemon")) report),
    ("an invalid retained transcript", "{"),
    ("a report for another derivation", transcript work (report.replace "selected.drv" "other.drv")),
    ("a report for another output path", transcript work (report.replace "expected" "other")),
    ("a payload mixing success and failure", mixed)] do
    IO.FS.writeFile terminal (receipt.setObjVal! "result" (.str payload)).compress
    require ((← recover identity handle).isNone) s!"recovered success from {label}"
    require (!(← recoverFailure identity handle)) s!"recovered a command failure from {label}"
    require ((← adapter.quiesce identity handle).isSome) s!"{label} erased independent physical evidence"

  IO.FS.writeFile terminal "{"
  require ((← recover identity handle).isNone) "a corrupt terminal record supplied a result"
  require ((← adapter.quiesce identity handle).isNone) "a corrupt terminal record supplied quiescence"

  let foreign := root / "foreign-nix-result"
  let foreignBoundary ← Boundary.openNew foreign
  foreignBoundary.pinLedger none
  let some () ← foreignBoundary.runRetaining binding (pure ((), some (transcript work report)))
    | throw (IO.userError "could not record the comparison authority's result")
  -- Preserve this authority's exact admission and replace only its terminal record.
  IO.FS.writeFile (foreign / s!"{binding.occurrence}.quiescence") exact
  let foreignAdapter ← openReplay foreign
  let some recoverForeign := foreignAdapter.recoverResult | throw (IO.userError "expected comparison replay")
  let foreignIdentity := foreignAdapter.identity handle
  require ((← recoverForeign foreignIdentity handle).isNone) "another authority's terminal record supplied a result"
  require ((← foreignAdapter.quiesce foreignIdentity handle).isNone) "another authority's record supplied quiescence"
  IO.println "Managed Nix replay verified exact work and authority and distinguished physical evidence from result corruption."

def main : List String → IO Unit
  | [root] => exercise (.mk root)
  | _ => throw (IO.userError "expected an absolute fixture directory")
