import HydraNixExecutionRecovery.Boundary
import HydraTestSupport.Assertions

open Lean Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.TestSupport (require)

private def derivation := r#"{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"expected"}},"inputs":{"drvs":{},"srcs":[]}}}}"#

private def report := r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/expected"}}]"#

private def work : Json := .mkObj [
  ("originStore", .str "local"), ("targetStore", .str "local"), ("storeDir", .str "/nix/store"),
  ("derivationPath", .str "/nix/store/selected.drv"), ("output", .str "out"),
  ("expectedPath", .str "/nix/store/expected")]

private def transcript (selected : Json) (build : String) (document := derivation) : String :=
  (Json.mkObj [("work", selected), ("derivation", .str document), ("report", .str build)]).compress

private def handle : Handle UInt64 UInt64 String := ⟨⟨1, 0⟩, ⟨4, 7, 0, "fixture-profile"⟩⟩

private def openReplay (directory : System.FilePath) (output := "out")
    (path : Option String := some "/nix/store/expected") (protectOutput := false) :
    IO (ManagedExecution UInt64 UInt64 String Hydra.Store.Realization.Bundle) := do
  -- Use an externally fenced ledger here. Historical replay uses only the
  -- transcript and the retained boundary binding, never the configured tools.
  let unused : System.FilePath := directory / "must-not-be-executed"
  let client : Hydra.Store.Nix.Client := ⟨unused, "local"⟩
  let adapter ← NixExecutionBoundary.openExecution {
    directory, nix := unused, systemdRun := unused, worker := unused,
    launches := .postgres ⟨unused, unused, "fixture"⟩ "pool" 1 } (fun _ =>
    pure ⟨client, client, "/nix/store", ⟨"/nix/store/selected.drv", #[(output, path)]⟩, output⟩) protectOutput
  adapter.pinLedger none
  return adapter

-- The retained selection names dev but has no path. Only the joined result
-- supplies that path. A sibling declaration alone cannot supply a result.
private def exerciseFloating (root : System.FilePath) : IO Unit := do
  let directory := root / "floating-result"
  let boundary ← Boundary.openNew directory
  boundary.pinLedger none
  let document := r#"{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"hashAlgo":"sha256","method":"nar"},"dev":{"hashAlgo":"sha256","method":"nar"}},"inputs":{"drvs":{},"srcs":[]}}}}"#
  let selected := (work.setObjVal! "output" (.str "dev")).setObjVal! "expectedPath" .null
  let built := r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"dev":"/nix/store/realized"}}]"#
  -- A floating graph still cannot override an evaluator's explicit path or
  -- supply an output that was never present in the evaluator's report.
  let interpret := fun outputs => interpretRealization ⟨"unused", "local"⟩ "/nix/store"
    ⟨"/nix/store/selected.drv", outputs⟩ "dev" document built
  require ((interpret #[("dev", some "/nix/store/realized")]).isOk)
    "the realized path did not confirm a matching prior observation"
  require (!(interpret #[("dev", some "/nix/store/other")]).isOk)
    "the realized path replaced a contradictory prior observation"
  require (!(interpret #[("out", none)]).isOk)
    "an omitted output was treated as a named output with unknown path"
  let some () ← boundary.runRetaining handle (pure ((), some (transcript selected built document)))
    | throw (IO.userError "could not record a floating result")
  let adapter ← openReplay directory "dev" none
  let some recover := adapter.recoverResult | throw (IO.userError "expected managed replay")
  let identity := adapter.identity handle
  let some bundle ← recover identity handle | throw (IO.userError "missing realized dev output")
  require (bundle.outputs == #[("dev", "/nix/store/realized")])
    "recovery lost the realized path or fabricated a sibling output"

  let terminal := directory / s!"{handle.occurrence}.quiescence"
  let receipt ← IO.ofExcept (Json.parse (← IO.FS.readFile terminal))
  let rooted ← openReplay directory "dev" none true
  let some recoverRooted := rooted.recoverResult | throw (IO.userError "expected protected replay")
  require ((← recoverRooted identity handle).isNone) "legacy success passed as a protected build"
  let original ← IO.ofExcept (Json.parse (transcript selected built document))
  for flag in [false, true] do
    let payload := (original.setObjVal! "protectedOutput" (.bool flag)).compress
    IO.FS.writeFile terminal (receipt.setObjVal! "result" (.str payload)).compress
    require ((← recover identity handle).isNone) "legacy replay accepted an explicit protection flag"
    let protectedResult ← recoverRooted identity handle
    require (protectedResult.isSome == flag) "protected replay failed to check its canonical flag"
    if let some result := protectedResult then
      require (result.outputs == bundle.outputs) "protected replay changed the selected output"
    require ((← rooted.quiesce identity handle).isSome) "the protection flag erased physical evidence"
  let invented := r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"dev":"/nix/store/realized","ghost":"/nix/store/ghost"}}]"#
  for (label, payload) in [
    ("backfilled selection", transcript (selected.setObjVal! "expectedPath" (.str "/nix/store/realized")) built document),
    ("changed selection", transcript (selected.setObjVal! "output" (.str "out")) built document),
    ("missing declaration", transcript selected built (document.replace "dev" "other")),
    ("sibling alone", transcript selected (built.replace "dev" "out") document),
    ("missing realized path", transcript selected (built.replace "\"/nix/store/realized\"" "null") document),
    ("invented output", transcript selected invented document)] do
    IO.FS.writeFile terminal (receipt.setObjVal! "result" (.str payload)).compress
    require ((← recover identity handle).isNone) s!"recovered floating result with {label}"

private def exercise (root : System.FilePath) : IO Unit := do
  exerciseFloating root
  let directory := root / "nix-result"
  let boundary ← Boundary.openNew directory
  boundary.pinLedger none
  let some () ← boundary.runRetaining handle (pure ((), some (transcript work report)))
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

  let terminal := directory / s!"{handle.occurrence}.quiescence"
  let exact ← IO.FS.readFile terminal
  let receipt ← IO.ofExcept (Json.parse exact)
  let failure := (Json.mkObj [("version", toJson (1 : Nat)), ("work", work), ("exitCode", toJson (9 : Nat))]).compress
  IO.FS.writeFile terminal (receipt.setObjVal! "result" (.str failure)).compress
  require (← recoverFailure identity handle) "the exact joined command failure could not be recovered"
  require ((← recover identity handle).isNone) "a joined command failure supplied a successful output"
  require (!(← recoverFailure identity otherClaimant)) "another claimant recovered the joined failure"
  require (!(← recoverFailure { identity with occurrence := "other" } handle)) "stale occurrence recovered failure"

  let failed ← IO.ofExcept (Json.parse failure)
  let success ← IO.ofExcept (Json.parse (transcript work report))
  let mixed := ((success.setObjVal! "version" (toJson (1 : Nat))).setObjVal! "exitCode" (toJson (9 : Nat))).compress
  for (label, payload) in [
    ("another origin store", transcript (work.setObjVal! "originStore" (.str "daemon")) report),
    ("an invalid retained transcript", "{"),
    ("a report for another derivation", transcript work (report.replace "selected.drv" "other.drv")),
    ("a report for another output path", transcript work (report.replace "expected" "other")),
    ("an unsupported failure version", (failed.setObjVal! "version" (toJson 2)).compress),
    ("a failure with an extra field", (failed.setObjVal! "message" (.str "other")).compress),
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
  let some () ← foreignBoundary.runRetaining handle (pure ((), some (transcript work report)))
    | throw (IO.userError "could not record the comparison authority's result")
  -- Preserve this authority's exact admission and replace only its terminal record.
  IO.FS.writeFile (foreign / s!"{handle.occurrence}.quiescence") exact
  let foreignAdapter ← openReplay foreign
  let some recoverForeign := foreignAdapter.recoverResult | throw (IO.userError "expected comparison replay")
  let foreignIdentity := foreignAdapter.identity handle
  require ((← recoverForeign foreignIdentity handle).isNone) "another authority's terminal record supplied a result"
  require ((← foreignAdapter.quiesce foreignIdentity handle).isNone) "another authority's record supplied quiescence"
  IO.println "Managed Nix replay verified exact work and authority and distinguished physical evidence from result corruption."

def main : List String → IO Unit
  | [root] => exercise (.mk root)
  | _ => throw (IO.userError "expected an absolute fixture directory")
