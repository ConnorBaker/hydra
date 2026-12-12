import Hydra.Agent.LaunchScope
import Hydra.Agent.NixExecutionBoundary

open Hydra.Agent
open Hydra.Agent.LaunchScope
open Hydra.Agent.NixExecutionBoundary (BuildMode)

private def require (test : Bool) (failure : String) : IO Unit :=
  unless test do throw (IO.userError failure)

private def evalPath (nix : System.FilePath) (store system name field : String)
    (floating := false) : IO String := do
  let expression := r#"let job = derivation {
    TEST_DECLARATION
    name = "TEST_NAME"; system = "TEST_SYSTEM"; builder = "/test/builder";
  }; in job.TEST_FIELD"#
  let expression := ((expression.replace "TEST_NAME" name).replace "TEST_SYSTEM" system)
    |>.replace "TEST_FIELD" field
    |>.replace "TEST_DECLARATION" (if floating then
      r#"__contentAddressed = true; outputs = [ "out" "dev" ];"# else "")
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--store", store, "--extra-experimental-features", "nix-command",
      "eval", "--raw", "--expr", expression]
  }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  return result.stdout.trimAscii.toString

private def descriptor (scope : Scope) (drv : String) (path : Option String) :
    LaunchDescriptor.Expected := {
  profile := scope.profile
  derivationPath := drv
  outputName := "out"
  outputPath := path
  storeDir := some scope.storeDir.toString
  originStore := some scope.origin.store
  targetStore := some scope.target.store
}

private def prepare (scope : Scope) (nix : System.FilePath) (descriptor : LaunchDescriptor.Expected) :
    IO (ExecutionAuthority.NixSelection × BuildMode) := do
  let encoded ← IO.ofExcept (LaunchDescriptor.encode descriptor)
  let ⟨_, launch⟩ ← IO.ofExcept (resolve scope encoded)
  let selected ← launch.prepare nix
  return (selected.launch.selection, .ofDeclaration selected.observed.observation.declaration)

def main (arguments : List String) : IO Unit := do
  let [nix, nixStore, system, root] := arguments
    | throw (IO.userError "expected pinned NIX NIX-STORE SYSTEM and a fresh private STORE directory")
  let nix := System.FilePath.mk nix
  let store := s!"local?root={root}"
  let client : Hydra.Store.Nix.Client := ⟨nixStore, store⟩
  let provisioned : Scope := ⟨"scope-fixture", client, client, "/nix/store", #[system]⟩
  let first ← evalPath nix store system "hydra-dynamic-initial-revision" "drvPath"
  let second ← evalPath nix store system "hydra-dynamic-next-revision" "drvPath"
  let firstPath ← evalPath nix store system "hydra-dynamic-initial-revision" "outPath"
  require (first != second) "the configured scope did not receive two different derivations"
  let known := descriptor provisioned first (some firstPath)
  let unknown := descriptor provisioned second none
  let (selectedFirst, firstMode) ← prepare provisioned nix known
  let (selectedSecond, secondMode) ← prepare provisioned nix unknown
  require (firstMode == .standard && secondMode == .standard)
    "an input-addressed declaration enabled floating builds"
  require (selectedFirst.job.drvPath == first && selectedFirst.job.outputs == #[("out", some firstPath)])
    "the initial revision lost its exact reported path"
  require (selectedSecond.job.drvPath == second && selectedSecond.job.outputs == #[("out", none)])
    "the second revision invented an expected path"

  -- Both this selection and the ordinary second revision omit the expected
  -- path. Only this graph declares a floating output under the selected name.
  let drv ← evalPath nix store system "hydra-floating" "drvPath" (floating := true)
  let floating := { descriptor provisioned drv none with outputName := "dev" }
  let (selected, mode) ← prepare provisioned nix floating
  require (mode == .floating) "preflight missed the floating declaration"
  require (selected.job.outputs == #[("dev", none)] &&
      (← selectedInstallable selected.storeDir selected.job selected.output) == drv ++ "^dev")
    "floating selection lost its name or acquired a path before realization"
  let .error _ ← (prepare provisioned nix { floating with outputName := "ghost" }).toBaseIO
    | throw (IO.userError "preflight accepted an undeclared floating output")
  for declaration in [.deferred, .fixed "digest" "nar"] do
    require (BuildMode.ofDeclaration declaration == .standard)
      "an absent literal path alone enabled floating builds"

  for bad in [{ known with originStore := none }, { known with targetStore := none },
      { known with storeDir := none }, { known with targetStore := some "different" },
      { known with originStore := some "different" }, { known with profile := "other-worker" }] do
    let encoded ← IO.ofExcept (LaunchDescriptor.encode bad)
    require (!(resolve provisioned encoded).isOk) "an omitted or changed route was accepted"
  require (!(resolve provisioned provisioned.profile).isOk) "an alias alone authorized dynamic work"

  let unsupported := { provisioned with systems := #[s!"not-{system}"] }
  let .error _ ← (prepare unsupported nix known).toBaseIO
    | throw (IO.userError "the worker admitted an unsupported required system")
  let .error _ ← (prepare provisioned nix { unknown with outputName := "different" }).toBaseIO
    | throw (IO.userError "the worker admitted a name missing from the observed derivation")
  let .error _ ← (prepare provisioned nix { known with outputPath := some "/nix/store/other" }).toBaseIO
    | throw (IO.userError "the worker admitted a known path contradicted by the derivation")
  let wrongStore := s!"local?root={root}-empty"
  let missing := { provisioned with origin := { client with store := wrongStore } }
  let .error _ ← (prepare missing nix (descriptor missing first none)).toBaseIO
    | throw (IO.userError "an empty store supplied another store's exact derivation")

  IO.println "One provisioned scope checked input-addressed and floating outputs without changing its route."
