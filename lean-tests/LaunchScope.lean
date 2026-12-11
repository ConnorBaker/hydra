import Hydra.Agent.LaunchScope

open Hydra.Agent
open Hydra.Agent.LaunchScope

private def require (test : Bool) (failure : String) : IO Unit :=
  unless test do throw (IO.userError failure)

private def evalPath (nix : System.FilePath) (store system name field : String) : IO String := do
  let expression := r#"let job = derivation {
    name = "TEST_NAME"; system = "TEST_SYSTEM"; builder = "/test/builder";
  }; in job.TEST_FIELD"#
  let expression := ((expression.replace "TEST_NAME" name).replace "TEST_SYSTEM" system)
    |>.replace "TEST_FIELD" field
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
    IO ExecutionAuthority.NixSelection := do
  let encoded ← IO.ofExcept (LaunchDescriptor.encode descriptor)
  let ⟨_, launch⟩ ← IO.ofExcept (resolve scope encoded)
  let selected ← launch.prepare nix
  return selected.launch.selection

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
  let selectedFirst ← prepare provisioned nix known
  let selectedSecond ← prepare provisioned nix unknown
  require (selectedFirst.job.drvPath == first && selectedFirst.job.outputs == #[("out", some firstPath)])
    "the initial revision lost its exact reported path"
  require (selectedSecond.job.drvPath == second && selectedSecond.job.outputs == #[("out", none)])
    "the second revision invented an expected path"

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

  IO.println "One provisioned scope checked two fresh derivations without changing its route."
