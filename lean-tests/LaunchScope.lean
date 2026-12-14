import HydraQueue.DurableQueue
import HydraRegistrySql.SQLiteJobsetRunRegistry
import HydraRegistrySql.SQLiteRealizationRegistration
import HydraCompletion.ResourceReservedSQLite
import HydraAdmission.SQLiteGrantProposalJournal
import HydraNixExecution.LaunchScope
import HydraNixExecution.NixExecutionBoundary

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

open Hydra.Completion Hydra.Controller
open Lean (Json toJson)

/-- Keep the dispatch scoped to the worker's private origin. The controller
can see the same derivation only through its configured metadata replica. -/
private def checkAdmission (nix nixStore sqlite : System.FilePath) (store system : String)
    (job : LaunchDescriptor.Expected) (paged : Bool) (dir : System.FilePath) : IO Unit := do
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "grants.sqlite"
  let limits : Array ResourceReservation.Limit := #[⟨"slot", 1⟩]
  let demand : Array ResourceReservation.Charge := #[⟨"slot", 1⟩]
  let target := "worker"
  let request := { job with originStore := some "worker-origin", targetStore := some target }
  let descriptor ← IO.ofExcept (LaunchDescriptor.encode request)
  let placement (claim : Nat) := Json.mkObj [
    ("id", toJson (toString claim)), ("worker", toJson s!"worker-{claim}"),
    ("claimant", toJson (toString claim)), ("operation", toJson (toString (claim + 10))),
    ("descriptor", toJson descriptor), ("demand", toJson demand)]
  let route (claim : Nat) := Json.mkObj [("claimant", toJson (toString claim)),
    ("host", toJson "127.0.0.1"), ("port", toJson (50000 + claim))]
  let worker (claim : Nat) (allowed : String) :=
    (route claim).setObjVal! "launchScopes" (toJson #[Json.mkObj [
      ("key", toJson job.profile), ("originStore", toJson "worker-origin"),
      ("targetStore", toJson target), ("metadataStore", toJson store),
      ("storeDir", toJson job.storeDir), ("systems", toJson #[allowed])]])
  let other := s!"unsupported-{system}"
  let config (second : String) := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson registrations), ("ledger", toJson ledger),
    ("pool", toJson "system-check"), ("resourceLimits", toJson limits),
    ("evaluationScopes", toJson (#[] : Array String)),
    ("realizationWorkers", toJson #[route 1, route 2]),
    ("realizationEligibility", Json.mkObj [("nix", toJson nix), ("nixStore", toJson nixStore),
      ("workers", toJson #[worker 1 other, worker 2 second])])]
  let decode (json : Json) := Lean.fromJson? (α := DurableQueue.Config) json
  require (!(decode ((config system).setObjVal! "realizationEligibility" .null)).isOk)
    "null policy silently disabled admission checks"
  require (!(decode ((config system).setObjVal! "realizationWorkers" (toJson #[route 1, route 1]))).isOk)
    "a different dispatch topology reused a capability"
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let evidence := (Json.mkObj [("placements", toJson #[placement 1, placement 2])]).compress.toUTF8
  let .registered key ← jobs.ensure ⟨⟨⟨1, 0⟩, ["job"], job.outputName⟩, 0, evidence⟩
    | throw (IO.userError "could not register scoped realization")
  let queue ← IO.ofExcept (decode (config system))
  let blocked ← IO.ofExcept (decode (config other))
  discard <| DurableQueue.run blocked true
  let store ← ResourceReservedSQLite.openStore sqlite ledger "system-check" limits
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "system-check"
  require ((← store.authority.held).isEmpty && (← journal.pending).isEmpty)
    "unsupported systems consumed capacity or prepared a grant"
  let some policy := queue.realizationEligibility | throw (IO.userError "missing eligibility policy")
  let readings ← IO.mkRef 0
  let transient := policy.withResolver fun {scope} {_} launch source => do
    if scope.systems.contains system then
      readings.modify (· + 1)
      if (← readings.get) > 1 then throw (IO.userError "lost origin after planning")
    policy.resolve launch source
  let changed := { queue with realizationEligibility := some transient }
  discard <| DurableQueue.run changed true
  require ((← readings.get) == 2 && (← store.authority.held).isEmpty && (← journal.pending).isEmpty)
    "a lost eligibility observation at submission left a proposal or a hold"
  let binding ← IO.ofExcept (ResourceReservation.Binding.encode ⟨descriptor, demand⟩)
  if paged then
    discard <| DurableQueue.run { queue with registrationPageSize := some 1 } true
    let some grant ← store.authority.dispatch key | throw (IO.userError "missing eligible offer")
    require (grant.claimant == 2 && grant.operation == 12 && grant.descriptor == binding &&
        (← store.authority.held).size == 1) "a stale first worker blocked the compatible alternative"
    return ()
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨key, 12, ⟨2, none, binding⟩⟩
  let .pending ← journal.prepare call | throw (IO.userError "failed to retain prepared proposal")
  discard <| DurableQueue.run blocked true
  require ((← journal.pending) == #[call] && (← store.authority.held).isEmpty)
    "a pending proposal bypassed the current system check"
  store.authority.reserve key
  let .grant (.recorded (.granted assignment)) ← store.authority.grant key call.operation call.request
    | throw (IO.userError "failed to simulate a lost grant reply")
  discard <| DurableQueue.run changed true
  require ((← readings.get) == 2 && (← journal.pending).isEmpty &&
    (← store.authority.held) == #[(key, assignment)])
    "recovery depended on a new eligibility observation"
  let some grant ← store.authority.dispatch key | throw (IO.userError "lost original dispatch")
  require (grant.claimant == 2 && grant.operation == 12 && grant.descriptor == binding)
    "eligibility altered the committed grant"


def main (arguments : List String) : IO Unit := do
  let [nix, nixStore, system, root, sqlite] := arguments
    | throw (IO.userError "expected pinned NIX NIX-STORE SYSTEM and a fresh private STORE directory and SQLITE")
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

  IO.FS.withTempDir (checkAdmission nix nixStore sqlite store system known true)
  IO.FS.withTempDir (checkAdmission nix nixStore sqlite store system floating false)
  IO.println "One provisioned scope checked input-addressed and floating outputs without changing its route."
