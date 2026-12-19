import HydraQueueSQLite.DurableQueue
import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import HydraStore.DerivationFootprint
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraAdmissionSQLite.GrantProposalJournal
import HydraNixExecution.LaunchScope
import HydraNixExecutionRecovery.Boundary
import HydraQueueNixLaws.Planning.WorkerLocality

open Hydra.Agent
open Hydra.Agent.LaunchScope
open Hydra.Agent.NixExecutionBoundary (BuildMode)

private def require (test : Bool) (failure : String) : IO Unit :=
  unless test do throw (IO.userError failure)

private def evalPath (nix : System.FilePath) (store system name field : String)
    (floating := false) (inputs := false) : IO String := do
  let expression := r#"let job = derivation {
    TEST_DECLARATION
    TEST_INPUTS
    name = "TEST_NAME"; system = "TEST_SYSTEM"; builder = "/test/builder";
  }; in job.TEST_FIELD"#
  let expression := ((expression.replace "TEST_NAME" name).replace "TEST_SYSTEM" system)
    |>.replace "TEST_FIELD" field
    |>.replace "TEST_DECLARATION" (if floating then
      r#"__contentAddressed = true; outputs = [ "out" "dev" ];"# else "")
  let expression := expression.replace "TEST_INPUTS" (if inputs then
    (r#"shared = builtins.toFile "common" "SHARED"; own = builtins.toFile "NAME" "OWN";"#
      |>.replace "NAME" name |>.replace "SHARED" (String.ofList (List.replicate 256 's'))
      |>.replace "OWN" (String.ofList (List.replicate 128 'x'))) else "")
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



private inductive Comparison where
  | detached | scalar | missing | stale | budget | joint
  deriving BEq, Repr

-- The fixture exclusively owns all three stores. No registrations change
-- between the first source read and the last authority check. The source
-- supplies both jobs. A has their shared input, B has both private inputs.
open Hydra.Controller.Planning.WorkerLocality in
private def checkRoster (nix nixStore sqlite : System.FilePath) (system source a b : String)
    (left right : LaunchDescriptor.Expected) (test : Comparison) (dir : System.FilePath) :
    IO Unit := do
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "grants.sqlite"
  let limits : Array ResourceReservation.Limit := #[⟨"slot", 2⟩]
  let demand : Array ResourceReservation.Charge := #[⟨"slot", 1⟩]
  let route (id : Nat) := Json.mkObj [("claimant", toJson (toString id)),
    ("host", toJson "127.0.0.1"), ("port", toJson (50000 + id))]
  let worker (id : Nat) (target : String) :=
    (route id).setObjVal! "footprintScope" (toJson target) |>.setObjVal! "launchScopes"
      (toJson #[Json.mkObj [("key", toJson left.profile), ("originStore", toJson source),
        ("targetStore", toJson target), ("storeDir", toJson left.storeDir), ("systems", toJson #[system])]])
  let queue : DurableQueue.Config ← IO.ofExcept <| Lean.fromJson? <| Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson registrations), ("ledger", toJson ledger),
    ("pool", toJson "joint"), ("resourceLimits", toJson limits), ("evaluationScopes", .arr #[]),
    ("realizationWorkers", toJson #[route 1, route 2]),
    ("realizationEligibility", Json.mkObj [("nix", toJson nix), ("nixStore", toJson nixStore),
      ("workers", toJson #[worker 1 a, worker 2 b])])]
  let some policy := queue.realizationEligibility | throw (IO.userError "missing roster policy")
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let launch (job : LaunchDescriptor.Expected) (target : String) :=
    IO.ofExcept (LaunchDescriptor.encode {job with targetStore := some target})
  let placement (id : Nat) (work : String) := Json.mkObj [
    ("id", toJson (toString id)), ("worker", toJson s!"worker-{id}"),
    ("claimant", toJson (toString id)), ("operation", toJson (toString (10 + id))),
    ("descriptor", toJson work), ("demand", toJson demand)]
  let mut keys := #[]
  for job in [left, right] do
    let offers := #[placement 1 (← launch job a), placement 2 (← launch job b)]
    let evidence := (Json.mkObj [("placements", toJson offers)]).compress.toUTF8
    let .registered key ← jobs.ensure ⟨⟨⟨1, 0⟩, [job.derivationPath], job.outputName⟩, 0, evidence⟩
      | throw (IO.userError "missing roster job")
    keys := keys.push (key, job)
  let store ← ResourceReservedSQLite.openStore sqlite ledger "joint" limits
  let calls ← IO.mkRef #[]
  let note := fun (tag : String) => calls.modify (·.push tag)
  let provider : Roster.Provider := fun q deadline => do
    note "read"
    if test == .missing then return none
    let mut rows := #[]
    for item in q.items do
      unless item.store == a || item.store == b do return none
      let selected ← IO.ofExcept (policy.select item.grant)
      unless selected.expected.targetStore == some item.store do return none
      let some paths ← Hydra.Store.DerivationFootprint.missingRoot nix ⟨nixStore, source⟩
          ⟨nixStore, item.store⟩ "/nix/store" item.root deadline | return none
      rows := rows.push (⟨q.scope, item, paths⟩ : Roster.Reply)
    let #[ax, bx, ay, byRow] := rows | return none
    let cost := fun (row : Roster.Reply) => (row.missing.toList.map Prod.snd).sum
    let shared := bx.missing.filter (byRow.missing.contains ·)
    unless ax.item.store == a && ay.item.store == a && bx.item.store == b && byRow.item.store == b &&
        !ax.missing.any (ay.missing.contains ·) && shared.size == 1 &&
        cost ax < cost bx && cost ay < cost byRow &&
        cost bx + cost byRow < cost ax + cost ay + (shared.toList.map Prod.snd).sum do return none
    note "joint"
    return some rows
  let acquire : Roster.Acquire := fun _ => do
    note "acquire"
    return some ⟨dir.toString, "isolated-stores", Roster.commonSource provider,
      (do note "current"; return test != .stale), note "release"⟩
  let live := Roster.refine IO.monoMsNow ⟨10000,4⟩ policy (if test == .budget then 3 else 4) acquire
  if test == .scalar then
    let observe : Observe := fun _ target call _ => do
      let selected ← IO.ofExcept (policy.select call)
      unless selected.expected.targetStore == some target do return none
      let some bytes ← Hydra.Store.DerivationFootprint.estimate nix ⟨nixStore, source⟩
          ⟨nixStore, target⟩ "/nix/store" selected.expected.derivationPath | return none
      note s!"scalar/{target}"
      return some bytes
    let scalar := {queue with workerLocality := some ⟨⟨10000,4⟩, .perOffer⟩}
    discard <| DurableQueue.run scalar true (observeWorker := some observe)
  else
    discard <| DurableQueue.run queue true (live := if test == .detached then none else some live)
  let expected := match test with
    | .detached | .budget => #[]
    | .scalar => #[s!"scalar/{a}",s!"scalar/{b}",s!"scalar/{a}",s!"scalar/{b}"]
    | .missing => #["acquire","read","release"]
    | .stale | .joint => #["acquire","read","joint","current","release"]
  let events ← calls.get
  require (events == expected) s!"{repr test} unexpected roster trace {events}"
  let held ← store.authority.held
  require (held.size == 2) "expected two held reservations"
  for (key, job) in keys do
    let some grant ← store.authority.dispatch key | throw (IO.userError "missing roster grant")
    let binding ← IO.ofExcept (ResourceReservation.Binding.encode
      ⟨← launch job (if test == .joint then b else a), demand⟩)
    require (grant.assignment == 0 && held.contains (key, grant.assignment) &&
        grant.claimant == (if test == .joint then 2 else 1) &&
        grant.operation == grant.claimant + 10 && grant.descriptor == binding)
      s!"{repr test} changed the wrong reservation"
  require ((← store.capacity) == #[⟨"slot",2,2⟩]) "joint pricing lost a charge"

private def rosterStores (nix nixStore sqlite : System.FilePath) (system source a b : String)
    (scope : Scope) : IO Unit := do
  let path (name field : String) := evalPath nix source system name field false true
  let left := descriptor scope (← path "joint-x" "drvPath") none
  let right := descriptor scope (← path "joint-y" "drvPath") none
  let copy (target : String) (paths : Array String) := do
    let result ← IO.Process.output {cmd := nix.toString, args :=
      #["--offline", "copy", "--from", source, "--to", target] ++ paths}
    require (result.exitCode == 0) result.stderr
  copy a #[← path "joint-x" "shared"]
  copy b #[← path "joint-x" "own", ← path "joint-y" "own"]
  for test in [Comparison.detached, .scalar, .missing, .stale, .budget, .joint] do
    IO.FS.withTempDir (checkRoster nix nixStore sqlite system source a b left right test)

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
  rosterStores nix nixStore sqlite system store s!"local?root={root}-a" s!"local?root={root}-b" provisioned
  IO.println "One provisioned scope checked input-addressed and floating outputs without changing its route."
