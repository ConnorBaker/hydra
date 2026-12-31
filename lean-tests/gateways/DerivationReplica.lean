import HydraQueueSQLite.NamedRealizationConsumer
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerServer.Grpc
import HydraWorker.NamedAuthority.Worker
import HydraElasticitySQLite.WarmPool
import HydraNixExecution.Agent
import HydraNixExecution.LaunchScope.InputRetention
import HydraNixExecution.LaunchScope.Footprint
import HydraWorkerFilesystem.ExecutionBoundary
import HydraNixApi.Iets.Report
import HydraStore.DerivationFootprint
import HydraQueueNixLaws.ReportMaterialization.Derivation.Query
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraWorkerServerLaws.Grpc
import HydraQueueSQLiteLaws.NamedRealizationConsumer
import HydraTestSupport.Assertions

open Hydra.Controller
open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Store
open Hydra.Store.DerivationReplica (Endpoint)
open Hydra.TestSupport (require)

private def checked (executable : System.FilePath) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := executable.toString, args }
  require (result.exitCode == 0) result.stderr
  return result.stdout

private def endpoint (nixStore root : System.FilePath) (name : String) : Endpoint :=
  ⟨⟨nixStore, "local?root=" ++ (root / name).toString⟩, ⟨name, "replica-fixture", "/nix/store"⟩⟩

private def valid (source : Endpoint) (path : String) : IO Bool := do
  let check ← IO.Process.output {
    cmd := source.client.executable.toString
    args := #["--store", source.client.store, "--check-validity", "--", path]
  }
  return check.exitCode == 0

-- Use a successful inventory call for absence. An inaccessible store is not cold.
private def requireAbsent (store : Endpoint) (paths : List String) : IO Unit := do
  let missing ← checked store.client.executable
    (#["--store", store.client.store, "--check-validity", "--print-invalid", "--"] ++ paths.toArray)
  let absent := missing.splitOn "\n"
  require (paths.all (absent.contains ·)) "expected the requested paths to be absent"

private def collect (store : Endpoint) : IO Unit := do
  discard <| checked store.client.executable #["--store", store.client.store, "--gc"]

private def namedJob (nix : System.FilePath) (origin : Endpoint) (system builder : String) : IO String := do
  let path ← checked nix #["--store", origin.client.store, "store", "add-path",
    "--name", "hydra-replica-builder", "--", builder]
  let source := (Lean.toJson path.trimAscii.toString).compress
  let system := (Lean.toJson system).compress
  let expression := r#"
    let input = builtins.toFile "hydra-replica-input" "replicated payload\n";
        job = derivation {
          name = "hydra-replica";
          system = "# ++ system ++ r#";
          builder = builtins.storePath "# ++ source ++ r#";
          args = [ "-c" "IFS= read -r text < \"$1\"; printf \"%s\\n\" \"$text\" > \"$out\""
            "hydra-replica-fixture" input ];
        };
    in { attrPath = [ "ci" "replica" ]; inherit (job) drvPath; outputs.out = job.outPath; }
  "#
  checked nix #["--store", origin.client.store, "eval", "--impure", "--json", "--expr", expression]

private def corrupt (chmod file : System.FilePath) : IO Unit := do
  discard <| checked chmod #["u+w", "--", file.toString]
  IO.FS.writeFile file "Replicated payload\n"

private def attempt : Attempt := ⟨23, 7⟩
private def input : InputObservation Nat String String := ⟨86, "replica source", "fixture invocation"⟩
private def binding : String := "provisioned origin"
private def name : List String := ["ci", "replica"]

private def materialize (raw : String) : IO (ReportMaterialization.State String Nat String String) := do
  let report ← IO.ofExcept ((Iets.parseLine raw).mapError IO.userError)
  let reader : Reader String (Iets.Report × String) IetsJournal.TerminalOutcome :=
    ⟨fun _ _ _ => pure (.page ⟨attempt, binding, 0, #[⟨0, (report, raw)⟩], none⟩)⟩
  let registry : RealizationHandoff.Registry Attempt (List String) Unit Unit := {
    ensure := fun _ => throw (IO.userError "the observation must not launch a realization")
    observe := pure #[]
  }
  let initial := ReportMaterialization.State.initial attempt input (fun _ => binding)
  let .ok progress ← ReportMaterialization.step reader registry initial 1 (fun _ => #[]) (fun _ _ => ())
    | throw (IO.userError "the attributed positive observation did not materialize")
  return progress.state

private structure CliFixture where
  executable : String
  nix : String
  nixStore : String
  sqlite : String
  database : System.FilePath
  primary : Endpoint

private def CliFixture.send (cli : CliFixture) (args : Array String) (input : String) :
    IO IO.Process.Output :=
  IO.Process.output { cmd := cli.executable, args } (some input)

private def CliFixture.schedule (cli : CliFixture) (report id : String) : IO String := do
  let report ← IO.ofExcept (Lean.Json.parse report)
  let request := Lean.Json.mkObj [
    ("source", Lean.Json.mkObj [("id", .str id), ("effectiveInputs", .str input.effectiveInputs),
      ("provenance", .str input.provenance)]),
    ("selection", Lean.Json.mkObj [("name", Lean.toJson name), ("output", .str "out")]),
    ("reports", .arr #[report])]
  let scheduled ← cli.send #["schedule"] request.compress
  require (scheduled.exitCode == 0) scheduled.stdout
  return scheduled.stdout

private def CliFixture.record (cli : CliFixture) (scheduled key origin : String) :
    IO IO.Process.Output :=
  cli.send #["agent", "record-origin", cli.nix, cli.nixStore, origin, "/nix/store",
    cli.sqlite, cli.database.toString, key] scheduled

private def CliFixture.realize (cli : CliFixture) (scheduled key : String) (worker : Endpoint)
    (replicas : Array String) : IO IO.Process.Output :=
  cli.send (#["agent", "from-replicas", cli.nix, cli.nixStore, worker.client.store, "/nix/store",
    cli.sqlite, cli.database.toString, key, cli.primary.client.store] ++ replicas) scheduled

private def CliFixture.snapshot (cli : CliFixture) : IO String :=
  checked cli.sqlite #["-batch", "-bail", "-init", "/dev/null", "--", cli.database.toString,
    "SELECT hex(attribution), hex(selection), hex(metadata) FROM hydra_derivation_origin_witnesses;"]

private def checkCliRecovery (cli : CliFixture) (scheduled changed snapshot : String)
    (worker damaged replica : Endpoint) (drv output : String) : IO Unit := do
  let choices := #[damaged.client.store, replica.client.store]
  require ((← cli.realize scheduled "missing" worker choices).exitCode == 1)
    "a replica supplied a derivation without a protected origin witness"
  require ((← cli.realize changed "job" worker choices).exitCode == 1)
    "a different input attribution reused the original derivation witness"
  require ((← cli.record scheduled "replacement" replica.client.store).exitCode == 2)
    "recording reassigned the registry to a replica after the primary disappeared"
  require ((← cli.record scheduled "missing" cli.primary.client.store).exitCode == 2)
    "recording supplied missing evidence after the primary disappeared"
  require ((← cli.record scheduled "job" cli.primary.client.store).exitCode == 0)
    "an exact recording replay required the unavailable primary"
  require ((← cli.realize scheduled "job" worker #[damaged.client.store]).exitCode == 1 &&
    !(← valid worker drv) && (← cli.snapshot) == snapshot)
    "a failed lookup or corrupt source changed the witness or the worker store"
  let realized ← cli.realize scheduled "job" worker choices
  require (realized.exitCode == 0 && (← valid worker output) && (← cli.snapshot) == snapshot)
    realized.stdout
  let response ← IO.ofExcept (Lean.Json.parse realized.stdout)
  let work ← IO.ofExcept (response.getObjVal? "work")
  let actual ← IO.ofExcept (work.getObjVal? "realization")
  let outputs ← IO.ofExcept (actual.getObjVal? "outputs")
  require ((actual.getObjValAs? String "drvPath").toOption == some drv &&
    (outputs.getObjValAs? String "out").toOption == some output)
    "the restarted agent changed the selected derivation or output"

section
open Hydra.Agent Hydra.Completion Lean
open Hydra.Agent.LaunchScope.Preparation

-- The managed action shares the checked local store. A fresh permission
-- must still consult the advertisement when all inputs are already present.
private def managedStart (nix sqlite root : System.FilePath) (cache warm : Endpoint)
    (job : Iets.Job) (output system : String) : IO Unit := do
  let db := root / "managed.sqlite"
  let store := (← ResourceReservedSQLite.openStore sqlite db "managed" #[⟨"cpu", 1⟩]).authority
  let some lineage := store.lineage | throw (IO.userError "missing managed lineage")
  ReservationScope.openNamedSQLite sqlite db
  let journal ← Recovery.openNamedSQLite sqlite db (some lineage)
  let key : Key := ⟨21, 4⟩
  let selector := some warm.client.store
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"builder", job.drvPath, "out", some output, some "/nix/store", selector, selector⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  store.reserve key
  let .grant (.recorded (.granted 0)) ← store.grant key 9 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing managed grant")
  let some dispatch ← store.dispatch key | throw (IO.userError "missing managed dispatch")
  let handle : Control.DispatchHandle := ⟨key, dispatch⟩
  let hits ← IO.mkRef (0 : Nat)
  let gate ← IO.mkRef false
  let directory := root / "execution"
  let physical ← ExecutionBoundary.Boundary.openNew directory
  let boundary := physical.managed fun assigned => do
    require (assigned == handle) "changed managed handle"
    hits.modify (· + 1)
    let deadline := (← IO.monoMsNow) + 30000
    while !(← gate.get) do
      require ((← IO.monoMsNow) < deadline) "execution gate timed out"
      IO.sleep 50
    realize nix warm.client "/nix/store" job "out"
  let profile : ProvisionedScope :=
    ⟨⟨"builder", warm.client, warm.client, "/nix/store", #[system]⟩, .direct cache.client⟩
  let scopes := Std.HashMap.emptyWithCapacity.insert "builder" profile
  let owner : InputRetention := ⟨directory, lineage.identity, "managed", boundary⟩
  let managed := owner.managed nix scopes
  let route : NamedAuthority.Route := ⟨owner.history, owner.scope, dispatch.claimant⟩
  let retry := InputRetention.retry directory nix profile route lineage.identity journal
  let cursor : Recovery.ManagedCursor := ⟨key, dispatch.assignment⟩
  let refuse := do
    let .error err ← (retry cursor).toBaseIO | throw (IO.userError "released pending inputs")
    require (err.toString == "input use is not confirmed closed") "wrong pending diagnosis"
  let id := managed.identity handle
  let interrupt ← IO.mkRef true
  let worker ← ExecutionAuthority.openManagedWorker store journal managed
  let worker := worker.withLaunchCheck fun h => do
    unless ← owner.preflight nix scopes h do return false
    -- Run cleanup at the cut between successful preparation and claim.
    refuse
    let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "claim preceded collection")
    collect warm
    require ((← valid warm job.drvPath) && !(← valid warm output)) "lost inputs or prebuilt output"
    if ← interrupt.get then
      interrupt.set false
      throw (IO.userError "interrupted after input retention")
    return true
  let .bound ← worker.bind handle | throw (IO.userError "managed bind")
  let some drv := (System.FilePath.mk job.drvPath).fileName | throw (IO.userError "missing basename")
  let info := root / "binary-cache" / ((drv.take 32).toString ++ ".narinfo")
  let hidden := root / "hidden.narinfo"
  IO.FS.rename info hidden
  let .error _ ← (worker.start handle).toBaseIO | throw (IO.userError "started without advertisement")
  let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "early managed claim")
  require ((← hits.get) == 0 && (← store.held) == #[(key, 0)] && (← store.dispatch key) == some dispatch &&
    (← valid warm job.drvPath) && !(← valid warm output)) "lost charge or started despite absent advertisement"
  IO.FS.rename hidden info
  IO.FS.writeFile (directory / "inputs") "unavailable"
  let .error _ ← (worker.start handle).toBaseIO | throw (IO.userError "launched without input registry")
  let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "claim before retention")
  require ((← hits.get) == 0 && (← store.held) == #[(key, 0)]) "retention failure changed the hold"
  IO.FS.removeFile (directory / "inputs")
  -- All archives remain offline. A warm quote cannot authorize a different
  -- operation even with the same occurrence, worker and descriptor.
  let quote (raw : String) := do
    let .ok job := LaunchDescriptor.NamedCapacity.select raw | return none
    footprint nix scopes #[job]
  require ((← quote dispatch.descriptor) == some 0) "warm input footprint unavailable"
  let .error stopped ← (worker.start handle).toBaseIO | throw (IO.userError "missed interruption")
  require (stopped.toString == "interrupted after input retention") "unexpected preflight failure"
  let (registry, _) ← owner.registry nix profile.launch
  let some original ← registry.lookupReference id.occurrence | throw (IO.userError "missing early pin")
  let .retained pin ← registry.observeReference original "interrupted"
    | throw (IO.userError "interrupted input binding is not live")
  let source := (endpoints profile.launch cache.client handle).1
  let (artifact, table) ← PublicationEvidence.advertiseAt nix source.client source.scope job.drvPath
  require (pin.observation.roots == #[artifact] && PublicationEvidence.sameMetadata table pin.original)
    "retained inputs differ from the current advertisement"
  let crossed := { handle with dispatch := { dispatch with operation := dispatch.operation + 1 } }
  require (boundary.occurrence crossed == id.occurrence &&
    (← quote crossed.dispatch.descriptor) == some 0) "changed occurrence or quote"
  let .error conflict ← (owner.preflight nix scopes crossed).toBaseIO
    | throw (IO.userError "different operation adopted the retained inputs")
  require (conflict.toString == "retention key conflicts with a different closure")
    "crossed preflight failed before comparing the attachment"
  let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "preflight claimed permission")
  require ((← store.held) == #[(key, 0)] && (← store.dispatch key) == some dispatch &&
    (← hits.get) == 0 && (← quote dispatch.descriptor) == some 0) "changed grant, execution or warm footprint"
  let .started ← worker.start handle | throw (IO.userError "managed retry failed")
  IO.FS.rename info hidden
  let .existing ← worker.start handle | throw (IO.userError "duplicate Start repeated preparation")
  IO.FS.rename hidden info
  let .claimed ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "missing managed launch")
  let some ref ← registry.lookupReference id.occurrence | throw (IO.userError "missing input binding")
  require (ref == original) "warm retry changed the input binding"
  let entered := (← IO.monoMsNow) + 20000
  while (← hits.get) == 0 do
    require ((← IO.monoMsNow) < entered) "missing managed entry"
    IO.sleep 50
  refuse
  let .claimed ← journal.retire ⟨key, dispatch⟩ | throw (IO.userError "retirement lost claim")
  refuse
  require (← managed.quiesce id handle).isNone "running occurrence released inputs"
  gate.set true
  let deadline := (← IO.monoMsNow) + 30000
  repeat
    if let some ⟨_, some result⟩ ← worker.observe handle then
      let bundle ← IO.ofExcept result
      require ((← hits.get) == 1 && bundle.outputs == #[("out", output)] &&
        (← store.held) == #[(key, 0)]) "managed retry changed output, action count or hold"
      break
    require ((← IO.monoMsNow) < deadline) "managed action did not finish"
    IO.sleep 50

  -- Contention with another preparation must not stall settlement.
  let crossed := {owner with history := "other"}
  let some (quiet, .error mismatch) ← crossed.quiesce nix scopes id handle
    | throw (IO.userError "crossed history released inputs")
  require (mismatch.toString == "input attachment mismatch") "wrong mismatch diagnosis"
  let binding := directory / "inputs" / (id.occurrence ++ ".json")
  IO.FS.rename binding (root / "missing")
  let some (_, .error missing) ← owner.quiesce nix scopes id handle
    | throw (IO.userError "missing input binding appeared released")
  require (missing.toString == "missing input binding") "wrong missing diagnosis"
  IO.FS.rename (root / "missing") binding
  IO.FS.withFile (directory / "inputs" / ".lock") .append fun lock => do
    lock.lock
    try
      let some (_, .error busy) ← owner.quiesce nix scopes id handle
        | throw (IO.userError "cleanup skipped the registry lock")
      require (busy.toString == "input registry busy") "wrong busy diagnosis"
      let some .quiescent ← worker.confirmQuiescence handle | throw (IO.userError "join failed")
      let .settled true ← worker.settle handle | throw (IO.userError "cleanup blocked settlement")
      require (← store.held).isEmpty "settled capacity still held"
    finally lock.unlock
  let .retained _ ← registry.observeReference ref "joined" | throw (IO.userError "inputs lost before release")
  let .mismatch ← InputRetention.retry directory nix profile {route with claimant := 20} lineage.identity journal cursor
    | throw (IO.userError "another claimant released inputs")
  let .released ← retry cursor | throw (IO.userError "journal cleanup failed")
  let .released ← registry.observeReference ref "retry" | throw (IO.userError "journal cleanup missed pin")
  for _ in [:2] do
    let some (replayed, .ok ()) ← owner.quiesce nix scopes id handle
      | throw (IO.userError "cleanup replay failed")
    require (replayed == quiet) "cleanup changed the join evidence"
  let .released ← registry.observeReference ref "retired" | throw (IO.userError "inputs still pinned")
  -- An abandoned preparation has no physical decision. Only an existing
  -- unused tombstone permits cleanup, even after a competing Start probe.
  let next : Key := ⟨22, 4⟩
  store.reserve next
  let .grant (.recorded (.granted 0)) ← store.grant next 10 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing abandoned grant")
  let some other ← store.dispatch next | throw (IO.userError "missing abandoned dispatch")
  let abandoned : Control.DispatchHandle := ⟨next, other⟩
  let whereAt : Recovery.ManagedCursor := ⟨next, other.assignment⟩
  require (← owner.preflight nix scopes abandoned) "second preparation rejected"
  let .error _ ← (retry whereAt).toBaseIO | throw (IO.userError "unrecorded use appeared unused")
  let .unused ← journal.retire ⟨next, other⟩ | throw (IO.userError "unused tombstone missing")
  let .released ← retry whereAt | throw (IO.userError "unused preparation remained pinned")
  let some reader := journal.managed | throw (IO.userError "missing occurrence journal")
  let .refused ← reader.claim ⟨next, other⟩ (managed.identity abandoned)
    | throw (IO.userError "late launch acquired a cleaned occurrence")
  require ((← store.held) == #[(next, 0)] && (← hits.get) == 1) "cleanup changed capacity or execution"
  collect warm
  requireAbsent warm [job.drvPath]

private def transport (server : _root_.Grpc.Server) : WorkerDispatch.ScopedTransport :=
  WorkerDispatch.ScopedTransport.viaGrpc fun service method bytes => do
    let some ⟨_, _, .clientStream call⟩ := server.methods.find? fun m => m.service == service && m.method == method
      | throw (IO.userError "missing handler")
    let (body, status) ← call #[bytes]
    return ⟨status, body, #[], _root_.Grpc.Metadata.trailersOnly status⟩

-- Exercise scoped worker commands in process. Each worker has fresh state.
-- Explicit ledger reopens stand in for the scaler observing a different Pod.
private def replaceWorker (nix sqlite root : System.FilePath) (cache cold : Endpoint)
    (job : Iets.Job) (output system : String) : IO Unit := do
  let db := root / "queue.sqlite"
  let cfg := root / "queue.json"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]
  let config := json% { sqlite: $(sqlite.toString), ledger: $(db.toString), pool: "fixture",
    resourceLimits: $(toJson limits), realizationWorkers: [{claimant: "19", host: "localhost", port: 1}] }
  IO.FS.writeFile cfg config.compress
  discard <| SQLiteHistory.query sqlite db "
    CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
    INSERT INTO hydra_queue_registration_binding VALUES(1);
    CREATE TABLE hydra_queue_capacity_mode(mode TEXT);
    INSERT INTO hydra_queue_capacity_mode VALUES('named');" (create := true)
  let store ← ResourceReservedSQLite.openStore sqlite db "fixture" limits
  let ledger := store.authority
  let some lineage := ledger.lineage | throw (IO.userError "lineage")
  discard <| Recovery.openNamedSQLite sqlite db (some lineage)
  ReservationScope.prepareSQLite sqlite db .named lineage
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named lineage
  let (history, some scope) ← inspect | throw (IO.userError "scope")
  let gate ← WarmPool.SQLite.openLedger sqlite db lineage scope #[19]
  let pin : NamedAuthority.Route := ⟨history, scope, 19⟩
  let warm ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  let service := NamedAuthority.serve pin inspect ledger warm
  let key : Key := ⟨17, 3⟩
  let old ← IO.ofExcept (WorkerInstance.parse "pod-A")
  let fresh ← IO.ofExcept (WorkerInstance.parse "pod-B")
  gate.reopen 19 old
  let selector := some cold.client.store
  let inner ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"builder", job.drvPath, "out", some output, some "/nix/store", selector, selector⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", 1⟩]⟩)
  let profile : ProvisionedScope :=
    ⟨⟨"builder", cold.client, cold.client, "/nix/store", #[system]⟩, .direct cache.client⟩
  let scopes := ({} : Std.HashMap String ProvisionedScope).insert "builder" profile
  let hits ← IO.mkRef (#[] : Array WorkerInstance)
  let failures ← IO.mkRef (#[] : Array WorkerInstance)
  let sweep := fun server => NamedRealizationConsumer.runFile cfg 0 100 true (fun _ => transport server)
  let make := fun instanceId => do
    let worker ← NamedAuthority.openWorker pin service (fun _ => do
      hits.modify (·.push instanceId)
      realize nix cold.client "/nix/store" job "out") true (.bound instanceId)
    let work := fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d
    let worker := worker.withLaunchCheck fun handle => do
      try preflight nix scopes work handle
      catch cause =>
        failures.modify (·.push instanceId)
        throw cause
    return (worker, sweep (Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
      (· == descriptor) (some ⟨inspect, 19⟩)))
  ledger.reserve key
  sweep _root_.Grpc.Server.empty
  let (_, prior) ← make old
  let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing grant")
  let some dispatch ← ledger.dispatch key | throw (IO.userError "missing dispatch")
  let .error _ ← prior.toBaseIO | throw (IO.userError "expected stage failure")
  let .unrecorded ← warm.journal.read ⟨key, dispatch⟩ | throw (IO.userError "early claim")
  require ((← failures.get) == #[old] && (← hits.get).isEmpty && (← ledger.held) == #[(key, 0)] &&
    (← ledger.dispatch key) == some dispatch && !(← valid cold output))
    "failed staging changed the pending grant or started a build"
  IO.FS.rename (root / "binary-cache" / "offline") (root / "binary-cache" / "nar")
  gate.reopen 19 fresh
  let (_, replacement) ← make fresh
  let deadline := (← IO.monoMsNow) + 30000
  repeat
    replacement
    if (← ledger.held).isEmpty then break
    require ((← IO.monoMsNow) < deadline) "replacement did not settle"
    IO.sleep 100
  let .retiredClaimed ← warm.journal.read ⟨key, dispatch⟩ | throw (IO.userError "not retired")
  let some base := (System.FilePath.mk output).fileName | throw (IO.userError "missing output basename")
  require ((← hits.get) == #[fresh] && (← valid cold output) &&
    (← IO.FS.readFile (root / "cold" / "nix" / "store" / base)) == "replicated payload\n")
    "replacement did not build the expected output exactly once"
  let checked ← SQLiteHistory.query sqlite db "
    SELECT COUNT(*) FROM hydra_resource_reserved_requests
    WHERE request_id=17 AND generation=3 AND state='succeeded' AND winning_operation=7
    AND (SELECT COUNT(*) FROM hydra_resource_reserved_grants)=1;"
  unless checked == "1" do throw (IO.userError "unexpected winning operation or grant count")
  -- Keep another permission consumed with no observed action or completion.
  let other : Key := ⟨18, 3⟩
  ledger.reserve other
  let .grant (.recorded (.granted 0)) ← ledger.grant other 8 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing second grant")
  let some issued ← ledger.dispatch other | throw (IO.userError "missing second dispatch")
  let .acquired ← service pin (.claim ⟨other, issued⟩ (.bound fresh))
    | throw (IO.userError "second claim not acquired")
  let third ← IO.ofExcept (WorkerInstance.parse "pod-C")
  gate.reopen 19 third
  let (direct, next) ← make third
  let .unavailable ← direct.bind ⟨other, issued⟩
    | throw (IO.userError "replacement bound a consumed permission")
  let .error _ ← next.toBaseIO | throw (IO.userError "replacement accepted consumed permit")
  let .claimed ← warm.journal.read ⟨other, issued⟩ | throw (IO.userError "claim forgotten")
  require ((← hits.get) == #[fresh] && (← ledger.held) == #[(other, 0)])
    "a fresh worker reused a consumed permission or lost the charge"

end

-- A trusted advertisement permits reuse of independently verified local
-- bytes even when the advertised NARs are no longer retrievable.
private def advertised (nix root : System.FilePath) (replica cold warm dirty : Endpoint)
    {dir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request dir job name) : IO Endpoint := do
  let directory := root / "binary-cache"
  let cache := { replica with client := { replica.client with store := "file://" ++ directory.toString } }
  replica.client.copyDerivationTo nix cache.client job.drvPath
  let receipt ← DerivationReplica.stageAdvertised nix cache warm selected
  require (receipt.root.path == job.drvPath && receipt.destination.selector == warm.client.store &&
    PublicationEvidence.sameMetadata receipt.advertised receipt.destination.table)
    "staged closure differs from advertisement"
  IO.FS.rename (directory / "nar") (directory / "offline")
  discard <| DerivationReplica.stageAdvertised nix cache warm selected
  -- Keep the route, advertisement and selected job fixed. A replacement
  -- with the same registrations can score zero yet fail verification.
  let estimate := DerivationFootprint.estimate nix cache.client warm.client dir job.drvPath
  require ((← estimate) == some 0) "verified warm closure was not local"
  let backing := root / warm.scope.destination
  let saved := root / "saved-worker"
  IO.FS.rename backing saved
  IO.FS.writeFile backing "unavailable"
  require (← estimate).isNone "inaccessible backing produced an estimate"
  IO.FS.removeFile backing
  IO.FS.rename (root / dirty.scope.destination) backing
  require ((← estimate) == some 0) "replacement changed the registered closure"
  for target in #[cold, warm] do
    let rejected ← try
      discard <| DerivationReplica.stageAdvertised nix cache target selected
      pure false
    catch _ => pure true
    require rejected "unavailable inputs or corrupt local contents produced a receipt"
  IO.FS.rename backing (root / dirty.scope.destination)
  IO.FS.rename saved backing
  discard <| DerivationReplica.stageAdvertised nix cache warm selected
  require (!(← valid cold job.drvPath)) "cold worker registered an unavailable derivation"
  return cache

def main (args : List String) : IO Unit := do
  let [nixArg, nixStore, system, builder, chmod, key, root, hydraRun, sqlite] := args
    | throw (IO.userError "expected NIX NIX-STORE SYSTEM BUILDER CHMOD SIGNING-KEY DIRECTORY HYDRA-RUN SQLITE")
  let nix := System.FilePath.mk nixArg
  let root := System.FilePath.mk root
  let configured := endpoint nixStore root
  let primary := configured "primary"
  let damaged := configured "damaged"
  let replica := configured "replica"
  let dirtyWorker := configured "dirty-worker"
  let worker := configured "worker"
  let cliWorker := configured "cli-worker"
  let cli : CliFixture := ⟨hydraRun, nixArg, nixStore, sqlite, root / "witness.sqlite3", primary⟩
  let transcript := root / "attributed-report.json"
  let admission := root / "admission.json"
  IO.FS.writeFile transcript (← namedJob nix primary system builder)
  let state ← materialize (← IO.FS.readFile transcript)
  let some citation := PositiveDiscovery.check state attempt binding 0 name
    | throw (IO.userError "expected the exact attempt, binding, ordinal, and attribute")
  let drv := citation.job.drvPath
  let some ("out", some outputPath) := citation.job.outputs[0]?
    | throw (IO.userError "expected the selected literal output")
  let storeDir := primary.scope.storeDir
  discard <| checked nix #["--store", primary.client.store, "store", "sign", "--recursive",
    "--key-file", key, "--", drv]
  let ⟨selected, _⟩ ← citation.queryDerivation nix primary.client storeDir "out"
  let witness ← DerivationReplica.observe nix primary selected
  let scheduled ← cli.schedule (← IO.FS.readFile transcript) "accepted-invocation"
  IO.FS.writeFile admission scheduled
  let recorded ← cli.record scheduled "job" primary.client.store
  require (recorded.exitCode == 0) recorded.stdout
  let before ← cli.snapshot
  require (!before.isEmpty) "record-origin did not retain the admitted closure"
  let some (dependency, _) := witness.table.toList.find? (·.1.endsWith "-hydra-replica-input")
    | throw (IO.userError "expected the transferred payload in the verified origin closure")
  let some dependencyBase := (System.FilePath.mk dependency).fileName
    | throw (IO.userError "expected a dependency basename")
  require (witness.table.size == 3) "expected a derivation plus two prerequisites"
  requireAbsent primary [outputPath]

  let unrooted := configured "unrooted"
  for replica in #[damaged, replica, dirtyWorker, unrooted] do
    primary.client.copyDerivationTo nix replica.client drv
  -- The fixture owns both isolated local stores. Root the derivation itself,
  -- without asking Nix to realise any output. No collection races this setup.
  let some tools := (System.FilePath.mk chmod).parent | throw (IO.userError "expected coreutils")
  let pin := root / "replica" / "nix" / "var" / "nix" / "gcroots" / "selected.drv"
  discard <| checked (tools / "ln") #["-s", "--", drv, pin.toString]
  for source in #[replica, unrooted] do
    let observed ← DerivationReplica.observe nix source selected
    require (PublicationEvidence.sameMetadata witness.table observed.table)
      "replica differed before collection"
    requireAbsent source [outputPath]
  for name in #["damaged", "dirty-worker"] do
    corrupt chmod (root / name / "nix" / "store" / dependencyBase)
  let damagedMetadata ← checked nix #["--store", damaged.client.store, "path-info", "--recursive",
    "--json", "--json-format", "2", "--", drv]
  let damagedTable ← IO.ofExcept ((PublicationEvidence.readMetadata storeDir damagedMetadata).mapError IO.userError)
  require (PublicationEvidence.sameMetadata witness.table damagedTable)
    "the corruption ablation must preserve the same root and registration metadata"
  require ((← cli.realize scheduled "job" cliWorker #[damaged.client.store]).exitCode == 1 &&
    !(← valid cliWorker drv)) "a healthy primary bypassed the explicitly approved candidate list"

  IO.FS.rename (root / "primary") (root / "lost-primary")
  IO.FS.writeFile (root / "primary") "primary unavailable"
  require (!(← valid primary drv)) "the previously verified origin still responds"
  let inputs := witness.table.toList.map Prod.fst
  for store in #[unrooted, replica] do collect store
  requireAbsent unrooted (outputPath :: inputs)
  requireAbsent worker (outputPath :: inputs)
  let .error lost ← DerivationReplica.stage witness nix #[unrooted] worker
    | throw (IO.userError "collected bytes staged from the historical witness")
  require (lost.map (·.source) == #["unrooted"]) "expected the unrooted source to fail"
  requireAbsent worker (outputPath :: inputs)
  let kept ← DerivationReplica.observe nix replica selected
  require (PublicationEvidence.sameMetadata witness.table kept.table)
    "the derivation root failed to preserve its exact closure"
  requireAbsent replica [outputPath]
  let recovered ← materialize (← IO.FS.readFile transcript)
  let some recoveredCitation := PositiveDiscovery.check recovered attempt binding 0 name
    | throw (IO.userError "the origin outage erased the retained attribution")
  require (recoveredCitation.line == citation.line && decide (recoveredCitation.job = citation.job))
    "recovering the report changed its derivation or attributed bytes"
  let changed ← cli.schedule (← IO.FS.readFile transcript) "different-invocation"
  checkCliRecovery cli (← IO.FS.readFile admission) changed before cliWorker damaged replica drv outputPath

  let .error badSources ← DerivationReplica.stage witness nix #[primary, damaged] worker
    | throw (IO.userError "unavailable and corrupt sources produced a staging receipt")
  require (badSources.map (·.source) == #["primary", "damaged"])
    "staging did not account for both failed provisioned sources"
  require (!(← valid worker drv)) "a source rejected before copy staged a derivation"
  replica.client.copyDerivationTo nix dirtyWorker.client drv
  require ((← IO.FS.readFile (root / "dirty-worker" / "nix" / "store" / dependencyBase)) ==
    "Replicated payload\n") "a successful Nix copy repaired the intended worker ablation"
  let .error rejectedWorker ← DerivationReplica.stage witness nix #[replica] dirtyWorker
    | throw (IO.userError "the healthy replica hid conflicting bytes already present at the worker")
  require (rejectedWorker.map (·.source) == #["replica"]) "expected the worker observation to reject"

  -- Fresh staging verifies both endpoints even when Nix can reuse the entire closure.
  let fresh := configured "fresh-worker"
  let ⟨current, staged⟩ ← DerivationReplica.observeAndStage nix replica fresh selected
  require (PublicationEvidence.sameMetadata witness.table current.table &&
    PublicationEvidence.sameMetadata current.table staged.destination.table &&
    staged.source.selector == replica.client.store && staged.destination.selector == fresh.client.store &&
    (← IO.FS.readFile (root / "fresh-worker" / "nix" / "store" / dependencyBase)) == "replicated payload\n")
    "fresh staging changed the selected closure"
  discard <| DerivationReplica.observeAndStage nix replica fresh selected
  for (source, target) in #[(damaged, fresh), (replica, dirtyWorker)] do
    let rejected ← try
        discard <| DerivationReplica.observeAndStage nix source target selected
        pure false
      catch _ => pure true
    require rejected "fresh staging accepted a corrupt source or receiver"

  -- A staging observation on its own leaves the receiving store collectable.
  collect fresh
  requireAbsent fresh inputs
  let cache ← advertised nix root replica (configured "cold") (configured "reuse") dirtyWorker selected
  managedStart nix sqlite root cache (configured "reuse") citation.job outputPath system
  replaceWorker nix sqlite root cache (configured "cold") citation.job outputPath system

  requireAbsent worker (outputPath :: inputs)
  requireAbsent replica [outputPath]
  let .ok (transfer, failures, bundle) ←
      Hydra.Agent.realizeFromReplicas nix selected witness #[primary, damaged, replica] worker
    | throw (IO.userError "failed over candidates did not produce a worker realization")
  require (failures.map (·.source) == #["primary", "damaged"] &&
    transfer.source.selector == replica.client.store && transfer.destination.selector == worker.client.store)
    "the transfer did not use the independently provisioned healthy replica"
  require (PublicationEvidence.sameMetadata witness.table transfer.destination.table &&
    bundle.client.store == worker.client.store && bundle.derivationPath == drv &&
    bundle.outputs == #[("out", outputPath)])
    "the realization changed the reported derivation, selected output or verified destination closure"
  let some outputBase := (System.FilePath.mk outputPath).fileName
    | throw (IO.userError "expected the realized output's basename")
  let built := root / "worker" / "nix" / "store" / outputBase
  requireAbsent replica [outputPath]
  require ((← IO.FS.readFile built) == "replicated payload\n" && !(← valid primary drv))
    "the worker did not build the selected bytes independently of the unavailable origin"
  -- Count logical NAR bytes missing at the cold observation, once per address.
  -- Compression, retries and transport framing can change physical traffic.
  let missingBytes := witness.table.toList.foldl (fun n row => n + row.2.narSize) 0
  IO.FS.removeFile pin
  collect replica
  requireAbsent replica (outputPath :: inputs)
  let localCopy ← DerivationReplica.observe nix worker selected
  require (PublicationEvidence.sameMetadata witness.table localCopy.table &&
    (← valid worker outputPath) && (← IO.FS.readFile built) == "replicated payload\n")
    "replica release changed the worker's verified closure or output"
  IO.println s!"cold input NAR bytes={missingBytes}"
  IO.println "stock Nix verified derivation replica retry passed"
