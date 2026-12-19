import HydraWorker.ExecutionAuthority.Core
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraNixApi.DerivationEvidence
import HydraEvaluationRpc.Grpc.Endpoint

open Lean Hydra Hydra.Agent Hydra.Agent.Grpc Hydra.Completion
open Hydra.Evaluator.Grpc (Endpoint)
open Std.Net Std.Async

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def checkDeclarations : IO Unit := do
  let path := some "/nix/store/result"
  let job : Evaluator.Iets.Job := ⟨"/nix/store/example.drv", #[("out", path), ("dev", path)]⟩
  let select := fun j => Evaluator.DerivationEvidence.request "/nix/store" j "out"
  let selected ← IO.ofExcept (select job)
  expect "single floating declaration" (select { job with outputs := #[("out", none)] }).isOk true
  for (first, second) in [(path, some "/nix/store/wrong"), (path, path), (none, path),
      (path, none), (none, none)] do
    expect "ambiguous selected output"
      (select { job with outputs := #[("out", first), ("out", second)] }).isOk false
  let drv : Evaluator.DerivationJson.Derivation :=
    ⟨"x86_64-linux", #[("out", .inputAddressed "result")], #[], #[]⟩
  let extra := { drv with outputs := drv.outputs.push ("out", .inputAddressed "wrong") }
  let check := fun entries => (Evaluator.DerivationEvidence.observe selected ⟨entries⟩).isOk
  expect "distinct output names can share a path" (check #[("example.drv", drv)]) true
  expect "ambiguous graph declaration" (check #[("example.drv", extra)]) false
  expect "ambiguous graph entry" (check #[("example.drv", drv), ("example.drv", extra)]) false

private def instantiate (nix : String) (store builder system name field : String) : IO String := do
  let expression := r#"let job = derivation {
    name = TEST_NAME; system = TEST_SYSTEM; builder = TEST_BUILDER;
    args = [ "-c" "printf 'from dynamic worker' > $out" ];
  }; in job.TEST_FIELD"#
  let expression := expression.replace "TEST_NAME" (toJson name).compress
    |>.replace "TEST_SYSTEM" (toJson system).compress
    |>.replace "TEST_BUILDER" (toJson builder).compress
    |>.replace "TEST_FIELD" field
  let result ← IO.Process.output {
    cmd := nix
    args := #["--store", store, "--extra-experimental-features", "nix-command",
      "eval", "--raw", "--expr", expression]
  }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  return result.stdout.trimAscii.toString

private def vacantPort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a fixture IPv4 address")
    return address.port
  finally
    socket.close

private def request (endpoint : Endpoint) (handle : DispatchHandle) (action : Hydra.Agent.Grpc.Command) :
    IO (Except Error Reply) := do
  let deadline ← endpoint.deadline
  callVia (endpoint.callBefore deadline) { handle, command := action }

private def command (endpoint : Endpoint) (handle : DispatchHandle) (action : Hydra.Agent.Grpc.Command) :
    IO Reply := do
  match ← request endpoint handle action with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest why) | .error (.invalidReply why) => throw (IO.userError why)

private def waitReady (endpoint : Endpoint) (handle : DispatchHandle) : IO Unit := do
  for _ in [:100] do
    let probe ← (request { endpoint with timeoutMs := 200 } handle .observe).toBaseIO
    if let .ok (.ok (.observation none)) := probe then return ()
    IO.sleep 25
  throw (IO.userError "the native worker did not start")

private def reserve (ledger : ReservedStore) (id : UInt64) (selection : LaunchDescriptor.Expected) :
    IO DispatchHandle := do
  let descriptor ← IO.ofExcept (LaunchDescriptor.encode selection)
  let key : Key := ⟨id, 0⟩
  ledger.reserve key
  let .grant (.recorded (.granted assignment)) ← ledger.grant key 0 ⟨0, none, descriptor⟩
    | throw (IO.userError "could not record the exact worker grant")
  return ⟨key, ⟨0, 0, assignment, descriptor⟩⟩

private def start (endpoint : Endpoint) (handle : DispatchHandle) (drv expectedPath : String) : IO Unit := do
  expect "bind the admitted exact descriptor" (← command endpoint handle .bind) (.binding .bound)
  expect "start from its exact launch permit" (← command endpoint handle .start) (.start .started)
  expect "repeated Start consumes no new permission" (← command endpoint handle .start) (.start .existing)
  for _ in [:600] do
    match ← command endpoint handle .observe with
    | .observation (some ⟨_, some (.ok evidence)⟩) =>
      expect "checked physical result" evidence ⟨drv, "out", expectedPath⟩
      expect "commit the checked decision" (← command endpoint handle (.complete evidence))
        (.completion (.decided .committed))
      return ()
    | .observation (some ⟨_, none⟩) => IO.sleep 30
    | result => throw (IO.userError s!"unexpected worker observation: {repr result}")
  throw (IO.userError "native worker did not report the selected output")

private def replacedDuringPreflight (sqlite database : System.FilePath) : IO Unit := do
  let ledger ← ReservedSQLite.openStore sqlite database "scope-race" 2
  let journal ← Agent.Recovery.openSQLite sqlite database
  let operation : DispatchHandle := ⟨⟨17, 0⟩, ⟨0, 0, 0, "preflight"⟩⟩
  ledger.reserve operation.key
  let .grant (.recorded (.granted 0)) ← ledger.grant operation.key 0 ⟨0, none, "preflight"⟩
    | throw (IO.userError "could not record the candidate to race")
  let reached ← IO.Promise.new (α := Unit)
  let unblock ← IO.Promise.new (α := Unit)
  let executions ← IO.mkRef (0 : Nat)
  let base ← Agent.ExecutionAuthority.openWorker ledger
    (fun _ => executions.modify (· + 1)) (fun _ => pure false) (some journal)
  let worker := base.withLaunchCheck fun _ => do
    reached.resolve ()
    IO.wait unblock.result!
    return true
  expect "bind prior to checking the graph" (← worker.bind operation) .bound
  let started ← IO.asTask (worker.start operation) (prio := .dedicated)
  try
    for _ in [:400] do
      if ← IO.hasFinished reached.result! then break
      IO.sleep 10
    unless ← IO.hasFinished reached.result! do
      throw (IO.userError "Start did not reach the preflight gate")
    let .grant (.recorded (.granted 1)) ← ledger.grant operation.key 1 ⟨0, some 0, "replacement"⟩
      | throw (IO.userError "the successor could not replace during preflight")
    unblock.resolve ()
    expect "a successful preflight did not authorize the superseded dispatch"
      (← IO.ofExcept (← IO.wait started)) .unavailable
    expect "the failed guarded Start made no launch" (← executions.get) 0
  finally
    unblock.resolve ()
    discard <| IO.wait started

def main (arguments : List String) : IO Unit := do
  let [worker, sqlite, nix, nixStore, builder, system, dir] := arguments
    | throw (IO.userError "expected WORKER SQLITE NIX NIX-STORE BUILDER SYSTEM PRIVATE-DIRECTORY")
  checkDeclarations
  let directory := System.FilePath.mk dir
  replacedDuringPreflight sqlite (directory / "preflight-race.sqlite")
  let storeRoot := directory / "store"
  let store := s!"local?store={storeRoot}&state={directory / "nix-state"}&log={directory / "nix-log"}"
  let database := directory / "ledger.sqlite"
  let pool := "dynamic"
  let config := Json.mkObj [
    ("nix", toJson nix), ("nixStore", toJson nixStore),
    ("ledger", Json.mkObj [("database", toJson database.toString), ("executable", toJson sqlite),
      ("pool", toJson pool), ("slots", toJson (3 : Nat)), ("durableLaunches", toJson true)]),
    ("launchScopes", .arr #[Json.mkObj [("key", toJson "compatible"),
      ("originStore", toJson store), ("targetStore", toJson store), ("storeDir", toJson storeRoot.toString),
      ("systems", toJson #[system])]])]
  let file := directory / "worker.json"
  IO.FS.writeFile file config.compress
  let port ← vacantPort
  let endpoint : Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let process ← IO.Process.spawn { cmd := worker, args := #[file.toString, s!"127.0.0.1:{port}"] }
  try
    let ledger ← ReservedSQLite.openStore sqlite database pool 3
    let journal ← Agent.Recovery.openSQLite sqlite database
    let exact := fun drv outputPath => ({
      profile := "compatible", derivationPath := drv, outputName := "out", outputPath,
      originStore := some store, targetStore := some store, storeDir := some storeRoot.toString
    } : LaunchDescriptor.Expected)
    let first ← instantiate nix store builder system "native-scope-revision-a" "drvPath"
    let firstPath ← instantiate nix store builder system "native-scope-revision-a" "outPath"
    let firstHandle ← reserve ledger 1 (exact first (some firstPath))
    waitReady endpoint firstHandle

    let unsupported ← instantiate nix store builder "unsupported-cpu-fixture" "native-scope-ineligible" "drvPath"
    let refused ← reserve ledger 2 (exact unsupported none)
    expect "bind the held descriptor before metadata recovery" (← command endpoint refused .bind)
      (.binding .bound)
    let .error (.status denied) ← request endpoint refused .start
      | throw (IO.userError "ineligible derivation reached Start")
    unless denied.code == .unavailable do throw (IO.userError "unexpected preflight failure classification")
    expect "eligibility failure consumed no launch permission"
      (← journal.read refused.key refused.dispatch) .unrecorded
    expect "unused permission can be retired" (← command endpoint refused .revoke) (.phase (some .quiescent))
    expect "unused ineligible dispatch released exactly its hold" (← command endpoint refused .settle)
      (.settlement (.settled true))

    start endpoint firstHandle first firstPath
    -- This graph is created after the first successful dispatch without changing worker configuration.
    let second ← instantiate nix store builder system "native-scope-revision-b" "drvPath"
    let secondPath ← instantiate nix store builder system "native-scope-revision-b" "outPath"
    let secondHandle ← reserve ledger 3 (exact second none)
    let altered ← IO.ofExcept (LaunchDescriptor.encode (exact first none))
    let forged := { secondHandle with dispatch := { secondHandle.dispatch with descriptor := altered } }
    expect "a valid selection from the scope cannot rebind the other durable grant"
      (← command endpoint forged .bind) (.binding .unavailable)
    let legacy := { secondHandle with dispatch := { secondHandle.dispatch with descriptor := "compatible" } }
    let .error (.status rejected) ← request endpoint legacy .bind
      | throw (IO.userError "the dynamic scope accepted an alias without a descriptor")
    unless rejected.code == .notFound do throw (IO.userError "unexpected legacy alias failure classification")
    start endpoint secondHandle second secondPath
    expect "initial selection committed" (← ledger.read firstHandle.key) (.terminal .succeeded)
    expect "previously unknown selection committed" (← ledger.read secondHandle.key) (.terminal .succeeded)
    for path in [firstPath, secondPath] do
      let some basename := (System.FilePath.mk path).fileName
        | throw (IO.userError "expected a selected store basename")
      expect "read exact content at the provisioned store"
        (← IO.FS.readFile (storeRoot / basename)) "from dynamic worker"
  finally
    try process.kill catch _ => pure ()
    discard process.wait

  IO.println "Native gRPC realized two fresh derivations through one durable provisioned worker scope."
