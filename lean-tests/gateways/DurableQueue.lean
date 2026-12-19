import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Identity
import HydraPlanning.Planning
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Reserved.Retirement
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraPlacementRpc.Grpc
import HydraPlacementHighs.Highs
import Std.Sync.Mutex
import HydraPlacementRpcLaws.Grpc

open Hydra.Completion Hydra.Controller
open Hydra.ProposalRetirement (Call)
open Hydra.Scheduler.Envelope (Limits)
open Lean (Json toJson)
open Std.Async Std.Net
open hydra_scheduler_v1 (PlanRequest PlanReply Selection)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def alternative (id worker : String) (operation claimant : Nat) (descriptor : String) : Json :=
  Json.mkObj [("id", toJson id), ("worker", toJson worker), ("operation", toJson (toString operation)),
    ("claimant", toJson (toString claimant)), ("descriptor", toJson descriptor)]

private def enrollment (offers : Array Json) : ByteArray :=
  (Json.mkObj [("placements", toJson offers)]).compress.toUTF8

private def withdrawal (call : Call) : Json :=
  Json.mkObj [
    ("request", toJson (toString call.key.request)), ("generation", toJson (toString call.key.generation)),
    ("operation", toJson (toString call.operation)), ("claimant", toJson (toString call.request.claimant)),
    ("descriptor", toJson call.request.descriptor)]

private def charge (key : Key) (id : String) (charges : Array Nat) : Json :=
  Json.mkObj [("request", toJson (Planning.requestId key)), ("alternative", toJson id),
    ("charges", toJson charges)]

private def evaluationCharge (key : Key) (id : String) (charges : Array Nat) : Json :=
  (charge key id charges).setObjVal! "kind" (toJson "evaluation")

private def dimension (name : String) (held : Nat) : Json :=
  Json.mkObj [("name", toJson name), ("limit", toJson (8 : Nat)), ("held", toJson held)]

private def launch (scheduler : String) (config : System.FilePath) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := scheduler
    args := #["reconcile", config.toString, "--once"] }

private def reconcile (scheduler : String) (config : System.FilePath) : IO Unit := do
  let result ← launch scheduler config
  unless result.exitCode == 0 && result.stderr.isEmpty do
    throw (IO.userError s!"queue process failed: {result.stderr}")

private def fixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let forecast := directory / "forecast.json"
  let config := directory / "queue.json"
  let fields := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson "queued-realization-and-evaluation"), ("slots", toJson (2 : Nat)),
    ("evaluationScopes", toJson #["jobs"]), ("forecast", toJson forecast)]
  IO.FS.writeFile config fields.compress
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let realizations ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let .accepted invocation ← evaluator.ensure "jobs".toUTF8 "run".toUTF8 ByteArray.empty
    (enrollment #[alternative "eval-a" "a" 1 31 "evaluate original inputs"])
    | throw (IO.userError "fixture did not register evaluation work")
  let evaluation : Key := ⟨invocation.attempt.invocation, invocation.attempt.number⟩
  let .registered realization ← realizations.ensure
    ⟨⟨invocation.attempt, ["ci", "job"], "out"⟩, 0, enrollment #[
      alternative "build-a" "a" 2 32 "realize output on a",
      alternative "build-b" "b" 3 33 "realize output on b"]⟩
    | throw (IO.userError "fixture did not register realization work")
  IO.FS.writeFile forecast (Json.mkObj [
    ("resources", toJson #[dimension "a early" 0, dimension "a late" 0,
      dimension "b early" 7, dimension "b late" 1]),
    ("offers", toJson #[evaluationCharge evaluation "eval-a" #[1, 7, 0, 0],
      charge realization "build-a" #[1, 7, 0, 0],
      charge realization "build-b" #[0, 0, 1, 7]])]).compress
  reconcile scheduler config
  let authority ← ReservedSQLite.openStore sqlite ledger "queued-realization-and-evaluation" 2
  let .some evaluating ← authority.dispatch evaluation
    | throw (IO.userError "the process did not consume the registered evaluation")
  let .some building ← authority.dispatch realization
    | throw (IO.userError "the process did not consume the registered realization")
  expect (evaluating.operation == 1 && evaluating.descriptor == "evaluate original inputs" &&
    building.operation == 3 && building.claimant == 33 && building.descriptor == "realize output on b")
    "phase advice did not change placement while preserving both exact demands"
  let .accepted later ← evaluator.ensure "jobs".toUTF8 "later-run".toUTF8 ByteArray.empty
    (enrollment #[
      alternative "later-a" "a" 100 31 "evaluate later on a",
      alternative "later-b" "b" 101 33 "evaluate later on b"])
    | throw (IO.userError "fixture did not register later evaluation work")
  let waiting : Key := ⟨later.attempt.invocation, later.attempt.number⟩
  IO.FS.writeFile forecast (Json.mkObj [
    ("resources", toJson #[dimension "predicted idle worker" 0]),
    ("offers", toJson #[evaluationCharge waiting "later-a" #[1], evaluationCharge waiting "later-b" #[1]])]).compress
  reconcile scheduler config
  expect ((← authority.held).size == 2 && (← authority.dispatch waiting).isNone)
    "a new scheduler process exceeded durable shared capacity"
  let .committed ← authority.resolve evaluation evaluating.claimant evaluating.assignment .succeeded
    | throw (IO.userError "fixture did not record the known evaluator outcome")
  expect (← authority.release evaluation evaluating.assignment) "fixture could not restore one slot"
  IO.FS.writeFile forecast "forecast unavailable"
  reconcile scheduler config
  let .some resumed ← authority.dispatch waiting
    | throw (IO.userError "hard-only fallback did not admit work after release")
  expect (resumed.operation == 100 && resumed.descriptor == "evaluate later on a" &&
      (← authority.held).size == 2)
    "hard-only fallback did not preserve exact offers and the shared quota"

  let .committed ← authority.resolve realization building.claimant building.assignment .succeeded
    | throw (IO.userError "fixture could not record the known realization outcome")
  expect (← authority.release realization building.assignment) "fixture could not restore a slot for fault testing"
  let .accepted cut ← evaluator.ensure "jobs".toUTF8 "faulted-run".toUTF8 ByteArray.empty
    (enrollment #[alternative "faulted-a" "a" 201 31 "evaluate after recovery"])
    | throw (IO.userError "fixture could not register the faulted evaluation")
  let faulted : Key := ⟨cut.attempt.invocation, cut.attempt.number⟩
  let query := SQLiteHistory.query sqlite ledger
  discard <| query "CREATE TRIGGER fail_preparation BEFORE INSERT ON hydra_grant_proposals
    WHEN NEW.operation = '201' BEGIN SELECT RAISE(ABORT, 'injected preparation failure'); END;"
  let failedPreparation ← launch scheduler config
  expect (failedPreparation.exitCode != 0 && failedPreparation.stderr.contains "injected preparation failure" &&
    failedPreparation.stdout.isEmpty && (← authority.dispatch faulted).isNone)
    "a failed preparation appeared successful or authorized a grant"
  discard <| query "DROP TRIGGER fail_preparation;
    CREATE TRIGGER fail_settlement BEFORE UPDATE OF receipt ON hydra_grant_proposals
    WHEN NEW.operation = '201' BEGIN SELECT RAISE(ABORT, 'injected settlement failure'); END;"
  let failedSettlement ← launch scheduler config
  let some recorded ← authority.dispatch faulted
    | throw (IO.userError "settlement failure lost the authoritative grant")
  expect (failedSettlement.exitCode != 0 && failedSettlement.stderr.contains "injected settlement failure" &&
    failedSettlement.stdout.contains "\"operation\":\"201\"" && recorded.operation == 201)
    "an unavailable receipt settlement hid the failure or the known grant"
  let failedRecovery ← launch scheduler config
  expect (failedRecovery.exitCode != 0 && failedRecovery.stderr.contains "injected settlement failure" &&
    failedRecovery.stdout.isEmpty)
    "an unavailable settlement during recovery appeared successful or resubmitted the grant"
  discard <| query "DROP TRIGGER fail_settlement;"
  reconcile scheduler config
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "queued-realization-and-evaluation"
  expect ((← journal.pending).isEmpty && (← authority.dispatch faulted).any (·.assignment == recorded.assignment))
    "recovery did not retain the original grant receipt"

  let overlapping := directory / "overlapping.sqlite"
  let unusedLedger := directory / "unused-ledger.sqlite"
  let otherEvaluations ← SQLiteJobsetRunRegistry.openRegistry sqlite overlapping
  let otherRealizations ← SQLiteRealizationRegistration.openRegistration sqlite overlapping 1 1
  let .accepted run ← otherEvaluations.ensure "jobs".toUTF8 "another".toUTF8 ByteArray.empty
    (enrollment #[alternative "eval-a" "a" 1 31 "evaluate"])
    | throw (IO.userError "fixture could not register the colliding evaluation")
  let .registered colliding ← otherRealizations.ensure
    ⟨⟨run.attempt, ["ci", "other"], "out"⟩, 0, enrollment #[alternative "build" "a" 2 31 "realize"]⟩
    | throw (IO.userError "fixture could not register the colliding realization")
  expect (colliding == ⟨run.attempt.invocation, run.attempt.number⟩)
    "the two registries did not produce identical numeric keys"
  let changed := (fields.setObjVal! "registrations" (toJson overlapping))
    |>.setObjVal! "ledger" (toJson unusedLedger)
  IO.FS.writeFile config changed.compress
  let result ← launch scheduler config
  expect (result.exitCode != 0 && result.stderr.contains "request-ID interval changed" &&
      !(← unusedLedger.pathExists))
    "a configuration with overlapping request IDs reached the grant authority"

private def retirementFixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let config := directory / "queue.json"
  let pool := "retiring-admission"
  let fields := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson (2 : Nat)), ("evaluationScopes", toJson #["jobs", "rivals"])]
  let write := fun (json : Json) => IO.FS.writeFile config json.compress
  let policy := fun json (rows : Array Json) => (json : Json).setObjVal! "withdrawals" (toJson rows)
  write fields
  reconcile scheduler config
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let add scope trigger offers : IO Key := do
    let .accepted run ← evaluator.ensure (scope : String).toUTF8 (trigger : String).toUTF8 ByteArray.empty
      (enrollment offers) | throw (IO.userError "could not register retirement fixture work")
    return ⟨run.attempt.invocation, run.attempt.number⟩
  let job ← add "jobs" "job" #[
    alternative "first" "a" 41 21 "original", alternative "second" "b" 42 22 "alternative"]
  let rival ← add "rivals" "rival" #[alternative "rival" "c" 43 23 "competing"]
  let freshKey ← add "rivals" "fresh" #[alternative "fresh" "d" 44 24 "never prepared"]
  let old : Call := ⟨job, 41, ⟨21, none, "original"⟩⟩
  let fresh : Call := ⟨freshKey, 44, ⟨24, none, "never prepared"⟩⟩
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let .pending ← journal.prepare old | throw (IO.userError "the fixture could not prepare the exact proposal")
  let stock ← ReservedSQLite.openStore sqlite ledger pool 2
  write (fields.setObjVal! "withdrawals" .null)
  let malformed ← launch scheduler config
  expect (malformed.exitCode != 0 && (← stock.held).isEmpty)
    "malformed retirement configuration reached grant admission"
  write (policy fields #[withdrawal old, withdrawal old])
  let duplicate ← launch scheduler config
  expect (duplicate.exitCode != 0 && duplicate.stderr.contains "multiple withdrawals" &&
      (← stock.held).isEmpty)
    "duplicate policy records reached grant admission"

  let omitted := fields.setObjVal! "evaluationScopes" (toJson #["rivals"])
  write (policy omitted #[withdrawal fresh])
  reconcile scheduler config
  write fields
  let downgraded ← launch scheduler config
  expect (downgraded.exitCode != 0 && downgraded.stderr.contains "requires retirement-aware admission")
    "omitting the policy silently reverted an initialized ledger to ordinary admission"
  let authority ← ReservedSQLite.Retirement.openStore sqlite ledger pool 2
  let some competing ← authority.pool.dispatch rival
    | throw (IO.userError "temporary omission blocked an independent ready request")
  let .unprepared ← journal.lookup fresh.key fresh.operation
    | throw (IO.userError "an expressly withdrawn fresh offer reached preparation")
  expect ((← authority.pool.held).size == 1 && competing.operation == 43 &&
    (← authority.observe old).isNone && (← authority.observe fresh).isNone && (← journal.pending).size == 1)
    "temporary omission retired the pending call or granted the expressly withdrawn offer"

  let wrong : Call := { old with request.descriptor := "stale descriptor" }
  write (policy fields #[withdrawal wrong, withdrawal fresh])
  let mismatch ← launch scheduler config
  expect (mismatch.exitCode != 0 && mismatch.stderr.contains "differs from the exact proposal" &&
      (← authority.observe old).isNone && (← authority.pool.dispatch job).isNone)
    "incorrect proposal binding authorized a retirement or a grant"

  write (policy fields #[withdrawal old, withdrawal fresh])
  reconcile scheduler config
  let .retired ← authority.submit old | throw (IO.userError "the withdrawn operation was not durably fenced")
  let .conflict ← authority.submit wrong | throw (IO.userError "a different payload matched the retirement")
  let some replacement ← authority.pool.dispatch job
    | throw (IO.userError "the confirmed retirement did not admit the distinct alternative")
  expect (replacement.operation == 42 && replacement.claimant == 22 && replacement.descriptor == "alternative" &&
      (← authority.pool.dispatch rival).any (·.assignment == competing.assignment) &&
      (← authority.pool.held).size == 2 && (← journal.pending).size == 1)
    "the replacement did not preserve exact dispatch, the other hold, and the original caller preparation"
  write (policy fields #[])
  reconcile scheduler config
  expect (decide ((← authority.observe old) = some .retired) &&
      (← authority.pool.dispatch job).any (·.assignment == replacement.assignment) &&
      (← authority.pool.held).size == 2)
    "a restart with no additional withdrawals lost the confirmed retirement or a dispatch"

private def withPlannerSocket (listen : Bool)
    (action : TCP.Socket.Server → UInt16 → IO α) : IO α := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    if listen then socket.listen 1
    let .v4 bound ← socket.getSockName | throw (IO.userError "expected a loopback fixture address")
    action socket bound.port
  finally
    socket.close

private def awaitPlanner [Inhabited α] (phase : String) (action : Async α) : IO α :=
  (do
    let timer ← Sleep.mk (.ofNat 10000)
    try
      Async.race action (do
        timer.wait
        throw (IO.userError s!"remote planner fixture timed out in {phase}"))
    finally
      timer.stop : Async α).block

private def acceptPlanner (listener : TCP.Socket.Server) : IO TCP.Socket.Client := do
  let some connection ← awaitPlanner "accept" (some <$> listener.accept)
    | throw (IO.userError "remote planner fixture accepted no connection")
  return connection

private def servePlannerHandler (listener : TCP.Socket.Server) (handle : H2.StreamHandler) : IO Unit := do
  let connection ← acceptPlanner listener
  try
    awaitPlanner "request handling"
      (H2.serveTransportAsync (H2.tcpTransportAsync connection) handle)
  finally
    connection.close

private def servePlanner (listener : TCP.Socket.Server)
    (replies : PlanRequest → IO (Array PlanReply))
    (alterReply : H2.StreamResponse → H2.StreamResponse := id) : IO Unit := do
  let service := Grpc.Server.empty.registerServerStream "hydra.scheduler.v1.Scheduler" "Plan" fun payload => do
    let request ← IO.ofExcept (PlanRequest.decode payload)
    return ((← replies request).map PlanReply.encode, .ok)
  let handle : H2.StreamHandler := service.handlerFor
  servePlannerHandler listener fun stream headers data endStream sent => do
    let response ← handle stream headers data endStream sent
    return if response.finished then alterReply response else response

private def replyFor (request : PlanRequest) (choices : Array Selection) : PlanReply :=
  ⟨request.snapshot_id, choices.foldl
    (fun bytes chosen => Proto.Wire.encodeBytes bytes 1 chosen.encode) ByteArray.empty⟩

private def remoteFixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let config := directory / "queue.json"
  let pool := "remote-admission"
  let fields := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson (2 : Nat)), ("evaluationScopes", toJson #["jobs"])]
  let remoteConfig := fun (port : UInt16) timeoutMs => fields.setObjVal! "remotePlanner" (Json.mkObj [
    ("host", toJson "localhost"), ("port", toJson port.toNat), ("timeoutMs", toJson (timeoutMs : Nat))])
  let configure := fun port timeout => IO.FS.writeFile config (remoteConfig port timeout).compress
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let add := fun trigger offers => do
    let .accepted run ← registry.ensure "jobs".toUTF8 (trigger : String).toUTF8 ByteArray.empty
      (enrollment offers) | throw (IO.userError "could not register remote planner fixture evaluation")
    return (⟨run.attempt.invocation, run.attempt.number⟩ : Key)
  let oldKey ← add "old" #[alternative "old" "worker-a" 31 11 "previously granted"]
  let evaluation ← add "new" #[alternative "evaluate" "worker-a" 32 11 "eligible evaluation"]
  let realizations ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let .registered realization ← realizations.ensure
    ⟨⟨⟨oldKey.request, oldKey.generation⟩, ["ci", "remote"], "out"⟩, 0, enrollment #[
      alternative "build-a" "worker-a" 33 11 "first choice",
      alternative "build-b" "worker-b" 34 12 "remote choice"]⟩
    | throw (IO.userError "could not register remote planner fixture realization")
  let authority ← ReservedSQLite.openStore sqlite ledger pool 2
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  DurableQueue.SQLiteIdentity.bind sqlite source ledger
  let original : Call := ⟨oldKey, 31, ⟨11, none, "previously granted"⟩⟩
  let .pending ← journal.prepare original | throw (IO.userError "could not retain the original proposal")
  authority.reserve original.key
  let .grant (.recorded (.granted assignment)) ←
      authority.grant original.key original.operation original.request
    | throw (IO.userError "could not simulate a committed grant with a lost reply")
  let checkUnavailable := fun (expected : String) => do
    let result ← launch scheduler config
    let .settled recovered (.granted number) ← journal.lookup original.key original.operation
      | throw (IO.userError s!"unavailable advice ({expected}) lost the original grant receipt")
    expect (recovered == original && number == assignment &&
      (← authority.held) == #[(original.key, assignment)] && (← journal.pending).isEmpty &&
      (← authority.dispatch evaluation).isNone && (← authority.dispatch realization).isNone)
      s!"unavailable advice ({expected}) changed grants or skipped receipt recovery: {result.stderr}"
    expect (result.exitCode != 0 && result.stderr.contains "remote planner:" &&
      result.stderr.contains expected && result.stdout.isEmpty)
      s!"expected unavailable advice ({expected}), got {result.exitCode}: {result.stdout}{result.stderr}"
  let evaluate : Selection := ⟨Planning.requestId evaluation, "evaluate", "worker-a"⟩
  let build : Selection := ⟨Planning.requestId realization, "build-b", "worker-b"⟩
  let header := fun name value => Hpack.HeaderField.mk (Grpc.Metadata.ascii name) (Grpc.Metadata.ascii value)
  let acceptedReply := fun request => pure #[replyFor request #[build]]
  let envelope := fun (media : String) => #[header ":status" "200", header "content-type" media]
  let replaceEnvelope := fun (headers : Array Hpack.HeaderField) (response : H2.StreamResponse) =>
    { response with headers := headers ++ response.headers.filter fun field =>
        field.name != Grpc.Metadata.ascii ":status" && field.name != Grpc.Metadata.ascii "content-type" }
  let issues : Array (Array Hpack.HeaderField × Array Hpack.HeaderField × String) := #[
    (envelope "text/plain", #[header "grpc-status" "0"], "requires a gRPC protobuf content type"),
    (#[header "content-type" "application/grpc+proto"], #[header "grpc-status" "0"],
      "requires an uninterrupted HTTP 200 response"),
    (#[header ":status" "200"] ++ envelope "application/grpc", #[header "grpc-status" "0"],
      "requires an uninterrupted HTTP 200 response"),
    (envelope "application/grpc" ++ #[header "content-type" "application/grpc+proto"],
      #[header "grpc-status" "0"], "requires one gRPC protobuf content type"),
    (envelope "application/grpc" ++ #[header "grpc-status" "0"], #[header "grpc-status" "0"],
      "requires a successful grpc-status trailer"),
    (envelope "application/grpc", #[header "grpc-status" "0", header "grpc-status" "0"],
      "requires a successful grpc-status trailer"),
    (envelope "text/plain", #[header "grpc-status" "9"], "requires a gRPC protobuf content type"),
    (envelope "application/grpc", #[header "grpc-status" "9"],
      "expected one explicit unary failure status without a message")]
  for (headers, trailers, diagnostic) in issues do
    withPlannerSocket true fun listener port => do
      configure port 4000
      let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener acceptedReply
        (fun response => { replaceEnvelope headers response with trailers })
      checkUnavailable diagnostic
      IO.ofExcept (← IO.wait peer)

  -- A canonical failure carries no PlanReply, unlike the malformed envelopes above.
  withPlannerSocket true fun listener port => do
    configure port 4000
    let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener (fun _ => pure #[])
      (fun response => { response with trailers := #[header "grpc-status" "9"] })
    checkUnavailable "gRPC status 9:"
    IO.ofExcept (← IO.wait peer)

  withPlannerSocket true fun listener port => do
    configure port 4000
    let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener fun request =>
      pure #[replyFor request #[evaluate, { build with machine := "wrong-worker" }]]
    checkUnavailable "reply selected an alternative outside the request's offers"
    IO.ofExcept (← IO.wait peer)

  withPlannerSocket true fun listener port => do
    configure port 4000
    let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener fun request =>
      pure #[replyFor request #[evaluate], replyFor request #[{ build with machine := "wrong-worker" }]]
    checkUnavailable "requires one unary reply"
    IO.ofExcept (← IO.wait peer)

  withPlannerSocket false fun _ port => do
    configure port 4000
    checkUnavailable "refused"

  withPlannerSocket true fun listener port => do
    configure port 1500
    let peer ← IO.asTask (prio := .dedicated) do
      let socket ← acceptPlanner listener
      try
        awaitPlanner "stalled handshake" do
          let (preface, _) ← H2.recvExactAsync (H2.tcpTransportAsync socket) H2.clientPreface.size
          expect (preface == H2.clientPreface) "the stalled peer received no HTTP/2 preface"
          while (← socket.recv? 4096).isSome do pure ()
      finally
        socket.close
    checkUnavailable "gRPC deadline expired"
    IO.ofExcept (← IO.wait peer)

  withPlannerSocket true fun listener port => do
    configure port 4000
    let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener acceptedReply
      (replaceEnvelope (envelope "Application/grpc ; charset=utf-8"))
    reconcile scheduler config
    IO.ofExcept (← IO.wait peer)
  let some selected ← authority.dispatch realization
    | throw (IO.userError "the valid planner did not supply a realization")
  expect (selected.operation == 34 && selected.claimant == 12 && selected.descriptor == "remote choice" &&
    (← authority.held).size == 2 && (← authority.dispatch evaluation).isNone)
    "the queue did not admit exactly the selected remote alternative under the shared quota"

private def reportLines (output : String) : IO (List Json) :=
  (output.splitOn "\n").filter (!·.isEmpty) |>.mapM (IO.ofExcept ∘ Json.parse)

private def field (row : Json) (key : String) : IO String :=
  IO.ofExcept (row.getObjValAs? String key)

-- Both modes must report just the checked hard plan, including when a
-- different operation subsequently wins the slot.
private def checkProposal (plan : Json) (key : Key) (pool mode : String)
    (effect : Option String) (id machine op : String) : IO Unit := do
  let resource := Json.mkObj [("name", toJson pool), ("limit", toJson "1"), ("held", toJson "0")]
  let selection := Json.mkObj [
    ("request", toJson (toString key.request)), ("generation", toJson (toString key.generation)),
    ("operation", toJson op), ("kind", toJson "evaluation"), ("alternative", toJson id),
    ("machine", toJson machine), ("charges", toJson #["1"])]
  let adviceMatches := match effect with
    | none => !(plan.getObjVal? "phaseAdvice").isOk
    | some value => (plan.getObjVal? "phaseAdvice").toOption == some (toJson value)
  expect ((← field plan "event") == "planning" && (← field plan "status") == "proposed" &&
    (← field plan "mode") == mode && adviceMatches &&
    (← IO.ofExcept (plan.getObjVal? "resources")) == toJson #[resource] &&
    (← IO.ofExcept (plan.getObjVal? "selections")) == toJson #[selection])
    s!"wrong {mode} forecast diagnostic for {repr effect}: {plan.compress}"

-- The same worker offers two alternatives. A changed placement therefore
-- cannot be diagnosed by comparing just the machine names.
private def localForecast (scheduler : String) (sqlite : System.FilePath) (effect : String)
    (report : Bool) (directory : System.FilePath) : IO Nat := do
  let source := directory / "jobs.sqlite"
  let ledger := directory / "ledger.sqlite"
  let forecast := directory / "forecast.json"
  let config := directory / "queue.json"
  let pool := "slots"
  let fields := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson (1 : Nat)), ("evaluationScopes", toJson #["jobs"]),
    ("forecast", toJson forecast)]
  IO.FS.writeFile config (if report then fields.setObjVal! "reportAuthority" (toJson pool) else fields).compress
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let .accepted run ← registry.ensure "jobs".toUTF8 "run".toUTF8 ByteArray.empty
    (enrollment #[alternative "a" "w" 10 11 "private-a", alternative "b" "w" 20 11 "private-b"])
    | throw (IO.userError "missing forecast fixture evaluation")
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  if effect != "unavailable" then
    let charges := #[evaluationCharge key "a" #[if effect == "preserved" then 1 else 2],
      evaluationCharge key "b" #[if effect == "declined" then 2 else 1]]
    IO.FS.writeFile forecast (Json.mkObj [
      ("resources", toJson #[dimension "cpu" 7]), ("offers", toJson charges)]).compress
  let result ← launch scheduler config
  expect (result.exitCode == 0 && result.stderr.isEmpty) s!"local forecast {effect}: {result.stderr}"
  let id := if effect == "changed" then "b" else "a"
  let op : UInt64 := if effect == "changed" then 20 else 10
  let store ← ReservedSQLite.openStore sqlite ledger pool 1
  let some grant ← store.dispatch key | throw (IO.userError "missing local forecast grant")
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let .settled call (.granted assignment) ← journal.lookup key op
    | throw (IO.userError "missing exact proposal receipt")
  expect (grant.operation == op && grant.descriptor == "private-" ++ id && grant.claimant == 11 &&
    grant.assignment == assignment && (← store.held) == #[(key, assignment)] &&
    call == ⟨key, op, ⟨11, none, grant.descriptor⟩⟩) s!"local forecast {effect} changed hard admission"
  if !report then
    expect (!result.stdout.contains "phaseAdvice") "disabled reporting exposed diagnostics"
    return assignment
  let [plan, submitted] ← reportLines result.stdout | throw (IO.userError result.stdout)
  checkProposal plan key pool "forecastConfigured" (some effect) id "w" (toString op)
  expect ((← field submitted "status") == "grantReceipt" && (← field submitted "operation") == toString op &&
    (← field submitted "assignment") == toString assignment && !(submitted.getObjVal? "phaseAdvice").isOk)
    "local forecast report lost the grant receipt"
  let retry ← launch scheduler config
  let [empty] ← reportLines retry.stdout | throw (IO.userError retry.stdout)
  expect (retry.exitCode == 0 && (← field empty "status") == "proposed" &&
    (← IO.ofExcept (empty.getObjValAs? (Array Json) "selections")).isEmpty &&
    !(empty.getObjVal? "phaseAdvice").isOk) "empty incumbent acquired a forecast diagnosis"
  return assignment

-- A clock advanced by the comparison itself exercises both checks without
-- sleeping or assuming anything about RPC latency.
private def forecastGuards (directory : System.FilePath) : IO Unit := do
  let path := directory / "guard.json"
  let key : Key := ⟨1, 0⟩
  let id := Planning.requestId key
  let hard : Hydra.Scheduler.Snapshot := ⟨"present", #[⟨"slots", 1, 0⟩],
    #[⟨id, .evaluation, #[⟨"a", "A", #[1]⟩, ⟨"b", "B", #[1]⟩]⟩]⟩
  let incumbent ← IO.ofExcept hard.plan
  let shifted : Hydra.Scheduler.Snapshot.Plan := ⟨hard.id, #[⟨id, .evaluation, ⟨"b", "B", #[1]⟩⟩]⟩
  let data := Json.mkObj [("resources", toJson #[dimension "cpu" 7]),
    ("offers", toJson #[evaluationCharge key "a" #[2], evaluationCharge key "b" #[1]])]
  let tagged := data.setObjVal! "snapshotId" (toJson hard.id)
  let fromTen := tagged.setObjVal! "originMs" (toJson 10)
  let timed := (data.setObjVal! "originMs" (toJson 10)).setObjVal! "validUntilMs" (toJson 20)
  let window := timed.setObjVal! "snapshotId" (toJson hard.id)
  let parsed ← IO.ofExcept (Hydra.Scheduler.ForecastGuard.parse window)
  expect ([9, 10, 19, 20].map (parsed.accepts hard.id) == [false, true, true, false] &&
    !parsed.accepts "present " 10) "forecast guard lost the exact identity or half-open window"
  let check (input : Json) (before after : Option Nat) (calls : Nat) (change : Bool) : IO Unit := do
    IO.FS.writeFile path input.compress
    let seen ← IO.mkRef 0
    let readClock ← IO.mkRef false
    let clock : IO Nat := do
      readClock.set true
      let some t := (if (← seen.get) == 0 then before else after)
        | throw (IO.userError "clock unavailable")
      return t
    let planner : DurableQueue.Planner := fun projected => do
      seen.modify (· + 1)
      return projected.plan
    let advice ← DurableQueue.refineForecastAt clock (some path) planner hard incumbent
    if calls == 1 && !(input.getObjVal? "validUntilMs").isOk then
      expect (!(← readClock.get)) "static forecast consulted the clock"
    let expected := if change then (shifted, some Hydra.Scheduler.PhaseAdvice.Effect.changed)
      else (incumbent, some .unavailable)
    expect ((← seen.get) == calls && advice.result == expected)
      s!"unexpected guard result at {repr before} → {repr after} for {input.compress}"
  -- Without an expiry, origin is metadata for offline projection.
  check (data.setObjVal! "originMs" (toJson 10)) none none 1 true
  check tagged none none 1 true
  check timed (some 10) (some 19) 1 true
  check window (some 10) (some 19) 1 true
  -- Identical times are valid at millisecond resolution. An observed
  -- rollback within the same interval invalidates the comparison.
  check window (some 19) (some 19) 1 true
  check window (some 19) (some 10) 1 false
  check timed (some 10) (some 10) 1 true
  check timed (some 11) (some 10) 1 false
  check (window.setObjVal! "snapshotId" (toJson "prior")) (some 10) (some 19) 0 false
  for t in [some 9, some 20, none] do
    check window t (some 10) 0 false
    check window (some 10) t 1 false
  let fractional ← IO.ofExcept (Json.parse "20.5")
  for (name, value) in [("snapshotId", Json.null), ("snapshotId", toJson "  "),
      ("snapshotId", toJson 7), ("originMs", Json.null), ("originMs", toJson (-1 : Int)),
      ("validUntilMs", Json.null), ("validUntilMs", toJson "20"), ("validUntilMs", fractional)] do
    let bad := (if name == "validUntilMs" then fromTen else data).setObjVal! name value
    expect (!(Hydra.Scheduler.ForecastGuard.parse bad).isOk) s!"accepted malformed guard {bad.compress}"
    check bad (some 10) (some 10) 0 false
  for t in [9, 10] do
    let bad := fromTen.setObjVal! "validUntilMs" (toJson t)
    expect (!(Hydra.Scheduler.ForecastGuard.parse bad).isOk) "accepted a non-increasing interval"
    check bad (some 10) (some 10) 0 false

private inductive ForecastCase where
  | missing | malformed | untyped | wrongKind | tooLarge | failed | incomplete
  | preserved | changed | competing | withdrawn | disabled
  | guarded | windowId | projectionId | expired | missingOrigin | nullTag
  deriving BEq, Repr

-- The local planner prefers A. The remote incumbent places just one request
-- on B. Its phase comparison can move that same request to C.
private def remoteForecast (scheduler : String) (sqlite directory : System.FilePath)
    (scenario : ForecastCase) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let forecast := directory / "forecast.json"
  let config := directory / "queue.json"
  let pool := "remote-advice"
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let add := fun trigger offers => do
    let .accepted run ← registry.ensure "jobs".toUTF8 (trigger : String).toUTF8 ByteArray.empty
      (enrollment offers) | throw (IO.userError "could not register phase fixture")
    return (⟨run.attempt.invocation, run.attempt.number⟩ : Key)
  let job ← add "job" #[alternative "a" "A" 10 11 "local",
    alternative "b" "B" 20 21 "incumbent", alternative "c" "C" 30 31 "advised"]
  let other ← add "other" #[alternative "d" "D" 40 41 "competing"]
  let authority ← ReservedSQLite.openStore sqlite ledger pool 1
  let jobId := Planning.requestId job
  let incumbent : Selection := ⟨jobId, "b", "B"⟩
  let advised : Selection := ⟨jobId, "c", "C"⟩
  let name := if scenario == .tooLarge then String.ofList (List.replicate 2048 'x') else "cpu"
  let third := match scenario with
    | .untyped => charge job "c" #[1]
    | .wrongKind => (charge job "c" #[1]).setObjVal! "kind" (toJson "realization")
    | _ => evaluationCharge job "c" #[1]
  let loadB := if scenario == .preserved then 1 else 2
  let offers := #[evaluationCharge job "a" #[2], evaluationCharge job "b" #[loadB],
    third.setObjVal! "machine" (toJson "C")]
  let data := Json.mkObj [("resources", toJson #[dimension name 7]), ("offers", toJson offers)]
  match scenario with
  | .missing => pure ()
  | .malformed => IO.FS.writeFile forecast "{"
  | _ => IO.FS.writeFile forecast data.compress

  let calls ← IO.mkRef (#[] : Array PlanRequest)
  let output ← withPlannerSocket true fun listener port => do
    let fields := Json.mkObj [("reportAuthority", toJson pool),
      ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
      ("pool", toJson pool), ("slots", toJson (1 : Nat)), ("evaluationScopes", toJson #["jobs"]),
      ("plannerWindowBytes", toJson (1024 : Nat)),
      ("remotePlanner", Json.mkObj [("host", toJson "localhost"), ("port", toJson port.toNat),
        ("timeoutMs", toJson (4000 : Nat))])]
    let fields := if scenario == .disabled then fields else fields.setObjVal! "forecast" (toJson forecast)
    let fields := if scenario == .withdrawn then
      fields.setObjVal! "withdrawals" (toJson #[withdrawal ⟨job, 30, ⟨31, none, "advised"⟩⟩]) else fields
    IO.FS.writeFile config fields.compress
    -- Close the observation interval with a separate RPC to count skipped
    -- comparisons without relying on a short socket timeout.
    let done ← IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) do
      while !(← done.get) do
        servePlanner listener fun request => do
          if request.snapshot_id == "done" then
            done.set true
            return #[replyFor request #[]]
          calls.modify (·.push request)
          if (← calls.get).size == 1 then
            -- Bind the file before replying. The guard belongs to the hard
            -- parent, excluding both the RPC window and forecast suffixes.
            let parent := (request.snapshot_id.dropEnd "/remote-window".length).toString
            let write := fun (input : Json) => IO.FS.writeFile forecast input.compress
            let until2100 := data.setObjVal! "validUntilMs" (toJson 4102444800000)
            match scenario with
            | .guarded => write ((until2100.setObjVal! "originMs" (toJson 1500000000000)).setObjVal!
                "snapshotId" (toJson parent))
            | .windowId => write (data.setObjVal! "snapshotId" (toJson request.snapshot_id))
            | .projectionId => write (data.setObjVal! "snapshotId" (toJson (parent ++ "/forecast")))
            | .expired => write ((data.setObjVal! "originMs" (toJson 0)).setObjVal! "validUntilMs" (toJson 1))
            | .missingOrigin => write until2100
            | .nullTag => write (data.setObjVal! "snapshotId" .null)
            | _ => pure ()
            return #[replyFor request #[incumbent]]
          -- Withdrawing C forces a second batch in this same sweep.
          if scenario == .withdrawn && (← calls.get).size == 3 then return #[]
          match scenario with
          | .preserved => return #[replyFor request #[incumbent]]
          | .failed => return #[]
          | .incomplete => return #[replyFor request #[]]
          | .competing =>
            -- The slot disappears between planning and grant.
            authority.reserve other
            discard <| authority.grant other 40 ⟨41, none, "competing"⟩
          | _ => pure ()
          return #[replyFor request #[advised]]
    let result ← launch scheduler config
    let endResult ← Hydra.Scheduler.Grpc.planRemote "127.0.0.1"
      ⟨IPv4Addr.ofParts 127 0 0 1, port⟩ 4000 ⟨"done", #[], #[]⟩
    IO.ofExcept (← IO.wait peer)
    let ok := if scenario == .withdrawn then result.exitCode != 0 && result.stderr.contains "remote planner:"
      else result.exitCode == 0 && result.stderr.isEmpty
    expect (ok && endResult.isOk) s!"remote comparison {repr scenario} failed: {result.stderr} {result.stdout}"
    return result.stdout

  let seen ← calls.get
  let skip := #[ForecastCase.missing, .malformed, .untyped, .wrongKind, .tooLarge, .disabled,
    .windowId, .projectionId, .expired, .missingOrigin, .nullTag].contains scenario
  let expectedCalls := if skip then 1 else if scenario == .withdrawn then 3 else 2
  expect (seen.size == expectedCalls) s!"unexpected RPC count for {repr scenario}"
  let hard ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeRequest seen[0]!.encode)
  -- Even a missing forecast must not bypass the baseline check on a custom planner.
  let stale : DurableQueue.Planner := fun _ => pure (.ok ⟨"wrong-window", #[]⟩)
  expect (!(← DurableQueue.withForecast (some forecast) stale hard).isOk &&
    !(← DurableQueue.withForecast none stale hard).isOk) "invalid hard incumbent reached fallback"
  expect (hard.resources == #[⟨pool, 1, 0⟩] && hard.requests.size == 2 &&
    hard.id.endsWith "/remote-window") "forecast affected the original hard planning window"
  unless skip do
    let phase ← IO.ofExcept (Hydra.Scheduler.Grpc.decodeRequest seen[1]!.encode)
    expect (phase.id == (hard.id.dropEnd "/remote-window".length).toString ++ "/forecast/remote-window" &&
      phase.resources == #[⟨pool, 1, 0⟩, ⟨"cpu", 8, 7⟩] &&
      phase.requests == #[⟨jobId, .evaluation, #[
        ⟨"a", "A", #[1, 2]⟩, ⟨"b", "B", #[1, loadB]⟩, ⟨"c", "C", #[1, 1]⟩]⟩])
      "comparison changed hard charges or included unselected work"
  if scenario == .failed then
    -- An in-process backend can raise an exception instead of returning
    -- the failed reply exercised over gRPC above.
    let baseline : Hydra.Scheduler.Snapshot.Plan :=
      ⟨hard.id, #[⟨jobId, .evaluation, ⟨"b", "B", #[1]⟩⟩]⟩
    let threw ← IO.mkRef false
    let interrupted : DurableQueue.Planner := fun snapshot => do
      if snapshot.id == hard.id then return .ok baseline
      threw.set true
      throw (IO.userError "comparison interrupted")
    let result ← DurableQueue.withForecast (some forecast) interrupted hard
    expect ((← threw.get) && result == .ok baseline) "comparison exception lost the checked incumbent"
  let plan :: rest ← reportLines output | throw (IO.userError "missing forecast report")
  let effect := match scenario with
    | .disabled => none
    | .incomplete => some "declined"
    | .preserved => some "preserved"
    | .changed | .competing | .withdrawn | .guarded => some "changed"
    | _ => some "unavailable"
  let (id, worker, op) := if effect == some "changed" then ("c", "C", "30") else ("b", "B", "20")
  checkProposal plan job pool "remote" effect id worker op
  expect (rest.all (fun line => !(line.getObjVal? "phaseAdvice").isOk))
    "a phase diagnosis leaked into a subsequent planning or admission event"
  if scenario == .withdrawn then
    let [failed, denied, unavailable] := rest | throw (IO.userError output)
    expect ((← field failed "event") == "planning" && (← field failed "status") == "plannerError" &&
      (← field failed "session") == (← field plan "session") && (← field failed "sweep") == (← field plan "sweep") &&
      (← IO.ofExcept (plan.getObjValAs? Nat "batch")) == 0 && (← IO.ofExcept (failed.getObjValAs? Nat "batch")) == 1 &&
      !(failed.getObjVal? "selections").isOk && (← field denied "status") == "deferred" &&
      (← field denied "stage") == "authorization" && (← field denied "reason") == "policy" &&
      (← field denied "operation") == op && (← field unavailable "status") == "candidatesUnavailable" &&
      (← authority.held).isEmpty && (← authority.dispatch job).isNone) output
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
    let .unprepared ← journal.lookup job 30 | throw (IO.userError "withdrew C after preparing it")
    return
  let [admission] := rest | throw (IO.userError output)
  let status := if scenario == .competing then "capacityRefused" else "grantReceipt"
  expect ((← field admission "event") == "admission" && (← field admission "status") == status &&
    (← field admission "operation") == op && (← field admission "stage") == "submission") output
  expect ((← authority.held).size == 1) "remote forecast failed to preserve the shared slot"
  if scenario == .competing then
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
    expect (!(admission.getObjVal? "assignment").isOk &&
      (← journal.pending) == #[⟨job, 30, ⟨31, none, "advised"⟩⟩] &&
      (← authority.dispatch job).isNone && (← authority.dispatch other).any (·.operation == 40))
      "a stale phase placement displaced a concurrent grant"
  else
    let some selected ← authority.dispatch job | throw (IO.userError "missing incumbent work")
    let expected : UInt64 × UInt64 × String :=
      if scenario == .changed || scenario == .guarded then (30, 31, "advised") else (20, 21, "incumbent")
    expect ((selected.operation, selected.claimant, selected.descriptor) == expected &&
      (← authority.dispatch other).isNone) s!"wrong placement for {repr scenario}"

-- Both machines tie on the hard objective. After the first solve, before
-- returning its reply, write a forecast that fits only the other machine.
-- Ignoring that second answer cannot pass, whichever way HiGHS breaks the tie.
private def highsForecast (scheduler : String) (sqlite directory : System.FilePath)
    (solver : Hydra.Scheduler.Highs.Config) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let forecast := directory / "forecast.json"
  let config := directory / "queue.json"
  let pool := "remote-highs"
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let .accepted run ← registry.ensure "jobs".toUTF8 "job".toUTF8 ByteArray.empty (enrollment #[
      alternative "a" "A" 10 11 "run on A", alternative "b" "B" 20 21 "run on B"])
    | throw (IO.userError "could not register HiGHS fixture")
  let job : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let jobId := Planning.requestId job
  let calls ← IO.mkRef (#[] : Array (Hydra.Scheduler.Snapshot × Hydra.Scheduler.Snapshot.Selection))
  let held (incumbent machine : String) := if incumbent == machine then 7 else 6
  let service := Hydra.Scheduler.Grpc.registerWithPlanner Grpc.Server.empty fun snapshot => do
    let .ok (.candidate result .optimal) ← Hydra.Scheduler.Highs.solve solver snapshot
      | return .error (.internal "expected an optimal HiGHS plan")
    let #[selected] := result.val.selected | return .error (.internal "expected one selection")
    if (← calls.get).isEmpty then
      let load := held selected.alternative.machine
      IO.FS.writeFile forecast (Json.mkObj [
        ("resources", toJson #[dimension "cpu A" (load "A"), dimension "cpu B" (load "B")]),
        ("offers", toJson #[evaluationCharge job "a" #[2, 0], evaluationCharge job "b" #[0, 2]])]).compress
    calls.modify (·.push (snapshot, selected))
    return .ok result.val
  withPlannerSocket true fun listener port => do
    IO.FS.writeFile config (Json.mkObj [
      ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
      ("pool", toJson pool), ("slots", toJson (1 : Nat)), ("evaluationScopes", toJson #["jobs"]),
      ("forecast", toJson forecast), ("remotePlanner", Json.mkObj [
        ("host", toJson "localhost"), ("port", toJson port.toNat), ("timeoutMs", toJson (10000 : Nat))])]).compress
    let peer ← IO.asTask (prio := .dedicated) do
      servePlannerHandler listener service.handlerFor
      servePlannerHandler listener service.handlerFor
    let result ← launch scheduler config
    IO.ofExcept (← IO.wait peer)
    expect (result.exitCode == 0 && result.stderr.isEmpty) s!"HiGHS queue failed: {result.stderr}"
  let #[(hard, original), (phase, advised)] ← calls.get
    | throw (IO.userError "expected a hard and a phase solution")
  let load := held original.alternative.machine
  expect (hard.id.endsWith "/remote-window" &&
    phase.id == (hard.id.dropEnd "/remote-window".length).toString ++ "/forecast/remote-window" &&
    hard.resources == #[⟨pool, 1, 0⟩] && hard.requests == #[⟨jobId, .evaluation, #[
      ⟨"a", "A", #[1]⟩, ⟨"b", "B", #[1]⟩]⟩] &&
    phase.resources == hard.resources ++ #[⟨"cpu A", 8, load "A"⟩, ⟨"cpu B", 8, load "B"⟩] &&
    phase.requests == #[⟨jobId, .evaluation, #[
      ⟨"a", "A", #[1, 2, 0]⟩, ⟨"b", "B", #[1, 0, 2]⟩]⟩] &&
    original.alternative.machine != advised.alternative.machine)
    "HiGHS did not move the same hard request to the only forecast fit"
  let authority ← ReservedSQLite.openStore sqlite ledger pool 1
  let some dispatch ← authority.dispatch job | throw (IO.userError "missing HiGHS-directed grant")
  let expected : UInt64 × UInt64 × String :=
    if advised.alternative.machine == "A" then (10, 11, "run on A") else (20, 21, "run on B")
  expect ((dispatch.operation, dispatch.claimant, dispatch.descriptor) == expected &&
    (← authority.held) == #[(job, dispatch.assignment)]) "lost the original offer or exact hard hold"
  IO.println s!"HiGHS moved {jobId} from {original.alternative.machine} to {advised.alternative.machine}"

-- Reopen the queue at each cut. Insert a competing grant after the
-- planner returns its two selections but before the queue can submit.
-- Each policy gets its own ledger and the same sequence of registrations.
open Hydra.Scheduler in
private def mixedContention (scheduler : String) (sqlite directory : System.FilePath)
    (planner : DurableQueue.Planner) : IO (Array (Snapshot × Snapshot.Plan)) := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "grants.sqlite"
  let config := directory / "queue.json"
  let pool := "mixed"
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let enroll (name : String) : IO (Call × Call) := do
    let .accepted run ← evaluator.ensure "jobs".toUTF8 name.toUTF8 ByteArray.empty
        (enrollment #[alternative "eval" "A" 10 11 ("inputs-" ++ name)])
      | throw (IO.userError "could not register evaluation")
    let .registered job ← jobs.ensure ⟨⟨run.attempt, ["ci", name], "out"⟩, 0,
        enrollment #[alternative "build" "B" 20 21 ("output-" ++ name)]⟩
      | throw (IO.userError "could not register realization")
    return (⟨⟨run.attempt.invocation, run.attempt.number⟩, 10, ⟨11, none, "inputs-" ++ name⟩⟩,
      ⟨job, 20, ⟨21, none, "output-" ++ name⟩⟩)
  let (eval, build) ← enroll "old"
  let authority ← ReservedSQLite.openStore sqlite ledger pool 2
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let rival : Call := ⟨⟨500, 0⟩, 30, ⟨31, none, "rival"⟩⟩
  let trace ← IO.mkRef (#[] : Array (Snapshot × Snapshot.Plan))
  let observe (snapshot : Snapshot) := do
    let plan ← IO.ofExcept (← planner snapshot)
    IO.ofExcept (snapshot.validate plan)
    if (← trace.get).isEmpty then
      authority.reserve rival.key
      let .grant (.recorded (.granted 0)) ← authority.grant rival.key rival.operation rival.request
        | throw (IO.userError "rival failed to take the first slot")
    trace.modify (·.push (snapshot, plan))
    return plan
  let sweep (left right : Call) (held : Nat) (expected : List (Call × String)) :=
      withPlannerSocket true fun listener port => do
    let previous := (← trace.get).size
    IO.FS.writeFile config (Json.mkObj [
      ("reportAuthority", toJson pool), ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
      ("pool", toJson pool), ("slots", toJson (2 : Nat)), ("evaluationScopes", toJson #["jobs"]),
      ("remotePlanner", Json.mkObj [("host", toJson "localhost"), ("port", toJson port.toNat),
        ("timeoutMs", toJson (10000 : Nat))])]).compress
    let done ← IO.mkRef false
    let service := Hydra.Scheduler.Grpc.registerWithPlanner Grpc.Server.empty fun snapshot => do
      if snapshot.id == "done" then
        done.set true
        return .ok ⟨snapshot.id, #[]⟩
      return .ok (← observe snapshot)
    let peer ← IO.asTask (prio := .dedicated) do
      while !(← done.get) do servePlannerHandler listener service.handlerFor
    let result ← launch scheduler config
    let endResult ← Hydra.Scheduler.Grpc.planRemote "127.0.0.1"
      ⟨IPv4Addr.ofParts 127 0 0 1, port⟩ 4000 ⟨"done", #[], #[]⟩
    IO.ofExcept (← IO.wait peer)
    expect (result.exitCode == 0 && result.stderr.isEmpty && endResult.isOk)
      s!"mixed sweep failed: {result.stderr} {result.stdout}"
    let snapshots ← trace.get
    let some (input, plan) := snapshots[previous]? | throw (IO.userError "missing planner call")
    expect (snapshots.size == previous + 1 && input.resources == #[⟨pool, 2, held⟩] &&
      input.requests == #[⟨Planning.requestId left.key, .evaluation, #[⟨"eval", "A", #[1]⟩]⟩,
        ⟨Planning.requestId right.key, .realization, #[⟨"build", "B", #[1]⟩]⟩] &&
      plan.selected.size == 2 - held) "unexpected mixed planning window"
    let mut submissions := #[]
    for row in ← reportLines result.stdout do
      unless (← field row "event") == "admission" do continue
      if (← field row "stage") == "submission" then
        submissions := submissions.push (← field row "request", ← field row "generation",
          ← field row "operation", ← field row "status")
    let wanted := expected.toArray.map fun (call, status) =>
      (toString call.key.request, toString call.key.generation, toString call.operation, status)
    expect (submissions == wanted) s!"unexpected mixed submissions: {result.stdout}"
  let dispatched (call : Call) := do
    let some hit ← authority.dispatch call.key | throw (IO.userError "missing grant")
    expect (hit.operation == call.operation && hit.claimant == call.request.claimant &&
      hit.assignment == 0 && hit.descriptor == call.request.descriptor)
      "dispatch did not retain the original call"
  let settle (call : Call) := do
    let .committed ← authority.resolve call.key call.request.claimant 0 .succeeded
      | throw (IO.userError "resolution failed")
    expect (← authority.release call.key 0) "release failed"
  let heldPair (left right : Call) := do
    let held ← authority.held
    expect (held.size == 2 && held.contains (left.key, 0) && held.contains (right.key, 0))
      "missing original allocation or unexpected assignment"
  let blocked := do
    dispatched rival
    dispatched eval
    heldPair rival eval
    expect ((← journal.pending) == #[build] &&
      (← authority.dispatch build.key).isNone &&
      (← authority.lookupGrantReceipt build.key build.operation build.request).isNone)
      "stale plan changed the winner or lost the exact refused call"
  sweep eval build 0 [(eval, "grantReceipt"), (build, "capacityRefused")]
  blocked
  let (laterEval, laterBuild) ← enroll "new"
  sweep laterEval laterBuild 2 [(build, "capacityRefused")]
  blocked
  settle rival
  sweep laterEval laterBuild 2 [(build, "grantReceipt")]
  dispatched eval
  dispatched build
  heldPair eval build
  let .settled original (.granted 0) ← journal.lookup build.key build.operation
    | throw (IO.userError "retry did not settle the original grant")
  expect (original == build && (← journal.pending).isEmpty &&
    (← authority.dispatch laterEval.key).isNone && (← authority.dispatch laterBuild.key).isNone)
    "fresh requests displaced the retry"
  settle eval
  settle build
  sweep laterEval laterBuild 0 [(laterEval, "grantReceipt"), (laterBuild, "grantReceipt")]
  dispatched laterEval
  dispatched laterBuild
  heldPair laterEval laterBuild
  expect (← journal.pending).isEmpty "fresh work failed"
  trace.get

private def compareMixed (scheduler : String) (sqlite directory : System.FilePath)
    (solver : Hydra.Scheduler.Highs.Config) : IO Unit := do
  let reference ← mixedContention scheduler sqlite (directory / "reference") (DurableQueue.planLocal none)
  let optimized ← mixedContention scheduler sqlite (directory / "highs") fun snapshot => do
    let .ok (.candidate plan .optimal) ← Hydra.Scheduler.Highs.solve solver snapshot
      | throw (IO.userError "expected optimal mixed plan")
    return .ok plan.val
  expect (reference == optimized) "planner inputs or checked choices differed across matched runs"
  IO.println "First fit and HiGHS agreed across four mixed sweeps, stale refusal and exact retry"

-- Each pair has two unit slots. The evaluator can use either slot.
-- Even-numbered builders require A. Odd-numbered builders can swap
-- places with their evaluator, so a full plan need not be unique.
open Hydra.Scheduler in
private def compareSlots (scheduler : String) (sqlite directory : System.FilePath)
    (solver : Highs.Config) (pairs : Nat) (reverse : Bool) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let slots := (Array.range pairs).flatMap fun i => #[s!"{i}-A", s!"{i}-B"]
  let limits := slots.map fun name => (⟨name, 1⟩ : ResourceReservation.Limit)
  let demand (name : String) : Array ResourceReservation.Charge := #[⟨name, 1⟩]
  let alternatives (i : Nat) (kind : Snapshot.Kind) :=
    let a := s!"{i}-A"
    let b := s!"{i}-B"
    if kind == .realization && i % 2 == 0 then #[a]
    else if kind == .evaluation && reverse then #[b, a] else #[a, b]
  let operation (slot : String) := if slot.endsWith "-A" then 1 else 2
  let claimant (i : Nat) (slot : String) := i * 2 + operation slot
  let enroll (i : Nat) (kind : Snapshot.Kind) (work : String) :=
    enrollment ((alternatives i kind).map fun slot =>
      (alternative slot slot (operation slot) (claimant i slot) work).setObjVal!
        "demand" (toJson (demand slot)))
  let mut rows := #[]
  for i in [:pairs] do
    let inputs := s!"inputs-{i}"
    let output := s!"output-{i}"
    let .accepted run ← registry.ensure "jobs".toUTF8 inputs.toUTF8 ByteArray.empty
        (enroll i .evaluation inputs) | throw (IO.userError "missing evaluator")
    let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
    let .registered job ← jobs.ensure ⟨⟨run.attempt, ["ci", output], "out"⟩, 0,
        enroll i .realization output⟩ | throw (IO.userError "missing builder")
    rows := rows.push (key, i, Snapshot.Kind.evaluation, inputs)
    rows := rows.push (job, i, Snapshot.Kind.realization, output)
  let registrations := rows
  let run (label : String) (planner : DurableQueue.Planner) := do
    let ledger := directory / s!"{label}.sqlite"
    let config := directory / s!"{label}.json"
    let trace ← IO.mkRef (#[] : Array (Snapshot × Snapshot.Plan))
    let service := Hydra.Scheduler.Grpc.registerWithPlanner Grpc.Server.empty fun snapshot => do
      -- Measure the entire planner callback, including HiGHS process
      -- startup and its own feasibility check. Time a separate replay.
      let start ← IO.monoNanosNow
      let plan ← IO.ofExcept (← planner snapshot)
      let planned ← IO.monoNanosNow
      IO.ofExcept (snapshot.validate plan)
      let checked ← IO.monoNanosNow
      let count := snapshot.requests.foldl (fun n r => n + r.alternatives.size) 0
      IO.println <| s!"{label} reverse={reverse} requests={snapshot.requests.size} offers={count}" ++
        s!" resources={snapshot.resources.size} selected={plan.selected.size}" ++
        s!" plannerNs={planned-start} validationReplayNs={checked-planned}"
      trace.modify (·.push (snapshot, plan))
      return .ok plan
    withPlannerSocket true fun listener port => do
      IO.FS.writeFile config (Json.mkObj [
        ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
        ("pool", toJson "slots"), ("resourceLimits", toJson limits), ("evaluationScopes", toJson #["jobs"]),
        ("remotePlanner", Json.mkObj [("host", toJson "localhost"), ("port", toJson port.toNat),
          ("timeoutMs", toJson (10000 : Nat))])]).compress
      let peer ← IO.asTask (prio := .dedicated) (servePlannerHandler listener service.handlerFor)
      let result ← launch scheduler config
      IO.ofExcept (← IO.wait peer)
      expect (result.exitCode == 0 && result.stderr.isEmpty) s!"{label} failed: {result.stderr}"
    let #[(input, plan)] ← trace.get | throw (IO.userError "expected one mixed batch")
    expect (input.resources == slots.map (fun slot => ⟨slot, 1, 0⟩) && input.requests.size == registrations.size)
      "unexpected initial resources or requests"
    let store ← ResourceReservedSQLite.openStore sqlite ledger "slots" limits
    let held ← store.authority.held
    expect (held.size == plan.selected.size) "unexpected number of granted assignments"
    for (key, i, kind, work) in registrations do
      let id := Planning.requestId key
      let offers := (alternatives i kind).map fun slot =>
        (⟨slot, slot, slots.map (fun s => if s == slot then 1 else 0)⟩ : Snapshot.Alternative)
      expect (input.requests.contains ⟨id, kind, offers⟩) "changed offer, kind or charge"
      let dispatch ← store.authority.dispatch key
      match plan.selected.find? (·.requestId == id) with
      | none => expect dispatch.isNone "deferred request received a dispatch"
      | some selected =>
        let slot := selected.alternative.machine
        let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, demand slot⟩)
        expect (held.contains (key, 0) &&
          dispatch == some ⟨(operation slot).toUInt64, (claimant i slot).toUInt64, 0, descriptor⟩)
          "dispatch changed the selected placement"
    let loads ← store.capacity
    expect (loads.map (·.name) == slots) "capacity dimensions changed"
    for load in loads do
      let used := (plan.selected.filter (·.alternative.machine == load.name)).size
      expect (load.held == used && used ≤ 1) "named charge disagrees with plan"
    return (input, plan)
  let (input, first) ← run "first-fit" (DurableQueue.planLocal none)
  let (same, best) ← run "highs" fun snapshot => do
    let .ok (.candidate plan .optimal) ← Highs.solve solver snapshot
      | throw (IO.userError "expected optimal named plan")
    return .ok plan.val
  -- At most one placement per request. Selecting every request gives
  -- a direct upper-bound witness independent of the solver's status.
  expect (input == same && best.selected.size == 2 * pairs) "unequal windows or incomplete optimum"
  for (key, i, kind, _) in registrations do
    let actual := first.selected.find? (·.requestId == Planning.requestId key)
    let expected := match kind with
      | .evaluation => some (if reverse then s!"{i}-B" else s!"{i}-A")
      | .realization =>
        if reverse then some s!"{i}-A" else if i % 2 == 1 then some s!"{i}-B" else none
    expect (actual.map (·.alternative.machine) == expected) "first fit ignored offer order"
  -- Exhibit a distinct tied optimum by swapping the two assignments
  -- on the second pair. Neither particular orientation is required.
  if pairs ≥ 2 then
    let swapped ← best.selected.mapM fun selection => do
      let slot := selection.alternative.machine
      if slot != "1-A" && slot != "1-B" then return selection
      let some request := input.requests.find? (·.id == selection.requestId)
        | throw (IO.userError "unknown selected request")
      let some other := request.alternatives.find? (·.machine != slot)
        | throw (IO.userError "missing tied alternative")
      return { selection with alternative := other }
    expect (swapped != best.selected && (input.validate ⟨input.id, swapped⟩).isOk)
      "expected another feasible full placement"

private def entries (bytes : ByteArray) : IO (Array ByteArray) := do
  let fields ← IO.ofExcept (Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes))
  return fields.filterMap fun field => if field.number == 1 then some field.payload else none

private def namedCapacityFixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let config := directory / "queue.json"
  let pool := "shared-io-placement"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu-a", 2⟩, ⟨"cpu-b", 2⟩, ⟨"io", 1⟩]
  let fields := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("resourceLimits", toJson limits), ("evaluationScopes", toJson #["jobs"])]
  let write := fun (json : Json) => IO.FS.writeFile config json.compress
  write fields
  reconcile scheduler config
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let demand (cpu : String) : Array ResourceReservation.Charge := #[⟨"io", 1⟩, ⟨cpu, 2⟩]
  let evalOffer := (alternative "evaluate" "worker-a" 91 31 "frozen inputs")
    |>.setObjVal! "demand" (toJson (demand "cpu-a"))
  let buildOffer := (alternative "build" "worker-b" 92 32 "frozen output")
    |>.setObjVal! "demand" (toJson (demand "cpu-b"))
  let .accepted eval ← evaluator.ensure "jobs".toUTF8 "run".toUTF8 ByteArray.empty
    (enrollment #[evalOffer]) | throw (IO.userError "failed to enroll the named-capacity evaluation")
  let evaluation : Key := ⟨eval.attempt.invocation, eval.attempt.number⟩
  let .registered realization ← jobs.ensure
    ⟨⟨eval.attempt, ["ci", "job"], "out"⟩, 0, enrollment #[buildOffer]⟩
    | throw (IO.userError "failed to enroll the named-capacity realization")
  let store ← ResourceReservedSQLite.openStore sqlite ledger pool limits.reverse
  let authority := store.authority
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let query := SQLiteHistory.query sqlite ledger
  discard <| query "CREATE TRIGGER fail_vector_settlement BEFORE UPDATE OF receipt ON hydra_grant_proposals
    BEGIN SELECT RAISE(ABORT, 'lost named-capacity settlement'); END;"
  let arrived ← Std.Mutex.new (0 : Nat)
  let offer (selected : Selection) (request : PlanRequest) : IO (Array PlanReply) := do
    arrived.atomically (modify (· + 1))
    let mut competing := false
    for _ in [:200] do
      if (← arrived.atomically get) == 2 then
        competing := true
        break
      IO.sleep 20
    expect competing "both processes did not reach planning before any grant"
    let held ← (← entries request.held).mapM fun entry =>
      IO.ofExcept (hydra_scheduler_v1.Resource.decode entry)
    expect (held.size == 3 && held.all (·.units == "0"))
      "remote planning did not read the actual empty two-worker resource scope"
    return #[replyFor request #[selected]]
  let configure := fun (file : System.FilePath) (port : UInt16) =>
    IO.FS.writeFile file (fields.setObjVal! "remotePlanner" (Json.mkObj [
      ("host", toJson "localhost"), ("port", toJson port.toNat), ("timeoutMs", toJson (7000 : Nat))])).compress
  withPlannerSocket true fun evalListener evalPort =>
    withPlannerSocket true fun buildListener buildPort => do
      let evalConfig := directory / "evaluation.json"
      let buildConfig := directory / "realization.json"
      configure evalConfig evalPort
      configure buildConfig buildPort
      let evalPeer ← IO.asTask (prio := .dedicated) <| servePlanner evalListener
        (offer ⟨Planning.requestId evaluation, "evaluate", "worker-a"⟩)
      let buildPeer ← IO.asTask (prio := .dedicated) <| servePlanner buildListener
        (offer ⟨Planning.requestId realization, "build", "worker-b"⟩)
      let left ← IO.asTask (prio := .dedicated) (launch scheduler evalConfig)
      let right ← IO.asTask (prio := .dedicated) (launch scheduler buildConfig)
      let left ← IO.ofExcept (← IO.wait left)
      let right ← IO.ofExcept (← IO.wait right)
      IO.ofExcept (← IO.wait evalPeer)
      IO.ofExcept (← IO.wait buildPeer)
      let failed (a b : IO.Process.Output) := a.exitCode != 0 &&
        a.stderr.contains "lost named-capacity settlement" && b.exitCode == 0 && b.stderr.isEmpty
      expect (failed left right || failed right left)
        s!"the competing CLI processes did not reach one grant and one refusal: {left.stderr}; {right.stderr}"
  let eval ← authority.dispatch evaluation
  let build ← authority.dispatch realization
  let (winner, dispatch, loser, cpu, work) ← match eval, build with
    | some won, none => pure (evaluation, won, realization, "cpu-a", "frozen inputs")
    | none, some won => pure (realization, won, evaluation, "cpu-b", "frozen output")
    | _, _ => throw (IO.userError "two separate worker offers did not contend for one shared I/O allocation")
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, demand cpu⟩)
  expect (dispatch.descriptor == descriptor && (← journal.pending).size == 2 &&
    (← store.capacity).foldl (fun total load => total + load.held) 0 == 3)
    "the authoritative vector changed the winner's original work or retained partial losing charges"
  discard <| query "DROP TRIGGER fail_vector_settlement;"
  reconcile scheduler config
  let .settled original (.granted assignment) ← journal.lookup winner dispatch.operation
    | throw (IO.userError "restart did not settle the original committed receipt at full capacity")
  expect (assignment == dispatch.assignment && original.request.descriptor == descriptor &&
    (← journal.pending).size == 1 && (← authority.dispatch loser).isNone)
    "the original grant changed or the queue admitted competing work before release"
  expect (← authority.release winner dispatch.assignment) "the original named allocation did not release"
  reconcile scheduler config
  expect ((← authority.dispatch loser).isSome && (← journal.pending).isEmpty &&
    (← store.capacity).foldl (fun total load => total + load.held) 0 == 3)
    "the exact previously refused call did not acquire the released shared capacity"
  let unit := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson (2 : Nat)), ("evaluationScopes", toJson #["jobs"])]
  write unit
  let downgrade ← launch scheduler config
  expect (downgrade.exitCode != 0 && downgrade.stderr.contains "different capacity mode")
    "a unit queue opened alongside the authorized named ledger"
  write (fields.setObjVal! "resourceLimits" (toJson #[{ name := "io", maximum := 2 : ResourceReservation.Limit }]))
  let reconfigure ← launch scheduler config
  expect (reconfigure.exitCode != 0 && reconfigure.stderr.contains "scope or limits changed")
    "an incompatible capacity change opened alongside the original authority"

private def cursorComparison (sqlite ledger : System.FilePath) : IO Unit := do
  let left ← DurableQueue.SQLiteCursor.openScope sqlite ledger #["a", "b"]
  let right ← DurableQueue.SQLiteCursor.openScope sqlite ledger #["b", "a"]
  let independent ← DurableQueue.SQLiteCursor.openScope sqlite ledger #["c"]
  let initial ← left
  expect (initial.after.isNone && (← initial.advance "1/0"))
    "a fresh cursor did not install its initial observed anchor"
  let stale ← left
  let first ← right
  expect (first.after == some "1/0" && (← first.advance "2/0"))
    "reordering the configured scopes did not read the same cursor"
  let wrapped ← right
  expect (wrapped.after == some "2/0" && (← wrapped.advance "1/0"))
    "the cursor did not record its cyclic return to the original anchor"
  expect (!(← stale.advance "3/0") && (← left).after == some "1/0" && (← independent).after.isNone)
    "a stale observation after wrap or another scope changed the cursor"

private def windowFixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let source := directory / "registrations.sqlite"
  let ledger := directory / "ledger.sqlite"
  let config := directory / "queue.json"
  let pool := "windowed-admission"
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let longWorker := String.ofList (List.replicate (140 * 1024) 'w')
  let oversizedWorker := String.ofList (List.replicate (256 * 1024) 'u')
  let .accepted oversized ← evaluator.ensure "jobs".toUTF8 "oversized".toUTF8 ByteArray.empty
    (enrollment #[alternative "oversized" oversizedWorker 70 21 "unsupported size"])
    | throw (IO.userError "could not register oversized window fixture work")
  let .accepted eval ← evaluator.ensure "jobs".toUTF8 "window-a".toUTF8 ByteArray.empty
    (enrollment #[
      alternative "a" longWorker 71 22 "evaluation from first window",
      alternative "a-fallback" "worker-a" 74 25 "evaluation fallback"])
    | throw (IO.userError "could not register first bounded window")
  let .registered buildKey ← jobs.ensure
    ⟨⟨eval.attempt, ["ci", "window-b"], "out"⟩, 0, enrollment #[
      alternative "b" longWorker 72 23 "exact veto", alternative "fallback" "worker-b" 73 24 "fallback"]⟩
    | throw (IO.userError "could not register second bounded window")
  let evalKey : Key := ⟨eval.attempt.invocation, eval.attempt.number⟩
  let oversizedKey : Key := ⟨oversized.attempt.invocation, oversized.attempt.number⟩
  let veto : Call := ⟨buildKey, 72, ⟨23, none, "exact veto"⟩⟩
  let evalVeto : Call := ⟨evalKey, 71, ⟨22, none, "evaluation from first window"⟩⟩
  let poolAuthority ← ReservedSQLite.Retirement.openStore sqlite ledger pool 2
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  DurableQueue.SQLiteIdentity.bind sqlite source ledger
  cursorComparison sqlite ledger
  let scan ← DurableQueue.SQLiteCursor.openScope sqlite ledger #["jobs"]
  let snapshots ← IO.mkRef (#[] : Array String)
  let inspect := fun key (alternatives : Array String) selected (request : PlanRequest) => do
    let #[only] ← entries request.requests
      | throw (IO.userError "the remote planner received more than one ready generation")
    let row ← IO.ofExcept (hydra_scheduler_v1.PlanningRequest.decode only)
    let offers ← (← entries row.alternatives).mapM (IO.ofExcept ∘ hydra_scheduler_v1.Alternative.decode)
    expect (request.encode.size ≤ Hydra.Scheduler.Grpc.maxRequestBytes &&
      row.id == Planning.requestId key && offers.map (·.id) == alternatives &&
      request.snapshot_id.endsWith "/remote-window" &&
      !(← snapshots.get).contains request.snapshot_id)
      s!"unexpected bounded observation for {Planning.requestId key}"
    snapshots.modify (·.push request.snapshot_id)
    return #[replyFor request selected]

  let configure (port : UInt16) (timeoutMs : Nat) (withdrawals : Array Call)
      (limits : Limits := .default) (windowBytes : Option Nat := none) : IO Unit := do
    let fields := Json.mkObj [
      ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
      ("pool", toJson pool), ("slots", toJson (2 : Nat)), ("evaluationScopes", toJson #["jobs"]),
      ("interval", toJson (200 : Nat)), ("withdrawals", toJson (withdrawals.map withdrawal)),
      ("plannerWindowBytes", toJson windowBytes),
      ("remotePlanner", Json.mkObj [
        ("host", toJson "localhost"), ("port", toJson port.toNat), ("timeoutMs", toJson timeoutMs),
        ("requestBytes", toJson limits.requestBytes), ("replyBytes", toJson limits.replyBytes)])]
    IO.FS.writeFile config fields.compress

  withPlannerSocket true fun listener port => do
    configure port 2500 #[veto]
    let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener
      (inspect evalKey #["a", "a-fallback"] #[
        ⟨Planning.requestId evalKey, "a-fallback", "worker-a"⟩,
        ⟨Planning.requestId buildKey, "fallback", "worker-b"⟩])
    let rejected ← launch scheduler config
    IO.ofExcept (← IO.wait peer)
    expect (rejected.exitCode != 0 && rejected.stderr.contains "reply selected an unknown request" &&
      rejected.stdout.isEmpty && (← journal.pending).isEmpty && (← poolAuthority.pool.held).isEmpty &&
      (← scan).after.isNone)
      "a reply for work outside the exact window was accepted or partially submitted"

  for (key, alternatives, expectedAnchor) in #[
    (evalKey, #["a", "a-fallback"], evalKey),
    (buildKey, #["b", "fallback"], oversizedKey)] do
    snapshots.set #[]
    withPlannerSocket true fun listener port => do
      configure port 2500 #[veto]
      let peer ← IO.asTask (prio := .dedicated) <| servePlanner listener (inspect key alternatives #[])
      let result ← launch scheduler config
      IO.ofExcept (← IO.wait peer)
      expect (result.exitCode == 0 && result.stdout.isEmpty &&
        (← scan).after == some (Planning.requestId expectedAnchor) &&
        (← poolAuthority.pool.held).isEmpty)
        "a validated empty reply did not advance the same scan across scheduler invocations"

  snapshots.set #[]
  withPlannerSocket true fun listener port => do
    configure port 2400 #[veto, evalVeto]
    let sawRetry ← IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) do
      servePlanner listener fun request => do
        let answer ← inspect evalKey #["a", "a-fallback"] #[
          ⟨Planning.requestId evalKey, "a", longWorker⟩] request
        IO.sleep 1450
        return answer
      try
        servePlanner listener fun request => do
          let answer ← inspect evalKey #["a-fallback"] #[
            ⟨Planning.requestId evalKey, "a-fallback", "worker-a"⟩] request
          sawRetry.set true
          IO.sleep 1450
          return answer
      catch cause =>
        -- The scheduler can close the connection before this late reply.
        unless ← sawRetry.get do throw cause
    let unavailable ← launch scheduler config
    IO.ofExcept (← IO.wait peer)
    expect ((← sawRetry.get) && (← snapshots.get).size == 2 &&
      unavailable.exitCode != 0 && unavailable.stderr.contains "gRPC deadline expired" &&
      unavailable.stdout.isEmpty && (← journal.pending).isEmpty && (← poolAuthority.pool.held).isEmpty)
      "the policy retry reset the sweep deadline, skipped the alternate exchange, or changed a grant"

  snapshots.set #[]
  withPlannerSocket true fun listener port => do
    configure port 2500 #[veto]
    let peer ← IO.asTask (prio := .dedicated) do
      servePlanner listener (inspect buildKey #["b", "fallback"] #[
        ⟨Planning.requestId buildKey, "b", longWorker⟩])
      servePlanner listener (inspect buildKey #["fallback"] #[
        ⟨Planning.requestId buildKey, "fallback", "worker-b"⟩])
      servePlanner listener (inspect evalKey #["a", "a-fallback"] #[⟨Planning.requestId evalKey, "a", longWorker⟩])
    let child ← IO.Process.spawn {
      cmd := scheduler, args := #["reconcile", config.toString],
      stdin := .null, stdout := .piped, stderr := .piped }
    try
      IO.ofExcept (← IO.wait peer)
      for _ in [:60] do
        if (← poolAuthority.pool.dispatch evalKey).isSome then break
        IO.sleep 25
      let some evaluated ← poolAuthority.pool.dispatch evalKey
        | throw (IO.userError "wrap to the first window never granted its offered evaluation")
      let some realized ← poolAuthority.pool.dispatch buildKey
        | throw (IO.userError "the later window never granted its realization")
      let .unprepared ← journal.lookup veto.key veto.operation
        | throw (IO.userError "the exact veto reached preparation")
      expect (evaluated.operation == 71 && evaluated.claimant == 22 &&
        realized.operation == 73 && realized.claimant == 24 && (← poolAuthority.pool.held).size == 2 &&
        (← poolAuthority.pool.dispatch oversizedKey).isNone)
        "windowed planning changed an exact grant, exceeded capacity, or admitted oversized work"
    finally
      if (← child.tryWait).isNone then child.kill
      discard <| child.wait
    let diagnostics ← child.stderr.readToEnd
    expect (diagnostics.contains s!"generation {Planning.requestId oversizedKey} exceeds its 262144-byte")
      "the individually oversized generation was skipped without a diagnostic"

  let some evaluated ← poolAuthority.pool.dispatch evalKey
    | throw (IO.userError "missing evaluation assignment before larger-envelope test")
  let .committed ← poolAuthority.pool.resolve evalKey evaluated.claimant evaluated.assignment .succeeded
    | throw (IO.userError "could not settle evaluation before larger-envelope test")
  expect (← poolAuthority.pool.release evalKey evaluated.assignment) "could not free one fixture slot"
  let wide ← IO.ofExcept (Limits.checked 400000 400000)
  let narrowReply ← IO.ofExcept (Limits.checked wide.requestBytes Limits.default.replyBytes)
  let runWithCaps (server client : Limits) : IO IO.Process.Output :=
    withPlannerSocket true fun listener port => do
      configure port 4000 #[veto] client (some wide.requestBytes)
      let endpoint := Hydra.Scheduler.Grpc.register Grpc.Server.empty server
      let handler := Hydra.Transport.Grpc.limitUnaryRequest server.requestWireBytes endpoint.handlerFor
      let peer ← IO.asTask (prio := .dedicated) (servePlannerHandler listener handler)
      let result ← launch scheduler config
      IO.ofExcept (← IO.wait peer)
      return result
  for (server, client, diagnostic) in #[
    (Limits.default, wide, "scheduler request is too large"),
    (narrowReply, wide, "scheduler reply is too large"),
    (wide, narrowReply, "decompressed message too large")] do
    let result ← runWithCaps server client
    expect (result.exitCode != 0 && result.stderr.contains diagnostic &&
      (← poolAuthority.pool.dispatch oversizedKey).isNone && (← poolAuthority.pool.held).size == 1)
      s!"unequal planner limits ({diagnostic}) hid a failed observation or granted work: {result.stderr}"
  let result ← runWithCaps wide wide
  let some admitted ← poolAuthority.pool.dispatch oversizedKey
    | throw (IO.userError s!"larger matching limits did not grant the former oversized request: {result.stderr}")
  expect (result.exitCode == 0 && admitted.operation == 70 && admitted.claimant == 21 &&
    (← poolAuthority.pool.held).size == 2)
    "larger matching limits changed the exact selected grant or exceeded the live quota"

-- Keep the packaged watchdog local to each independent group. Direct runs
-- without a group exercise this same list in order.
private def queueGroups (scheduler : String) (sqlite directory : System.FilePath) :
    List (String × IO Unit) := [
  ("admission", do
    fixture scheduler sqlite directory
    retirementFixture scheduler sqlite (directory / "retirement")
    remoteFixture scheduler sqlite (directory / "remote")),
  ("forecast", do
    forecastGuards directory
    for effect in ["unavailable", "declined", "preserved", "changed"] do
      let observed ← IO.FS.withTempDir (localForecast scheduler sqlite effect true)
      let silent ← IO.FS.withTempDir (localForecast scheduler sqlite effect false)
      expect (observed == silent) s!"reporting changed the {effect} assignment"
    let scenarios := #[ForecastCase.missing, .malformed, .untyped, .wrongKind, .tooLarge,
        .failed, .incomplete, .preserved, .changed, .competing, .withdrawn, .disabled,
        .guarded, .windowId, .projectionId, .expired, .missingOrigin, .nullTag]
    for scenario in scenarios, i in [:scenarios.size] do
      remoteForecast scheduler sqlite (directory / s!"phase-{i}") scenario),
  ("window", do
    windowFixture scheduler sqlite (directory / "remote-window")
    namedCapacityFixture scheduler sqlite (directory / "named-capacity"))]

def main (args : List String) : IO Unit := do
  match args with
  | ["--highs", scheduler, sqlite, directory, solver, timeout] =>
    compareMixed scheduler sqlite directory ⟨solver, timeout, 3000⟩
    for (pairs, reverse) in [(1, false), (2, false), (2, true), (4, false)] do
      compareSlots scheduler sqlite (directory / s!"slots-{pairs}-{reverse}")
        ⟨solver, timeout, 3000⟩ pairs reverse
    highsForecast scheduler sqlite directory ⟨solver, timeout, 3000⟩
  | ["--group", group, scheduler, sqlite, directory] =>
    let some (_, run) := (queueGroups scheduler sqlite directory).find? (·.1 == group)
      | throw (IO.userError s!"unknown durable queue group {group}")
    run
  | [scheduler, sqlite, directory] =>
    for (_, run) in queueGroups scheduler sqlite directory do run
  | _ => throw (IO.userError "expected the pinned scheduler and SQLite executables and an isolated directory")
