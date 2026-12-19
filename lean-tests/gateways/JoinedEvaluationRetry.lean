import Std.Async.TCP
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Identity
import HydraQueueSQLite.NamedEvaluationConsumer
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved.Turnover
import HydraSqlSQLite.Client
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.ManagedIets.Descriptor
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal
import HydraQueue.NamedEvaluationConsumer.JoinedRetry
import HydraSqlSQLiteLaws.Client

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

private def token (n : UInt8) : ByteArray := ⟨Array.replicate 32 n⟩

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def refused (action : IO Inspection) (message : String) : IO Unit := do
  let .refused ← action | throw (IO.userError message)

open Hydra.Controller
open Lean (Json toJson)

private def setupQueue (sqlite dir : System.FilePath) (id : JournalAuthority.Id) : IO Unit := do
  let registrations := dir / "registrations.sqlite"
  let ledger := dir / "ledger.sqlite"
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  discard <| SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  DurableQueue.Capacity.Mode.bind (.named #[⟨"cpu", 4⟩]) sqlite ledger
  discard <| SQLiteGrantProposalJournal.openJournal sqlite ledger "retry"
  DurableQueue.SQLiteIdentity.bind sqlite registrations ledger true
  let route := Json.mkObj [("authority", toJson id.val), ("claimant", toJson "17"),
    ("host", toJson "127.0.0.1"), ("port", toJson 1), ("enablePrelaunch", toJson true)]
  IO.FS.writeFile (dir / "queue.json") (Json.mkObj [("sqlite", toJson sqlite), ("ledger", toJson ledger),
    ("registrations", toJson registrations), ("pool", toJson "retry"), ("evaluators", toJson #[route]),
    ("resourceLimits", toJson #[Json.mkObj [("name", toJson "cpu"), ("maximum", toJson 4)]])]).compress

-- Exercise competing operations at the comparison point in isolated
-- ledger histories. No Start consumes these synthetic grants.
private def races (sqlite dir : System.FilePath) (call next : GrantCall) : IO Unit := do
  for race in ["resolved", "released", "replaced", "suppressed"] do
    let ledger := dir / s!"{race}.sqlite"
    let store ← ResourceReservedSQLite.openStore sqlite ledger "retry" #[⟨"cpu", 4⟩]
    let some pin := store.authority.lineage | throw (IO.userError "missing lineage")
    store.authority.reserve call.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
      | throw (IO.userError "race seed failed")
    match race with
    | "resolved" =>
      let .committed ← store.authority.resolve call.key 17 0 .failed | throw (IO.userError "resolve")
    | "released" => check (← store.authority.release call.key 0) "release"
    | "replaced" =>
      let .grant (.recorded (.granted 1)) ← store.authority.grant call.key 99 next.request
        | throw (IO.userError "competing grant")
    | _ =>
      discard <| Hydra.Sql.SQLite.query sqlite ledger "
        CREATE TRIGGER suppress BEFORE INSERT ON hydra_resource_reserved_charges
        BEGIN SELECT RAISE(IGNORE); END;"
    let held ← store.authority.held
    let outcome ← (ResourceReservedSQLite.turnover sqlite ledger pin call 0 next).toBaseIO
    match outcome with
    | .error _ => check (race == "suppressed") s!"unexpected SQL exception {race}"
    | .ok result => check (!result && race != "suppressed") s!"won comparison {race}"
    check ((← store.authority.held) == held &&
      (← store.authority.lookupGrantReceipt next.key next.operation next.request).isNone)
      s!"partial transaction {race}"

private def withEvaluator (scheduler evaluator : String) (sqlite dir : System.FilePath)
    (id : JournalAuthority.Id) (visit : IO.Process.SpawnArgs → IO Unit)
    (offline : IO.Process.SpawnArgs → IO Unit := fun _ => pure ()) : IO Unit := do
  let host := Std.Net.IPv4Addr.ofParts 127 0 0 1
  let listener ← Std.Async.TCP.Socket.Server.mk
  let config := dir / "queue.json"
  let probe : IO.Process.SpawnArgs := {
    cmd := scheduler, args := #["retry-evaluation", config.toString, (dir / "intent.json").toString] }
  let port ← try
      listener.bind (.v4 ⟨host, 0⟩)
      let port := (← listener.getSockName).port
      let queue ← IO.ofExcept (Json.parse (← IO.FS.readFile config))
      let evaluators ← IO.ofExcept (queue.getObjVal? "evaluators" >>= Json.getArr?)
      let #[route] := evaluators | throw (IO.userError "expected one evaluator")
      IO.FS.writeFile config (queue.setObjVal! "evaluators"
        (toJson #[route.setObjVal! "port" (toJson port.toNat)])).compress
      offline probe
      pure port
    finally listener.close
  let file := dir / "evaluator.json"
  let profile : Profiles.Profile := ⟨"managed", "fixture", #[], some ManagedIets.profileDescriptor⟩
  IO.FS.writeFile file (Json.mkObj [("sqlite", toJson sqlite), ("journal", toJson (dir / "journal.sqlite")),
    ("prelaunchAuthority", toJson id.val), ("iets", toJson "/never-run"), ("profiles", toJson #[profile]),
    ("managedIets", Json.mkObj [("directory", toJson dir), ("systemdRun", toJson "/never-run")])]).compress
  let child ← IO.Process.spawn {cmd := evaluator, args := #[file.toString, s!"127.0.0.1:{port}"]}
  try
    let deadline := (← IO.monoMsNow) + 10000
    repeat
      let peer ← Std.Async.TCP.Socket.Client.mk
      let connected ← try ((peer.connect (.v4 ⟨host, port⟩)).block).toBaseIO finally peer.close
      if connected.isOk then break
      if (← child.tryWait).isSome || (← IO.monoMsNow) ≥ deadline then
        throw (IO.userError "evaluator startup failed")
      IO.sleep 20
    visit probe
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

-- Discard the first reply from the installed scheduler. The evaluator's
-- retained join is supplied by the fixture without launching a command.
private def liveRetry (scheduler evaluator : String) (sqlite dir : System.FilePath)
    (id : JournalAuthority.Id) : IO Unit :=
  withEvaluator scheduler evaluator sqlite dir id fun probe => do
    let first ← IO.Process.spawn { probe with stdout := .null }
    check ((← first.wait) == 0) "scheduler did not commit"
    let replay ← IO.Process.output probe
    check (replay.exitCode == 0 && replay.stdout.trimAscii.toString == "recorded 1")
      s!"scheduler lost grant receipt: {replay.stderr}"


-- None of the competing issuers has called Start. The protected reader
-- therefore sees an unknown target even when another writer owns it.
private def reservations {id : JournalAuthority.Id} (sqlite dir : System.FilePath)
    (store : ResourceReservation.Store) (route : Protected Unit id) (call : GrantCall)
    (work : Descriptor) (submit : UInt64 → UInt8 → IO Result) : IO Key := do
  let claim := fun (key : Key) (authority : String) (attempt : Journal.Attempt) (op : UInt8) => do
    let prior ← IO.ofExcept (Descriptor.create attempt authority work.profile work.profileBinding.toUTF8
      (token op) (requiresAuthority := true))
    let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨prior.encode, #[⟨"cpu", 2⟩]⟩)
    return (⟨key, 42, ⟨18, none, charged⟩⟩ : GrantCall)
  let issue := fun (rival : GrantCall) => do
    store.authority.reserve rival.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant rival.key rival.operation rival.request
      | throw (IO.userError "rival could not acquire its reservation")
  let denied := fun (number : UInt64) (op : UInt8) => do
    let intent : Intent := ⟨call, 0, number, 42, token op⟩
    let .proposed _ proposed ← inspect IetsInventoryProfile.executionDecoder store route
        (·.quiescent false) intent (fun _ _ => true) | throw (IO.userError "expected unknown target")
    let held ← store.authority.held
    let .refused ← submit number op | throw (IO.userError "competing reservation lost its target")
    check ((← store.authority.held) == held &&
      (← store.authority.lookupGrantReceipt call.key 42 proposed.request).isNone)
      "collision changed the ledger"
  let reserved ← claim ⟨91, 1⟩ id.val ⟨91, 4⟩ 15
  issue reserved
  denied 4 16
  check (← store.authority.release reserved.key 0) "release rival"
  denied 4 16
  denied 5 15
  let prepared ← SQLiteGrantProposalJournal.openJournal sqlite (dir / "ledger.sqlite") "other-scope"
  let .pending ← prepared.prepare (← claim ⟨91, 2⟩ id.val ⟨91, 18446744073709551615⟩ 17)
    | throw (IO.userError "rival proposal")
  denied 18446744073709551615 18
  denied 7 17
  -- Equal numbers on a different journal, opaque unrelated proposals
  -- and equal attempt numbers in another invocation do not collide.
  let foreign ← JournalAuthority.fresh
  let .pending ← prepared.prepare (← claim ⟨91, 3⟩ foreign.val work.attempt 12)
    | throw (IO.userError "foreign proposal")
  let .pending ← prepared.prepare ⟨⟨94, 0⟩, 42, ⟨19, none, "opaque"⟩⟩
    | throw (IO.userError "opaque proposal")
  let unrelated ← claim ⟨95, 0⟩ id.val ⟨95, 2⟩ 20
  issue unrelated
  return unrelated.key


private def retryReplacement (call : GrantCall) : Json :=
  Json.mkObj [("request", toJson 91), ("generation", toJson 0), ("operation", toJson 41),
    ("claimant", toJson 17), ("expected", Json.null), ("descriptor", toJson call.request.descriptor),
    ("assignment", toJson 0), ("nextAttempt", toJson 2), ("nextOperation", toJson 42),
    ("nextToken", toJson (Array.replicate 32 12))]

private def writeInstruction (file : System.FilePath) (identity service diagnostic : String)
    (payload : Json) : IO Unit :=
  IO.FS.writeFile file (Json.mkObj [("ledgerIdentity", toJson identity), ("unit", toJson service),
    ("reportCount", toJson 0), ("exitCode", toJson 1), ("stderr", toJson diagnostic),
    ("replacement", payload)]).compress

-- A protected journal that is unavailable or open leaves the retry
-- undecided. Each scheduler invocation is new, with the same instruction.
-- A later joined diagnostic with another exit code cannot transfer the
-- charge, even when the occurrence, diagnostic text and other fields match.
private def lateRetry (scheduler evaluator : String) (sqlite dir : System.FilePath)
    (id : JournalAuthority.Id) (store : ResourceReservation.Store) (call : GrantCall)
    (old : Descriptor) (unit : String) (code : UInt32) : IO Unit := do
  let ledger := dir / "ledger.sqlite"
  let some pin := store.authority.lineage | throw (IO.userError "missing lineage")
  writeInstruction (dir / "intent.json") pin.identity unit "diagnostic" (retryReplacement call)
  let intent : Intent := ⟨call, 0, 2, 42, token 12⟩
  let (_, encoded) ← IO.ofExcept (intent.successor old)
  let next := intent.call encoded
  let capacity ← store.capacity
  let assertPending := fun (cut : String) => do
    let reopened ← ResourceReservedSQLite.openPinnedStore sqlite ledger "retry" #[⟨"cpu", 4⟩] pin
    let .pending (some 0) ← reopened.authority.authority call.key
      | throw (IO.userError s!"{cut} lost the pending predecessor")
    let some (.recorded (.granted 0)) ←
        reopened.authority.lookupGrantReceipt call.key call.operation call.request
      | throw (IO.userError s!"{cut} lost the predecessor receipt")
    check ((← reopened.authority.dispatch call.key) == some ⟨41, 17, 0, call.request.descriptor⟩ &&
      (← reopened.authority.held) == #[(call.key, 0)] && (← reopened.capacity) == capacity &&
      (← reopened.authority.lookupGrantReceipt next.key next.operation next.request).isNone)
      s!"{cut} changed the original dispatch, charge or successor receipt"
  withEvaluator scheduler evaluator sqlite dir id (fun probe => do
    let openResult ← IO.Process.output probe
    check (openResult.exitCode != 0 && openResult.stderr.contains "evaluation retry refused")
      s!"open read did not reach the guarded refusal: {openResult.stderr}"
    assertPending "open read"
    let journal := (← SQLiteJournal.openProtected sqlite (dir / "journal.sqlite") id).store
    let some bytes := IetsJournal.encodeJoined old.attempt old.source unit
        (IetsJournal.encodeTerminal (.commandFailed code "diagnostic"))
      | throw (IO.userError "late join encoding failed")
    let .sealed ← journal.seal old.attempt ⟨0, bytes⟩ | throw (IO.userError "seal late predecessor")
    let late ← IO.Process.output probe
    if code == 1 then
      check (late.exitCode == 0 && late.stdout.trimAscii.toString == "transferred 1")
        s!"matching late evidence did not recover: {late.stderr}"
      let .pending (some 1) ← store.authority.authority call.key
        | throw (IO.userError "matching late evidence resolved the request")
      let some (.recorded (.granted 1)) ←
          store.authority.lookupGrantReceipt next.key next.operation next.request
        | throw (IO.userError "matching late evidence did not retain the exact successor grant")
      check ((← store.authority.held) == #[(call.key, 1)] && (← store.capacity) == capacity)
        "matching late evidence did not transfer the exact charge"
      let .stale ← store.authority.resolve call.key call.request.claimant 0 .failed
        | throw (IO.userError "late predecessor proposal resolved the successor")
      let replay ← IO.Process.output probe
      check (replay.exitCode == 0 && replay.stdout.trimAscii.toString == "recorded 1")
        "replacement scheduler did not recover the exact receipt"
    else
      check (late.exitCode != 0 && late.stderr.contains "evaluation retry refused")
        s!"conflicting code passed the retained instruction: {late.stderr}"
      assertPending "conflicting seal") (fun probe => do
    let unavailable ← IO.Process.output probe
    check (unavailable.exitCode != 0 && unavailable.stderr.contains "connection refused")
      s!"expected an unavailable protected reader: {unavailable.stderr}"
    assertPending "unavailable protected reader")

/-- Script the producer Start. Use the installed file reader,
pinned transfer and normal held sweep on a saturated headless ledger. -/
private def command {id : JournalAuthority.Id} (scheduler evaluator : String) (sqlite dir : System.FilePath)
    (store : ResourceReservation.Store) (route : Protected Unit id)
    (unit : String) (call next : GrantCall) (work : Descriptor) : IO Unit := do
  races sqlite dir call next
  let some pin := store.authority.lineage | throw (IO.userError "missing lineage")
  let replacement := retryReplacement call
  let config := dir / "queue.json"
  let request := dir / "intent.json"
  let invoke := NamedEvaluationConsumer.retryFile IetsInventoryProfile.executionDecoder
    config request DurableQueue.lastEvaluation (fun _ => .ok (.bound route))
  let write := writeInstruction request
  write (String.ofList (List.replicate 64 '0')) unit "diagnostic" replacement
  let .error _ ← invoke.toBaseIO | throw (IO.userError "wrong ledger")
  write pin.identity "another.service" "diagnostic" replacement
  let .refused ← invoke | throw (IO.userError "wrong service")
  write pin.identity unit "another" replacement
  let .refused ← invoke | throw (IO.userError "wrong diagnostic")
  let unrelated ← reservations sqlite dir store route call work fun number op => do
    let payload := (replacement.setObjVal! "nextAttempt" (toJson number.toNat)).setObjVal!
      "nextToken" (toJson (Array.replicate 32 op.toNat))
    write pin.identity unit "diagnostic" payload
    invoke
  write pin.identity unit "diagnostic" replacement
  -- Discard the first reply and reconstruct the caller from its exact file.
  liveRetry scheduler evaluator sqlite dir id
  let .recorded 1 ← invoke | throw (IO.userError "lost committed transfer")
  let .stale ← store.authority.resolve call.key 17 0 .failed | throw (IO.userError "stale settlement")
  let #[full] ← store.capacity | throw (IO.userError "missing capacity")
  check (full.held == 4) "transfer lost a competing hold"
  check (← store.authority.release unrelated 0) "release unrelated hold"
  check ((← store.authority.held) == #[(call.key, 1)]) "wrong charge after stale settlement"
  let #[load] ← store.capacity | throw (IO.userError "missing capacity")
  check (load.held == 2) "transfer lost its charge"
  let journal := (← SQLiteJournal.openProtected sqlite (dir / "journal.sqlite") id).store
  let start := fun (req : Profiles.Request) (binding op : ByteArray) => do
    check (req.attempt == work.attempt && req.profile == work.profile &&
      binding == work.profileBinding.toUTF8 && op == work.operation) "crossed Start"
    let .created ← journal.begin req.attempt work.source | throw (IO.userError "duplicate Start")
    return Except.error ()
  let sweep := NamedEvaluationConsumer.runFile IetsInventoryProfile.executionDecoder
    config DurableQueue.lastEvaluation true (fun _ => .ok (.bound { route with start }))
  let .error _ ← sweep.toBaseIO | throw (IO.userError "expected hidden Start reply")
  let some bytes := IetsJournal.encodeJoined work.attempt work.source
    "hydra-iets-fedcba9876543210fedcba9876543210.service" (IetsJournal.encodeTerminal .completed)
    | throw (IO.userError "join successor")
  let .sealed ← journal.seal work.attempt ⟨0, bytes⟩ | throw (IO.userError "successor never started")
  sweep
  let .terminal 1 .succeeded ← store.authority.authority call.key | throw (IO.userError "missing success")
  let .recorded 1 ← invoke | throw (IO.userError "lost receipt after completion")
  check (← store.authority.held).isEmpty "replay charged terminated work"


private inductive Scenario where
  | unjoined
  | joined
  | command
  | late (code : UInt32)

/-- Test policy changes on the same diagnostic. The fixture supplies the
join and authorization as inputs, without running any evaluator. -/
private def exercise (scheduler evaluator : String) (sqlite dir : System.FilePath)
    (scenario : Scenario) : IO Unit := do
  IO.FS.createDirAll dir
  let database := dir / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite database
  let journal := (← SQLiteJournal.openProtected sqlite database id).store
  let route : Protected Unit id := {
    claimant := 17
    start := fun _ _ _ => throw (IO.userError "unexpected Start")
    reader := ← SQLiteJournal.openReader sqlite database id
    prelaunch := fun _ => throw (IO.userError "unexpected prelaunch") }
  let store ← ResourceReservedSQLite.openStore sqlite (dir / "ledger.sqlite") "retry" #[⟨"cpu", 4⟩]
  match scenario with
  | .command | .late _ => setupQueue sqlite dir id
  | _ => pure ()
  let profile : Profiles.Profile := ⟨"managed", "fixture", #[], some ManagedIets.profileDescriptor⟩
  let old ← IO.ofExcept (Descriptor.create ⟨91, 1⟩ id.val profile.key (profile.binding "/never-run")
    (token 11) (requiresAuthority := true))
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨old.encode, #[⟨"cpu", 2⟩]⟩)
  let call : GrantCall := ⟨⟨91, 0⟩, 41, ⟨17, none, charged⟩⟩
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "original grant failed")
  let intent : Intent := ⟨call, 0, 2, 42, token 12⟩
  let run := inspect IetsInventoryProfile.executionDecoder store route (·.quiescent false)
  let permit := fun (_ : Intent) (e : Seal) => e.descriptor == old && e.assignment == 0
  let .created ← journal.begin old.attempt old.source | throw (IO.userError "begin predecessor")
  refused (run intent permit) "open predecessor"
  let failure := IetsJournal.encodeTerminal (.commandFailed 1 "diagnostic")
  let unit := "hydra-iets-0123456789abcdef0123456789abcdef.service"
  if let .late code := scenario then
    return ← lateRetry scheduler evaluator sqlite dir id store call old unit code
  let joined := match scenario with | .unjoined => false | _ => true
  let some bytes := IetsJournal.encodeJoined old.attempt old.source unit failure
    | throw (IO.userError "join encoding failed")
  let .sealed ← journal.seal old.attempt ⟨0, if joined then bytes else failure⟩
    | throw (IO.userError "seal predecessor")
  unless joined do
    refused (run intent permit) "missing join"
    refused (inspect IetsInventoryProfile.executionDecoder store route (fun _ => pure true) intent permit)
      "quiescence alone bypassed the missing join"
    return
  refused (run intent (fun _ _ => false)) "missing authorization"
  refused (inspect IetsInventoryProfile.executionDecoder store route (fun _ => pure false) intent permit)
    "missing physical confirmation"
  refused (run { intent with old := { call with key := ⟨91, 1⟩ } } permit) "crossed generation"
  refused (run { intent with assignment := 1 } (fun _ _ => true)) "crossed assignment"
  refused (run { intent with nextAttempt := 1 } permit) "reused sealed first attempt"
  refused (run { intent with nextToken := token 11 } permit) "reused token"
  refused (run { intent with nextOperation := 41 } permit) "reused operation"
  let .proposed evidence next ← run intent permit | throw (IO.userError "no proposal")
  let work ← IO.ofExcept (NamedCapacity.interpret next.request.descriptor)
  check (evidence.joined.isSome && next.key == call.key && next.operation == 42 &&
    next.request.claimant == 17 && next.request.expected == some 0 && work.attempt == ⟨91, 2⟩ &&
    work.source != old.source && work.operation == token 12 && work.profileBinding == old.profileBinding &&
    work.requiresAuthority && work.authority == id.val) "wrong proposal"
  let .created ← journal.begin ⟨91, 3⟩ work.source | throw (IO.userError "occupy attempt")
  refused (run { intent with nextAttempt := 3 } permit) "occupied target"
  check ((← store.authority.held) == #[(call.key, 0)] &&
    (← store.authority.lookupGrantReceipt next.key next.operation next.request).isNone)
    "inspection changed predecessor or acquired grant"
  if let .command := scenario then return ← command scheduler evaluator sqlite dir store route unit call next work
  -- Only the test driver performs these effects.
  check (← store.authority.release call.key 0) "predecessor release"
  -- The pending stamp can outlive its charge. A proposal alone therefore
  -- cannot witness the held premise of the physical retirement step.
  let .proposed _ _ ← run intent permit | throw (IO.userError "pending stamp lost at release")
  check (← store.authority.held).isEmpty "inspection restored a released charge"
  let .grant (.recorded (.granted 1)) ← store.authority.grant next.key next.operation next.request
    | throw (IO.userError "unavailable successor")
  let .created ← journal.begin work.attempt work.source | throw (IO.userError "successor already used")
  let .recorded 1 ← run intent (fun _ _ => false) | throw (IO.userError "lost historical receipt")
  refused (run { intent with nextToken := token 15 } permit) "conflicting receipt"
  refused (run { intent with nextAttempt := 4, nextOperation := 43, nextToken := token 16 } permit)
    "stale stamp"
  check ((← store.authority.held) == #[(call.key, 1)]) "successor charge changed"

def main (args : List String) : IO Unit := do
  let [sqlite, dir, scheduler, evaluator] := args | throw (IO.userError "expected SQLITE FRESH_DIR SCHEDULER EVALUATOR")
  exercise scheduler evaluator sqlite (System.FilePath.mk dir / "missing") .unjoined
  exercise scheduler evaluator sqlite (System.FilePath.mk dir / "joined") .joined
  exercise scheduler evaluator sqlite (System.FilePath.mk dir / "transfer") .command
  exercise scheduler evaluator sqlite (System.FilePath.mk dir / "late-matching") (.late 1)
  exercise scheduler evaluator sqlite (System.FilePath.mk dir / "late-crossed-code") (.late 2)
