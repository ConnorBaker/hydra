import HydraQueueSQLite.JointRealizationConsumer
import HydraQueueSQLite.NamedEvaluationMaterialization.Joint
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLite.NamedEvaluationMaterialization
import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Reserved
import HydraPlacementRpc.Grpc
import HydraPlacementRpcLaws.Grpc
import HydraTestSupport.Assertions

open Hydra.Controller Hydra.Completion
open Lean (Json toJson)
open Std.Async Std.Net
open Hydra.TestSupport (expect)

private def enrollment (operation : UInt64) (worker : String := "worker") : ByteArray :=
  (Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "offer"), ("worker", toJson worker), ("operation", toJson (toString operation)),
    ("claimant", toJson "9"), ("descriptor", toJson s!"payload {operation}")]])]).compress.toUTF8

private def launch (scheduler : String) (config : System.FilePath) : IO IO.Process.Output :=
  IO.Process.output { cmd := scheduler, args := #["reconcile", config.toString, "--once"] }

private def invoke (scheduler : String) (file : System.FilePath) : IO Unit := do
  let outcome ← launch scheduler file
  expect (outcome.exitCode == 0) s!"scheduler process failed: {outcome.stderr}"

private def paging (scheduler : String) (sqlite guard dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let pool := "bounded"
  let fields := Json.mkObj [("sqlite", toJson guard), ("registrations", toJson registrations),
    ("ledger", toJson ledger), ("pool", toJson pool), ("slots", toJson (16 : Nat)),
    ("evaluationScopes", toJson #["beta", "alpha"])]
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let reals ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let register := fun (scope : String) (n : UInt64) => do
    let .accepted run ← evals.ensure scope.toUTF8 (toString n).toUTF8 ByteArray.empty (enrollment n)
      | throw (IO.userError "evaluation registration was not fresh")
    return (⟨run.attempt.invocation, run.attempt.number⟩ : Key)
  let a ← register "alpha" 31
  let b ← register "alpha" 32
  let c ← register "alpha" 33
  let old ← register "alpha" 34
  let d ← register "beta" 35
  let realize := fun (n : UInt64) => do
    let .registered key ← reals.ensure
      ⟨⟨⟨a.request, a.generation⟩, [toString n], "out"⟩, 0, enrollment n⟩
      | throw (IO.userError "realization registration was not fresh")
    return key
  let r₁ ← realize 41
  let r₂ ← realize 42
  let r₃ ← realize 43
  IO.FS.writeFile file fields.compress
  let unbounded ← launch scheduler file
  expect (unbounded.exitCode != 0 && unbounded.stderr.contains "fixture rejected an unbounded registration read")
    "the no-page ablation did not hit the old full read"

  let store ← ReservedSQLite.openStore sqlite ledger pool 16
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let prior : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨old, 34, ⟨9, none, "payload 34"⟩⟩
  let .pending ← journal.prepare prior | throw (IO.userError "could not retain the out-of-page proposal")
  let configured := fields.setObjVal! "registrationPageSize" (toJson (2 : Nat))
  let recorded := fun (key : Key) (operation : UInt64) => do
    let some job ← store.dispatch key | throw (IO.userError s!"missing dispatch for {key.request}")
    expect (job.operation == operation && job.claimant == 9 && job.descriptor == s!"payload {operation}")
      "page acquisition or recovery changed the exact retained grant call"
  IO.FS.writeFile file configured.compress
  invoke scheduler file
  recorded a 31
  recorded b 32
  recorded old 34
  expect ((← journal.pending).isEmpty && (← store.dispatch c).isNone && (← store.dispatch d).isNone)
    "pending recovery depended on the fresh page, or the first page grabbed another source"
  let reordered := configured.setObjVal! "evaluationScopes" (toJson #["alpha", "beta"])
  IO.FS.writeFile file reordered.compress
  invoke scheduler file
  recorded d 35
  invoke scheduler file
  recorded r₁ 41
  recorded r₂ 42
  expect ((← store.dispatch r₃).isNone && (← store.dispatch c).isNone)
    "the realization page exceeded its row limit"
  let later ← register "alpha" 36
  invoke scheduler file
  recorded c 33
  expect ((← store.dispatch later).isNone) "a later append changed the retained page's limit"
  invoke scheduler file
  invoke scheduler file
  recorded r₃ 43
  invoke scheduler file
  expect (← store.dispatch later).isNone "an append extended the first alpha round"
  -- A new round starts at a, b and revisits c, old before reaching later.
  for _ in [:6] do invoke scheduler file
  recorded later 36
  expect ((← store.held).size == 9) "repeated cold launches overcharged or dropped a grant"

-- Both evaluation scopes get a turn with one slot. A later alpha arrival
-- cannot displace either original registration when the slot is returned.
private def scopeTurns (sqlite dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let config : DurableQueue.Config := {
    sqlite := some sqlite, registrations := dir / "runs.sqlite", ledger := dir / "ledger.sqlite"
    pool := "scopes", slots := 1, evaluationScopes := #["alpha", "beta"], registrationPageSize := some 1 }
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite config.registrations
  let register := fun (scope : String) (n : UInt64) => do
    let .accepted run ← evals.ensure scope.toUTF8 (toString n).toUTF8 ByteArray.empty (enrollment n)
      | throw (IO.userError "expected fresh evaluation")
    return (⟨run.attempt.invocation, run.attempt.number⟩ : Key)
  let b ← register "beta" 1
  let a ← register "alpha" 2
  let store ← ReservedSQLite.openStore sqlite config.ledger config.pool 1
  let turn := do
    discard <| DurableQueue.run config true
    let #[(key, stamp)] ← store.held | throw (IO.userError "expected one evaluation grant")
    let .committed ← store.resolve key 9 stamp .succeeded
      | throw (IO.userError "could not resolve evaluation")
    expect (← store.release key stamp) "could not return the evaluation slot"
    return key
  let first ← turn
  discard <| register "alpha" 3
  let second ← turn
  expect ((first == a && second == b) || (first == b && second == a))
    "later enrollment displaced a registration from the first two scope turns"

-- A held evaluation defers the first realization. Keep the source nonempty
-- after every one-row visit, even across process replacement.
private def appendWhileDeferred (scheduler : String) (sqlite guard dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let pool := "append"
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let .accepted run ← evals.ensure "jobs".toUTF8 "first".toUTF8 ByteArray.empty (enrollment 1)
    | throw (IO.userError "expected fresh evaluation")
  let blocker : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let reals ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let append := fun (n : UInt64) => do
    let .registered key ← reals.ensure ⟨⟨run.attempt, [toString n], "out"⟩, 0, enrollment n⟩
      | throw (IO.userError "expected fresh realization")
    return key
  let old ← append 2
  discard <| append 3
  IO.FS.writeFile file (Json.mkObj [("sqlite", toJson guard), ("registrations", toJson registrations),
    ("ledger", toJson ledger), ("pool", toJson pool), ("slots", toJson (1 : Nat)),
    ("evaluationScopes", toJson #["jobs"]), ("registrationPageSize", toJson (1 : Nat))]).compress
  let store ← ReservedSQLite.openStore sqlite ledger pool 1
  let cycle := invoke scheduler file *> invoke scheduler file
  cycle
  let some grant ← store.dispatch blocker | throw (IO.userError "missing capacity blocker")
  expect (← store.dispatch old).isNone "deferred realization bypassed capacity"
  let firstAppend ← append 4
  cycle
  discard <| append 5
  let .committed ← store.resolve blocker grant.claimant grant.assignment .succeeded
    | throw (IO.userError "could not resolve capacity blocker")
  expect (← store.release blocker grant.assignment) "could not release capacity blocker"
  cycle
  expect ((← store.dispatch old).any (·.operation == 2) && (← store.dispatch firstAppend).isNone)
    "ongoing appends displaced the deferred realization after capacity returned"

-- Match arrivals, one-row turns and resolutions across two histories.
-- Move only the last release across the oldest realization's third visit.
private def returningSlot (scheduler : String) (sqlite guard dir : System.FilePath)
    (aligned : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let pool := "returning"
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let .accepted run ← evals.ensure "jobs".toUTF8 "first".toUTF8 ByteArray.empty (enrollment 1)
    | throw (IO.userError "missing initial evaluation")
  let blocker : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let reals ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let append := fun (n : UInt64) => do
    let .registered key ← reals.ensure ⟨⟨run.attempt, [toString n], "out"⟩, 0, enrollment n⟩
      | throw (IO.userError "missing realization registration")
    return key
  let old ← append 2
  let third ← append 3
  IO.FS.writeFile file (Json.mkObj [("sqlite", toJson guard), ("registrations", toJson registrations),
    ("ledger", toJson ledger), ("pool", toJson pool), ("slots", toJson (1 : Nat)),
    ("evaluationScopes", toJson #["jobs"]), ("registrationPageSize", toJson (1 : Nat))]).compress
  let store ← ReservedSQLite.openStore sqlite ledger pool 1
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let call := fun key (op : UInt64) =>
    (⟨key, op, ⟨9, none, s!"payload {op}"⟩⟩ : Hydra.GrantProposal.Call UInt64 UInt64 String)
  let granted := fun key op => do
    let expected := call key op
    let .settled saved (.granted 0) ← journal.lookup key op | throw (IO.userError "missing settlement")
    let some (.recorded (.granted 0)) ← store.lookupGrantReceipt key op expected.request
      | throw (IO.userError "missing matching grant receipt")
    let some dispatch ← store.dispatch key | throw (IO.userError "missing winner")
    expect (saved == expected && dispatch == ⟨op, 9, 0, expected.request.descriptor⟩ &&
      (← store.held) == #[(key, 0)]) "grant changed its operation, assignment or charge"
  let deferred := do
    let .unknown ← store.authority old | throw (IO.userError "unexpected reservation for deferred work")
    let .unprepared ← journal.lookup old 2 | throw (IO.userError "deferred request reached preparation")
    expect ((← store.lookupGrantReceipt old 2 (call old 2).request).isNone &&
      (← store.dispatch old).isNone) "deferred request acquired authority"
  let finish := fun key => do
    let .committed ← store.resolve key 9 0 .succeeded | throw (IO.userError "missing winner to resolve")
    expect ((← store.held) == #[(key, 0)]) "resolution alone returned the slot"
  let release := fun key => do
    expect (← store.release key 0) "release failed"
    expect (← store.held).isEmpty "release left the slot occupied"
  let visit := fun (key cut : Key) => do
    let some watched ← SQLiteRealizationRegistration.byKey sqlite registrations old
      | throw (IO.userError "missing oldest realization")
    let offers ← DurableQueue.placements (.unit 1) watched.evidence (intent := some watched)
    expect (watched == ⟨⟨run.attempt, ["2"], "out"⟩, 0, enrollment 2⟩ &&
      DurableQueue.hasExactOffer offers (call old 2)) "oldest realization or its offer changed"
    invoke scheduler file
    let observe ← DurableQueue.SQLiteCursor.openRegistrationPages sqlite ledger #["jobs"]
    let some anchor := (← observe).after | throw (IO.userError "missing visit cursor")
    let position ← IO.ofExcept (Json.parse anchor)
    expect (position == Json.mkObj [("nextSource", toJson (0 : Nat)),
      ("after", toJson #[blocker.request, key.request]), ("through", toJson #[blocker.request, cut.request])])
      s!"wrong realization visit or upper bound: {anchor}"
  -- Each realization visit follows one evaluation turn. The first cut ends at operation 3.
  invoke scheduler file
  granted blocker 1
  finish blocker
  visit old third
  deferred
  let fourth ← append 4
  release blocker
  invoke scheduler file
  visit third third
  granted third 3
  finish third
  -- The next cut now contains operations 2 through 5.
  let fifth ← append 5
  invoke scheduler file
  visit old fifth
  deferred
  discard <| append 6
  release third
  invoke scheduler file
  visit third fifth
  deferred
  discard <| append 7
  invoke scheduler file
  visit fourth fifth
  granted fourth 4
  finish fourth
  discard <| append 8
  invoke scheduler file
  visit fifth fifth
  deferred
  -- The returning page starts at the same old key despite the later arrivals.
  let ninth ← append 9
  invoke scheduler file
  expect ((← store.held) == #[(fourth, 0)]) "lost the last hold before the watched turn"
  if aligned then release fourth
  visit old ninth
  if aligned then granted old 2
  else
    deferred
    release fourth
    deferred

-- A realization wins between the evaluation snapshot and the actual comparison.
-- Both roles share the same ledger. Move release across a cold pending sweep.
private def mixedRetry (scheduler : String) (sqlite guard dir : System.FilePath)
    (early : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let pool := "shared"
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let .accepted run ← evals.ensure "jobs".toUTF8 "mixed".toUTF8 ByteArray.empty (enrollment 1)
    | throw (IO.userError "missing mixed evaluation")
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨key, 1, ⟨9, none, "payload 1"⟩⟩
  let reals ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let .registered build ← reals.ensure ⟨⟨run.attempt, ["other"], "out"⟩, 0, enrollment 2⟩
    | throw (IO.userError "missing competing realization")
  let store ← ReservedSQLite.openStore sqlite ledger pool 1
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  let queue := Json.mkObj [("sqlite", toJson guard), ("registrations", toJson registrations),
    ("ledger", toJson ledger), ("pool", toJson pool), ("slots", toJson (1 : Nat)),
    ("evaluationScopes", toJson #["jobs"]), ("registrationPageSize", toJson (1 : Nat)),
    ("reportAuthority", toJson "mixed")]
  let visit := fun (expected : List (String × String)) => do
    let answer ← launch scheduler file
    expect (answer.exitCode == 0) s!"mixed scheduler failed: {answer.stderr}"
    let mut events := #[]
    for line in answer.stdout.splitOn "\n" do
      if line.isEmpty then continue
      let row ← IO.ofExcept (Json.parse line)
      let text := fun field => IO.ofExcept (row.getObjValAs? String field)
      if (← text "event") != "admission" then continue
      expect ((← text "authority") == "mixed" && (← text "pool") == pool &&
        (← text "request") == toString key.request && (← text "generation") == toString key.generation &&
        (← text "operation") == "1") "crossed mixed retry identity"
      events := events.push (← text "stage", ← text "status")
    expect (events.toList == expected) s!"wrong mixed admission events: {answer.stdout}"
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a planner listener")
    let server := Hydra.Scheduler.Grpc.registerWithPlanner Grpc.Server.empty fun snapshot => do
      let #[item] := snapshot.requests | throw (IO.userError "expected one selected evaluation")
      let plan ← IO.ofExcept snapshot.plan
      expect (item.kind == .evaluation && item.id == Planning.requestId key &&
        plan.selected.map (·.requestId) == #[item.id]) "evaluation did not fit"
      let writer ← ReservedSQLite.openStore sqlite ledger pool 1
      writer.reserve build
      let .grant (.recorded (.granted 0)) ← writer.grant build 2 ⟨9, none, "payload 2"⟩
        | throw (IO.userError "competing realization missed the slot")
      return .ok plan
    let peer ← IO.asTask (prio := .dedicated) (do
      let socket ← listener.accept
      try H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
      finally socket.close : Async Unit).block
    IO.FS.writeFile file (queue.setObjVal! "remotePlanner" (Json.mkObj [
      ("host", toJson "127.0.0.1"), ("port", toJson address.port.toNat)])).compress
    visit [("submission", "capacityRefused")]
    IO.ofExcept (← IO.wait peer)
  finally
    listener.close
  IO.FS.writeFile file queue.compress
  let observe ← DurableQueue.SQLiteCursor.openRegistrationPages sqlite ledger #["jobs"]
  let some anchor := (← observe).after | throw (IO.userError "missing evaluation cursor")
  let position ← IO.ofExcept (Json.parse anchor)
  expect ((← IO.ofExcept (position.getObjValAs? Nat "nextSource")) == 1 &&
    (← IO.ofExcept (position.getObjValAs? (Array UInt64) "after")) == #[key.request, 0])
    "the pending retry did not begin on the realization turn"
  let some (.recorded (.granted 0)) ← store.lookupGrantReceipt build 2 ⟨9, none, "payload 2"⟩
    | throw (IO.userError "missing competing realization receipt")
  let blocked := do
    expect ((← journal.pending) == #[call] && (← store.dispatch key).isNone &&
      (← store.lookupGrantReceipt key 1 call.request).isNone &&
      (← store.held) == #[(build, 0)]) "lost pending evaluation or competing hold"
  blocked
  let .committed ← store.resolve build 9 0 .succeeded | throw (IO.userError "resolve failed")
  expect (!(← store.release build 1)) "wrong assignment released the competitor"
  blocked
  let retry := fun status => visit [("recovery", "receiptNotObserved"), ("submission", status)]
  unless early do
    retry "capacityRefused"
    blocked
  expect (← store.release build 0) "failed to release the competing realization"
  expect ((← store.held).isEmpty && (← journal.pending) == #[call]) "release settled an evaluation"
  retry "grantReceipt"
  let .settled saved (.granted 0) ← journal.lookup key 1 | throw (IO.userError "missing settlement")
  let some (.recorded (.granted 0)) ← store.lookupGrantReceipt key 1 call.request
    | throw (IO.userError "missing exact evaluation receipt")
  let installed := do
    expect (saved == call && (← journal.pending).isEmpty && (← store.held) == #[(key, 0)] &&
      (← store.dispatch key) == some ⟨1, 9, 0, call.request.descriptor⟩) "wrong recovered assignment"
  installed
  let .grant (.recorded (.granted 0)) ← store.grant key 1 call.request
    | throw (IO.userError "exact evaluation replay failed")
  installed

-- Full inventory can plan both classes together. When only one request
-- fits, test lexical coverage on a fixed set and numeric page order separately.
private def mixedWindow : IO Unit := do
  let row := fun n kind => (⟨Planning.requestId ⟨n, 0⟩, kind, #[⟨"local", "worker", #[1]⟩]⟩ :
    Hydra.Scheduler.Snapshot.Request)
  let build := row DurableQueue.firstRealization .realization
  let eval := row 10 .evaluation
  let mixed : Hydra.Scheduler.Snapshot := ⟨"mixed", #[⟨"pool", 2, 0⟩], #[build, eval]⟩
  let bytes := (Hydra.Scheduler.Grpc.encodeRequest mixed).size
  let window := fun after cap => IO.ofExcept <|
    Hydra.Scheduler.Grpc.selectWindow mixed mixed.id after cap
  let whole ← window none bytes
  let plan ← IO.ofExcept whole.snapshot.plan
  expect (plan.selected.map (·.requestId) == #[build.id, eval.id])
    "a fitting mixed batch lost work or changed first-fit order"
  let first ← window none (bytes - 1)
  let next ← window first.lastConsidered (bytes - 1)
  let #[a] := first.snapshot.requests | throw (IO.userError "expected one mixed request")
  let #[b] := next.snapshot.requests | throw (IO.userError "expected one resumed request")
  expect (a.id != b.id && #[a.id, b.id].contains build.id && #[a.id, b.id].contains eval.id)
    "two lexical windows did not cover both fitting requests"
  let older := row 9 .evaluation
  let page := { mixed with requests := #[older, eval] }
  let cap := (Hydra.Scheduler.Grpc.encodeRequest page).size - 1
  let ordered ← IO.ofExcept <| Hydra.Scheduler.Grpc.selectWindow page page.id none cap true
  expect (ordered.snapshot.requests.map (·.id) == #[older.id] && ordered.lastConsidered == some older.id)
    "an ordered planner window skipped the numeric page head or consumed its unsent tail"

private def wirePrefix (scheduler : String) (sqlite guard dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let pool := "bounded-remote"
  let evals ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  for i in [:8] do
    discard <| evals.ensure "excluded".toUTF8 (toString i).toUTF8 ByteArray.empty (enrollment i.toUInt64)
  let longWorker := String.ofList (List.replicate (140 * 1024) 'w')
  let register := fun (n : UInt64) => do
    let .accepted run ← evals.ensure "jobs".toUTF8 (toString n).toUTF8 ByteArray.empty (enrollment n longWorker)
      | throw (IO.userError "expected fresh remote enrollment")
    return (⟨run.attempt.invocation, run.attempt.number⟩ : Key)
  let a ← register 91
  let b ← register 92
  expect (a.request == 9 && b.request == 10) "the input did not distinguish numeric and lexical order"
  let store ← ReservedSQLite.openStore sqlite ledger pool 2
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 address ← listener.getSockName | throw (IO.userError "expected an IPv4 planner listener")
    let handler : H2.StreamHandler := (Hydra.Scheduler.Grpc.register Grpc.Server.empty).handlerFor
    let peer ← IO.asTask (prio := .dedicated) (do
      for _ in [:2] do
        let socket ← listener.accept
        try H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
        finally socket.close : Async Unit).block
    IO.FS.writeFile file (Json.mkObj [("sqlite", toJson guard), ("registrations", toJson registrations),
      ("ledger", toJson ledger), ("pool", toJson pool), ("slots", toJson (2 : Nat)),
      ("evaluationScopes", toJson #["jobs"]), ("registrationPageSize", toJson (2 : Nat)),
      ("remotePlanner", Json.mkObj [("host", toJson "127.0.0.1"), ("port", toJson address.port.toNat)])]).compress
    invoke scheduler file
    expect ((← store.dispatch a).any (·.operation == 91) && (← store.dispatch b).isNone)
      "the first wire window started out of numeric order or consumed the unsent suffix"
    -- Reproduce an older scheduler's durable anchor after its first partial page.
    let observe ← DurableQueue.SQLiteCursor.openRegistrationPages sqlite ledger #["jobs"]
    let cursor ← observe
    let some anchor := cursor.after | throw (IO.userError "missing wire cursor")
    let retained ← IO.ofExcept (Json.parse anchor)
    let anchors ← IO.ofExcept (retained.getObjValAs? (Array UInt64) "after")
    expect (anchors == #[a.request, 0]) "wire cursor skipped the unsent registration"
    let legacy := Json.mkObj [("nextSource", toJson (1 : Nat)), ("after", toJson anchors)]
    expect (← cursor.advance legacy.compress) "failed to install a legacy cursor"
    -- If upgrading resets the anchor to zero, only a is visible on the next turn.
    let queue ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    IO.FS.writeFile file (queue.setObjVal! "registrationPageSize" (toJson (1 : Nat))).compress
    invoke scheduler file
    expect ((← store.dispatch b).isNone) "the empty realization source did not get its turn"
    invoke scheduler file
    expect ((← store.dispatch b).any (·.operation == 92)) "fresh resume skipped the unsent registered suffix"
    IO.ofExcept (← IO.wait peer)
  finally
    listener.close

-- Another writer may win with the same bytes, advance farther or seal
-- after the original page. Only the exact ordinal range is evidence.
private def reportReadback (sqlite ledger registrations : System.FilePath) (lineage : LedgerLineage)
    (grant : ResourceReservedSQLite.RecordedGrant) : IO Unit := do
  let reopen := NamedEvaluationMaterialization.SQLite.openJournal sqlite ledger ⟨lineage, "policy".toUTF8⟩ 100
  let reader ← reopen
  let writer ← reopen
  let start ← reader.position grant
  let raw := r#"{"attrPath":["a"],"drvPath":"a.drv","outputs":{"out":null}}"#
  let a ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport raw.toUTF8)
  let duplicate ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport (raw ++ " ").toUTF8)
  let b ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport
    r#"{"attrPath":["b"],"drvPath":"b.drv","outputs":{"out":null}}"#.toUTF8)
  let first : NamedEvaluationMaterialization.SQLite.Rows := #[⟨0, a⟩]
  let pair := first.push ⟨1, duplicate⟩
  let marker : Option (Hydra.Evaluator.Journal.Terminal Hydra.Evaluator.IetsJournal.TerminalOutcome) :=
    some ⟨2, .completed⟩
  expect (← reader.readback grant start first none).isNone "inferred a page without a cursor"
  -- Exercise the two storage adapters with opaque evidence. A parent
  -- registration can survive an interrupted report checkpoint.
  let attach := fun file => SQLiteRealizationRegistration.openRegistration sqlite file
    DurableQueue.firstRealization DurableQueue.lastRealization
  let registry ← attach registrations
  let fork := registrations.addExtension "fork"
  IO.FS.writeBinFile fork (← IO.FS.readBinFile registrations)
  let request : SQLiteRealizationRegistration.SelectedIntent :=
    ⟨⟨⟨grant.call.key.request, grant.call.key.generation⟩, a.1.name, "out"⟩, start.next, raw.toUTF8⟩
  let .registered originalKey ← registry.ensure request
    | throw (IO.userError "first report did not obtain a parent receipt")
  let snapshot : IO (Array NamedEvaluationMaterialization.SQLite.Receipt) := do
    return (← registry.observe).map fun (item, key) =>
      ⟨item.origin.name, item.origin.selection, item.ordinal, Hydra.Sql.encodeBlob item.evidence,
        key.request, key.generation⟩
  let selected : NamedEvaluationMaterialization.SQLite.Coverage := ⟨.ok (← snapshot), snapshot⟩
  let unchanged : NamedEvaluationMaterialization.SQLite.Coverage := ⟨.ok #[], snapshot⟩
  -- A row error after the first insert must roll back the cursor, rows
  -- and completion, on both the argv and stdin paths through SQLite.
  let sql := fun (command : String) => do
    let result ← IO.Process.output { cmd := sqlite.toString, args := #["-batch", "-init", "/dev/null",
      "-ifexists", "--", ledger.toString, command] }
    expect (result.exitCode == 0) result.stderr
  sql "CREATE TRIGGER interrupt_row BEFORE INSERT ON hydra_queue_report_rows
    WHEN NEW.ordinal = '1' BEGIN SELECT RAISE(ABORT, 'interrupted second row'); END;"
  let large ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport
    (raw ++ String.ofList (List.replicate 33000 ' ')).toUTF8)
  for attempted in [pair, first.push ⟨1, large⟩] do
    let copy := ledger.addExtension "interrupted"
    IO.FS.writeBinFile copy (← IO.FS.readBinFile ledger)
    let reader ← NamedEvaluationMaterialization.SQLite.openJournal sqlite copy ⟨lineage, "policy".toUTF8⟩ 100
    reader.accept grant start attempted marker
    let .error _ ← (reader.append grant start first none selected).toBaseIO
      | throw (IO.userError "dropped a pending seal")
    let .error _ ← (reader.append grant start #[⟨0, duplicate⟩] marker selected).toBaseIO
      | throw (IO.userError "changed a pending raw report")
    let .error err ← (reader.append grant start attempted marker selected).toBaseIO
      | throw (IO.userError "accepted an interrupted row")
    expect (err.toString.contains "interrupted second row") "did not reach the second row"
    expect (← reader.pending grant start).isSome "lost pending page on rollback"
    let ⟨0, none⟩ ← reader.position grant | throw (IO.userError "advanced after interrupted row")
    expect (← reader.prior grant first).isEmpty "partial page survived an insert failure"
  sql "DROP TRIGGER interrupt_row;"
  -- Suppress the committed reply at the caller boundary. A stale retry
  -- observes the original range and must not issue a second receipt.
  let send : IO Unit := do
    writer.accept grant start first none
    writer.append grant start first none selected
    throw (IO.userError "dropped append response")
  let .error lostReply ← send.toBaseIO | throw (IO.userError "expected reply loss")
  expect (lostReply.toString.contains "dropped append response") "first write did not commit"
  let reader ← reopen
  reader.verify grant snapshot
  let .error cause ← (reader.append grant start first none selected).toBaseIO
    | throw (IO.userError "attributed a competing append to this client")
  expect (cause.toString.contains "matching report page") "missing readback after the stale append"
  let .error _ ← (reader.append grant start (first.push ⟨1, b⟩) marker selected).toBaseIO
    | throw (IO.userError "accepted a longer stale page")
  expect (← reader.prior grant #[⟨1, b⟩]).isEmpty "stale page leaked a suffix beyond the cursor"
  let some ⟨1, none⟩ ← reader.readback grant start first none
    | throw (IO.userError "stale page changed the cursor or marked completion")
  let recovered ← attach registrations
  let .registered retried ← recovered.ensure request
    | throw (IO.userError "lost the registration on checkpoint retry")
  expect (retried == originalKey) "reopened registry changed the parent key"
  let changed := { request with evidence := (raw ++ " ").toUTF8 }
  for altered in [changed, { request with ordinal := start.next + 1 }] do
    let .conflict ← recovered.ensure altered
      | throw (IO.userError "rebound an earlier answer to different evidence or ordinal")
  -- A fork can issue the same numeric key to different evidence. The
  -- matching grant and checkpoint cannot identify a registry continuation.
  let copied ← attach fork
  let .registered conflicting ← copied.ensure changed
    | throw (IO.userError "copied registry did not start at the same cut")
  expect (conflicting == retried) "fork did not reproduce the same key"
  let .conflict ← copied.ensure request
    | throw (IO.userError "the fork accepted two different answers")
  let after ← reader.position grant
  let other := { grant with call.request.descriptor := "different source" }
  let refused := fun (action : IO Unit) => do
    let .error _ ← action.toBaseIO | throw (IO.userError "accepted a foreign report observation")
  refused (discard <| reader.position other)
  refused (discard <| reader.prior other first)
  -- Substitute a ledger with identical grant, policy, range and cursor.
  -- An existing handle must reject it at every read and mutation.
  let observe ← DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage "policy".toUTF8
  let cursor ← observe
  let original := ledger.addExtension "original"
  IO.FS.rename ledger original
  IO.FS.writeBinFile ledger (← IO.FS.readBinFile original)
  sql "UPDATE hydra_queue_report_policy SET binding = X'00';"
  refused (discard <| observe)
  refused (discard <| cursor.advance "changed")
  refused (discard <| reader.readRound 1 cursor.after)
  refused (discard <| reader.position grant)
  refused (discard <| reader.prior grant first)
  expect (← reader.readback grant start first none).isNone "matched a page under a different policy"
  refused (reader.append grant after #[⟨1, duplicate⟩] none unchanged)
  refused (reader.finishUnselected grant)
  refused (discard <| reopen)
  sql "UPDATE hydra_queue_report_policy SET binding = CAST('policy' AS BLOB);
    UPDATE hydra_resource_reserved_lineage SET identity = randomblob(32);"
  refused (discard <| observe)
  refused (discard <| cursor.advance "foreign")
  refused (discard <| reader.readRound 1 cursor.after)
  refused (discard <| reader.position grant)
  refused (discard <| reader.prior grant first)
  refused (discard <| reader.readback grant start first none)
  let .error lost ← (reader.append grant start first none selected).toBaseIO
    | throw (IO.userError "accepted stale append on another ledger")
  expect (!(lost.toString.contains "matching report page")) "recovered the page on a foreign ledger"
  refused (reader.append grant after #[⟨1, duplicate⟩] none unchanged)
  refused (reader.finishUnselected grant)
  refused (discard <| reopen)
  sql "DELETE FROM hydra_resource_reserved_lineage;"
  refused (discard <| reopen)
  sql "CREATE TEMP TABLE check_foreign(ok INTEGER CHECK(ok = 1));
    INSERT INTO check_foreign SELECT
      NOT EXISTS (SELECT 1 FROM hydra_resource_reserved_lineage)
      AND NOT EXISTS (SELECT 1 FROM hydra_queue_report_rows WHERE request_id = '2' AND ordinal = '1')
      AND NOT EXISTS (SELECT 1 FROM hydra_queue_materialized_grants WHERE request_id = '2')
      AND EXISTS (SELECT 1 FROM hydra_queue_report_cursor WHERE request_id = '2' AND next_ordinal = '1');"
  IO.FS.rename original ledger
  writer.accept grant after #[⟨1, duplicate⟩] none
  writer.append grant after #[⟨1, duplicate⟩] none unchanged
  let some ⟨2, none⟩ ← reader.readback grant start first none
    | throw (IO.userError "missed a page before an unmarked continuation")
  expect (← reader.readback grant start pair marker).isNone "inferred a seal from its count"
  let last ← reader.position grant
  writer.accept grant last #[] marker
  writer.append grant last #[] marker unchanged
  let reader ← reopen
  for (pos, rows, terminal) in [(start, pair, marker), (start, first, none), (last, #[], marker)] do
    let some ⟨2, some ⟨2, .completed⟩⟩ ← reader.readback grant pos rows terminal
      | throw (IO.userError "lost the marker or an earlier page across reopen")
  for rows in [first.push ⟨1, a⟩, first.push ⟨0, a⟩, #[⟨0, duplicate⟩, ⟨1, duplicate⟩]] do
    expect (← reader.readback grant start rows marker).isNone "accepted a changed occurrence"
  expect (← reader.readback other start pair marker).isNone "accepted another producer"
  expect (← reader.readback grant start pair (some ⟨2, .commandFailed 1 "failed"⟩)).isNone
    "accepted another outcome"
  expect (← reader.readback grant start pair (some ⟨3, .completed⟩)).isNone "accepted another count"
  expect (← reader.readback grant last #[] none).isNone "accepted an idle poll"

-- Only the evaluator endpoint is scripted. Reopen the scheduler’s
-- one-page sweep on every visit, including after a lost checkpoint.
open Hydra.Evaluator NamedEvaluationMaterialization RemoteEvaluationWork in
private def openPages (sqlite dir : System.FilePath) (rollback := false) (replace := false)
    (early := false) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let attach := SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  discard <| attach
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let store ← ResourceReservedSQLite.openStore sqlite ledger "pages" limits
  DurableQueue.Capacity.Mode.bind (.named limits) sqlite ledger
  discard <| SQLiteGrantProposalJournal.openJournal sqlite ledger "pages"
  DurableQueue.SQLiteIdentity.bind sqlite registrations ledger true
  let binding := r#"{"selections":[{"name":["x"],"output":"dev"},{"name":["x"],"output":"out"},{"name":["y"],"output":"out"}]}"#
  let .accepted run ← runs.ensure "ci".toUTF8 "t".toUTF8 ByteArray.empty binding.toUTF8
    | throw (IO.userError "missing evaluator enrollment")
  let attempt := run.attempt
  let profile : Profiles.Profile := { key := "ci", source := "jobs.nix" }
  let work ← IO.ofExcept (Descriptor.create attempt "producer" "ci" (profile.binding "eval")
    ⟨Array.replicate 32 7⟩)
  let desc ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let grant : ResourceReservedSQLite.RecordedGrant :=
    ⟨⟨⟨attempt.invocation, attempt.number⟩, 4, ⟨9, none, desc⟩⟩, 0⟩
  store.authority.reserve grant.call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant grant.call.key 4 grant.call.request
    | throw (IO.userError "missing evaluator grant")
  let some lineage := store.authority.lineage | throw (IO.userError "missing lineage")
  let placements : Array Placement := #[⟨"build", "w", 1, 2, "worker", "local", #[⟨"cpu", 1⟩]⟩]
  let rules : Array Rule := #[("x", "dev"), ("x", "out"), ("y", "out")].map fun (name, output) =>
    ⟨"producer", "ci", [name], output, "local", "/nix/store", placements⟩
  -- One repeated retained entry cannot cover two distinct rules. In the
  -- other direction it is validation, not membership, that excludes reuse.
  let repeated := r#"{"selections":[{"name":["x"],"output":"dev"},{"name":["x"],"output":"dev"},{"name":["y"],"output":"out"}]}"#
  let bad := rules.take 1 ++ rules.take 1 ++ rules.extract 2 rules.size
  expect ((verifySelections binding.toUTF8 rules.reverse).isOk &&
    !(verifySelections repeated.toUTF8 rules).isOk) "wrong retained selection correspondence"
  let render := NamedPlacement.encodeOffer limits
  expect ((validation render ⟨rules, none⟩).isOk && !(validation render ⟨bad, none⟩).isOk)
    "configured rule may not occupy two places"
  let maxEval := DurableQueue.firstRealization - 1
  let reopen := SQLite.openJournal sqlite ledger ⟨lineage, (toJson rules).compress.toUTF8⟩ maxEval
  let x := if rollback then
    r#"{"attrPath":["x"],"drvPath":"/nix/store/x.drv","outputs":{"out":null}}"#.toUTF8
    else r#"{"attrPath":["x"],"drvPath":"/nix/store/x.drv","outputs":{"out":null,"dev":null}}"#.toUTF8
  let y := r#"{"attrPath":["y"],"drvPath":"/nix/store/y.drv","outputs":{"out":null}}"#.toUTF8
  let page := fun n payload =>
    (⟨attempt, work.source, n, #[⟨n, payload⟩], none⟩ : Journal.Page ByteArray ByteArray ByteArray)
  let pull := fun (offset width : Nat) (reply : Option (Journal.Page ByteArray ByteArray ByteArray))
      (failure : Bool) => do
    let journal ← reopen
    let pending ← journal.pending grant (← journal.position grant)
    let cached := pending.isSome
    let called ← IO.mkRef false
    let endpoint : Endpoint Unit := .legacy ⟨"producer", 9, fun _ _ _ =>
      throw (IO.userError "unexpected evaluator Start"), ⟨fun requested next limit => do
        expect (requested == attempt && next == offset && limit == width) "foreign page request"
        called.set true
        if cached then throw (IO.userError "producer unavailable during replay")
        let some response := reply | throw (IO.userError "evaluator unavailable")
        return .page response⟩⟩
    let round ← openRounds sqlite ledger registrations "pages" store limits maxEval 1 ⟨rules, some width⟩
      (fun name => if name == "producer" then some endpoint else none)
    let failed := (← round (if replace && offset == 2 && cached then 10000 else 0)).failed
    expect ((← called.get) == !cached && failed == failure) s!"unexpected sweep at {offset}"
    let pos ← (← reopen).position grant
    expect (pos.next == (if failure then offset else offset + (reply.map (·.reports.size)).getD 0) &&
      (if failure then pos.terminal.isNone else if cached then decide (pos.terminal = pending.bind Prod.snd)
        else pos.terminal.isSome == (reply.bind (·.terminal)).isSome))
      "wrong durable cursor"
  let visit := fun offset reply => pull offset 1 (some reply)
  let sql := fun stmt => do
    let result ← IO.Process.output { cmd := sqlite.toString, args := #["-batch", "-init", "/dev/null",
      "-ifexists", "--", ledger.toString, stmt] }
    expect (result.exitCode == 0) result.stderr
  discard <| reopen
  let empty ← IO.FS.readBinFile registrations
  if rollback then
    -- Keep the same producer, grant, enrollment and source identity.
    -- A stale allocator could give y the key acknowledged for x.
    visit 0 (page 0 x) false
    let retained ← IO.FS.readBinFile registrations
    let #[(first, key)] ← (← attach).observe | throw (IO.userError "missing first receipt")
    let closed := { page 1 y with terminal := some ⟨2, IetsJournal.encodeTerminal .completed⟩ }
    IO.FS.writeBinFile registrations empty
    visit 1 closed true
    expect (← (← attach).observe).isEmpty "allocated a child from a rolled-back registry"
    let checkpoint ← IO.FS.readBinFile ledger
    sql "UPDATE hydra_queue_report_receipts SET receipts = CAST('[]' AS BLOB);"
    visit 1 closed true
    expect (← (← attach).observe).isEmpty "allocated despite omitted receipt at a nonzero cursor"
    -- Counterexample outside the protected history. A coordinated rewrite
    -- of both records removes the only queue evidence of the original key.
    sql "DELETE FROM hydra_queue_report_selections;"
    visit 1 closed false
    let #[(replacement, reused)] ← (← attach).observe | throw (IO.userError "expected a forked receipt")
    expect (replacement.origin.name == ["y"] && reused == key) "expected key reuse on the rewritten fork"
    IO.FS.writeBinFile ledger checkpoint
    IO.FS.writeBinFile registrations retained
    visit 1 closed false
    let #[(original, old), (second, fresh)] ← (← attach).observe
      | throw (IO.userError "incomplete registrations after restoring the original source")
    expect (first == original && old == key && fresh != key && second.origin.name == ["y"])
      "reused the first key or changed its citation"
    return
  -- Test malformed fresh replies independently of the pending replay below.
  let baseline := (← IO.FS.readBinFile ledger, ← IO.FS.readBinFile registrations)
  visit 0 (page 0 x) false
  let next := page 1 y
  let conflict := r#"{"attrPath":["x"],"drvPath":"/nix/store/z.drv","outputs":{"out":null}}"#.toUTF8
  for bad in [page 0 x, page 2 y, { next with attempt.number := attempt.number + 1 },
      { next with attempt.invocation := attempt.invocation + 1 },
      { next with source := "other".toUTF8 }, { next with reports := #[⟨2, y⟩] }, page 1 conflict] do
    visit 1 bad true
  pull 1 1 none true
  IO.FS.writeBinFile ledger baseline.1
  IO.FS.writeBinFile registrations baseline.2
  sql "CREATE TRIGGER cut BEFORE INSERT ON hydra_queue_report_rows
    BEGIN SELECT RAISE(ABORT, 'interrupted first checkpoint'); END;"
  -- The registry commits all three selections before the first checkpoint fails.
  let repeated := x ++ " ".toUTF8
  let acceptedMarker : SQLite.Seal := if early then some ⟨4, .completed⟩ else none
  let wide := { page 0 x with
    reports := #[⟨0, x⟩, ⟨1, repeated⟩, ⟨2, y⟩]
    terminal := acceptedMarker.map (fun m => ⟨m.reportCount, IetsJournal.encodeTerminal m.outcome⟩) }
  let rows : SQLite.Rows ← wide.reports.mapM fun row => do
    return ⟨row.ordinal, ← IO.ofExcept (IetsJournal.decodeReport row.report)⟩
  pull 0 3 (some wide) true
  let initial ← (← attach).observe
  let #[(dev, firstKey), (original, key), (later, other)] := initial
    | throw (IO.userError "missing early registrations")
  expect (dev.origin.name == ["x"] && dev.origin.selection == "dev" && dev.ordinal == 0 &&
    original.origin.selection == "out" && firstKey != key && firstKey != other)
    "lost the order or identity of two outputs on one report"
  let checkReceipts := fun n => do
    let expected : Array SQLite.Receipt := (initial.take n).map fun (item, key) =>
      ⟨item.origin.name, item.origin.selection, item.ordinal, Hydra.Sql.encodeBlob item.evidence,
        key.request, key.generation⟩
    let result ← IO.Process.output { cmd := sqlite.toString, args := #["-batch", "-init", "/dev/null",
      "-ifexists", "--", ledger.toString, "SELECT lower(hex(receipts)) FROM hydra_queue_report_receipts;"] }
    expect (result.exitCode == 0 && result.stdout.trimAscii.toString ==
      Hydra.Sql.encodeBlob (toJson expected).compress.toUTF8) "checkpoint changed the ordered registrations"
  expect (original.origin.name == ["x"] && original.ordinal == 0 && later.origin.name == ["y"] &&
    later.ordinal == 2 && key != other) "wrong first answers on the interrupted page"
  sql "DROP TRIGGER cut;"
  if replace then
    let .grant (.recorded (.granted 1)) ← store.authority.grant grant.call.key 5
        {grant.call.request with expected := some 0}
      | throw (IO.userError "missing replacement grant")
  let checkSuffix := fun (n : Nat) => do
    let journal ← reopen
    let pos ← journal.position grant
    expect (pos.next == n && decide (pos.terminal = (if n == 0 then none else acceptedMarker)))
      "wrong marker at a partial checkpoint"
    let some (pending, marker) ← journal.pending grant pos
      | throw (IO.userError "missing accepted suffix")
    expect (decide (marker = acceptedMarker) && decide (pending.toList.map (fun r => (r.ordinal, r.report)) =
      (rows.extract n).toList.map (fun r => (r.ordinal, r.report)))) "changed accepted suffix"
  if early then
    -- A one-row retry must preserve the marker of the entire accepted page.
    let journal ← reopen
    let receipts : Array SQLite.Receipt := (initial.take 2).map fun (item, key) =>
      ⟨item.origin.name, item.origin.selection, item.ordinal, Hydra.Sql.encodeBlob item.evidence,
        key.request, key.generation⟩
    for wrong in [none, some ⟨3, .completed⟩] do
      let .error err ← (journal.append grant ⟨0, none⟩ (rows.take 1) wrong
          ⟨.ok receipts, pure receipts⟩).toBaseIO
        | throw (IO.userError "changed the accepted marker")
      expect (err.toString.contains "changed pending evaluator page") "failed before marker comparison"
  checkSuffix 0
  visit 0 (page 0 x) false
  checkReceipts 2
  checkSuffix 1
  let .error _ ← (SQLite.openJournal sqlite ledger ⟨lineage, (toJson rules.reverse).compress.toUTF8⟩
      maxEval).toBaseIO | throw (IO.userError "reopened under a reordered selection policy")
  let retained ← IO.FS.readBinFile registrations
  visit 1 (page 1 repeated) false
  checkReceipts 2
  checkSuffix 2
  -- Both x rows are now durable. The outstanding y has a key and
  -- an accepted row even while the checkpoint still excludes it.
  let partialJournal ← reopen
  let some ⟨2, _⟩ ← partialJournal.readback grant ⟨0, none⟩ (rows.take 2) acceptedMarker
    | throw (IO.userError "checkpoint lost or reordered the distinct x records")
  let #[xRow, _, yRow] := rows | throw (IO.userError "expected three decoded reports")
  let #[first] ← partialJournal.prior grant #[xRow, yRow]
    | throw (IO.userError "checkpoint exposed y before retry")
  expect (first.ordinal == 0 && IetsJournal.encodeReport first.report == x)
    "checkpoint restored the later x occurrence"
  expect ((← (← attach).observe) == initial) "unavailable suffix changed the original registrations"
  visit 2 (page 2 y) false
  checkReceipts 3
  let some ⟨3, _⟩ ← (← reopen).readback grant ⟨0, none⟩ rows acceptedMarker
    | throw (IO.userError "narrow retries did not restore the exact original page")
  expect ((← (← attach).observe) == initial && later.origin.attempt == attempt)
    "lost selected answer across open pages"
  let markerOnly := { page 3 y with reports := #[], terminal := some ⟨3, IetsJournal.encodeTerminal .completed⟩ }
  if replace then
    let journal ← reopen
    let pos ← journal.position grant
    expect (← journal.pending grant pos).isNone "retained an already consumed page"
    expect (!(← journal.resume grant)) "resumed a superseded grant after consuming its page"
    if early then
      -- A retained count of four supplies no authority for the missing fourth row.
      let ⟨3, some ⟨4, .completed⟩⟩ := pos | throw (IO.userError "lost the early marker")
      let .error err ← (journal.accept grant pos #[⟨3, yRow.report⟩] acceptedMarker).toBaseIO
        | throw (IO.userError "accepted an unseen predecessor row under the earlier seal")
      expect (err.toString.contains "superseded evaluator" && (← journal.pending grant pos).isNone)
        "failed before the winner comparison or recorded stale work"
      return
    let .error _ ← (journal.accept grant pos #[] (some ⟨3, .completed⟩)).toBaseIO
      | throw (IO.userError "accepted a fresh predecessor seal")
    let .error _ ← (journal.accept grant pos #[⟨3, yRow.report⟩] none).toBaseIO
      | throw (IO.userError "accepted a fresh predecessor report")
    expect (← journal.pending grant pos).isNone "recorded stale work"
    let ⟨3, none⟩ ← journal.position grant | throw (IO.userError "advanced a stale cursor")
    return
  IO.FS.writeBinFile registrations empty
  visit 3 markerOnly true
  IO.FS.writeBinFile registrations retained
  let checkpoint ← IO.FS.readBinFile ledger
  sql "DELETE FROM hydra_queue_report_selections;"
  visit 3 markerOnly true
  IO.FS.writeBinFile ledger checkpoint
  sql "DELETE FROM hydra_queue_report_receipts;"
  visit 3 markerOnly true
  IO.FS.writeBinFile ledger checkpoint
  visit 3 markerOnly false
  checkReceipts 3
  let some ⟨3, some ⟨3, .completed⟩⟩ ← (← reopen).readback grant ⟨3, none⟩ #[] (some ⟨3, .completed⟩)
    | throw (IO.userError "could not drain after restoring the receipt frontier")

open JointRealizationConsumer Hydra.Agent Hydra.Agent.NixExecutionBoundary in
private def jointBridge (c : JointRealizationConsumer.Config) (key : Key) (path : String)
    (sql : System.FilePath → String → IO Unit) (invalid : IO Unit → IO Unit) : IO Unit := do
  let some target := c.policy.target | throw (IO.userError "missing joint target")
  let tagged := Json.mkObj [("jointRealization", toJson c)]
  let .ok (some _) := JointRealizationConsumer.parse tagged
    | throw (IO.userError "joint profile did not parse")
  expect (JointRealizationConsumer.parse (tagged.setObjVal! "ledger" (toJson c.ledger))).toOption.isNone
    "accepted scalar fields in joint configuration"
  let denied := fun (t : Option NamedEvaluationMaterialization.Joint.Target) =>
    invalid (reconcile { c with policy := { c.policy with target := t } })
  denied none
  denied (some {target with claimant := target.claimant + 1})
  denied (some {target with history := target.scope})
  invalid (discard <| JointRealizationConsumer.Binding.open c false)
  let b ← JointRealizationConsumer.Binding.open c true
  expect (key == b.key) "joint child key changed"
  let call := b.offer.firstCall b.key
  let journal ← SQLiteGrantProposalJournal.openJournal c.sqlite c.database b.journalScope
  let .pending ← journal.prepare call | throw (IO.userError "cannot prepare grouped call")
  let restore := fun (stmt : String) => do
    let snapshot ← IO.FS.readBinFile c.database
    sql c.database stmt
    invalid (reconcile c)
    IO.FS.writeBinFile c.database snapshot
  restore "UPDATE hydra_joint_source SET owner = X'00';"
  restore "UPDATE hydra_joint_children SET descriptor = X'00';"
  restore "DELETE FROM hydra_native_worker_evidenced_scope;"
  restore "DELETE FROM hydra_joint_children;"
  restore "DELETE FROM hydra_joint_children; DELETE FROM hydra_joint_source;"
  expect (← b.authority.held).isEmpty "invalid pending call acquired capacity"
  reconcile c
  reconcile c
  let .granted g ← WorkerDispatch.recover b.authority call | throw (IO.userError "missing family grant")
  let h := g.handle
  let .ok work := NamedDemand.decode h.dispatch.descriptor | throw (IO.userError "bad descriptor")
  expect (work.outputs == [("dev", none), ("out", some path)]) "changed selection at admission"
  let hold := fun () => do
    expect ((← b.authority.held) == #[(key, h.dispatch.assignment)]) "expected exactly one held family"
  hold ()
  restore "DELETE FROM hydra_joint_source;"
  restore "DELETE FROM hydra_joint_children;"
  let owner : NamedDemand.Subject := ⟨h, ("hydra_reserved_evidenced", target.history), target.boundary⟩
  let rows : List NamedDemand.Row := [⟨"dev", path, "dev", 4⟩, ⟨"out", path, "out", 7⟩]
  let r := (toJson (owner, rows)).compress.toUTF8
  let op := s!"joint-{target.history}-{key.request}-{key.generation}"
  let successor := fun k => (Json.mkObj [("key", toJson k), ("directory", toJson target.directory),
    ("destination", toJson target.destination), ("identity", toJson target.scope)]).compress.toUTF8
  let t := successor op
  invalid (b.save h r (successor "other"))
  let run := fun mode => do
    let visited ← IO.mkRef (0 : Nat)
    let result ← JointRealizationConsumer.execute c fun _ _ => ⟨fun q => do
      visited.modify (· + 1)
      unless q.handle == h do return .ok .refused
      match q.command with
      | .advance =>
        if mode == "refused" then return .ok .refused
        if mode == "swap" then return .ok (.ready (toJson (owner, rows.reverse)).compress.toUTF8)
        return .ok (.ready r)
      | .commit expected =>
        unless expected == r && mode == "commit" do return .ok .refused
        discard <| (b.authority.resolve key h.dispatch.claimant h.dispatch.assignment (.succeeded r)).toBaseIO
        return .error (.unobserved (IO.userError "lost commit"))
      | .read => return .ok (.historical (if mode == "changed" then ByteArray.empty else r))
      | .retain expected =>
        if mode == "retain" then return .error (.unobserved (IO.userError "lost handoff"))
        return .ok (.retained expected (if mode == "wrong" then successor "other" else t))
      | .settle expected =>
        if mode == "unknown" then return .ok (.settlement expected .unknown)
        if mode == "busy" then return .ok (.settlement expected .busy)
        if mode == "settle" then
          discard <| (b.authority.release key h.dispatch.assignment).toBaseIO
          return .error (.unobserved (IO.userError "lost settlement"))
        return .ok (.settlement expected (.settled true))⟩
    return (result, ← visited.get)
  let .refused := (← run "refused").1 | throw (IO.userError "accepted refusal")
  let (.unobserved, 1) ← run "swap" | throw (IO.userError "committed a changed ready report")
  let (.unobserved, 2) ← run "commit" | throw (IO.userError "assumed commit success")
  hold ()
  for mode in ["changed", "retain", "wrong"] do
    let .unobserved := (← run mode).1 | throw (IO.userError "accepted a missing handoff")
    hold ()
  expect (← b.saved h r).isNone "saved a missing successor"
  sql c.database "CREATE TRIGGER cut BEFORE UPDATE ON hydra_joint_children
    BEGIN SELECT RAISE(ABORT, 'cut before settlement'); END;"
  invalid (discard <| run "settle")
  hold ()
  sql c.database "DROP TRIGGER cut;"
  let (.refused, 3) ← run "unknown" | throw (IO.userError "unknown settlement accepted")
  expect ((← b.saved h r) == some t) "missing durable handoff"
  let (.waiting, 3) ← run "busy" | throw (IO.userError "busy settlement accepted")
  let (.refused, 3) ← run "held" | throw (IO.userError "accepted held settlement")
  hold ()
  let (.unobserved, 3) ← run "settle" | throw (IO.userError "assumed release success")
  expect (← b.authority.held).isEmpty "lost release remained held"
  reconcile c
  let (.historical r' t', 1) ← run "replay" | throw (IO.userError "mutated completed family")
  expect (r == r' && t == t') "changed terminal or successor on replay"

-- Exercise the production reader and registration loop against an actual
-- protected SQLite journal. No evaluator or realization start is needed.
open Hydra.Evaluator NamedEvaluationMaterialization RemoteEvaluationWork in
private def jointPages (sqlite dir : System.FilePath) (missing := false) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  let reports := dir / "reports.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite reports
  let source ← SQLiteJournal.openProtected sqlite reports id
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let registry ← SQLiteRealizationRegistration.openRegistration sqlite registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let store ← ResourceReservedSQLite.openStore sqlite ledger "pages" limits
  DurableQueue.Capacity.Mode.bind (.named limits) sqlite ledger
  discard <| SQLiteGrantProposalJournal.openJournal sqlite ledger "pages"
  DurableQueue.SQLiteIdentity.bind sqlite registrations ledger true
  let scope ← Hydra.Agent.ReservationScope.readNamedSQLite sqlite ledger
  DurableQueue.SQLiteIdentity.pin sqlite registrations scope
  let some lineage := store.authority.lineage | throw (IO.userError "missing parent lineage")
  let profile : Profiles.Profile := { key := "ci", source := "jobs.nix" }
  let token : ByteArray := ⟨Array.replicate 32 7⟩
  let producer := Json.mkObj [("authority", toJson id.val), ("profile", toJson profile.key),
    ("journalSource", toJson ((profile.binding "eval").data.map UInt8.toNat)),
    ("operation", toJson (token.data.map UInt8.toNat))]
  let rule : Joint.Rule := ⟨id.val, profile.key, ["ci", "pkg"], ["dev", "out"]⟩
  -- Typed reports can carry duplicate keys that a JSON object would discard.
  let project := fun rows => (Joint.project rule ⟨"drv", rows⟩).toOption.map (·.entries)
  expect ((project #[("dev", none), ("dev", none)]).isNone &&
    (project #[("dev", none), ("out", some "p"), ("out", some "p")]).isNone &&
    project #[("x", none), ("out", some "p"), ("x", some "other"), ("dev", none)] ==
      some [("dev", none), ("out", some "p")]) "joint projection lost multiplicity, order or a floating member"
  let database := dir / "joint.sqlite"
  let unit ← ReservedSQLite.openEvidenceStore sqlite database "units" 1
  let some pin := unit.lineage | throw (IO.userError "missing unit history")
  Hydra.Agent.ReservationScope.prepareSQLite sqlite database .evidenced pin
  discard <| SQLiteHistory.queryPinned pin sqlite database
    "INSERT INTO hydra_native_worker_evidenced_scope VALUES (1, randomblob(32));"
  let (_, some active) ← Hydra.Agent.ReservationScope.observePinnedSQLite sqlite database .evidenced pin
    | throw (IO.userError "missing unit scope")
  let target : Joint.Target := ⟨pin.identity, active, "000102030405060708090a0b0c0d0e0f", 13, 27, "local", (dir / "roots").toString⟩
  let policy : Joint.Policy := ⟨#[rule], some target⟩
  let legacy : Joint.Policy := ⟨#[rule], none⟩
  expect (legacy.bytes == (Json.mkObj [("joint", toJson #[rule])]).compress.toUTF8) "changed old policy bytes"
  let .ok (.joint saved _) := Lean.fromJson? (α := SelectionConfig)
      (Json.mkObj [("selections", toJson legacy)]) | throw (IO.userError "original policy no longer parses")
  expect (saved == legacy) "invented a target for an old selection"
  let schedule : EvaluationEnrollment.Placement := ⟨"eval", 4, 9, #[⟨"cpu", 1⟩]⟩
  let binding := Json.mkObj [("producer", producer), ("evaluationPlacement", toJson schedule),
    ("selections", toJson policy)]
  let .accepted run ← runs.ensure "ci".toUTF8 "t".toUTF8 ByteArray.empty binding.compress.toUTF8
    | throw (IO.userError "missing joint enrollment")
  let attempt := run.attempt
  let #[offer] ← DurableQueue.placements (.named limits) run.binding (some attempt)
    | throw (IO.userError "missing evaluation offer")
  let call := offer.firstCall ⟨attempt.invocation, attempt.number⟩
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing evaluation grant")
  let work ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  let .created ← source.store.begin attempt work.source | throw (IO.userError "missing protected journal")
  let drv := "/nix/store/00000000000000000000000000000000-ci.drv"
  let path := "/nix/store/00000000000000000000000000000000-ci"
  let outputs := [("extra", Json.null), ("out", toJson path)] ++ if missing then [] else [("dev", Json.null)]
  let raw := Json.mkObj [("attrPath", toJson rule.name), ("drvPath", toJson drv), ("outputs", Json.mkObj outputs)]
  let .appended ← source.store.append attempt 0 raw.compress.toUTF8 | throw (IO.userError "append failed")
  let endpoint : Endpoint Unit := .bound (authority := id) ⟨9, fun _ _ _ =>
    throw (IO.userError "unexpected evaluator start"), ← SQLiteJournal.openReader sqlite reports id,
    fun _ => throw (IO.userError "unexpected prelaunch")⟩
  let openVisit := fun rules => Joint.openRounds sqlite ledger registrations "pages" store limits
    (DurableQueue.firstRealization - 1) 1 rules (some 1) (fun _ => some endpoint)
  let visit := do return (← (← openVisit policy) 0).failed
  let read := Joint.read sqlite registrations ledger lineage.identity scope limits policy attempt rule
  let invalid := fun (action : IO Unit) => do
    let .error _ ← action.toBaseIO | throw (IO.userError "expected joint refusal")
  let sql := fun (db : System.FilePath) stmt => do
    let result ← IO.Process.output { cmd := sqlite.toString, args := #["-batch", "-bail", "-init", "/dev/null",
      "-ifexists", "--", db.toString, stmt] }
    expect (result.exitCode == 0) result.stderr
  if missing then
    expect (← visit) "accepted a proper subset"
    expect (← registry.observe).isEmpty "allocated a child for an incomplete report"
    return
  let .ok (.joint _ _) := Lean.fromJson? (α := SelectionConfig) (Json.mkObj [("selections", toJson policy)])
    | throw (IO.userError "joint configuration did not parse")
  let mixed := (toJson policy).setObjVal! "output" (toJson "out")
  expect (Lean.fromJson? (α := SelectionConfig) (Json.mkObj [("selections", mixed)])).toOption.isNone
    "ignored an additional scalar selection"
  for names in [[], ["out", "dev"], ["out", "out"], ["dev"], ["extra", "out"]] do
    let other := { rule with outputs := names }
    invalid (discard <| Joint.read sqlite registrations ledger lineage.identity scope limits ⟨#[other], some target⟩ attempt other)
  discard <| openVisit policy
  sql ledger "CREATE TRIGGER cut BEFORE INSERT ON hydra_queue_report_receipts
    BEGIN SELECT RAISE(ABORT, 'cut after registration'); END;"
  expect (← visit) "expected an interrupted checkpoint"
  let #[(before, original)] ← registry.observe | throw (IO.userError "expected one grouped registration")
  invalid (discard read)
  sql ledger "DROP TRIGGER cut;"
  expect (!(← visit)) "could not recover the interrupted joint receipt"
  let (item, key) ← read
  expect (item == before && key == original && item.origin.selection == rule.selection &&
    (← registry.observe).size == 1) "changed joint key or original selection on retry"
  let some text := String.fromUTF8? item.evidence | throw (IO.userError "invalid joint evidence")
  let json ← IO.ofExcept (Json.parse text)
  let reference ← IO.ofExcept (json.getObjVal? "jointReport")
  let selected ← IO.ofExcept (reference.getObjValAs? (List (String × Option String)) "selected")
  expect (selected == [("dev", none), ("out", some path)]) "changed literal, name order or sibling set"
  jointBridge ⟨sqlite, registrations, ledger, "pages", limits, lineage.identity, scope, policy,
    attempt.invocation, attempt.number, rule, database, "units", 1, "127.0.0.1", 50080⟩ key path sql invalid
  let scalar := enrollment 5
  let injected ← IO.ofExcept (Json.parse ((String.fromUTF8? scalar).getD ""))
  for (selection, evidence) in [(rule.selection, scalar),
      ("out", (injected.setObjVal! "jointReport" reference).compress.toUTF8)] do
    let altered := { item with origin := { item.origin with selection }, evidence }
    let alternatives ← DurableQueue.placements (.unit 1) evidence (intent := some altered)
    expect alternatives.isEmpty "joint registration authorized a scalar placement"
  let other := { rule with outputs := ["extra", "out"] }
  invalid (discard <| openVisit ⟨#[other], some target⟩)
  invalid (discard <| Joint.read sqlite registrations ledger lineage.identity scope limits ⟨#[other], some target⟩ attempt other)
  let otherPath := { rule with name := ["ci.pkg"] }
  invalid (discard <| Joint.read sqlite registrations ledger lineage.identity scope limits ⟨#[otherPath], some target⟩ attempt otherPath)
  invalid (discard <| Joint.read sqlite registrations ledger lineage.identity scope limits policy
    { attempt with number := 1 } rule)
  let snapshot ← IO.FS.readBinFile registrations
  for statement in ["UPDATE hydra_realization_intents SET selection = X'6f7574';",
      "UPDATE hydra_realization_intents SET request_id = request_id + 1;",
      "UPDATE hydra_realization_intents SET ordinal = '1';", "DELETE FROM hydra_queue_ledger_pin;",
      "UPDATE hydra_jobset_runs SET binding = X'7b7d';"] do
    sql registrations statement
    invalid (discard read)
    IO.FS.writeBinFile registrations snapshot
  discard read
  let malicious := Json.mkObj [("placements", Json.arr #[Json.mkObj [("id", toJson "x"),
    ("worker", toJson "w"), ("claimant", toJson "9"), ("operation", toJson "5"),
    ("descriptor", toJson "payload"), ("demand", toJson schedule.demand)]])]
  let #[placement] ← DurableQueue.placements (.named limits) malicious.compress.toUTF8
    | throw (IO.userError "missing scalar positive control")
  let forged := placement.firstCall key
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "pages"
  let .pending ← journal.prepare forged | throw (IO.userError "could not prepare scalar recovery")
  sql registrations s!"UPDATE hydra_realization_intents SET evidence = X'{Hydra.Sql.encodeBlob malicious.compress.toUTF8}';"
  invalid (discard read)
  for page in [none, some 1] do
    discard <| DurableQueue.run {
      sqlite := some sqlite, registrations, ledger, pool := "pages",
      resourceLimits := some limits, evaluationScopes := #[], registrationPageSize := page } true
    expect ((← journal.pending).size == 1 && (← store.authority.dispatch key).isNone)
      "recovered a scalar proposal against a joint registration"
  IO.FS.writeBinFile registrations snapshot
  sql ledger "DELETE FROM hydra_queue_report_selections;"
  invalid (discard read)

-- A report marker can precede its last row. A growing grant inventory must
-- let the reader return to that row even when every one-grant page is full.
private def reportRounds (sqlite dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let registrations := dir / "runs.sqlite"
  let ledger := dir / "ledger.sqlite"
  discard <| SQLiteJobsetRunRegistry.openRegistry sqlite registrations
  let store ← ResourceReservedSQLite.openStore sqlite ledger "reports" #[⟨"cpu", 5⟩]
  discard <| SQLiteGrantProposalJournal.openJournal sqlite ledger "reports"
  DurableQueue.SQLiteIdentity.bind sqlite registrations ledger true
  let grant := fun (n : UInt64) => do
    let key : Key := ⟨n, 0⟩
    let work ← IO.ofExcept (ResourceReservation.Binding.encode ⟨s!"evaluation {n}", #[⟨"cpu", 1⟩]⟩)
    store.authority.reserve key
    let .grant (.recorded (.granted 0)) ← store.authority.grant key n ⟨9, none, work⟩
      | throw (IO.userError s!"could not grant evaluation {n}")
  let some lineage := store.authority.lineage | throw (IO.userError "missing reservation identity")
  let reopen := do
    let journal ← NamedEvaluationMaterialization.SQLite.openJournal sqlite ledger ⟨lineage, "policy".toUTF8⟩ 100
    let observe ← DurableQueue.SQLiteCursor.openReportSweep sqlite ledger lineage "policy".toUTF8
    return (journal, ← observe)
  let visit := fun (expected : UInt64) => do
    let (journal, cursor) ← reopen
    let (rows, token) ← journal.readRound 1 cursor.after
    let #[row] := rows | throw (IO.userError "expected one report grant")
    expect (row.call.key.request == expected)
      s!"expected report grant {expected}, got {row.call.key.request}"
    if expected == 1 then
      let before ← journal.position row
      let raw := if before.next == 0 then
        r#"{"attrPath":["a"],"drvPath":"a.drv","outputs":{"out":null}}"#
      else
        r#"{"attrPath":["b"],"drvPath":"b.drv","outputs":{"out":null}}"#
      let report ← IO.ofExcept (Hydra.Evaluator.IetsJournal.decodeReport raw.toUTF8)
      journal.accept row before #[⟨before.next, report⟩] (some ⟨2, .completed⟩)
      journal.append row before #[⟨before.next, report⟩] (some ⟨2, .completed⟩) ⟨.ok #[], pure #[]⟩
    let some token := token | throw (IO.userError "missing report cursor")
    expect (← cursor.advance token) "could not advance the report sweep"
    return row
  let (journal, stale) ← reopen
  for limit in [0, 33] do
    let .error _ ← (journal.readRound limit stale.after).toBaseIO
      | throw (IO.userError s!"accepted report page size {limit} on an empty ledger")
  let (#[], none) ← journal.readRound 1 stale.after
    | throw (IO.userError "empty ledger moved the report sweep")
  grant 1
  grant 2
  let (#[preview], some token) ← journal.readRound 1 stale.after
    | throw (IO.userError "missing initial report page")
  expect (preview.call.key.request == 1) "the report sweep started out of order"
  let first ← visit 1
  grant 3
  discard <| visit 2
  expect (!(← stale.advance token)) "a stale reader advanced the report sweep"
  let ⟨1, some ⟨2, .completed⟩⟩ ← journal.position first
    | throw (IO.userError "lost the first report or terminal marker")
  grant 4
  discard <| visit 1
  expect ((← journal.position first).next == 2) "the deferred report did not resume"
  discard <| visit 2
  discard <| visit 3
  let last ← visit 4
  -- Another reader finishes the last grant before this round reaches it.
  discard <| visit 2
  discard <| visit 3
  journal.finishUnselected last
  grant 5
  reportReadback sqlite ledger registrations lineage (← visit 2)

-- Every fresh process visits held calls, but an omitted route leaves the
-- charge intact. Keep adding higher requests to both ranges before each
-- wake. Waiting for an empty suffix misses the first grant throughout this trace.
private def heldRounds (scheduler : String) (sqlite dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let ledger := dir / "ledger.sqlite"
  let file := dir / "queue.json"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 12⟩]
  let endpoint := Json.mkObj [("claimant", toJson "8"), ("host", toJson "127.0.0.1"), ("port", toJson 1)]
  let configure := fun (batch : Nat) => IO.FS.writeFile file (Json.mkObj [
    ("sqlite", toJson sqlite), ("ledger", toJson ledger), ("registrations", toJson (dir / "runs.sqlite")),
    ("pool", toJson "held"), ("resourceLimits", toJson limits), ("evaluationScopes", toJson #["ci"]),
    ("evaluationBatch", toJson batch), ("realizationBatch", toJson batch),
    ("evaluators", toJson #[endpoint.setObjVal! "authority" (toJson "other")]),
    ("realizationWorkers", toJson #[endpoint])]).compress
  configure 1
  invoke scheduler file
  let store ← ResourceReservedSQLite.openStore sqlite ledger "held" limits
  let grant := fun (n : UInt64) => do
    let profile : Hydra.Evaluator.Profiles.Profile := { key := "ci", source := "jobs.nix" }
    let eval ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create ⟨n, 0⟩ "missing" "ci"
      (profile.binding "evaluator") ⟨Array.replicate 32 n.toUInt8⟩)
    let build ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
      { profile := "ci", derivationPath := s!"/nix/store/job-{n}.drv", outputName := "out" })
    for (request, payload) in [(n, eval.encode), (DurableQueue.firstRealization + n, build)] do
      let key : Key := ⟨request, 0⟩
      let work ← IO.ofExcept (ResourceReservation.Binding.encode ⟨payload, #[⟨"cpu", 1⟩]⟩)
      store.authority.reserve key
      let .grant (.recorded (.granted 0)) ← store.authority.grant key n ⟨9, none, work⟩
        | throw (IO.userError s!"missing held grant {request}")
  let visit := fun (expected : List UInt64) => do
    for (kind, offset, reason) in [
        ("evaluation", 0, "the granted evaluator authority has no configured route"),
        ("realization", DurableQueue.firstRealization, "no route for this realization claimant")] do
      let result ← IO.Process.output {cmd := scheduler, args := #[s!"execute-{kind}s", file.toString, "--once"]}
      let label := s!"hydra-scheduler: held {kind} "
      let visited := (result.stderr.splitOn "\n").filter (·.startsWith label)
      let wanted := expected.map fun n => s!"{label}{offset + n}:0:{n}: {reason}"
      expect (result.exitCode != 0 && visited == wanted) s!"expected {wanted}, got {result.stderr}"
  grant 9
  grant 10
  visit [9]
  grant 11
  visit [10]
  configure 2
  grant 12
  visit [9, 10]
  grant 13
  visit [11, 12]
  grant 14
  visit [9, 10]
  let #[⟨"cpu", 12, 12⟩] ← store.capacity | throw (IO.userError "a failed visit released capacity")

def main (args : List String) : IO Unit := do
  let [scheduler, sqlite, guard, dir] := args
    | throw (IO.userError "expected scheduler, SQLite, guarded SQLite and scratch directory")
  let dir := System.FilePath.mk dir
  heldRounds scheduler sqlite (dir / "held")
  scopeTurns sqlite (dir / "scopes")
  reportRounds sqlite (dir / "reports")
  openPages sqlite (dir / "open-pages")
  openPages sqlite (dir / "replaced") false true
  openPages sqlite (dir / "early-marker") false true true
  jointPages sqlite (dir / "joint")
  jointPages sqlite (dir / "joint-missing") true
  openPages sqlite (dir / "rollback") true
  appendWhileDeferred scheduler (System.FilePath.mk sqlite) (System.FilePath.mk guard) (dir / "append")
  for aligned in [false, true] do
    returningSlot scheduler sqlite guard (dir / (if aligned then "aligned" else "missed")) aligned
    mixedRetry scheduler sqlite guard (dir / (if aligned then "early" else "late")) aligned
  paging scheduler (System.FilePath.mk sqlite) (System.FilePath.mk guard) (dir / "paging")
  mixedWindow
  wirePrefix scheduler (System.FilePath.mk sqlite) (System.FilePath.mk guard) (dir / "wire")
  IO.println "bounded held, report and registration rounds, deferred revisit, returning slot, legacy resume, exact proposal and wire prefix passed"
