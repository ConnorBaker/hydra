module

import HydraCompletionPostgres.Store
import HydraSqlPostgres.Transaction
import HydraCompletionSQLite.Store
import HydraEvaluationPostgres.Journal
import HydraSqlPostgres.Service
public import HydraCompletionPostgresLaws.Store
public import HydraCompletionSQLiteLaws.Store

namespace HydraCompletionHistoryTest

open Hydra.Completion

-- Both fields in this key exceed a database's signed 64-bit range.
private def completed : Key := ⟨18446744073709551615, 18446744073709551615⟩
-- Changing a single high bit must produce a different request or generation.
private def otherGeneration : Key := { completed with generation := 9223372036854775807 }
private def unrelated : Key := { completed with request := 9223372036854775807 }
private def contested : Key := ⟨0, 0⟩
private def assignmentFirst : Key := ⟨0, 1⟩
private def resolutionFirst : Key := ⟨0, 2⟩

private def expect [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def waitForReply (marker gate : System.FilePath) (reply : String) : IO Unit := do
  -- Signal after commit. The VM kills this process while its reply is blocked.
  IO.FS.writeFile marker "committed\n"
  IO.FS.withFile gate .read fun handle => do
    unless (← handle.getLine).isEmpty do
      IO.println reply

private def prepare (store : Store) (marker gate : System.FilePath) : IO Unit := do
  expect "fresh history" (← store.read completed) .unknown
  expect "resolution before reserve" (← store.resolve completed .failed) .unknown
  expect "missing request remains unknown" (← store.read completed) .unknown
  store.reserve completed
  store.reserve completed
  expect "repeat reserve" (← store.read completed) .pending
  store.reserve otherGeneration
  expect "initial terminal decision" (← store.resolve completed .succeeded) .committed
  waitForReply marker gate "completion returned to caller"

private def checkConcurrentResolution (store : Store) : IO Unit := do
  store.reserve contested
  let start ← IO.Promise.new (α := Unit)
  let run := fun (outcome : Outcome) => do
    IO.wait start.result!
    store.resolve contested outcome
  let left ← IO.asTask (prio := .dedicated) (run .failed)
  let right ← IO.asTask (prio := .dedicated) (run .cancelled)
  start.resolve ()
  let leftResult ← MonadExcept.ofExcept (← IO.wait left)
  let rightResult ← MonadExcept.ofExcept (← IO.wait right)
  let winner ← match leftResult, rightResult with
    | .committed, .conflict => pure Outcome.failed
    | .conflict, .committed => pure Outcome.cancelled
    | _, _ =>
      throw (IO.userError s!"expected one commit and one conflict, got {repr (leftResult, rightResult)}")
  expect "concurrent decision matches the winning resolve" (← store.read contested) (.terminal winner)

private def checkExposed (store : Store) : IO Unit := do
  expect "read unacknowledged terminal commit" (← store.read completed) (.terminal .succeeded)
  expect "other generation remains pending" (← store.read otherGeneration) .pending
  expect "unrelated request remains unknown" (← store.read unrelated) .unknown
  expect "fresh contest key remains unknown" (← store.read contested) .unknown

private def recover (store : Store) : IO Unit := do
  checkExposed store
  expect "same terminal retry" (← store.resolve completed .succeeded) .alreadyCommitted
  expect "different terminal retry" (← store.resolve completed .failed) .conflict
  store.reserve completed
  checkExposed store
  checkConcurrentResolution store

private def initializeGuarded (store : GuardedStore) : IO Unit := do
  expect "guarded history starts independently" (← store.read completed) .unknown
  expect "unknown generation cannot grant authority" (← store.assign completed none) none
  expect "unknown generation cannot resolve" (← store.resolve completed 0 .failed) .unknown
  store.reserve completed
  expect "pending without an assignment cannot resolve" (← store.resolve completed 0 .failed) .stale
  expect "grant first assignment" (← store.assign completed none) (some 0)
  expect "assignment preserves pending observation" (← store.read completed) .pending
  store.reserve otherGeneration
  expect "another generation has its own first assignment"
    (← store.assign otherGeneration none) (some 0)
  for key in [assignmentFirst, resolutionFirst] do
    store.reserve key
    expect "give each race a current assignment" (← store.assign key none) (some 0)

private def contendForReplacement (store : GuardedStore) (key : Key) : IO Unit := do
  match ← store.assign key (some 0) with
  | some 1 => IO.println "granted"
  | none => IO.println "refused"
  | some assignment => throw (IO.userError s!"unexpected replacement assignment {assignment}")

private def contendForResolution (store : GuardedStore) (key : Key) : IO Unit := do
  match ← store.resolve key 0 .succeeded with
  | .committed => IO.println "committed"
  | .stale => IO.println "stale"
  | result => throw (IO.userError s!"unexpected concurrent resolution {repr result}")

private def checkRaceHistory (store : GuardedStore) : IO Unit := do
  expect "losing resolution leaves the reassigned row pending" (← store.read assignmentFirst) .pending
  expect "replacement can commit" (← store.resolve assignmentFirst 1 .failed) .committed
  expect "winning resolution fixes the terminal outcome"
    (← store.read resolutionFirst) (.terminal .succeeded)
  expect "winning resolution retains authority for its receipt"
    (← store.resolve resolutionFirst 0 .succeeded) .alreadyCommitted
  expect "refused replacement has no authority"
    (← store.resolve resolutionFirst 1 .succeeded) .stale

private def raceKey : String → IO Key
  | "1" => pure assignmentFirst
  | "2" => pure resolutionFirst
  | _ => throw (IO.userError "expected the generation of a guarded race")

private def checkStalePredecessor (store : GuardedStore) : IO Unit := do
  expect "old controller cannot make a first commitment" (← store.resolve completed 0 .failed) .stale
  expect "stale proposal leaves no terminal decision" (← store.read completed) .pending

private def commitReplacement (store : GuardedStore) : IO Unit := do
  expect "replacement assignment can commit" (← store.resolve completed 1 .failed) .committed

private def recoverGuarded (store : GuardedStore) : IO Unit := do
  expect "read winner's committed decision" (← store.read completed) (.terminal .failed)
  expect "exact winning proposal can recover its receipt"
    (← store.resolve completed 1 .failed) .alreadyCommitted
  expect "same assignment cannot change the decision"
    (← store.resolve completed 1 .succeeded) .conflict
  expect "stale assignment with the same outcome receives no receipt"
    (← store.resolve completed 0 .failed) .stale
  expect "terminal generation cannot grant new authority"
    (← store.assign completed (some 1)) none
  expect "other generation stays pending" (← store.read otherGeneration) .pending
  expect "replacement assignment cannot resolve another generation"
    (← store.resolve otherGeneration 1 .succeeded) .stale
  expect "other generation keeps its own authority"
    (← store.resolve otherGeneration 0 .succeeded) .committed
  expect "other generation's decision cannot replace the winner's"
    (← store.read completed) (.terminal .failed)

private abbrev GrantModel := GrantRecovery.State UInt64 UInt64 String
private abbrev GrantRequest := GrantRecovery.Request UInt64 String

private def refusedOperation : UInt64 := 18446744073709551614
private def originalOperation : UInt64 := 18446744073709551615
private def originalRequest : GrantRequest :=
  ⟨18446744073709551615, none, ("source:'café':\n".push (Char.ofNat 0)) ++ "end"⟩

private def replacement : Bool → UInt64 × GrantRequest
  | true => (1, ⟨9223372036854775808, some 0, "left: résumé"⟩)
  | false => (2, ⟨4, some 0, "right: build\n"⟩)

private def initialGrantModel : GrantModel :=
  let denied := (GrantRecovery.State.empty.grant completed refusedOperation originalRequest).2
  ((denied.reserve completed).grant completed originalOperation originalRequest).2

private def observeDispatch (label : String) (store : RecoverableStore) (model : GrantModel)
    (key : Key) : IO Unit := do
  let actual ← store.dispatch key
  let expected := model.pendingDispatch key
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def compareGrant (label : String) (store : RecoverableStore) (model : GrantModel)
    (key : Key) (operation : UInt64) (request : GrantRequest) : IO GrantModel := do
  let (receipt, next) := model.grant key operation request
  expect label (← store.grant key operation request) receipt
  return next

private def prepareRecoverable (store : RecoverableStore) (marker gate : System.FilePath) : IO Unit := do
  expect "fresh recoverable generation" (← store.read completed) .unknown
  expect "unknown generation cannot resolve" (← store.resolve completed originalRequest.claimant 0 .failed) .unknown
  let denied ← compareGrant "pre-reservation refusal" store GrantRecovery.State.empty completed
    refusedOperation originalRequest
  expect "recording a refusal does not reserve" (← store.read completed) .unknown
  store.reserve completed
  let reserved := denied.reserve completed
  let reserved ← compareGrant "pre-reservation refusal still holds when the expectation would match"
    store reserved completed refusedOperation originalRequest
  observeDispatch "rejected or unassigned generation has no dispatch" store reserved completed
  discard <| compareGrant "first successful grant" store reserved completed originalOperation originalRequest
  waitForReply marker gate "grant returned to caller"

private def reopenRecoverable (store : RecoverableStore) : IO Unit := do
  let model := initialGrantModel
  -- A fresh process must recover the original bytes and assignment without replaying the grant.
  observeDispatch "dispatch available before grant retry" store model completed
  expect "grant leaves the generation pending" (← store.read completed) .pending
  expect "unrelated request remains unknown" (← store.read unrelated) .unknown
  discard <| compareGrant "recover original grant receipt" store model completed originalOperation originalRequest
  discard <| compareGrant "recover pre-reservation refusal" store model completed refusedOperation originalRequest
  discard <| compareGrant "same operation refuses different descriptor" store model completed originalOperation
    { originalRequest with descriptor := originalRequest.descriptor ++ ":changed" }
  discard <| compareGrant "same operation refuses different expectation" store model completed originalOperation
    { originalRequest with expected := some 18446744073709551616 }
  discard <| compareGrant "different claimant cannot recover a grant receipt" store model completed originalOperation
    { originalRequest with claimant := 0 }
  observeDispatch "replays leave the original dispatch unchanged" store model completed

private def contendRecoverable (store : RecoverableStore) (left : Bool) : IO GrantRecovery.Result := do
  let (operation, request) := replacement left
  store.grant completed operation request

private def queuedContender (store : RecoverableStore) (left : Bool) : IO Unit := do
  match ← contendRecoverable store left with
  | .recorded (.granted 1) => IO.println "granted"
  | .recorded .rejected => IO.println "refused"
  | result => throw (IO.userError s!"unexpected concurrent grant {repr result}")

private def concurrentContenders (store : RecoverableStore) : IO Unit := do
  let start ← IO.Promise.new (α := Unit)
  let run := fun left => do
    IO.wait start.result!
    contendRecoverable store left
  let left ← IO.asTask (prio := .dedicated) (run true)
  let right ← IO.asTask (prio := .dedicated) (run false)
  start.resolve ()
  let leftResult ← MonadExcept.ofExcept (← IO.wait left)
  let rightResult ← MonadExcept.ofExcept (← IO.wait right)
  match leftResult, rightResult with
  | .recorded (.granted 1), .recorded .rejected => IO.println "left"
  | .recorded .rejected, .recorded (.granted 1) => IO.println "right"
  | _, _ => throw (IO.userError s!"expected one grant and one refusal, got {repr (leftResult, rightResult)}")

private def compareResolution (label : String) (store : RecoverableStore) (model : GrantModel)
    (key : Key) (claimant : UInt64) (assignment : Authorized.Assignment) (outcome : Outcome) :
    IO GrantModel := do
  let (receipt, next) := model.resolve key claimant assignment outcome
  expect label (← store.resolve key claimant assignment outcome) receipt
  return next

private def finishRecoverable (store : RecoverableStore) (leftWon : Bool) : IO Unit := do
  let (winner, winningRequest) := replacement leftWon
  let (loser, losingRequest) := replacement (!leftWon)
  let afterWinner := (initialGrantModel.grant completed winner winningRequest).2
  let model := (afterWinner.grant completed loser losingRequest).2
  observeDispatch "durable winner agrees with a legal order of concurrent grants" store model completed
  discard <| compareGrant "winner's replay returns its assignment" store model completed winner winningRequest
  discard <| compareGrant "loser's replay keeps its refusal" store model completed loser losingRequest
  discard <| compareGrant "changing a refused operation cannot claim newly matching authority"
    store model completed loser { losingRequest with expected := some 1 }
  discard <| compareGrant "original grant remains replayable after takeover"
    store model completed originalOperation originalRequest
  discard <| compareResolution "historical claimant with historical assignment is stale"
    store model completed originalRequest.claimant 0 .succeeded
  discard <| compareResolution "wrong claimant with current assignment is stale"
    store model completed originalRequest.claimant 1 .succeeded
  discard <| compareResolution "current claimant with historical assignment is stale"
    store model completed winningRequest.claimant 0 .succeeded
  expect "stale resolutions leave the generation pending" (← store.read completed) .pending
  observeDispatch "historical replays cannot restore the old dispatch" store model completed
  let model ← compareResolution "the new assignment can resolve"
    store model completed winningRequest.claimant 1 .succeeded
  observeDispatch "terminal generation has no dispatch" store model completed
  discard <| compareResolution "terminal outcome replay is stable"
    store model completed winningRequest.claimant 1 .succeeded
  discard <| compareResolution "terminal decision cannot change"
    store model completed winningRequest.claimant 1 .failed
  discard <| compareResolution "superseded claimant cannot replay the winner's outcome"
    store model completed originalRequest.claimant 1 .succeeded
  discard <| compareGrant "historical assignment can still recover its grant receipt"
    store model completed originalOperation originalRequest
  discard <| compareGrant "terminal generation refuses a fresh operation"
    store model completed 3 { winningRequest with expected := some 1 }
  expect "another generation starts independently" (← store.read otherGeneration) .unknown
  store.reserve otherGeneration
  let model ← compareGrant "operation identity can be reused in a different generation"
    store (model.reserve otherGeneration) otherGeneration originalOperation
    { originalRequest with descriptor := "different generation" }
  observeDispatch "different generation retains its own descriptor" store model otherGeneration
  store.reserve completed
  expect "terminal result survives reserve and unrelated grant" (← store.read completed) (.terminal .succeeded)
  observeDispatch "terminal authority remains ineligible for dispatch" store model completed

private def recoverableSide : String → IO Bool
  | "left" => pure true
  | "right" => pure false
  | _ => throw (IO.userError "expected the left or right contender")

private def runRecoverable (store : RecoverableStore) : List String → IO Unit
  | ["prepare", marker, gate] => prepareRecoverable store ⟨marker⟩ ⟨gate⟩
  | ["reopen"] => reopenRecoverable store
  | ["contend", side] => do queuedContender store (← recoverableSide side)
  | ["race"] => concurrentContenders store
  | ["finish", side] => do finishRecoverable store (← recoverableSide side)
  | _ => throw (IO.userError "expected a recoverable completion test phase")

private def discoveryRequest : UInt64 := 18446744073709551615
private def reassigned : Key := ⟨discoveryRequest, 18446744073709551615⟩
private def secondGeneration : Key := ⟨discoveryRequest, 9223372036854775807⟩
private def terminal : Key := ⟨discoveryRequest, 0⟩
private def neverGranted : Key := ⟨discoveryRequest, 1⟩
private def outsideScope : Key := { reassigned with request := 9223372036854775807 }

private def takeoverOperation : UInt64 := 1
private def takeoverRequest : GrantRequest :=
  ⟨3, some 0, originalRequest.descriptor ++ ":replacement"⟩
private def secondRequest : GrantRequest := ⟨5, none, "second generation\n"⟩

private def prepareDiscovery (store : RecoverableStore) (marker gate : System.FilePath) : IO Unit := do
  for key in [reassigned, secondGeneration, terminal, neverGranted, outsideScope] do
    store.reserve key
  for key in [reassigned, terminal, outsideScope] do
    expect "initial discovery fixture grant" (← store.grant key originalOperation originalRequest)
      (.recorded (.granted 0))
  expect "replacement grant is committed" (← store.grant reassigned takeoverOperation takeoverRequest)
    (.recorded (.granted 1))
  expect "one operation can grant authority in another generation"
    (← store.grant secondGeneration takeoverOperation secondRequest) (.recorded (.granted 0))
  expect "a granted generation is resolved before recovery"
    (← store.resolve terminal originalRequest.claimant 0 .succeeded) .committed
  waitForReply marker gate "grant discovery fixture ready"

private abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 String

private def expectDiscovered (store : RecoverableStore) (discovery : DispatchDiscovery)
    (expected : Array (Key × Dispatch)) : IO Unit := do
  let keys ← discovery.observe
  -- Each required key must occur once. The adapters can choose their observation order.
  expect "discovered key count" keys.size expected.size
  let dispatches ← keys.mapM fun key => do pure (key, ← store.dispatch key)
  for (key, dispatch) in expected do
    let some (_, actual) := dispatches.find? (fun entry => entry.1 == key)
      | throw (IO.userError s!"missing discovered key {repr key}")
    unless actual = some dispatch do
      throw (IO.userError s!"dispatch for {repr key}: expected {repr dispatch}, got {repr actual}")

private def reopenDiscovery (store : RecoverableStore)
    (openDiscovery : Option UInt64 → IO DispatchDiscovery) : IO Unit := do
  let expectedInRequest : Array (Key × Dispatch) := #[
    (reassigned, ⟨takeoverOperation, takeoverRequest.claimant, 1, takeoverRequest.descriptor⟩),
    (secondGeneration, ⟨takeoverOperation, secondRequest.claimant, 0, secondRequest.descriptor⟩)]
  let outside : Key × Dispatch :=
    (outsideScope, ⟨originalOperation, originalRequest.claimant, 0, originalRequest.descriptor⟩)
  -- Observe the whole ledger, then scope by request without supplying any generation keys.
  expectDiscovered store (← openDiscovery none) (expectedInRequest.push outside)
  let discovery ← openDiscovery (some discoveryRequest)
  expectDiscovered store discovery expectedInRequest
  expect "superseded operation still has a historical receipt"
    (← store.grant reassigned originalOperation originalRequest) (.recorded (.granted 0))
  expectDiscovered store discovery expectedInRequest

private def resumeDiscovery (store : RecoverableStore)
    (openDiscovery : Option UInt64 → IO DispatchDiscovery) : IO Unit := do
  reopenDiscovery store openDiscovery
  expect "the first terminal decision survives writer failure" (← store.read terminal) (.terminal .succeeded)
  expect "the first terminal decision can be replayed"
    (← store.resolve terminal originalRequest.claimant 0 .succeeded) .alreadyCommitted
  let (operation, request) := replacement false
  let request := { request with expected := some 1 }
  expect "the new writer can replace the replicated assignment"
    (← store.grant reassigned operation request) (.recorded (.granted 2))
  expect "the new writer accepts resolution from the new assignment"
    (← store.resolve reassigned request.claimant 2 .failed) .committed
  expect "the new writer records the terminal decision" (← store.read reassigned) (.terminal .failed)

private def runDiscovery (store : RecoverableStore)
    (openDiscovery : Option UInt64 → IO DispatchDiscovery) : List String → IO Unit
  | ["prepare", marker, gate] => prepareDiscovery store ⟨marker⟩ ⟨gate⟩
  | ["reopen"] => reopenDiscovery store openDiscovery
  | ["resume"] => resumeDiscovery store openDiscovery
  | _ => throw (IO.userError "expected a dispatch discovery test phase")

open Hydra.Evaluator in
private def reportAttempt : Journal.Attempt := ⟨18446744073709551615, 9223372036854775808⟩

open Hydra.Evaluator in
private def sealedAttempt : Journal.Attempt := { reportAttempt with number := 9223372036854775809 }

private def reportSource := "source: café".toUTF8
private def sealedSource := "source: sealed branch".toUTF8
private def firstReport : ByteArray := ⟨#[0, 127, 255]⟩
private def secondReport : ByteArray := ⟨#[255, 13, 10]⟩

open Hydra.Evaluator in
private def promotedSeal : Journal.Terminal ByteArray := ⟨1, ⟨#[109, 0, 255]⟩⟩

open Hydra.Evaluator in
private def withJournalSession {α : Type} (executable : System.FilePath) (sealing : Bool)
    (act : Hydra.Sql.Session → IO α) : IO α := IO.FS.withTempDir fun dir => do
  let host ← IO.getEnv "PGHOST" >>= fun
    | some h => pure h | none => throw (IO.userError "missing PGHOST")
  let port := (← IO.getEnv "PGPORT").getD "5432"
  let db ← IO.getEnv "PGDATABASE" >>= fun
    | some d => pure d | none => throw (IO.userError "missing PGDATABASE")
  let user ← IO.getEnv "PGUSER" >>= fun
    | some u => pure u | none => throw (IO.userError "missing PGUSER")
  let services := (← IO.FS.realPath dir) / "services.conf"
  -- The native client deliberately ignores ambient PGAPPNAME. Identify only
  -- the seal writer in the explicit profile observed by the SyncRep test.
  let label := if sealing then "application_name=hydra-failover-seal\n" else ""
  IO.FS.writeFile services s!"[journal]\nhost={host}\nport={port}\ndbname={db}\nuser={user}\n{label}"
  try
    act (⟨executable, services, "journal"⟩ : Hydra.Sql.Postgres.Service).session
  finally
    Hydra.Sql.Postgres.closePool

open Hydra.Evaluator in
private def prepareReportJournal (executable : System.FilePath) : IO Unit :=
  withJournalSession executable false fun session => do
    let journal ← PostgresJournal.openSession session
    expect "bind evaluation source on first writer" (← journal.begin reportAttempt reportSource) .created
    expect "commit the first report on first writer" (← journal.append reportAttempt 0 firstReport) .appended
    expect "bind a separate attempt to seal on the first writer"
      (← journal.begin sealedAttempt sealedSource) .created
    expect "commit the report for the attempt to seal"
      (← journal.append sealedAttempt 0 secondReport) .appended
    IO.println "evaluator journal fixture ready"

open Hydra.Evaluator in
private def sealBeforePromotion (executable ready gate : System.FilePath) : IO Unit :=
  withJournalSession executable true fun session => do
    let journal ← PostgresJournal.openSession session
    expect "seal writer label" (← session.withWrite fun tx => tx.queryScalar "SHOW application_name")
      "hydra-failover-seal"
    IO.FS.writeFile ready "ready to seal\n"
    IO.FS.withFile gate .read fun signal => do
      expect "release the tagged seal transaction" (← signal.getLine) "seal\n"
    expect "seal the prepared attempt" (← journal.seal sealedAttempt promotedSeal) .sealed
    IO.println "evaluator journal seal acknowledged"

open Hydra.Evaluator in
private def expectReportPage (reader : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (source : ByteArray)
    (start limit : Nat) (reports : Array (Nat × Array UInt8))
    (terminal : Option (Nat × Array UInt8)) : IO Unit := do
  let .page page ← reader.readPage attempt start limit
    | throw (IO.userError s!"expected an evaluation journal page at ordinal {start}")
  expect "evaluation attempt binding" page.attempt attempt
  expect "evaluation source binding" page.source.data source.data
  expect "evaluation page start" page.start start
  expect "evaluation report ordinals and bytes" (page.reports.map fun report => (report.ordinal, report.report.data))
    reports
  expect "evaluation terminal marker" (page.terminal.map fun marker => (marker.reportCount, marker.outcome.data))
    terminal

open Hydra.Evaluator in
private def resumeReportJournal (executable : System.FilePath) : IO Unit :=
  withJournalSession executable false fun session => do
    let reader := PostgresJournal.readerSession session
    expectReportPage reader reportAttempt reportSource 0 2 #[(0, firstReport.data)] none
    let expectedSeal := some (promotedSeal.reportCount, promotedSeal.outcome.data)
    expectReportPage reader sealedAttempt sealedSource 0 2 #[(0, secondReport.data)] expectedSeal
    expectReportPage reader sealedAttempt sealedSource 1 2 #[] expectedSeal
    let journal ← PostgresJournal.openSession session
    expect "retry the acknowledged seal" (← journal.seal sealedAttempt promotedSeal) .replayed
    expect "a different outcome cannot replace the promoted seal"
      (← journal.seal sealedAttempt { promotedSeal with outcome := "different".toUTF8 }) .conflict
    expect "a sealed attempt cannot acquire a new report"
      (← journal.append sealedAttempt 1 firstReport) .closed
    expect "replay the original evaluation source binding" (← journal.begin reportAttempt reportSource) .replayed
    expect "reject a changed source binding" (← journal.begin reportAttempt "different source".toUTF8) .conflict
    expect "replay the original report" (← journal.append reportAttempt 0 firstReport) .replayed
    expect "reject changes to the original report" (← journal.append reportAttempt 0 secondReport) .conflict
    expect "append the next report on the promoted writer" (← journal.append reportAttempt 1 secondReport) .appended
    let marker : Journal.Terminal ByteArray := ⟨2, "complete".toUTF8⟩
    expect "seal on the promoted writer" (← journal.seal reportAttempt marker) .sealed
    expectReportPage reader reportAttempt reportSource 0 2 #[(0, firstReport.data), (1, secondReport.data)]
      (some (2, marker.outcome.data))

private def pgTx (executable : System.FilePath) : Hydra.Sql.Postgres.Transaction :=
  Hydra.Sql.Postgres.transactionOn { cmd := executable.toString }

public def run : List String → IO Unit
  | ["prepare", "postgres", executable, marker, gate] => do
    prepare (← Postgres.openStoreWith (pgTx ⟨executable⟩ · false)) ⟨marker⟩ ⟨gate⟩
  | ["prepare", "sqlite", executable, database, marker, gate] => do
    prepare (← SQLite.openStore ⟨executable⟩ ⟨database⟩) ⟨marker⟩ ⟨gate⟩
  | ["observe", "postgres", executable] => do
    checkExposed (← Postgres.openStoreWith (pgTx ⟨executable⟩ · false))
  | ["recover", "postgres", executable] => do
    recover (← Postgres.openStoreWith (pgTx ⟨executable⟩ · false))
  | ["recover", "sqlite", executable, database] => do
    recover (← SQLite.openStore ⟨executable⟩ ⟨database⟩)
  | ["guarded-initialize", executable] => do
    initializeGuarded (← Postgres.openGuardedWith (pgTx ⟨executable⟩))
  | ["guarded-contend", executable] => do
    contendForReplacement (← Postgres.openGuardedWith (pgTx ⟨executable⟩)) completed
  | ["guarded-race-assign", executable, generation] => do
    contendForReplacement (← Postgres.openGuardedWith (pgTx ⟨executable⟩)) (← raceKey generation)
  | ["guarded-race-resolve", executable, generation] => do
    contendForResolution (← Postgres.openGuardedWith (pgTx ⟨executable⟩)) (← raceKey generation)
  | ["guarded-race-recover", executable] => do
    checkRaceHistory (← Postgres.openGuardedWith (pgTx ⟨executable⟩))
  | ["guarded-stale", executable] => do
    checkStalePredecessor (← Postgres.openGuardedWith (pgTx ⟨executable⟩))
  | ["guarded-commit", executable] => do
    commitReplacement (← Postgres.openGuardedWith (pgTx ⟨executable⟩))
  | ["guarded-recover", executable] => do
    recoverGuarded (← Postgres.openGuardedWith (pgTx ⟨executable⟩))
  | "recoverable" :: "postgres" :: executable :: command => do
    runRecoverable (← Postgres.openRecoverableWith (pgTx ⟨executable⟩)) command
  | "recoverable" :: "sqlite" :: executable :: database :: command => do
    runRecoverable (← SQLite.openRecoverableStore ⟨executable⟩ ⟨database⟩) command
  | "discovery" :: "postgres" :: executable :: command => do
    runDiscovery (← Postgres.openRecoverableWith (pgTx ⟨executable⟩))
      (Postgres.openDispatchDiscoveryWith (pgTx ⟨executable⟩)) command
  | "discovery" :: "sqlite" :: executable :: database :: command => do
    runDiscovery (← SQLite.openRecoverableStore ⟨executable⟩ ⟨database⟩)
      (SQLite.openDispatchDiscovery ⟨executable⟩ ⟨database⟩) command
  | ["report-journal", "postgres", executable, "prepare"] => prepareReportJournal ⟨executable⟩
  | ["report-journal", "postgres", executable, "seal", ready, gate] =>
    sealBeforePromotion ⟨executable⟩ ⟨ready⟩ ⟨gate⟩
  | ["report-journal", "postgres", executable, "resume"] => resumeReportJournal ⟨executable⟩
  | _ =>
    throw (IO.userError "expected a completion history or evaluator journal test command")

end HydraCompletionHistoryTest
