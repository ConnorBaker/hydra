import Grpc
import Hydra.Completion.SQLite
import Hydra.Completion.Sql
import Hydra.Evaluator.Capture
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Iets
import Hydra.Evaluator.IetsJournal
import Hydra.Evaluator.Remote
import Hydra.Evaluator.SQLiteJournal

namespace HydraEvaluatorJournalTest

open Hydra.Completion
open Hydra.Evaluator

private abbrev BytesJournal := Journal.Store ByteArray ByteArray ByteArray
private abbrev Reader := Journal.Reader ByteArray ByteArray ByteArray
private abbrev Cursor := Remote.Cursor ByteArray ByteArray ByteArray

private def attempt : Journal.Attempt := ⟨18446744073709551615, 1⟩
private def otherAttempt : Journal.Attempt := ⟨attempt.invocation, 2⟩
private def ietsAttempt : Journal.Attempt := ⟨attempt.invocation, 3⟩
private def source := "workspace A".toUTF8
private def otherSource := "workspace B".toUTF8
private def ietsSource := "pinned Iets fixture jobset".toUTF8
private def firstReport :=
  "{\"attrPath\":[\"ready\"],\"drvPath\":\"/nix/store/ready.drv\",\"outputs\":{\"out\":null}}"
private def secondReport :=
  "{\"attrPath\":[\"late\"],\"error\":\"another job failed\",\"fatal\":false}"
private def lateFailure := "evaluator failed after publishing its reports"

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def parseReport (raw : String) : IO (Iets.Report × String) := do
  let parsed ← IO.ofExcept ((Iets.parseLine raw).mapError IO.userError)
  return (parsed, raw)

private def signalAndWait (marker gate : System.FilePath) (expected : String) : IO Unit := do
  IO.FS.writeFile marker "committed\n"
  let parent ← IO.FS.Handle.mk gate .read
  require ((← parent.getLine) == expected) "fault gate received an unexpected acknowledgement"

-- Control a producer failure while using the Iets adapter's typed report parser.
private def producer (marker gate : System.FilePath) : Backend (Iets.Report × String) Iets.Job
    Iets.Diagnostic (Except Iets.RunError Unit) where
  interpret := fun (report, _) => (report.name, report.result)
  run := fun emit => do
    emit (← parseReport firstReport)
    signalAndWait marker gate "finish\n"
    emit (← parseReport secondReport)
    return .error (.commandFailed 7 lateFailure)

private def produce (journal : BytesJournal) (marker gate : System.FilePath) : IO Unit := do
  let .created ← journal.begin otherAttempt otherSource
    | throw (IO.userError "the other attempt was already present")
  let .appended ← journal.append otherAttempt 0 secondReport.toUTF8
    | throw (IO.userError "could not append the independent attempt's report")
  let .ok (.sealed 2 (.error (.commandFailed 7 diagnostic))) ← Capture.run journal attempt source
      (producer marker gate) IetsJournal.encodeReport IetsJournal.observeTerminal
    | throw (IO.userError "expected two committed reports followed by the mock producer's late failure")
  require (diagnostic == lateFailure) "the producer returned a different terminal diagnostic"

private def captureIets (journal : BytesJournal) (executable : String) (arguments : Array String) : IO Unit := do
  let .ok (.sealed 2 (.ok ())) ← IetsJournal.capture journal ietsAttempt ietsSource executable arguments
    | throw (IO.userError "the real Iets invocation did not commit its two reports and observed exit")
  pure ()

private def address (raw : String) : IO (String × UInt16) := do
  let [host, port] := raw.splitOn ":"
    | throw (IO.userError "expected a host and port")
  let some number := port.toNat?
    | throw (IO.userError "expected a decimal port")
  require (!host.isEmpty && number > 0 && number < 65536) "invalid host or port"
  return (host, number.toUInt16)

private def serve (journal : BytesJournal) (rawAddress : String) : IO Unit := do
  let (host, port) ← address rawAddress
  _root_.Grpc.Server.serveH2c (Hydra.Evaluator.Grpc.register .empty journal.reader) { host, port }

private def withReader (rawAddress : String) (action : Reader → IO Unit) : IO Unit := do
  let (host, port) ← address rawAddress
  let channel ← _root_.Grpc.Channel.connectH2c host port
  let reader : Reader := ⟨fun selected start limit => do
    match ← Hydra.Evaluator.Grpc.readPage channel selected start limit with
    | .ok result => return result
    | .error (.transport cause) => throw cause
    | .error (.status status) => throw (IO.userError s!"remote journal rejected the read: {status.message}")
    | .error (.invalidRequest message) | .error (.invalidReply message) => throw (IO.userError message)⟩
  try action reader finally channel.close

private def poll (reader : Reader) (cursor : Cursor) : IO (Remote.Progress ByteArray ByteArray ByteArray) := do
  match ← Remote.poll reader cursor 1 with
  | .ok result => return result
  | .error cause => throw (IO.userError s!"evaluation cursor rejected the page: {repr cause}")

private def checkFirstReport (reports : Array (Journal.ReportAt ByteArray)) : IO Iets.Job := do
  let #[{ ordinal := 0, report := raw }] := reports
    | throw (IO.userError "expected the original positive report at offset zero")
  require (raw.data == firstReport.toUTF8.data) "the first page changed the report bytes"
  let some line := String.fromUTF8? raw
    | throw (IO.userError "expected the original UTF-8 job report")
  let ({ name := ["ready"], result := .ok job }, _) ← parseReport line
    | throw (IO.userError "the first report did not contain the expected positive job")
  require (job.outputs == #[("out", none)]) "the selected output was not retained"
  return job

private def first (reader : Reader) : IO (Cursor × Iets.Job) := do
  let progress ← poll reader (.initial attempt source)
  let job ← checkFirstReport progress.reports
  require (progress.cursor.next == 1 && progress.cursor.outcome.isNone)
    "the first page did not preserve its open boundary"
  return (progress.cursor, job)

private def checkOpen (reader : Reader) (cursor : Cursor) : IO Unit := do
  let .page page ← reader.readPage attempt cursor.next 1
    | throw (IO.userError "the current offset must return a page")
  require (page.reports.isEmpty && page.terminal.isNone) "the producer should still have an open empty tail"
  let same ← poll reader cursor
  require (same.reports.isEmpty && same.cursor.next == cursor.next && same.cursor.outcome.isNone)
    "the empty tail advanced or sealed the controller's cursor"

private def checkBinding (reader : Reader) : IO Unit := do
  let .page separate ← reader.readPage otherAttempt 0 1
    | throw (IO.userError "expected an independent page for the other attempt")
  require (separate.attempt == otherAttempt && separate.source.data == otherSource.data)
    "the journal confused input bindings for two attempts"
  let .error .wrongSource ← Remote.poll reader (.initial otherAttempt source) 1
    | throw (IO.userError "the controller accepted an attempt bound to a different source")
  let misrouted : Reader := ⟨fun _ start limit => reader.readPage otherAttempt start limit⟩
  let .error .wrongAttempt ← Remote.poll misrouted (.initial attempt source) 1
    | throw (IO.userError "the controller accepted a page addressed to a different attempt")
  pure ()

private def grantKey : Key := ⟨attempt.invocation, attempt.number⟩
private def grantClaimant : UInt64 := 23

private def grantRequest (job : Iets.Job) : GrantRecovery.Request UInt64 String :=
  ⟨grantClaimant, none, job.drvPath ++ "^out"⟩

private def expectGrant (store : RecoverableStore) (job : Iets.Job) : IO Unit := do
  -- The operation ID is the report ordinal, scoped to this attempt's request generation.
  let .recorded (.granted 0) ← store.grant grantKey 0 (grantRequest job)
    | throw (IO.userError "the grant operation did not return the original assignment")
  pure ()

private def checkDispatch (store : RecoverableStore) (job : Iets.Job) : IO Unit := do
  let expected : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨0, grantClaimant, 0, (grantRequest job).descriptor⟩
  let actual ← store.dispatch grantKey
  unless actual = some expected do
    throw (IO.userError s!"expected the committed dispatch {repr expected}, got {repr actual}")

-- This fixture checkpoints one page. The SQLite row survives controller replacement.
private def cursorQuery (sqlite database : System.FilePath) (statement : String) : IO String :=
  Sql.run sqlite #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list", "-ifexists", "--",
    database.toString, "PRAGMA synchronous = EXTRA;\n" ++ statement] (rejectStderr := true)

private def initializeCursor (sqlite database : System.FilePath) : IO Unit := do
  discard <| cursorQuery sqlite database
    "CREATE TABLE fixture_evaluation_cursor (next INTEGER PRIMARY KEY CHECK (next = 1)) STRICT;"

private def readCursor (sqlite database : System.FilePath) : IO Nat := do
  let actual ← cursorQuery sqlite database "SELECT COALESCE((SELECT next FROM fixture_evaluation_cursor), 0);"
  let some next := actual.toNat? | throw (IO.userError s!"invalid durable cursor: {actual}")
  return next

private def acknowledge (sqlite database : System.FilePath) (cursor : Cursor) : IO Unit := do
  require (cursor.next == 1) "unexpected cursor at the fixture's durable acknowledgement"
  discard <| cursorQuery sqlite database "INSERT INTO fixture_evaluation_cursor VALUES (1);"

private def interrupt (reader : Reader) (sqlite database marker gate : System.FilePath) : IO Unit := do
  let store ← SQLite.openRecoverableStore sqlite database
  initializeCursor sqlite database
  let (cursor, job) ← first reader
  store.reserve grantKey
  expectGrant store job
  checkDispatch store job
  signalAndWait marker gate "acknowledge\n"
  acknowledge sqlite database cursor

private def resume (reader : Reader) (sqlite database : System.FilePath) : IO Unit := do
  require ((← readCursor sqlite database) == 0) "the interrupted controller advanced the cursor"
  let store ← SQLite.openRecoverableStore sqlite database
  let (cursor, job) ← first reader
  checkDispatch store job
  expectGrant store job
  checkDispatch store job
  checkOpen reader cursor
  checkBinding reader
  acknowledge sqlite database cursor

private def checkFailure (bytes : ByteArray) : IO Unit := do
  let .ok (.commandFailed 7 diagnostic) := IetsJournal.decodeTerminal bytes
    | throw (IO.userError "expected an explicit late evaluator exit with status 7")
  require (diagnostic == lateFailure) "the terminal observation did not keep the original diagnostic"

private def finish (reader : Reader) (sqlite database : System.FilePath) : IO Unit := do
  let saved ← readCursor sqlite database
  require (saved == 1) "the recovered cursor was not acknowledged"
  let .page resumed ← reader.readPage attempt saved 1
    | throw (IO.userError "the acknowledged offset did not return a page")
  let some { reportCount := 2, outcome := terminal } := resumed.terminal
    | throw (IO.userError "the terminal marker did not preserve the report bound")
  checkFailure terminal
  let #[{ ordinal := 1, report := raw }] := resumed.reports
    | throw (IO.userError "the acknowledged offset must start at the second report")
  require (raw.data == secondReport.toUTF8.data) "the second report bytes changed"
  let (received, job) ← first reader
  let complete ← poll reader received
  require (complete.cursor.next == 2 && complete.reports.size == 1)
    "the remote cursor did not consume the last report"
  let some outcome := complete.cursor.outcome
    | throw (IO.userError "the complete prefix did not retain its terminal observation")
  checkFailure outcome
  let .page closed ← reader.readPage attempt complete.cursor.next 1
    | throw (IO.userError "the closed offset did not return a page")
  require (closed.reports.isEmpty && closed.terminal.isSome) "the closed empty tail lost its terminal marker"
  checkDispatch (← SQLite.openRecoverableStore sqlite database) job

private def verifyIets (raw : Reader) : IO Unit := do
  let reader := IetsJournal.reader raw
  let .ok first ← Remote.poll reader (.initial ietsAttempt ietsSource) 1
    | throw (IO.userError "the first actual Iets page failed validation")
  require (first.reports.size == 1 && first.cursor.next == 1 && first.cursor.outcome.isNone)
    "a partial Iets page prematurely finished its cursor"
  let .ok last ← Remote.poll reader first.cursor 1
    | throw (IO.userError "the second actual Iets page failed validation")
  require (last.reports.size == 1 && last.cursor.next == 2 && last.cursor.outcome == some .completed)
    "the native gRPC endpoint did not return both Iets reports and the successful exit"
  let reports : Array Iets.Report := (first.reports ++ last.reports).map fun entry => entry.report.1
  let some (.ok job) := (reports.find? (fun report => report.name == ["ci", "job"])).map Iets.Report.result
    | throw (IO.userError "the Iets journal lost its discovered job")
  require (job.drvPath.endsWith ".drv" && job.outputs.any (fun (name, _) => name == "out"))
    "the Iets journal altered the job's derivation or output name"
  let some (.error diagnostic) := (reports.find? (fun report => report.name == ["ci", "rejected"])).map
      Iets.Report.result
    | throw (IO.userError "the Iets journal lost its per-job diagnostic")
  require (!diagnostic.fatal) "a per-job diagnostic incorrectly became an invocation failure"

def run : List String → IO Unit
  | ["serve", endpoint, sqlite, database] => do
    serve (← SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩) endpoint
  | ["produce", sqlite, database, marker, gate] => do
    produce (← SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩) ⟨marker⟩ ⟨gate⟩
  | ["interrupt", endpoint, sqlite, database, marker, gate] =>
    withReader endpoint fun reader => interrupt reader ⟨sqlite⟩ ⟨database⟩ ⟨marker⟩ ⟨gate⟩
  | ["resume", endpoint, sqlite, database] =>
    withReader endpoint fun reader => resume reader ⟨sqlite⟩ ⟨database⟩
  | ["finish", endpoint, sqlite, database] =>
    withReader endpoint fun reader => finish reader ⟨sqlite⟩ ⟨database⟩
  | "capture-iets" :: sqlite :: database :: executable :: arguments => do
    captureIets (← SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩) executable arguments.toArray
  | ["verify-iets", endpoint] => withReader endpoint verifyIets
  | _ => throw (IO.userError "expected serve, produce, interrupt, resume, finish, capture-iets, or verify-iets")

end HydraEvaluatorJournalTest

def main := HydraEvaluatorJournalTest.run
