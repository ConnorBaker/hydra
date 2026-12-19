import Grpc
import HydraNix.Direct
import HydraCompletionSql.Codec
import HydraCompletionSQLite.Store
import HydraQueue.ReportMaterialization
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationSQLite.Journal
import HydraCompletionSqlLaws.Codec
import HydraCompletionSQLiteLaws.Store

namespace HydraEvaluatorRegistrationTest

open Lean Hydra.Completion Hydra.Evaluator
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller
open Hydra.Realization.Registration (Intent)
open Hydra.Store.Nix (Client)

private abbrev RealizationIntent := Intent Journal.Attempt (List String) String ByteArray
private abbrev RealizationRegistry := Registry Journal.Attempt (List String) String ByteArray
private abbrev Event := Iets.Report × String
private abbrev Result := IetsJournal.TerminalOutcome
private abbrev Reader := Journal.Reader ByteArray Event Result
private abbrev State := ReportMaterialization.State ByteArray UInt64 String String

private def attempt : Journal.Attempt := ⟨18446744073709551615, 3⟩
private def boundSource := "pinned two-job Iets fixture with distinct output selections"

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def parse [FromJson α] (encoded : String) : IO α :=
  IO.ofExcept ((Json.parse encoded >>= fromJson?).mapError IO.userError)

private def render [ToJson α] (value : α) : String := (toJson value).compress

private def withReader (host rawPort : String) (action : Reader → IO Unit) : IO Unit := do
  let some port := rawPort.toNat? | throw (IO.userError "expected a decimal port")
  require (port > 0 && port < 65536) "expected a valid port"
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := { host, port := port.toUInt16 }
  let raw : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun selected start limit => do
    let reply ← Hydra.Evaluator.Grpc.readPage endpoint selected start limit
    IO.ofExcept (reply.mapError fun error => IO.userError error.message)⟩
  action (IetsJournal.reader raw)

private def capture (sqlite database ready : System.FilePath) (executable : String) (args : Array String) : IO Unit := do
  let stored ← Hydra.Evaluator.SQLiteJournal.openJournal sqlite database
  let observed := { stored with append := fun invocation ordinal report => do
    let receipt ← stored.append invocation ordinal report
    if ordinal == 1 && receipt == .appended then IO.FS.writeFile ready "committed\n"
    return receipt }
  let .ok (.sealed 3 (.ok ())) ← IetsJournal.capture observed attempt boundSource.toUTF8 executable args
    | throw (IO.userError "expected two real Iets jobs, one diagnostic, and a completed invocation")
  pure ()

private def expectOpen (reader : Reader) : IO Unit := do
  let .page tail ← reader.readPage attempt 2 1
    | throw (IO.userError "expected an open tail at the committed ordinal")
  require (tail.source == boundSource.toUTF8 && tail.reports.isEmpty && tail.terminal.isNone)
    "expected the bound Iets invocation to retain its open report tail"

private structure ReportEvidence where
  source : String
  derivation : String
  outputs : Array (String × Option String)
  deriving FromJson, ToJson

private def initial : State := .initial attempt ⟨attempt.invocation, boundSource, "Iets"⟩
  (fun observation => observation.effectiveInputs.toUTF8)

private def selected : List String → Option String
  | ["ci", "first"] => some "out"
  | ["ci", "second"] => some "debug"
  | _ => none

private def materialize (reader : Reader) (registry : RealizationRegistry) (state : State) (limit : Nat) :
    IO (ReportMaterialization.Progress ByteArray UInt64 String String String ByteArray) := do
  let reply ← ReportMaterialization.step reader registry state limit
    (fun report => ((selected report.name).filter fun name => report.job.outputs.any (·.1 == name)).toArray)
    (fun report _ => (render (⟨report.source.effectiveInputs, report.job.drvPath, report.job.outputs⟩ :
      ReportEvidence)).toUTF8)
  let .ok observed := reply | throw (IO.userError "could not materialize the Iets report page")
  return observed

private def sameIntent (left right : RealizationIntent) : Bool :=
  left.origin.attempt == right.origin.attempt && left.origin.name == right.origin.name &&
    left.origin.selection == right.origin.selection && left.ordinal == right.ordinal &&
    left.evidence.data == right.evidence.data

private def openRegistry (sqlite database : System.FilePath) : IO RealizationRegistry :=
  Hydra.Controller.SQLiteRealizationRegistration.openRegistration sqlite database
    18446744073709551614 18446744073709551615

private def observePair (registry : RealizationRegistry) : IO (Array (RealizationIntent × Key)) := do
  let records ← registry.observe
  let #[(left, first), (right, second)] := records
    | throw (IO.userError "expected two committed registrations")
  require (left.origin.attempt == attempt && right.origin.attempt == attempt &&
    first != second && left.origin.name != right.origin.name && left.origin.selection != right.origin.selection)
    "both selected outputs must have independent keys in the same attempt"
  return records

private def matchReplay (durable replayed : Array (RealizationIntent × Key)) : IO Unit := do
  require (durable.size == replayed.size) "the resumed page did not acknowledge both intents"
  for (intent, key) in durable do
    require (replayed.any (fun (stored, replayKey) => sameIntent intent stored && key == replayKey))
      "the resumed page lost the exact report evidence, selection, or original generation"

private def checkpoint (sqlite database : System.FilePath) (statement : String) : IO String :=
  Sql.run sqlite #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list", "-ifexists", "--",
    database.toString, "PRAGMA synchronous = EXTRA;\n" ++ statement] (rejectStderr := true)

private def cursorValue (sqlite database : System.FilePath) : IO String :=
  checkpoint sqlite database "SELECT COALESCE((SELECT next FROM fixture_registration_cursor), 0);"

private def acknowledge (sqlite database : System.FilePath) : IO Unit := do
  discard <| checkpoint sqlite database "INSERT INTO fixture_registration_cursor VALUES (2);"

private def register (reader : Reader) (sqlite database marker gate : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite database
  require ((← registry.observe).isEmpty) "expected an empty registration scope before the crash"
  discard <| checkpoint sqlite database
    "CREATE TABLE fixture_registration_cursor (next INTEGER PRIMARY KEY CHECK (next = 2)) STRICT;"
  expectOpen reader
  let loseReply := { registry with ensure := fun intent => do
    let result ← registry.ensure intent
    if intent.ordinal == 1 then
      let .registered _ := result | throw (IO.userError "second registration did not commit")
      discard <| observePair registry
      IO.FS.writeFile marker "committed\n"
      let signal ← IO.FS.Handle.mk gate .read
      require ((← signal.getLine) == "acknowledge\n") "registration failpoint was unexpectedly released"
    return result }
  discard <| materialize reader loseReply initial 2
  acknowledge sqlite database

private structure Work where
  name : List String
  output : String
  report : ReportEvidence
  deriving FromJson, ToJson

private structure Assignment where
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  stamp : Nat
  work : Work
  deriving FromJson, ToJson

private def Assignment.key (assignment : Assignment) : Key := ⟨assignment.request, assignment.generation⟩

private def Assignment.grant (assignment : Assignment) : GrantRecovery.Request UInt64 String :=
  ⟨assignment.claimant, none, render assignment.work⟩

private def makeAssignment (intent : RealizationIntent) (key : Key) : IO Assignment := do
  let some raw := String.fromUTF8? intent.evidence
    | throw (IO.userError "committed report evidence is not UTF-8")
  let report : ReportEvidence ← parse raw
  require (report.source == boundSource && selected intent.origin.name == some intent.origin.selection)
    "the committed intent lacks the expected original source or selected output"
  return ⟨key.request, key.generation, intent.ordinal.toUInt64, 109, 0,
    ⟨intent.origin.name, intent.origin.selection, report⟩⟩

private def expectGrant (store : RecoverableStore) (assignment : Assignment) : IO Unit := do
  let .recorded (.granted stamp) ← store.grant assignment.key assignment.operation assignment.grant
    | throw (IO.userError "the expected assignment did not receive its grant receipt")
  require (stamp == assignment.stamp) "the grant retry changed its assignment"

private def requireDispatch (store : RecoverableStore) (assignment : Assignment) : IO Unit := do
  let some current ← store.dispatch assignment.key
    | throw (IO.userError "the granted realization was not dispatchable")
  require (current.operation == assignment.operation && current.claimant == assignment.claimant &&
    current.assignment == assignment.stamp && current.descriptor == render assignment.work)
    "the dispatch changed the assigned work or authority"

private def resume (reader : Reader) (sqlite database : System.FilePath) : IO Unit := do
  require ((← cursorValue sqlite database) == "0") "the dead controller acknowledged its page"
  let registry ← openRegistry sqlite database
  let durable ← observePair registry
  let completion ← SQLite.openRecoverableStore sqlite database
  for (_, key) in durable do
    require ((← completion.read key) == .unknown && (← completion.dispatch key).isNone)
      "registration created completion authority before scheduling"
  let replayed ← materialize reader registry initial 2
  require (replayed.state.cursor.next == 2 && replayed.state.cursor.outcome.isNone)
    "the new controller did not resume the two open reports"
  matchReplay durable replayed.registrations
  let work ← durable.mapM fun (intent, key) => do
    let assignment ← makeAssignment intent key
    completion.reserve assignment.key
    expectGrant completion assignment
    requireDispatch completion assignment
    return assignment
  acknowledge sqlite database
  IO.println (render work)

private structure Realized where
  assignment : Assignment
  outputPath : String
  dependency : String
  deriving FromJson, ToJson

private def valid (store : Client) (path : String) : IO Bool := do
  let result ← IO.Process.output {
    cmd := store.executable.toString
    args := #["--store", store.store, "--check-validity", "--print-invalid", "--", path]
  }
  unless result.exitCode == 0 do
    throw (IO.userError s!"could not observe path validity in {store.store}\n{result.stderr}")
  let invalid := result.stdout.trimAscii.toString
  if invalid.isEmpty then return true
  require (invalid == path) "store returned an unexpected invalid path"
  return false

private def expectedOutput (work : Work) : IO String := do
  let some (_, some output) := work.report.outputs.find? (fun entry => entry.1 == work.output)
    | throw (IO.userError "the accepted report lacks the selected output path")
  return output

private def physical (targetRoot : System.FilePath) (storePath : String) : IO System.FilePath := do
  let some name := (System.FilePath.mk storePath).fileName
    | throw (IO.userError "the build result is not a store path")
  return targetRoot / "nix" / "store" / name

private def realizeOne (nix : System.FilePath) (origin target : Client) (root : System.FilePath)
    (assignment : Assignment) : IO Realized := do
  let work := assignment.work
  let drv := work.report.derivation
  let output ← expectedOutput work
  require (origin.store != target.store && (← valid origin drv) && !(← valid origin output) &&
    !(← valid target drv) && !(← valid target output))
    "the worker did not start with only an exported source derivation and an empty target"
  let sourceClosure ← origin.requisites drv
  require (sourceClosure.contains drv && sourceClosure.any (·.endsWith "-hydra-iets-parallel-dependency.drv"))
    "the source export lacks the original derivation closure"
  let bundle ← Hydra.Agent.realizeFrom nix origin target ⟨"/nix/store"⟩ ⟨drv, work.report.outputs⟩ work.output
  require (bundle.client.store == target.store && bundle.derivationPath == drv &&
    bundle.outputs == #[(work.output, output)]) "realization returned a different store, derivation, or named output"
  let targetClosure ← target.requisites drv
  require (sourceClosure.size == targetClosure.size && sourceClosure.all targetClosure.contains)
    "the builder did not receive the exact derivation closure"
  let #[dependency] ← target.references output
    | throw (IO.userError "the selected output does not refer to exactly one build dependency")
  let closure ← bundle.requisites work.output
  require (closure.size == 2 && closure.contains output && closure.contains dependency &&
    dependency.endsWith "-hydra-iets-parallel-dependency-dev") "the selected output closure differs"
  let some label := work.name.getLast? | throw (IO.userError "the granted job name was empty")
  require ((← IO.FS.readFile (← physical root output)) == s!"{label}\n{dependency}\n" &&
    (← IO.FS.readFile (← physical root dependency)) == "headers\n" &&
    (← valid target output) && !(← valid origin output))
    "the builder did not realize the expected bytes exclusively in its own store"
  return ⟨assignment, output, dependency⟩

private def execute (nix nixStore : System.FilePath) (origin root descriptor : String) : IO Unit := do
  let assignments : Array Assignment ← parse descriptor
  require (assignments.size == 2) "the worker expected two granted capsule entries"
  let built ← assignments.mapM (realizeOne nix ⟨nixStore, origin⟩ ⟨nixStore, s!"local?root={root}"⟩ ⟨root⟩)
  IO.println (render built)

private def complete (reader : Reader) (sqlite database : System.FilePath) (evidence : String) : IO Unit := do
  expectOpen reader
  let results : Array Realized ← parse evidence
  let #[left, right] := results | throw (IO.userError "expected two selected build results")
  require (left.assignment.key != right.assignment.key && left.outputPath != right.outputPath &&
    left.dependency == right.dependency) "the actual work did not realize distinct outputs with their shared input"
  let store ← SQLite.openRecoverableStore sqlite database
  for built in results do
    let assignment := built.assignment
    require (built.outputPath == (← expectedOutput assignment.work)) "the returned path differs from the admitted output"
    requireDispatch store assignment
  for built in results do
    let assignment := built.assignment
    let .committed ← store.resolve assignment.key assignment.claimant assignment.stamp .succeeded
      | throw (IO.userError "the current assignment could not commit its checked realization")

private def checkPending (sqlite database : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite database
  let store ← SQLite.openRecoverableStore sqlite database
  for (intent, key) in ← observePair registry do
    require ((← store.read key) == .pending) "a rejected worker response changed completion"
    requireDispatch store (← makeAssignment intent key)

private def history (reader : Reader) (sqlite database : System.FilePath) (release : String) : IO Unit := do
  require ((← cursorValue sqlite database) == "2") "the recovered two-report page was not checkpointed"
  let registry ← openRegistry sqlite database
  let records ← observePair registry
  let earlier ← materialize reader registry initial 2
  matchReplay records earlier.registrations
  let later ← materialize reader registry earlier.state 1
  require (later.registrations.isEmpty && later.state.cursor.next == 3 &&
    later.state.cursor.outcome == some .completed) "the final diagnostic did not close the real Iets invocation"
  let some (.error diagnostic) := later.state.table.reports[["ci", "waitForConsumer"]]?
    | throw (IO.userError "the late Iets diagnostic was lost")
  require (!diagnostic.fatal && (diagnostic.message.splitOn release).length == 2)
    "the diagnostic does not show the producer read its release value"
  let store ← SQLite.openRecoverableStore sqlite database
  for (intent, key) in records do
    let assignment ← makeAssignment intent key
    let .alreadyCommitted ← store.resolve key assignment.claimant assignment.stamp .succeeded
      | throw (IO.userError "the completion receipt changed after closing evaluation")
    expectGrant store assignment
    require ((← store.read key) == .terminal .succeeded && (← store.dispatch key).isNone)
      "historical registration or grant replay changed a realization's current dispatch authority"

def run : List String → IO Unit
  | "capture" :: sqlite :: database :: marker :: executable :: arguments =>
    capture ⟨sqlite⟩ ⟨database⟩ ⟨marker⟩ executable arguments.toArray
  | ["ready", host, port] => withReader host port expectOpen
  | ["register", host, port, sqlite, database, marker, gate] =>
    withReader host port fun reader => register reader ⟨sqlite⟩ ⟨database⟩ ⟨marker⟩ ⟨gate⟩
  | ["resume", host, port, sqlite, database] =>
    withReader host port fun reader => resume reader ⟨sqlite⟩ ⟨database⟩
  | ["realize", nix, nixStore, origin, root, capsule] =>
    execute ⟨nix⟩ ⟨nixStore⟩ origin root capsule
  | ["complete", host, port, sqlite, database, capsule] =>
    withReader host port fun reader => complete reader ⟨sqlite⟩ ⟨database⟩ capsule
  | ["pending", sqlite, database] => checkPending ⟨sqlite⟩ ⟨database⟩
  | ["history", host, port, sqlite, database, release] =>
    withReader host port fun reader => history reader ⟨sqlite⟩ ⟨database⟩ release
  | _ => throw (IO.userError "expected capture, ready, register, resume, realize, complete, pending, or history")

end HydraEvaluatorRegistrationTest

def main := HydraEvaluatorRegistrationTest.run
