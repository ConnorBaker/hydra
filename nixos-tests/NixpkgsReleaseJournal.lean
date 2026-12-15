import Grpc
import HydraRegistry.StandingEvaluation
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluation.IetsJournal
import HydraEvaluation.Remote
import HydraEvaluationSQLite.Journal
import Lean.Data.Json

open Lean Hydra.Controller Hydra.Evaluator

private abbrev RawReader := Journal.Reader ByteArray ByteArray ByteArray
private abbrev ReleaseBinding := UInt64 × ByteArray

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def attempt (invocation : String) : IO Journal.Attempt := do
  let some id := invocation.toNat?
    | throw (IO.userError "expected a decimal invocation identifier")
  require (id < UInt64.size) "invocation identifier exceeds UInt64"
  require (toString id == invocation) "expected a canonical decimal invocation identifier"
  return ⟨id.toUInt64, 0⟩

private def endpoint (address : String) : IO (String × UInt16) := do
  let [host, port] := address.splitOn ":"
    | throw (IO.userError "expected the host and port of the journal service")
  let some number := port.toNat?
    | throw (IO.userError "expected a decimal port")
  require (!host.isEmpty && number > 0 && number < 65536) "invalid host or port"
  return (host, number.toUInt16)

private def withReader (address : String) (action : RawReader → IO Unit) : IO Unit := do
  let (host, port) ← endpoint address
  let remote : Hydra.Evaluator.Grpc.Endpoint := { host, port }
  let reader : RawReader := ⟨fun selected start limit => do
    match ← Hydra.Evaluator.Grpc.readPage remote selected start limit with
    | .ok result => return result
    | .error (.transport cause) => throw cause
    | .error (.status status) => throw (IO.userError status.message)
    | .error (.invalidRequest message) | .error (.invalidReply message) =>
      throw (IO.userError message)⟩
  action reader

/-- Only the effective inputs participate in revision comparison.
The journal retains the entire envelope, including the capture command. -/
private structure ReleaseInput where
  invocation : String
  source : String
  executable : String
  args : List String
  deriving FromJson

private def releaseInput (attempt : Journal.Attempt) (binding : String) : IO ReleaseInput := do
  let input : ReleaseInput ← IO.ofExcept (Json.parse binding >>= fromJson?)
  require (input.invocation == toString attempt.invocation) "release invocation mismatch"
  return input

private def selectedJobs (source : String) : IO (Array (List String)) := do
  let source ← IO.ofExcept (Json.parse source)
  let jobs : Array (List String) ← IO.ofExcept (source.getObjValAs? (Array (List String)) "jobs")
  require (!jobs.isEmpty) "select at least one release job"
  return jobs

private def capture (sqlite database executable invocation binding : String) (args : List String) :
    IO Unit := do
  let attempt ← attempt invocation
  let input ← releaseInput attempt binding
  require (input.executable == executable && input.args == args) "release command mismatch"
  let selected ← selectedJobs input.source
  let journal ← SQLiteJournal.openJournal sqlite database
  match ← IetsJournal.capture journal attempt binding.toUTF8 executable args.toArray with
  | .ok (.sealed count (.ok ())) =>
    require (count == selected.size)
      s!"the selected release slice reported {count} jobs, expected {selected.size}"
  | .ok (.sealed _ (.error (.commandFailed code diagnostic))) =>
    throw (IO.userError s!"Iets exited with status {code}\n{diagnostic}")
  | .ok (.unsealed _ (.error (.processFailed cause))) => throw cause
  | .error (.beginFailed cause) | .error (.appendFailed _ cause) |
    .error (.evaluatorFailed _ cause) | .error (.sealFailed _ cause) => throw cause
  | _ => throw (IO.userError "the pinned Nixpkgs release slice did not complete and seal")

private def observe (raw : RawReader) (attempt : Journal.Attempt) (binding : String) :
    IO ((UInt64 × String) × Array Json) := do
  let input ← releaseInput attempt binding
  let selected ← selectedJobs input.source
  let reader := IetsJournal.reader raw
  let mut cursor := Remote.Cursor.initial attempt binding.toUTF8
  let mut names : Array (List String) := #[]
  let mut jobs : Array Json := #[]
  for ordinal in [:selected.size] do
    let progress ← match ← Remote.poll reader cursor 1 with
      | .ok progress => pure progress
      | .error cause => throw (IO.userError s!"remote page validation at ordinal {ordinal}: {repr cause}")
    let #[entry] := progress.reports
      | throw (IO.userError "expected exactly one report on the current page")
    let report := entry.report.1
    require (entry.ordinal == ordinal && selected.contains report.name && !names.contains report.name)
      s!"unexpected release job {repr report.name} at ordinal {entry.ordinal}"
    let .ok job := report.result
      | throw (IO.userError s!"release job {repr report.name} returned a diagnostic")
    require (job.drvPath.startsWith "/nix/store/" && job.drvPath.endsWith ".drv" &&
      job.outputs.any (fun (name, _) => name == "out")) "missing named derivation output"
    require (progress.cursor.next == ordinal + 1) "cursor did not advance by one report"
    if ordinal + 1 == selected.size then
      require (progress.cursor.outcome == some .completed) "the final page lost its successful terminal"
    else
      require progress.cursor.outcome.isNone "a partial page prematurely completed the cursor"
    cursor := progress.cursor
    names := names.push report.name
    jobs := jobs.push (Json.mkObj [
      ("name", toJson report.name), ("drvPath", toJson job.drvPath),
      ("outputs", Json.mkObj (job.outputs.toList.map fun (name, path) => (name, toJson path)))])
  let .page tail ← reader.readPage attempt cursor.next 1
    | throw (IO.userError "the sealed cursor lost its final offset")
  require (tail.source == binding.toUTF8 && tail.reports.isEmpty &&
    tail.terminal == some ⟨selected.size, .completed⟩) "the closed tail lost its source or marker"
  require (cursor.attempt == attempt && cursor.source == binding.toUTF8 &&
    cursor.outcome == some .completed) "standing demand requires the bound completed observation"
  return ((cursor.attempt.invocation, input.source), jobs)

private def verify (raw : RawReader) (attempt : Journal.Attempt) (binding : String) : IO Unit := do
  let ((invocation, source), jobs) ← observe raw attempt binding
  IO.println (Json.mkObj [("invocation", toJson invocation), ("source", ← IO.ofExcept (Json.parse source)),
    ("jobs", .arr jobs)]).compress

private def verifyStanding (raw : RawReader) (earlier : Journal.Attempt) (earlierSource : String)
    (later : Journal.Attempt) (laterSource : String) : IO Unit := do
  -- The fixture supplies two accepted requests. Replay determines their qualifying evidence.
  let first : ReleaseBinding := (earlier.invocation, (← releaseInput earlier earlierSource).source.toUTF8)
  let second : ReleaseBinding := (later.invocation, (← releaseInput later laterSource).source.toUTF8)
  require (first.1 < second.1 && first.2 != second.2) "expected two distinct ordered release bindings"
  let recheck (request : ReleaseBinding) :=
    StandingEvaluation.recheck fun id : UInt64 => decide (request.1 ≤ id)
  let everyRevision (request : ReleaseBinding) :=
    StandingEvaluation.everyRevision (fun id : UInt64 => decide (request.1 ≤ id)) request.2

  let ((id, source), _) ← observe raw later laterSource
  let laterBinding : ReleaseBinding := (id, source.toUTF8)
  let laterOnly : StandingEvaluation.Snapshot ReleaseBinding UInt64 ByteArray :=
    ⟨[first, second], [laterBinding]⟩
  require (laterOnly.outstanding recheck).isEmpty "the later result should discharge both rechecks"
  require (laterOnly.outstanding everyRevision == [first])
    "the first exact release request must remain outstanding"

  let ((id, source), _) ← observe raw earlier earlierSource
  let earlierBinding : ReleaseBinding := (id, source.toUTF8)
  let both := { laterOnly with qualified := earlierBinding :: laterOnly.qualified }
  require (both.outstanding recheck).isEmpty "the earlier result reopened a recheck"
  require (both.outstanding everyRevision).isEmpty "both exact release requests should be discharged"

def main : List String → IO Unit
  | "capture" :: sqlite :: database :: executable :: invocation :: source :: "--" :: args =>
    capture sqlite database executable invocation source args
  | ["ready", address] => withReader address fun reader => do
    let .unknown ← reader.readPage ⟨0, 0⟩ 0 1
      | throw (IO.userError "the journal did not return unknown for an unused attempt")
    pure ()
  | ["verify", address, invocation, source] => do
    let attempt ← attempt invocation
    withReader address fun reader => verify reader attempt source
  | ["verify-standing", address, earlierId, earlierSource, laterId, laterSource] => do
    let earlier ← attempt earlierId
    let later ← attempt laterId
    withReader address fun reader => verifyStanding reader earlier earlierSource later laterSource
  | ["reject-source", address, invocation, source] => do
    let attempt ← attempt invocation
    withReader address fun reader => do
      let .error .wrongSource ← Remote.poll reader (.initial attempt source.toUTF8) 1
        | throw (IO.userError "a mismatched revision binding was accepted")
      pure ()
  | _ => throw (IO.userError "expected capture, ready, verify, verify-standing, or reject-source")
