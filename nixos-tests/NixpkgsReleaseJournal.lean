import Grpc
import HydraRegistry.StandingEvaluation
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluation.IetsJournal
import HydraIngestion.Remote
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

private def selectedJobs (source : Json) : IO (Array (List String)) := do
  let jobs : Array (List String) ← IO.ofExcept (source.getObjValAs? (Array (List String)) "jobs")
  require (!jobs.isEmpty) "select at least one release job"
  return jobs

private def capture (sqlite database executable invocation binding : String) (args : List String) :
    IO Unit := do
  let attempt ← attempt invocation
  let input ← releaseInput attempt binding
  require (input.executable == executable && input.args == args) "release command mismatch"
  let selected ← selectedJobs (← IO.ofExcept (Json.parse input.source))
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

/-- The caller freezes the preview before capture and separately retains
the segmented names in SQLite ordinal order immediately after capture. -/
private structure Offer where
  binding : String
  jobs : List Json
  order : List (List String)
  deriving FromJson

private def releaseRow (system : String) (raw : Json) (report : Iets.Report) :
    IO (List String × Iets.Job) := do
  let .ok job := report.result
    | throw (IO.userError s!"release job {repr report.name} returned a diagnostic")
  let observed ← IO.ofExcept (raw.getObjValAs? String "system")
  require (observed == system) "release system mismatch"
  require (job.drvPath.startsWith "/nix/store/" && job.drvPath.endsWith ".drv" &&
    job.outputs.any (fun (name, _) => name == "out") &&
    job.outputs.all fun (name, path) =>
      !name.isEmpty && path.any (·.startsWith "/nix/store/")) "missing named derivation output"
  return (report.name, job)

private def declared (job : Iets.Job) (output : String) : Option (String × String) := do
  let some path ← job.outputs.toList.lookup output | none
  return (job.drvPath, path)

private def observe (raw : RawReader) (attempt : Journal.Attempt) (binding offer : String) :
    IO ((UInt64 × String) × Array (List String × Iets.Job)) := do
  let input ← releaseInput attempt binding
  let source ← IO.ofExcept (Json.parse input.source)
  let selected ← selectedJobs source
  let system ← IO.ofExcept (source.getObjValAs? String "system")
  let expected : Offer ← IO.ofExcept (Json.parse offer >>= fromJson?)
  let offered ← expected.jobs.mapM fun row => do
    releaseRow system row (← IO.ofExcept (Iets.decodeReport row))
  let reader := IetsJournal.reader raw
  let mut cursor := Remote.Cursor.initial attempt binding.toUTF8
  let mut observed : Array (List String × Iets.Job) := #[]
  for ordinal in [:selected.size] do
    let progress ← match ← Remote.poll reader cursor 1 with
      | .ok progress => pure progress
      | .error cause => throw (IO.userError s!"remote page validation at ordinal {ordinal}: {repr cause}")
    let #[entry] := progress.reports
      | throw (IO.userError "expected exactly one report on the current page")
    require (entry.ordinal == ordinal) "unexpected report ordinal"
    let row ← releaseRow system (← IO.ofExcept (Json.parse entry.report.2)) entry.report.1
    observed := observed.push row
    require (progress.cursor.next == ordinal + 1) "cursor did not advance by one report"
    if ordinal + 1 == selected.size then
      require (progress.cursor.outcome == some .completed) "the final page lost its successful terminal"
    else
      require progress.cursor.outcome.isNone "a partial page prematurely completed the cursor"
    cursor := progress.cursor
  let .ok tail ← Remote.pollFresh reader attempt binding.toUTF8 cursor.next none 1
    | throw (IO.userError "the sealed cursor lost its final offset")
  require (tail.source == binding.toUTF8 && tail.reports.isEmpty &&
    tail.terminal == some ⟨selected.size, .completed⟩) "the closed tail lost its source or marker"
  require (cursor.attempt == attempt && cursor.source == binding.toUTF8 &&
    cursor.outcome == some .completed) "standing demand requires the bound completed observation"
  require (StandingEvaluation.matchesInventory expected.binding.toUTF8 tail.source
    selected.toList offered observed.toList) "release inventory mismatch"
  -- The independent preview supplies the expected declarations. Only
  -- the recorded history supplies the ordering, including after restart.
  let projected := StandingEvaluation.orderedOutputs (selected.toList.map (·, "out"))
    (fun (report, _) => (report.name, report.result.toOption)) declared cursor.received.toList
  let claims ← expected.order.mapM fun name => do
    let some job := offered.lookup name | throw (IO.userError "unknown cited release job")
    let some (drv, path) := declared job "out" | throw (IO.userError "missing cited output")
    pure (some (name, drv, "out", path))
  require (projected == claims) "release citation mismatch"
  return ((cursor.attempt.invocation, input.source), observed)

private def verify (raw : RawReader) (attempt : Journal.Attempt) (binding offer : String) : IO Unit := do
  let ((invocation, source), rows) ← observe raw attempt binding offer
  let jobs := rows.map fun (name, job) => Json.mkObj [
    ("name", toJson name), ("drvPath", toJson job.drvPath),
    ("outputs", Json.mkObj (job.outputs.toList.map fun (key, path) => (key, toJson path)))]
  IO.println (Json.mkObj [("invocation", toJson invocation), ("source", ← IO.ofExcept (Json.parse source)),
    ("jobs", .arr jobs)]).compress

private structure CopyPlan where
  producer : String
  rank : Nat
  receiver : String
  epoch : Nat
  name : List String
  output : String
  deriving FromJson, DecidableEq

private structure Built where
  binding : String
  retry : Nat
  ordinal : Nat
  drvPath : String
  artifact : String
  deriving FromJson, DecidableEq

private structure ObjectRow where
  path : String
  narHash : String
  narSize : Nat
  references : List String
  deriving FromJson

private def ObjectRow.entry (row : ObjectRow) :=
  (row.path, (row.narHash, row.narSize), row.references)

private structure Copy where
  plan : CopyPlan
  built : Built
  origin : List ObjectRow
  received : List ObjectRow
  deriving FromJson

/-- Replay the entire discovery inventory before checking just the selected
copy. The driver supplies the expected plan independently of the receipt and
verifies both recursive store reads under their respective trust policies. -/
private def verifyCopy (raw : RawReader) (attempt : Journal.Attempt)
    (address binding offer expected evidence : String) : IO Unit := do
  let plan : CopyPlan ← IO.ofExcept (Json.parse expected >>= fromJson?)
  require (plan.producer == address) "release producer mismatch"
  let copy : Copy ← IO.ofExcept (Json.parse evidence >>= fromJson?)
  let ((_, source), rows) ← observe raw attempt binding offer
  let system ← IO.ofExcept (Json.parse source >>= (·.getObjValAs? String "system"))
  require (plan.name == ["hello", system] && plan.output == "out") "unexpected release selection"
  let some (ordinal, (_, job)) := rows.toList.zipIdx.map Prod.swap |>.find? (·.2.1 == plan.name)
    | throw (IO.userError "missing release job")
  let some (drv, path) := declared job plan.output | throw (IO.userError "missing declared output")
  let built : Built := ⟨binding, attempt.number.toNat, ordinal, drv, path⟩
  require (StandingEvaluation.matchesCopy (plan, built) (copy.plan, copy.built) path
    (copy.origin.map ObjectRow.entry) (copy.received.map ObjectRow.entry)) "release copy mismatch"

private def verifyStanding (raw : RawReader) (earlier : Journal.Attempt) (earlierSource earlierOffer : String)
    (later : Journal.Attempt) (laterSource laterOffer : String) : IO Unit := do
  -- The fixture supplies two accepted requests. Replay determines their qualifying evidence.
  let first : ReleaseBinding := (earlier.invocation, (← releaseInput earlier earlierSource).source.toUTF8)
  let second : ReleaseBinding := (later.invocation, (← releaseInput later laterSource).source.toUTF8)
  require (first.1 < second.1 && first.2 != second.2) "expected two distinct ordered release bindings"
  let recheck (request : ReleaseBinding) :=
    StandingEvaluation.recheck fun id : UInt64 => decide (request.1 ≤ id)
  let everyRevision (request : ReleaseBinding) :=
    StandingEvaluation.everyRevision (fun id : UInt64 => decide (request.1 ≤ id)) request.2

  let ((id, source), _) ← observe raw later laterSource laterOffer
  let laterBinding : ReleaseBinding := (id, source.toUTF8)
  let laterOnly : StandingEvaluation.Snapshot ReleaseBinding UInt64 ByteArray :=
    ⟨[first, second], [laterBinding]⟩
  require (laterOnly.outstanding recheck).isEmpty "the later result should discharge both rechecks"
  require (laterOnly.outstanding everyRevision == [first])
    "the first exact release request must remain outstanding"

  let ((id, source), _) ← observe raw earlier earlierSource earlierOffer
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
  | ["verify", address, invocation, source, offer] => do
    let attempt ← attempt invocation
    withReader address fun reader => verify reader attempt source offer
  | ["verify-copy", address, invocation, source, offer, plan, evidence] => do
    let attempt ← attempt invocation
    withReader address fun reader => verifyCopy reader attempt address source offer plan evidence
  | ["verify-standing", address, earlierId, earlierSource, earlierOffer,
      laterId, laterSource, laterOffer] => do
    let earlier ← attempt earlierId
    let later ← attempt laterId
    withReader address fun reader =>
      verifyStanding reader earlier earlierSource earlierOffer later laterSource laterOffer
  | ["reject-source", address, invocation, source] => do
    let attempt ← attempt invocation
    withReader address fun reader => do
      let .error .wrongSource ← Remote.poll reader (.initial attempt source.toUTF8) 1
        | throw (IO.userError "a mismatched revision binding was accepted")
      pure ()
  | _ => throw (IO.userError "expected capture, ready, verify, verify-copy, verify-standing, or reject-source")
