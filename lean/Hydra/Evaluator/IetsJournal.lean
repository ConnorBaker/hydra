module

public import Hydra.Evaluator.Capture
public import Hydra.Evaluator.Iets
public import Hydra.Evaluator.Remote
import all Hydra.Denotation.Evaluation
import all Hydra.Denotation.EvaluationIngestion
import all Hydra.Evaluator.ReportStream

/-! Capture one Iets invocation and interpret its journal pages. The caller
supplies the source binding and chooses the store used to retain observations. -/

namespace Hydra.Evaluator.IetsJournal

open Lean Journal

/-- Evidence that the evaluator never started or a record of its exit. The outcome
supplies no coverage of job names. -/
public inductive TerminalOutcome where
  /-- The evaluator never started. Preparation failure and a successful
  prelaunch request can produce identical diagnostics. -/
  | prelaunchRejected (diagnostic : String)
  | completed
  | commandFailed (exitCode : UInt32) (stderr : String)
  deriving DecidableEq, BEq, Repr

private inductive TerminalJson where
  | prelaunchRejected (diagnostic : String)
  | completed
  | commandFailed (exitCode : Nat) (stderr : String)
  deriving FromJson, ToJson

/-- Encode the terminal observation as UTF-8 JSON. -/
public def encodeTerminal (outcome : TerminalOutcome) : ByteArray :=
  let value : TerminalJson := match outcome with
    | .prelaunchRejected diagnostic => .prelaunchRejected diagnostic
    | .completed => .completed
    | .commandFailed code stderr => .commandFailed code.toNat stderr
  (toJson value).compress.toUTF8

/-- Interpret the stored terminal observation. A process exit failure must
carry a nonzero exit code. -/
private def decodeOutcome (json : Json) : Except String TerminalOutcome := do
  let value : TerminalJson ← fromJson? json
  match value with
  | .prelaunchRejected diagnostic => return .prelaunchRejected diagnostic
  | .completed => return .completed
  | .commandFailed code stderr =>
    unless 0 < code && code < UInt32.size do throw "invalid process exit code"
    return .commandFailed (UInt32.ofNat code) stderr

private structure JoinedJson where
  managedIets : Nat
  invocation : UInt64
  attempt : UInt64
  source : Array Nat
  unit : String
  outcome : Json
  deriving FromJson, ToJson

/-- A terminal command outcome associated with the drained local evaluator
service. The reader constructs this fact only for the exact attempt and source. -/
public structure ExecutionJoin where
  private mk ::
  unit : String
  deriving DecidableEq, Repr

/-- The logical command outcome and independent local execution evidence. -/
public structure ObservedTerminal where
  outcome : TerminalOutcome
  joined : Option ExecutionJoin
  deriving DecidableEq, Repr

private def validUnit (unit : String) : Bool :=
  let nonce := (unit.drop 11 |>.dropEnd 8).toString
  unit.startsWith "hydra-iets-" && unit.endsWith ".service" && nonce.length == 32 &&
    nonce.toList.all ("0123456789abcdef".contains ·)

private def decodeTerminalEnvelope (bytes : ByteArray) :
    Except String (TerminalOutcome × Option JoinedJson) := do
  let some text := String.fromUTF8? bytes | throw "terminal observation is not UTF-8"
  let json ← Json.parse text
  if (json.getObjVal? "managedIets").isOk then
    let record : JoinedJson ← fromJson? json
    unless (toJson record).compress == text && record.managedIets == 1 &&
        validUnit record.unit && record.source.all (· < 256) do
      throw "invalid managed evaluator terminal record"
    let outcome ← decodeOutcome record.outcome
    if let .prelaunchRejected _ := outcome then
      throw "managed evaluator join requires a command exit"
    return (outcome, some record)
  return (← decodeOutcome json, none)

/-- Encode the managed command outcome with its separately confirmed join.
The source includes the original profile binding and operation token. -/
public def encodeJoined (attempt : Attempt) (source : ByteArray) (unit : String)
    (outcome : ByteArray) : Option ByteArray := do
  let text ← String.fromUTF8? outcome
  let value ← (Json.parse text).toOption
  guard (validUnit unit)
  let record : JoinedJson := ⟨1, attempt.invocation, attempt.number, source.data.map UInt8.toNat, unit, value⟩
  return (toJson record).compress.toUTF8

/-- Read an unmanaged terminal observation. Managed observations require
the exact attempt and byte binding supplied to `decodeObservedTerminal`. -/
public def decodeTerminal (bytes : ByteArray) : Except String TerminalOutcome := do
  let (outcome, joined) ← decodeTerminalEnvelope bytes
  if joined.isSome then throw "managed evaluator terminal requires the exact attempt and source"
  return outcome

/-- Check any execution receipt against the exact attempt and complete source,
including the token recorded at the original journal begin. -/
public def decodeObservedTerminal (attempt : Attempt) (source bytes : ByteArray) :
    Except String ObservedTerminal := do
  let (outcome, joined) ← decodeTerminalEnvelope bytes
  let some record := joined | return ⟨outcome, none⟩
  unless record.invocation == attempt.invocation && record.attempt == attempt.number &&
      record.source == source.data.map UInt8.toNat do
    throw "managed evaluator evidence belongs to another attempt or source"
  return ⟨outcome, some ⟨record.unit⟩⟩

/-- Retain the original JSONL record alongside its report's committed ordinal. -/
public def encodeReport (event : Iets.Report × String) : ByteArray :=
  event.2.toUTF8

/-- Recover the parsed report and the original JSONL text. -/
public def decodeReport (bytes : ByteArray) : Except String (Iets.Report × String) := do
  let some line := String.fromUTF8? bytes | throw "Iets report is not UTF-8"
  return (← Iets.parseLine line, line)

/-- Retain a known preparation refusal or the observed exit after collecting
the report stream. Process I/O and consumer failures leave the attempt open. -/
public def observeTerminal : Except Iets.RunError Unit → Option ByteArray
  | .ok () => some (encodeTerminal .completed)
  | .error (.prelaunchRejected cause) => some (encodeTerminal (.prelaunchRejected cause.toString))
  | .error (.commandFailed code stderr) =>
    if code == 0 then none else some (encodeTerminal (.commandFailed code stderr))
  | .error _ => none

/-- A process error supplies no terminal evidence about whether a launch took place. -/
public theorem observeTerminal_process_error (cause : IO.Error) :
    observeTerminal (.error (.processFailed cause)) = none := by
  simp [observeTerminal]

/-- An evaluator that never started cannot have produced reports. -/
public def TerminalOutcome.validReportCount (outcome : TerminalOutcome) (reportCount : Nat) : Bool :=
  match outcome with
  | .prelaunchRejected _ => reportCount == 0
  | _ => true

/-- The zero-report prelaunch marker leaves every name unknown under the
delivery semantics, which require an independent certificate for absence. -/
public theorem prelaunch_lookup_unknown {Id Key Provenance : Type*}
    (source : Hydra.Evaluation.InputObservation Id Key Provenance) (diagnostic : String) (name : List String) :
    let reports : ReportStream.Reports (List String) Iets.Job Iets.Diagnostic := .empty
    let marker : ReportStream.EndMarker (List String) TerminalOutcome := ⟨0, .prelaunchRejected diagnostic, none⟩
    (reports.project source (some marker)).discovery.lookup name = .unknown := by
  classical
  intro reports marker
  let discovery := (reports.project source (some marker)).discovery
  change discovery.lookup name = .unknown
  have missing : reports.report name = none := by
    simp [reports, ReportStream.Reports.report, ReportStream.Reports.empty]
  have noReport : discovery.report name = none := by
    simp [discovery, Hydra.Evaluation.Prefix.discovery, ReportStream.Reports.project_report, missing]
  by_cases covered : name ∈ discovery.coverage
  · have absent := (Hydra.Evaluation.Discovery.lookup_absent_iff discovery name).mpr ⟨noReport, covered⟩
    have certified := ((reports.lookup_absent_iff source marker name).mp absent).2.2
    simp [marker] at certified
  · simp [Hydra.Evaluation.Discovery.lookup, noReport, covered]

/-- Capture an invocation under the caller's immutable source binding. The
generic capture operation commits each report and handles uncertain writes. -/
public def capture {Source : Type} (store : Store Source ByteArray ByteArray) (attempt : Attempt)
    (source : Source) (executable : String) (args : Array String) (controlled : Option IetsContext.Launch := none) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  Capture.run store attempt source (Iets.backend executable args (controlled := controlled)) encodeReport observeTerminal

/-- Interpret one committed page without changing its binding, ordinals, or
marker count. An invalid payload fails the read before exposing any of its reports. -/
public def readWith {Source Event Outcome : Type} (raw : Reader Source ByteArray ByteArray)
    (decodeRow : ByteArray → Except String Event)
    (interpret : Attempt → Source → ByteArray → Except String Outcome)
    (logical : Outcome → TerminalOutcome) : Reader Source Event Outcome where
  readPage := fun attempt start limit => do
    match ← raw.readPage attempt start limit with
    | .unknown => return .unknown
    | .offsetAhead next => return .offsetAhead next
    | .expired firstAvailable => return .expired firstAvailable
    | .page page =>
      let reports ← page.reports.mapM fun entry => do
        let report ← IO.ofExcept <| (decodeRow entry.report).mapError fun error =>
          IO.userError s!"cannot read Iets report at ordinal {entry.ordinal}: {error}"
        return ⟨entry.ordinal, report⟩
      let terminal ← page.terminal.mapM fun marker => do
        let outcome ← IO.ofExcept <| (interpret page.attempt page.source marker.outcome).mapError fun error =>
          IO.userError s!"cannot read Iets terminal observation: {error}"
        unless (logical outcome).validReportCount marker.reportCount do
          throw (IO.userError "a prelaunch refusal must have zero reports")
        return ⟨marker.reportCount, outcome⟩
      return .page ⟨page.attempt, page.source, page.start, reports, terminal⟩

/-- Read a journal that carries only unmanaged terminal records. An abstract
source need not be interpretable as a managed attempt's byte binding. -/
public def unmanagedReader {Source : Type} (raw : Reader Source ByteArray ByteArray) :
    Reader Source (Iets.Report × String) TerminalOutcome :=
  readWith raw decodeReport (fun _ _ => decodeTerminal) id

/-- Read the logical outcome of a byte-bound Iets journal. Validate a managed
terminal's embedded attribution before projecting away its execution evidence. -/
public def reader (raw : Reader ByteArray ByteArray ByteArray) :
    Reader ByteArray (Iets.Report × String) TerminalOutcome :=
  readWith raw decodeReport (fun attempt source bytes => (·.outcome) <$> decodeObservedTerminal attempt source bytes) id

/-- Read the logical marker and validate any joined execution at the same
bounded journal observation used by the reservation controller. -/
public def executionReader (raw : Reader ByteArray ByteArray ByteArray) :
    Reader ByteArray (Iets.Report × String) ObservedTerminal :=
  readWith raw decodeReport decodeObservedTerminal (·.outcome)

/-- Replay this attempt through the streaming evaluator interface. A local
polling failure is separate from an observed producer exit. -/
public def backend (raw : Reader ByteArray ByteArray ByteArray)
    (attempt : Attempt) (source : ByteArray) (limit : Nat) (polling : Remote.Polling) :
    Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Remote.Error TerminalOutcome) :=
  Remote.backend (reader raw) attempt source limit polling fun (report, _) =>
    (report.name, report.result)

end Hydra.Evaluator.IetsJournal
