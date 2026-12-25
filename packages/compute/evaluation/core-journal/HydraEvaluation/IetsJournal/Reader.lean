module

public import HydraEvaluationApi.Terminal
public import HydraNixApi.Iets.Report
public import HydraIngestion.Remote
import HydraEvaluationApi.ExecutionEvidence
import HydraFoundation.Hex
import HydraStoreApi.Evaluation
import HydraIngestion.EvaluationIngestion
import HydraIngestion.ReportStream

/-! Interpret retained Iets reports and execution evidence using the supplied
journal reader. A replay does not need access to the evaluator process. -/

namespace Hydra.Evaluator.IetsJournal

open Lean Journal

private structure JoinedJson where
  managedIets : Nat
  invocation : UInt64
  attempt : UInt64
  source : Array Nat
  unit : String
  outcome : Json
  deriving FromJson, ToJson

/-- Recover the command nonce from an exact managed evaluator unit name. -/
public def commandNonce? (unit : String) : Option String := do
  let nonce := (unit.drop 11 |>.dropEnd 8).toString
  guard (unit.startsWith "hydra-iets-" && unit.endsWith ".service" && nonce.length == 32 &&
    nonce.toList.all Hydra.Hex.isLowerHexDigit)
  return nonce

private def decodeTerminalEnvelope (bytes : ByteArray) :
    Except String (TerminalOutcome × Option JoinedJson) := do
  let some text := String.fromUTF8? bytes | throw "terminal observation is not UTF-8"
  let json ← Json.parse text
  if json.getObj?.toOption.any (·.contains "managedIets") then
    let record : JoinedJson ← fromJson? json
    unless (toJson record).compress == text && record.managedIets == 1 &&
        (commandNonce? record.unit).isSome && record.source.all (· < 256) do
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
  guard (commandNonce? unit).isSome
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

/-- Canonicalize an Iets report JSON value by validating its report structure
and erasing volatile `stats` telemetry before compact serialization. -/
@[expose] public def canonicalizeReportJson (value : Json) : Except String String :=
  match value with
  | .obj obj =>
    match Iets.decodeReport (.obj obj) with
    | .ok _ => .ok (Json.obj (obj.erase "stats")).compress
    | .error err => .error err
  | _ => .error "JSON object expected"

/-- Parse and canonicalize a single JSONL report line, omitting volatile `stats`. -/
@[expose] public def canonicalizeReportLine (line : String) : Except String String := do
  canonicalizeReportJson (← Json.parse line)

/-- Retain the deterministic report bytes (with volatile `stats` removed) for
profiles opting into `"deterministicReports": true`. -/
public def encodeDeterministicReport (event : Iets.Report × String) : ByteArray :=
  match canonicalizeReportLine event.2 with
  | .ok canonical => canonical.toUTF8
  | .error _ => event.2.toUTF8

/-- Recover the parsed report and the original JSONL text. -/
public def decodeReport (bytes : ByteArray) : Except String (Iets.Report × String) := do
  let some line := String.fromUTF8? bytes | throw "Iets report is not UTF-8"
  return (← Iets.parseLine line, line)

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
  intro reports marker
  let discovery := (reports.project source (some marker)).discovery
  change discovery.lookup name = .unknown
  have missing : reports.report name = none := by
    simp [reports, ReportStream.Reports.report, ReportStream.Reports.empty]
  have noReport : discovery.report name = none := by
    simp [discovery, Hydra.Evaluation.Prefix.discovery, ReportStream.Reports.project_report, missing]
  refine (Hydra.Evaluation.Discovery.lookup_unknown_iff discovery name).mpr ⟨noReport, ?_⟩
  intro covered
  have absent := (Hydra.Evaluation.Discovery.lookup_absent_iff discovery name).mpr ⟨noReport, covered⟩
  exact ((reports.lookup_absent_iff source marker name).mp absent).2.2

/-- Check a producer's payloads, including any count constraint on the marker. -/
public def payloadDecoder {Source Event Outcome : Type}
    (decodeRow : ByteArray → Except String Event)
    (interpret : Attempt → Source → ByteArray → Except String Outcome)
    (logical : Outcome → TerminalOutcome) : Remote.PayloadDecoder Source Event Outcome where
  report := fun ordinal bytes => (decodeRow bytes).mapError fun error =>
    s!"cannot read Iets report at ordinal {ordinal}: {error}"
  terminal := fun attempt source count bytes => do
    let outcome ← (interpret attempt source bytes).mapError fun error =>
      s!"cannot read Iets terminal observation: {error}"
    unless (logical outcome).validReportCount count do
      throw "a prelaunch refusal must have zero reports"
    return outcome

/-- Interpret one committed page without changing its binding, ordinals, or
marker count. An invalid payload fails the read before exposing any of its reports. -/
public def readWith {Source Event Outcome : Type} (raw : Reader Source ByteArray ByteArray)
    (decodeRow : ByteArray → Except String Event)
    (interpret : Attempt → Source → ByteArray → Except String Outcome)
    (logical : Outcome → TerminalOutcome) : Reader Source Event Outcome :=
  (payloadDecoder decodeRow interpret logical).reader raw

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
