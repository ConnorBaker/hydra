module

public import HydraAdmission.LiveAdmission
public import HydraCompletionApi.ResourceReservation.Json
import HydraEvaluation.IetsInventoryProfile.Binding
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraQueue.DurableQueue.RequestRange
import all HydraQueueSQLite.DurableQueue.Pins.Core
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraAdmission.EvaluationEnrollment
import HydraQueue.DurableQueue.RealizationEnrollment
import HydraCompletionSQLite.History
import HydraFoundation.Config
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client

/-! Read one scheduled selection from an already provisioned, pinned named
queue. The reads rely on protected paths and immutable registrations, first
answers and grants across calls. There is no transaction spanning the files. -/

namespace Hydra.Controller.DurableQueue.SQLiteSelection

open Completion Evaluator NamedEvaluationMaterialization
open Completion.ResourceReservation (Limit)
open Lean (Json toJson fromJson?)

private def json (bytes : ByteArray) : IO Json := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8 in registration")
  IO.ofExcept (Json.parse text)

private def pins (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) : IO (LedgerLineage × RegistrationSource) := do
  let source ← Sql.readOnlySQLite sqlite registrations DurableQueue.Pins.source
  let pool ← Sql.readOnlySQLite sqlite ledger
    "SELECT lower(hex(name)) FROM hydra_resource_reserved_scope WHERE singleton = 1;"
  let some pool := (Sql.decodeBlob pool).bind String.fromUTF8?
    | throw (IO.userError "missing named resource pool")
  IO.ofExcept (ResourceReservedSQLite.validateLimits pool limits)
  let row ← Sql.readOnlySQLite sqlite ledger (← DurableQueue.Pins.ledger pool limits)
  let some identity := DurableQueue.Pins.decode source row
    | throw (IO.userError "inconsistent queue, limits or registration history")
  unless identity.history == history && identity.scope == scope && source.endsWith (":" ++ scope) do
    throw (IO.userError "expected a registration source pinned to this named queue")
  let guardSql := DurableQueue.Pins.sourceGuard (DurableQueue.Pins.sourceMatches source)
  return (SQLiteHistory.atIdentity identity.domain history sqlite ledger, ⟨registrations, guardSql⟩)

private def evaluator (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (limits : Array Limit) (attempt : Journal.Attempt) (binding : ByteArray) :
    IO ResourceReservedSQLite.RecordedGrant := do
  discard <| IO.ofExcept (EvaluationEnrollment.Schedule.decode (← json binding))
  let offers ← DurableQueue.placements (.named limits) binding (some attempt)
  let key : Key := ⟨attempt.invocation, attempt.number⟩
  let row ← SQLiteHistory.queryPinned lineage sqlite ledger s!"
    SELECT operation FROM hydra_resource_reserved_grants
    WHERE {SQLiteHistory.keyCondition key} AND assignment IS NOT NULL;"
  let some operation := row.toNat?
    | throw (IO.userError "expected one successful evaluation grant")
  let operation := UInt64.ofNat operation
  unless toString operation == row do throw (IO.userError "invalid evaluator operation")
  let grant ← ResourceReservedSQLite.recordedGrant sqlite ledger key operation lineage
  unless DurableQueue.hasExactOffer offers grant.call do
    throw (IO.userError "evaluation grant outside the registered schedule")
  return grant

private def policy (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (limits : Array Limit) : IO (SQLite.Scope × Array Rule) := do
  let row ← SQLiteHistory.queryPinned lineage sqlite ledger
    "SELECT lower(hex(binding)) FROM hydra_queue_report_policy WHERE singleton = 1;"
  let some bytes := Sql.decodeBlob row | throw (IO.userError "missing report policy")
  let selections ← IO.ofExcept (fromJson? (← json bytes))
  IO.ofExcept (validation limits ⟨selections, none⟩)
  return (⟨lineage, bytes⟩, selections)

private def positive (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (grant : ResourceReservedSQLite.RecordedGrant) (job : List String) (ordinal : Nat) :
    IO Iets.Job := do
  let invalid := IO.userError "missing first positive report checkpoint"
  unless ordinal < (← SQLite.position sqlite ledger scope grant).next do throw invalid
  let row ← SQLite.readGrant sqlite ledger scope grant s!"
    SELECT ordinal || ':' || lower(hex(report)) FROM hydra_queue_report_rows
    WHERE {SQLite.key grant} AND name = X'{Sql.encodeBlob (toJson job).compress.toUTF8}'
    ORDER BY length(ordinal), ordinal LIMIT 1;"
  let [index, raw] := row.splitOn ":" | throw invalid
  unless index == toString ordinal do throw invalid
  let some bytes := Sql.decodeBlob raw | throw invalid
  let (report, _) ← IO.ofExcept (IetsJournal.decodeReport bytes)
  unless report.name == job do throw invalid
  let .ok value := report.result | throw invalid
  return value

/-- A scheduled realization and the first checkpointed report that justified
its registered alternatives. The report preserves the evaluator attribution. -/
public structure Selection where
  /-- The request and generation assigned to the registered output. -/
  key : Key
  /-- The derivation path from the first positive report for the job. -/
  derivation : String
  /-- The selected output path when the evaluator already knows it. -/
  path : Option String
  /-- The registered worker alternatives with their original launch descriptors. -/
  offers : Array (LiveAdmission.Placement UInt64 UInt64 String)
  /-- The exact headless report retained in the registration evidence. -/
  report : Json
  /-- The complete registered launch used to recover the evaluator grant. -/
  registration : Json

/-- Recover the exact registered job and output, with its persisted positive
report citation. A registered intent can precede the report checkpoint.
Wait for that first answer, without requiring an evaluator seal. -/
public def read (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) (project jobset trigger : String) (invocation : UInt64)
    (job : List String) (output : String) : IO Selection := do
  let (lineage, source) ← pins sqlite registrations ledger history scope limits
  let some run ← SQLiteJobsetRunRegistry.lookupExisting sqlite registrations
      (toJson (project, jobset)).compress.toUTF8 trigger.toUTF8
    | throw (IO.userError "unknown jobset trigger")
  unless run.attempt == ⟨invocation, 0⟩ && invocation < DurableQueue.firstRealization do
    throw (IO.userError "wrong scheduled invocation")
  let intents ← SQLiteRealizationRegistration.byAttempt sqlite registrations run.attempt
  let #[(intent, key)] := intents.filter (fun (i, _) =>
      i.origin.attempt == run.attempt && i.origin.name == job && i.origin.selection == output)
    | throw (IO.userError "expected one registered job output")
  unless key.generation == 0 && DurableQueue.firstRealization ≤ key.request do
    throw (IO.userError "wrong realization key space")
  let grant ← evaluator sqlite ledger lineage limits run.attempt run.binding
  let work ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret grant.call.request.descriptor)
  let mode ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
  unless work.attempt == run.attempt && mode.isNone do
    throw (IO.userError "expected the registered attempt and ordinary evaluator reports")
  let (reportScope, selections) ← policy sqlite ledger lineage limits
  let rules := rulesFor selections work
  checkSelections sqlite source grant rules
  let value ← positive sqlite ledger reportScope grant job intent.ordinal
  let #[(_, path)] := value.outputs.filter (·.1 == output)
    | throw (IO.userError "expected one entry for the selected output")
  let report : Accepted := ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
    intent.ordinal, job, value⟩
  let expected ← IO.ofExcept (evidence limits rules grant report output)
  unless intent.evidence == expected do throw (IO.userError "inconsistent registered report citation")
  let offers ← DurableQueue.placements (.named limits) expected
  if offers.isEmpty then throw (IO.userError "missing registered worker offers")
  let reference ← IO.ofExcept (Hydra.Config.decodeObj (← json expected)
    (Hydra.Config.field (α := Json) · "headlessReport"))
  return ⟨key, value.drvPath, path, offers, reference, ← json run.binding⟩

end Hydra.Controller.DurableQueue.SQLiteSelection
