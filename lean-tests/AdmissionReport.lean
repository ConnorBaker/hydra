import Hydra.Controller.AdmissionReport
import Hydra.Controller.DurableQueue
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Completion.ReservedSQLite
import Hydra.Completion.SQLiteHistory

open Hydra.Completion Hydra.Controller
open Lean (Json toJson)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def text (json : Json) (key : String) : IO String :=
  IO.ofExcept (json.getObjValAs? String key)

private def reportLines (output : String) : IO (List Json) :=
  (output.splitOn "\n").filter (!·.isEmpty) |>.mapM (IO.ofExcept ∘ Json.parse)

private def launch (scheduler : String) (config : System.FilePath) : IO IO.Process.Output :=
  IO.Process.output { cmd := scheduler, args := #["reconcile", config.toString, "--once"] }

private def queueFixture (scheduler : String) (sqlite directory : System.FilePath) : IO Unit := do
  let source := directory / "enrollments.sqlite"
  let ledger := directory / "reservations.sqlite"
  let config := directory / "queue.json"
  let pool := "fixture capacity"
  let operation : UInt64 := 18446744073709551615
  let configJson := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("slots", toJson (1 : Nat)), ("evaluationScopes", toJson #["builds"]),
    ("reportAuthority", toJson "fixture authority")]
  IO.FS.writeFile config configJson.compress
  let initialized ← launch scheduler config
  expect (initialized.exitCode == 0 && initialized.stderr.isEmpty) "could not initialize queue"
  let evaluator ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let .accepted run ← evaluator.ensure "builds".toUTF8 "input".toUTF8 ByteArray.empty
    "{\"placements\":[]}".toUTF8 | throw (IO.userError "missing fixture evaluation")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let secret := "private invocation descriptor"
  let placements := Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "build-on-a"), ("worker", toJson "worker-a"), ("operation", toJson (toString operation)),
    ("claimant", toJson "22"), ("descriptor", toJson secret)]])]
  let .registered key ← intents.ensure
    ⟨⟨run.attempt, ["example"], "out"⟩, 0, placements.compress.toUTF8⟩
    | throw (IO.userError "missing fixture realization")
  let query := SQLiteHistory.query sqlite ledger
  discard <| query "CREATE TRIGGER fail_receipt BEFORE UPDATE OF receipt ON hydra_grant_proposals
    BEGIN SELECT RAISE(ABORT, 'receipt write unavailable'); END;"
  let original ← launch scheduler config
  let [plan, submitted] ← reportLines original.stdout
    | throw (IO.userError "reporting mode emitted an unexpected record stream")
  expect (original.exitCode != 0 && original.stderr.contains "receipt write unavailable" &&
    !original.stdout.contains secret && !original.stdout.contains "receipt write unavailable")
    "a reporting failure appeared successful or exposed protected data"
  expect ((← text plan "event") == "planning" && (← text plan "status") == "proposed" &&
    (← text plan "mode") == "inline" && !(plan.getObjVal? "phaseAdvice").isOk &&
    (← text plan "authority") == "fixture authority" && (← text plan "pool") == pool)
    "planning advice lost its authoritative scope labels"
  let #[choice] ← IO.ofExcept (plan.getObjValAs? (Array Json) "selections")
    | throw (IO.userError "the report omitted the offered placement")
  expect ((← text choice "alternative") == "build-on-a" && (← text choice "machine") == "worker-a" &&
    (← text choice "kind") == "realization" &&
    (← IO.ofExcept (choice.getObjValAs? (Array String) "charges")) == #["1"])
    "the report lost the selected alternative's attributed charge"
  expect ((← text submitted "event") == "admission" && (← text submitted "stage") == "submission" &&
    (← text submitted "status") == "grantReceipt" && (← text submitted "journalSettlement") == "uncertain" &&
    (← text submitted "session") == (← text plan "session"))
    "the authority grant and uncertain caller settlement were conflated"
  let checkOriginal := fun event => do
    expect ((← text event "request") == toString key.request &&
      (← text event "generation") == toString key.generation && (← text event "operation") == toString operation)
      "the report changed the original call's numeric identity"
  checkOriginal choice
  checkOriginal submitted
  let store ← ReservedSQLite.openStore sqlite ledger pool 1
  let some before ← store.dispatch key | throw (IO.userError "no authoritative grant was retained")
  expect ((← text submitted "assignment") == toString before.assignment && before.descriptor == secret)
    "the report confused the authoritative assignment with a different attempt"

  discard <| query "DROP TRIGGER fail_receipt;"
  let retry ← launch scheduler config
  let [empty, recovered] ← reportLines retry.stdout | throw (IO.userError "missing recovery report")
  expect (retry.exitCode == 0 && retry.stderr.isEmpty && (← text recovered "stage") == "recovery" &&
    (← text recovered "status") == "grantReceipt" && (← text recovered "journalSettlement") == "settled" &&
    (← text recovered "assignment") == toString before.assignment &&
    (← text recovered "session") != (← text submitted "session"))
    "restarting the queue failed to correlate the original grant"
  expect ((← text empty "status") == "proposed" &&
    (← IO.ofExcept (empty.getObjValAs? (Array Json) "selections")).isEmpty)
    "valid empty advice was reported as unavailable"
  checkOriginal recovered
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger pool
  expect ((← journal.pending).isEmpty && (← store.held) == #[(key, before.assignment)])
    "reporting prepared a second grant or lost the original hold"

private def invalidAdviceFixture : IO Unit := do
  let session ← AdmissionReport.Session.open "fixture authority" "fixture capacity" .remote
  let offers ← IO.ofExcept (Planning.Offers.capture "ready-example" #[]
    (#[] : Array (Planning.OfferedRequest UInt64 UInt64 String)))
  let observe := session.observePlanning (pure 9)
  -- A malformed hard plan must fail before consulting a forecast.
  let unexpected : Planning.OfferedRefinement UInt64 UInt64 String :=
    fun _ _ => throw (IO.userError "compared invalid incumbent")
  let .error (.invalidPlan _) ← Planning.candidates offers
    (fun _ => pure (.ok ⟨"other-snapshot", #[]⟩ : Except String _)) (some observe) (some unexpected)
    | throw (IO.userError "a reply with an unrelated identity became a proposal")
  let .error (.plannerRejected _) ← Planning.candidates offers
    (fun _ => pure (.error "private peer details" : Except String _)) (some observe)
    | throw (IO.userError "a planner error became a proposal")
  let .error (.plannerIO _) ← Planning.candidates offers
    (fun _ => throw (IO.userError "private timeout detail")) (some observe)
    | throw (IO.userError "a transport error became a proposal")
  let records ← IO.mkRef (#[] : Array String)
  session.finish 9 #[] #[] (fun line => records.modify (·.push line))
  let raw ← records.get
  let lines ← raw.mapM (IO.ofExcept ∘ Json.parse)
  expect ((← lines.mapM (text · "status")) == #["invalidPlan", "plannerError", "plannerUnavailable"] &&
    (← lines.mapM (fun line => IO.ofExcept (line.getObjValAs? Nat "batch"))) == #[0, 1, 2] &&
    (lines.all fun line => !(line.getObjVal? "selections").isOk && !(line.getObjVal? "phaseAdvice").isOk) &&
    raw.all (fun line => !line.contains "private"))
    "invalid, rejected, and unavailable replies must be distinguishable from empty advice"
  let triedSink ← IO.mkRef false
  session.finish 9 #[.interrupted] #[] fun _ => do
    triedSink.set true
    throw (IO.userError "diagnostic sink unavailable")
  expect (← triedSink.get) "the diagnostic sink failure was never exercised"

def main (arguments : List String) : IO Unit := do
  let [scheduler, sqlite] := arguments | throw (IO.userError "expected scheduler and SQLite executables")
  invalidAdviceFixture
  IO.FS.withTempDir (queueFixture scheduler (System.FilePath.mk sqlite))
