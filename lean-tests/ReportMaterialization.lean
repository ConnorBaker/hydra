import Hydra.Controller.ReportMaterialization

/- Run with `lake env lean --run lean-tests/ReportMaterialization.lean`. -/

open Hydra.Completion (Key)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Realization.Registration (Intent)

private abbrev Evidence := String × String
private abbrev Selected := Intent Attempt (List String) String Evidence
private abbrev Model := Hydra.Realization.Registration.State Attempt (List String) String Evidence

private def attempt : Attempt := ⟨54, 2⟩
private def original : InputObservation UInt64 String String := ⟨97, "locked revision", "timer occurrence"⟩

private def manifest (source : InputObservation UInt64 String String) : String :=
  (Lean.toJson [toString source.id, source.effectiveInputs, source.provenance]).compress

private def rawReports : Array ByteArray := #[
  "{\"attrPath\":[\"ci\",\"first\"],\"drvPath\":\"first.drv\",\"outputs\":{\"out\":null,\"debug\":null}}".toUTF8,
  "{\"attrPath\":[\"ci\",\"second\"],\"drvPath\":\"second.drv\",\"outputs\":{\"out\":null}}".toUTF8,
  "{ \"outputs\": { \"debug\": null, \"out\": null }, \"drvPath\": \"first.drv\", \"attrPath\": [\"ci\",\"first\"] }".toUTF8
]

private def check (message : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError message)

def main : IO Unit := do
  let cursors ← IO.mkRef (#[] : Array Nat)
  let rawReader : Reader String ByteArray ByteArray := ⟨fun requested start limit => do
    cursors.modify (·.push start)
    if requested != attempt then return .unknown
    if start > rawReports.size then return .offsetAhead rawReports.size
    let reports := (rawReports.extract start (start + limit)).mapIdx fun index report => ⟨start + index, report⟩
    let terminal := if start == rawReports.size then
      some ⟨rawReports.size, IetsJournal.encodeTerminal (.commandFailed 7 "late evaluator failure")⟩
    else none
    return .page ⟨attempt, manifest original, start, reports, terminal⟩⟩
  let reader := IetsJournal.reader rawReader
  let model ← IO.mkRef (Hydra.Realization.Registration.State.empty 101 : Model)
  let acknowledged ← IO.mkRef (#[] : Array (Selected × Key))
  let attempts ← IO.mkRef (#[] : Array Selected)
  let dropped ← IO.mkRef false
  let registry : Registry Attempt (List String) String Evidence := {
    ensure := fun intent => do
      attempts.modify (·.push intent)
      let prior ← model.get
      let (receipt, next) := prior.ensure 200 intent
      model.set next
      if let .registered key := receipt then
        if next.next > prior.next then acknowledged.modify (·.push (intent, key))
        if intent.ordinal == 1 && !(← dropped.get) then
          dropped.set true
          throw (IO.userError "reply lost after durable registration")
      return receipt
    observe := acknowledged.get
  }
  let initial := State.initial attempt original manifest
  let select := fun (report : AcceptedReport UInt64 String String) =>
    if report.job.outputs.any (fun output => output.1 == "debug") then #["out", "debug"] else #["out"]
  let evidence := fun (report : AcceptedReport UInt64 String String) (_ : String) =>
    (manifest report.source, report.job.drvPath)
  let apply := fun state => step reader registry state 3 select evidence

  let .error (.registrationIO 1 (.userError "reply lost after durable registration")) ← apply initial
    | throw (IO.userError "lost registration reply unexpectedly returned a checkpoint")
  check "initial cursor or table advanced after the failed page"
    (initial.cursor.next == 0 && initial.table.reports.isEmpty)
  let committed ← registry.observe
  check "the failure fixture must commit all three selected intents" (committed.size == 3)

  let .ok recovered ← apply initial | throw (IO.userError "replaying the unchanged page failed")
  check "retry did not return the same registered intents and keys"
    (decide (recovered.registrations = committed))
  check "each selected intent should be attempted once per application"
    (decide ((← attempts.get) = (committed ++ committed).map Prod.fst))
  check "retry allocated a new key" ((← model.get).next == 104)
  check "registration lost the attempt, original input, or canonical ordinal"
    (committed.all fun (intent, _) => intent.origin.attempt == attempt &&
      intent.evidence.1 == manifest original &&
      if intent.origin.name == ["ci", "first"] then intent.ordinal == 0 else intent.ordinal == 1)
  check "raw duplicate created another intent or blocked progress"
    (recovered.state.cursor.next == 3 && recovered.state.table.reports.size == 2)
  let .open := recovered.state.table.phase | throw (IO.userError "positive page prematurely closed evaluation")

  let .ok finished ← apply recovered.state | throw (IO.userError "reading the late outcome failed")
  let .sealed (.commandFailed 7 "late evaluator failure") none := finished.state.table.phase
    | throw (IO.userError "late evaluator failure was lost or produced coverage")
  check "late outcome erased accepted reports or emitted new intents"
    (finished.state.table.reports.size == 2 && finished.registrations.isEmpty)
  check "failed page or replay caused a skipped read" ((← cursors.get) == #[0, 0, 3])
  IO.println "report materialization passed"
