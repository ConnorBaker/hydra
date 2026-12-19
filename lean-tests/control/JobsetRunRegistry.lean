import HydraRegistry.JobsetRunRegistry
import HydraRegistrySQLite.JobsetRunRegistry
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationSQLite.Journal

open Hydra.Controller Hydra.Evaluator

private def scope := "project:nightly".toUTF8
private def trigger := ByteArray.mk #[0, 255, 58, 10]
private def request := ByteArray.mk #[254, 0]
private def binding := "explicit source and arguments".toUTF8
private def firstLine :=
  "{\"attrPath\":[\"a.b\",\"job\"],\"drvPath\":\"/nix/store/example.drv\",\"outputs\":{\"out\":null}}"

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def record (sqlite database : System.FilePath) : IO Unit := do
  let lookup := SQLiteJobsetRunRegistry.lookupExisting sqlite database scope trigger
  let .error _ ← lookup.toBaseIO | throw (IO.userError "unavailable history looked empty")
  require (!(← database.pathExists)) "trigger lookup created the missing database"
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  require (← lookup.map Option.isNone) "unregistered trigger has a binding"
  let journal ← SQLiteJournal.openJournal sqlite database
  let .accepted run ← registry.ensure scope trigger request binding
    | throw (IO.userError "fresh trigger was not accepted")
  require (run.attempt == ⟨1, 0⟩) "expected the first invocation and initial attempt"
  let report ← IO.ofExcept ((Iets.parseLine firstLine).mapError IO.userError)
  let backend : Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit) :=
    ⟨fun (report, _) => (report.name, report.result), fun emit => do
      emit (report, firstLine)
      return .ok ()⟩
  let .ok (.sealed evidence) ← EvaluationWork.run journal run.descriptor (fun _ => backend)
      IetsJournal.encodeReport IetsJournal.observeTerminal
    | throw (IO.userError "evaluation report and seal were not recorded")
  require (evidence.terminal.reportCount == 1) "expected the report count at the seal"

private def recover (sqlite database : System.FilePath) : IO Unit := do
  let some saved ← SQLiteJobsetRunRegistry.lookupExisting sqlite database scope trigger
    | throw (IO.userError "missing trigger in the retained history")
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let journal ← SQLiteJournal.openJournal sqlite database
  let some bound ← registry.lookup scope trigger | throw (IO.userError "committed trigger was lost")
  require (bound.attempt == saved.attempt && bound.binding == saved.binding && bound.request == saved.request)
    "opening the registry changed the observed trigger"
  let .replayed original ← registry.ensure scope trigger request "new resolution candidate".toUTF8
    | throw (IO.userError "exact trigger retry did not replay")
  require (bound.attempt == original.attempt && original.attempt == ⟨1, 0⟩ &&
    original.binding.data == binding.data && original.request.data == request.data)
    "exact retry changed the original run, request, or source binding"
  let .conflict ← registry.ensure scope trigger ByteArray.empty binding
    | throw (IO.userError "changed request at the same trigger did not conflict")
  let .accepted fresh ← registry.ensure scope "new trigger".toUTF8 request binding
    | throw (IO.userError "fresh trigger for the same inputs did not allocate a run")
  require (fresh.attempt == ⟨2, 0⟩) "fresh trigger reused the original invocation"
  -- Capture opaque events without assigning them job names or interpreting their bytes.
  let produce := fun (input : ByteArray) (emit : ByteArray → IO Unit) => do
    require (input.data == binding.data) "producer received the wrong input"
    emit trigger
    emit request
    return binding
  let .ok (.sealed committed) ← EvaluationWork.runStream journal fresh.descriptor produce id some
    | throw (IO.userError "opaque stream was not sealed")
  require (committed.terminal == ⟨2, binding⟩) "opaque stream lost its terminal observation"
  let replay : ByteArray → (ByteArray → IO Unit) → IO ByteArray := fun _ _ =>
    throw (IO.userError "replay restarted an existing producer")
  let .ok (.sealed recovered) ← EvaluationWork.runStream journal fresh.descriptor replay id some
    | throw (IO.userError "a one-report page did not recover the full stream seal")
  require (recovered.terminal == committed.terminal && recovered.descriptor.attempt == fresh.attempt &&
      recovered.descriptor.input.data == binding.data) "replay changed the stream evidence"
  let .page retained ← journal.reader.readPage fresh.attempt 0 2
    | throw (IO.userError "opaque stream disappeared")
  let #[⟨0, firstBytes⟩, ⟨1, secondBytes⟩] := retained.reports
    | throw (IO.userError "opaque stream lost report ordinals")
  require (firstBytes.data == trigger.data && secondBytes.data == request.data)
    "capture changed the opaque report bytes"
  let .accepted other ← registry.ensure "different scope".toUTF8 trigger request binding
    | throw (IO.userError "same trigger in different scope did not allocate independently")
  require (other.attempt == ⟨3, 0⟩) "different scope reused an evaluator invocation"
  let .replayed _ ← registry.ensure scope trigger request "another resolution candidate".toUTF8
    | throw (IO.userError "original trigger did not replay after another registration")
  let some (latestTrigger, latest) ← registry.latest scope
    | throw (IO.userError "scope lost its latest run")
  require (latestTrigger.data == "new trigger".toUTF8.data && latest.attempt == fresh.attempt)
    "replay or another scope changed the latest fresh registration"
  let #[(found, first), (_, second)] ← registry.inventory scope
    | throw (IO.userError "inventory did not recover the two accepted occurrences")
  require (found.data == trigger.data && first.attempt == original.attempt && second.attempt == fresh.attempt)
    "inventory changed the original trigger bytes or allocated identities"
  let #[(firstToken, firstPage)] ← registry.page scope 0 1
    | throw (IO.userError "expected one retained run at the first page")
  require (firstToken.data == trigger.data && firstPage.attempt == original.attempt)
    "the first page changed the original receipt"
  let .accepted later ← registry.ensure scope "later trigger".toUTF8 request binding
    | throw (IO.userError "could not append a run between inventory pages")
  let #[(_, secondPage), (_, thirdPage)] ← registry.page scope firstPage.attempt.invocation 2
    | throw (IO.userError "expected two later runs in scope")
  require (secondPage.attempt == fresh.attempt && thirdPage.attempt == later.attempt)
    "the exclusive cursor repeated an entry, missed a later run, or crossed scopes"
  require (← (registry.page scope later.attempt.invocation 1).map Array.isEmpty)
    "expected an empty tail page"
  require (← (registry.page scope 0 0).map Array.isEmpty) "zero limit returned a run"
  let .page page ← (IetsJournal.reader journal.reader).readPage original.attempt 0 8
    | throw (IO.userError "fresh controller could not read the original attempt")
  let #[{ ordinal := 0, report := (report, raw) }] := page.reports
    | throw (IO.userError "the original report ordinal was lost")
  require (page.source.data == original.binding.data && report.name == ["a.b", "job"] && raw == firstLine)
    "recovered report was attributed to another source or changed"
  require (page.terminal == some ⟨1, .completed⟩) "the recovered report seal changed"
  IO.println "Recovered the original run, attributed report, and seal in an independent Lean process"

def main : List String → IO Unit
  | ["record", sqlite, database] => record sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | _ => throw (IO.userError "expected record|recover SQLITE DATABASE")
