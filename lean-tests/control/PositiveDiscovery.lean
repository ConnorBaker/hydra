import HydraRegistryLaws.Execution.RealizationRegistration
import HydraQueueSQLite.NamedEvaluationMaterialization
import HydraEvaluation.ReportRanges.Reader
import HydraQueueNixLaws.ReportMaterialization.Derivation
import HydraEvaluationLaws.ReportRanges.Reader

open Hydra.Controller.PositiveDiscovery
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller.ReportMaterialization (State step)
open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)

private def attempt : Attempt := ⟨42, 3⟩
private def input : InputObservation Nat String String := ⟨7, "locked revision", "trigger 7"⟩
private def binding := "configured producer profile and operation token".toUTF8
private def name := ["ci", "job"]

private def job :=
  r#"{"attrPath":["ci","job"],"drvPath":"/nix/store/job.drv","outputs":{"out":"/nix/store/job","debug":null}}"#

private def diagnostic := r#"{"attrPath":["ci.job"],"error":"different name","fatal":false}"#

private def rawReader (source : ByteArray) : Reader ByteArray ByteArray ByteArray :=
  ⟨fun _ _ _ => pure (.page ⟨attempt, source, 0,
    #[⟨0, job.toUTF8⟩, ⟨1, diagnostic.toUTF8⟩, ⟨2, job.toUTF8⟩], none⟩)⟩

private def graph (root outputBasename : String) : String :=
  let template := r#"{
    "version":4,"derivations":{"ROOT":{
      "version":4,"system":"x86_64-linux",
      "outputs":{"out":{"path":"OUTPUT"},"debug":{"hashAlgo":"sha256","method":"nar"}},
      "inputs":{
        "drvs":{"generator.drv":{"outputs":["generated"],"dynamicOutputs":{
          "generated":{"outputs":["dev"],"dynamicOutputs":{}}
        }}},"srcs":["source"]
      }
    }}
  }"#
  (template.replace "ROOT" root).replace "OUTPUT" outputBasename

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def document (root outputBasename : String) : IO DerivationJson.Document :=
  IO.ofExcept ((DerivationJson.parse (graph root outputBasename)).mapError (IO.userError ∘ reprStr))

open Hydra.Evaluator.ReportRanges (Request Fragment pullM)
open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs)
open Hydra.Controller.ReportMaterialization.Core (notify)

-- Change only the second fragment. A failed pull supplies no page to the classifier.
private def ranges (ordinal : Nat) (line : String) (edit : Fragment → Fragment := id) := do
  let bytes := line.toUTF8
  let req : Request := ⟨some "producer", attempt, ordinal, (bytes.size + 1) / 2⟩
  pullM (m := IO) req 2 (fun offset => do
    let fragment : Fragment := ⟨req.authority, ⟨attempt, ordinal, offset, ⟨bytes.size, binding⟩,
      none, bytes.extract offset (offset + req.limit)⟩⟩
    return .ok (if offset == 0 then fragment else edit fragment)) id

private def checkReplay : IO Unit := do
  for edit in ([
      fun f => { f with echo := some "other" },
      fun f => { f with chunk.attempt := ⟨42, 4⟩ },
      fun f => { f with chunk.attempt := ⟨43, 3⟩ },
      fun f => { f with chunk.offset := 0 },
      fun f => { f with chunk.ordinal := 1 }] : List (Fragment → Fragment)) do
    let .error _ ← ranges 0 job edit
      | throw (IO.userError "a misattributed or reordered range produced a page")
  let initial : State ByteArray Nat String String := State.initial attempt input (fun _ => binding)
  let rule : Rule := {
    authority := "producer", profile := "ci", name, output := "debug",
    originStore := "local", placements := #[] }
  let model ← IO.mkRef (Hydra.Realization.Registration.State.empty 17 :
    Hydra.Realization.Registration.State Attempt (List String) String Iets.Job)
  let calls ← IO.mkRef 0
  let registry : Registry Attempt (List String) String Iets.Job := {
    ensure := fun intent => do
      calls.modify (· + 1)
      model.modifyGet (·.ensure 18 intent)
    observe := pure #[]
  }
  let receipts ← IO.mkRef (#[] : Array Hydra.Completion.Key)
  let apply := fun state line => do
    let reader : Reader ByteArray ByteArray ByteArray := ⟨fun _ ordinal _ => do
      let (_, page) ← IO.ofExcept ((← ranges ordinal line).mapError IO.userError)
      return page⟩
    step (IetsJournal.reader reader) registry state 1
      (fun c => selectedOutputs #[rule] c.name c.job) (fun c _ => c.job)
      (fun _ key => receipts.modify (·.push key))

  -- The reader always returns the original, valid page, even when the
  -- caller requests the same bytes for another attempt or binding.
  for crossed in ([⟨43, 3⟩, ⟨42, 4⟩] : List Attempt) do
    let .error (.remote .wrongAttempt) ← apply (State.initial crossed input (fun _ => binding)) job
      | throw (IO.userError "a valid page crossed evaluation attempts")
  let .error (.remote .wrongSource) ← apply (State.initial attempt input (fun _ => "other".toUTF8)) job
    | throw (IO.userError "a valid page crossed source bindings")
  require ((← calls.get) == 0 && (← receipts.get).isEmpty)
    "a rejected page called the registry or its receipt callback"
  let .ok first ← apply initial job | throw (IO.userError "missing first registration")
  let #[(item, _)] := first.registrations | throw (IO.userError "expected one registration")
  require (item.origin == ⟨attempt, name, "debug"⟩ && item.ordinal == 0)
    "the registration changed the selected unresolved output or its origin"
  let (prior, .error (.io _)) ← notify initial first (fun _ => throw (IO.userError "cut"))
    | throw (IO.userError "a failed notification advanced the checkpoint")
  require ((check prior attempt binding 0 name).isNone && (← receipts.get) == #[⟨17, 0⟩])
    "a receipt alone exposed a citation or was lost at the cut"
  let .ok retry ← apply prior job | throw (IO.userError "lost registration on retry")
  let (saved, .ok ()) ← notify prior retry (fun _ => pure ())
    | throw (IO.userError "could not save the retried page")
  let duplicate := r#"{"attrPath":["ci","job"],"drvPath":"/nix/store/job.drv","outputs":{"debug":null,"out":"/nix/store/job"}}"#
  let .ok later ← apply saved duplicate | throw (IO.userError "incompatible duplicate")
  let some cited := check later.state attempt binding 0 name
    | throw (IO.userError "lost the original positive citation")
  require (item.evidence == cited.job && cited.job.outputs.contains ("debug", none))
    "the registration did not cite the unresolved output of the original job"
  require (later.state.cursor.outcome.isNone && cited.line == job &&
    (check later.state attempt binding 1 name).isNone && later.registrations.isEmpty &&
    (← receipts.get) == #[⟨17, 0⟩, ⟨17, 0⟩])
    "replay changed the key or a duplicate replaced the first positive"

  -- Equal bytes alone cannot recover provenance chosen at initialization.
  let changed := { input with provenance := "trigger 8" }
  let .ok crossed ← apply (State.initial attempt changed (fun _ => binding)) job
    | throw (IO.userError "a constant source encoding unexpectedly distinguished trigger provenance")
  let some other := check crossed.state attempt binding 0 name
    | throw (IO.userError "fixture expected the same citation under the changed trigger")
  require (other.job == cited.job && other.line == cited.line &&
    other.acceptedReport.source.provenance != cited.acceptedReport.source.provenance)
    "source encoding counterexample did not preserve the page while changing provenance"

def main : IO Unit := do
  checkReplay
  let registry : Registry Attempt (List String) Unit Unit := {
    ensure := fun _ => throw (IO.userError "unexpected registration in the fixture")
    observe := pure #[]
  }
  let initial : State ByteArray Nat String String := State.initial attempt input (fun _ => binding)
  let ingest := fun source => step (IetsJournal.reader (rawReader source)) registry initial 3
    (fun _ => #[]) (fun _ _ => ())
  let .error (.remote .wrongSource) ← ingest "unrelated invocation binding".toUTF8
    | throw (IO.userError "a wrong journal binding entered the accepted checkpoint")
  let .ok progress ← ingest binding
    | throw (IO.userError "could not ingest the positive fixture prefix")
  let state := progress.state
  require state.cursor.outcome.isNone "the positive fixture must remain open"
  let some citation := check state attempt binding 0 name
    | throw (IO.userError "the first accepted positive lacked a citation")
  let accepted := citation.acceptedReport
  require (accepted.source.id == input.id && accepted.source.effectiveInputs == input.effectiveInputs &&
    accepted.source.provenance == input.provenance && citation.line == job)
    "citation changed the original input or report"
  require (check state ⟨42, 4⟩ binding 0 name).isNone "a replacement attempt reused the citation"
  require (check state attempt "another binding".toUTF8 0 name).isNone "citation crossed input bindings"
  require (check state attempt binding 2 name).isNone "a duplicate replaced the original ordinal"
  require (check state attempt binding 0 ["ci.job"]).isNone "the same dotted spelling changed the name"
  require (check state attempt binding 1 ["ci.job"]).isNone "a diagnostic became a positive citation"

  let graph ← document "job.drv" "job"
  let .ok ⟨selected, observed⟩ := citation.observeDerivation "/nix/store" "out" graph
    | throw (IO.userError "the selected named output did not match its graph")
  require (selected.basename == "job.drv" && selected.reportedPath == some "/nix/store/job" &&
    observed.declaration.path? == some "job" && observed.derivation.system == "x86_64-linux")
    "the graph observation changed the reported job, output, or system"
  let #[("generator.drv", nested)] := observed.derivation.inputDerivations
    | throw (IO.userError "the graph observation lost its nested derivation requirement")
  let #[("generated", child)] := nested.dynamicOutputs
    | throw (IO.userError "the graph observation lost its generated output requirement")
  require (child.outputs == #["dev"] && observed.derivation.inputSources == #["source"])
    "the graph observation lost an output or source requirement"
  let .ok ⟨_, deferred⟩ := citation.observeDerivation "/nix/store" "debug" graph
    | throw (IO.userError "an unresolved content-addressed output was rejected")
  require deferred.declaration.path?.isNone "the checker invented a literal output path"
  require (!(citation.observeDerivation "/another/store" "out" graph).isOk)
    "citation crossed store directories"
  require (!(citation.observeDerivation "/nix/store" "all" graph).isOk)
    "citation selected an unreported output"
  let foreignOutput := { citation.job with outputs := #[("debug", some "/another/store/job")] }
  require (!(DerivationEvidence.request "/nix/store" foreignOutput "debug").isOk)
    "an unresolved graph declaration admitted a foreign reported output path"
  let wrongOutput ← document "job.drv" "different"
  require (!(citation.observeDerivation "/nix/store" "out" wrongOutput).isOk)
    "citation accepted a contradictory output path"
  let wrongRoot ← document "other.drv" "job"
  require (!(citation.observeDerivation "/nix/store" "out" wrongRoot).isOk)
    "citation used an unrelated derivation with the same output"
