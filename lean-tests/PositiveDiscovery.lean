import Hydra.Controller.PositiveDiscovery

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

def main : IO Unit := do
  let registry : Registry Attempt (List String) Unit Unit := ⟨
    fun _ => throw (IO.userError "unexpected registration in the fixture"), pure #[]⟩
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
