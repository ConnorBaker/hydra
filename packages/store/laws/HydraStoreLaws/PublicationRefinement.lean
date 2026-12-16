module

public import HydraExecutionLaws.JobPublication
public import HydraStore.PublicationSelection
public import HydraStoreLaws.RealizationRefinement
import all HydraExecutionLaws.JobPublication
import all HydraStore.PublicationSelection
import all HydraStoreApi.AdmissibleRealization
import Std.Data.TreeMap.Lemmas

namespace Hydra.Store.PublicationRefinement

open Capabilities PublicationEvidence

/-- An exact output requires both its reported path and its resolved NAR
identity in the same origin table. -/
public theorem exactView_output (observed : Realization.Observations) (origin : Table)
    (drv name : String) :
    (exactView observed origin).outputs.output drv name =
      (observed.interpretation.output drv name).bind (resolve origin) := by
  cases entry : observed.interpretation drv <;>
    simp [exactView, Hydra.Realization.Interpretation.output_eq, entry]

/-- An exact selection's identity for each requested name is the one at its
terminal report's path in the fixed origin table. -/
public theorem Selected.output_origin {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) (name : request.names) :
    resolve origin.table (selected.result.output name).path = some (selected.result.output name) := by
  have supplies := (Request.select_eq_some_iff.mp selected.checked).2 name
  rw [exactView_output] at supplies
  obtain ⟨path, _, found⟩ := Option.bind_eq_some_iff.mp supplies
  rwa [resolve_path found]

/-- A passing comparison preserves the complete metadata of each receiving
address, including its reference addresses. -/
public theorem agreesOnRows_lookup {origin destination : Table}
    (checked : agreesOnRows origin destination = true) {path : String} {metadata : Metadata}
    (found : destination[path]? = some metadata) : origin[path]? = some metadata :=
  of_decide_eq_true ((List.all_eq_true.mp checked) (path, metadata)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found))

/-- A passing receiving capture establishes a usable closure for all selected
artifacts together in one coherent destination observation. -/
public theorem checkDestination_usable {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) {expected : Scope} {selector : String}
    {receiving : Receipt} {observation : JobPublication.DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    AddressedClosure.usable observation.references observation.resolve observation.accepted
      (Set.range selected.result.output) := by
  have roots : receiving.roots.toList.toFinset = selected.result.roots := by
    simp only [checkDestination, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact checked.1.2
  convert receiving.usable coherent using 1
  rw [← selected.result.coe_roots, ← roots]
  ext artifact
  simp

/-- A passing capture preserves the expected scope and its origin metadata.
The operator's configuration binds the logical destination to its selector. -/
public theorem checkDestination_scope {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) {expected : Scope} {selector : String}
    {receiving : Receipt} (checked : checkDestination selected expected selector receiving = true) :
    receiving.scope.destination = expected.destination ∧
    receiving.scope.observation = expected.observation ∧
    receiving.scope.storeDir = expected.storeDir ∧
    receiving.selector = selector ∧ agreesOnRows origin.table receiving.table = true := by
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨destination, observation⟩, storeDir⟩, _⟩, selector⟩, _⟩, metadata⟩ := checked
  exact ⟨destination, observation, storeDir, selector, metadata⟩

section

variable
    {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {request : Request String String} {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job))
    (root : Job → String) (requested : request.root = root job)
    (allowed : Evaluation.InputObservation Id Key Provenance → Job →
      Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact)
    (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
    (classify : Artifact → Option String)
    (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact =
      some drv → classify artifact = some drv)

include member requested admitted classified

/-- One admissible answer at the historical job, before any transfer.
All its output names refer to the same terminal derivation. -/
public theorem Selected.cited_realization :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => Hydra.Realization.admissibleResults (allowed source job) classify
        (root job) request.chain request.names) facts := by
  obtain ⟨reach, supplied⟩ := Request.select_eq_some_iff.mp selected.checked
  have reached := (exactView transcript.observed origin.table).resolveChain_of_classified
    classify classified reach
  rw [requested] at reached
  exact ⟨job, member, _, admitted, selected.result.terminal, reached, supplied⟩

/-- A selected Nix transcript and a matching receiving capture establish a
published answer for a historical job. The caller supplies the resolution
of the reported job, the acceptance policy for the exact origin view, and
the correspondence of the receiving capture to one store observation. -/
public theorem Selected.cited_publication
    {expected : Scope} {selector : String} {receiving : Receipt}
    {observation : JobPublication.DestinationObservation Artifact String}
    (checked : checkDestination selected expected selector receiving = true)
    (coherent : Coherent receiving.table observation.references observation.resolve observation.accepted) :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => JobPublication.directResults (allowed source job) classify (root job)
        request.chain request.names observation) facts := by
  obtain ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested
    allowed facts admitted classify classified
  exact ⟨cited, lookup, answer, checkDestination_usable selected checked coherent⟩

end

/-- The union of worker selections supplies precisely the named paths
of this single joint selection. The origin supplies artifact identity,
which the individual path reports cannot establish. -/
public theorem Selected.coordinated {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    {calls : List Realization.Bundle} {names : List String}
    (demand : ∀ name, name ∈ names ↔ name ∈ request.names)
    (checked : transcript.terminal.checkDemand names calls = true) :
    ∀ name : request.names, ∀ path,
      (∃ worker ∈ calls, (name.val, path) ∈ worker.outputs) ↔
        path = (selected.result.output name).path := by
  obtain ⟨agree, covered⟩ := Realization.Bundle.checkDemand_iff.mp checked
  intro name path
  have exactPath := selected.terminalOutputs name
  constructor
  · rintro ⟨worker, included, seen⟩
    exact Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath)
  · rintro rfl
    obtain ⟨worker, included, found⟩ := covered _ ((demand _).mpr name.property)
    obtain ⟨reported, read⟩ := Option.isSome_iff_exists.mp found
    have seen := Realization.Bundle.output_mem read
    have same := Option.some.inj (((agree worker included).2.2.2.1 _ _ seen).2.symm.trans exactPath)
    exact ⟨worker, included, same ▸ seen⟩

end Hydra.Store.PublicationRefinement
