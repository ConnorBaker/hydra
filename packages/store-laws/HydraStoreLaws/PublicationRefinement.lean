module

public import HydraExecutionLaws.JobPublication
public import HydraStoreApi.Capabilities
public import HydraStore.PublicationEvidence
public import HydraStoreLaws.RealizationRefinement
import all HydraExecutionLaws.JobPublication
import all HydraStoreApi.AdmissibleRealization
import Std.Data.TreeMap.Lemmas

/-! Interpret a checked Nix transcript using one origin table of exact NAR
identities. A single terminal bundle supplies the selected outputs. A receiving
observation confirms the same artifacts and their reference closure. -/

namespace Hydra.Store.PublicationRefinement

open Capabilities PublicationEvidence

/-- Lift each reported path through one fixed Nix metadata table. Only the
exact origin identity of a documented derivation can be followed as one. -/
public def exactView (observed : Realization.Observations) (origin : Table) :
    RealizationView String String Artifact where
  outputs drv := (observed.interpretation drv).map fun named name =>
    (named name).bind (resolve origin)
  asDerivation artifact :=
    if resolve origin artifact.path = some artifact then observed.asDerivation artifact.path else none

/-- An exact output requires both its reported path and its resolved NAR
identity in the same origin table. -/
public theorem exactView_output (observed : Realization.Observations) (origin : Table)
    (drv name : String) :
    (exactView observed origin).outputs.output drv name =
      (observed.interpretation.output drv name).bind (resolve origin) := by
  cases entry : observed.interpretation drv <;>
    simp [exactView, Hydra.Realization.Interpretation.output_eq, entry]

/-- A selected answer comes from one terminal bundle in the checked transcript,
with exact NAR identities supplied by the origin capture. -/
public structure Selected (request : Request String String)
    (transcript : Realization.ChainObservation) (origin : Receipt) where
  private mk ::
  /-- The exact output identities and resolved terminal derivation. -/
  result : Selection request Artifact
  /-- The complete chain and every selected output succeed in the fixed view. -/
  checked : request.select (exactView transcript.observed origin.table) = some result
  /-- The selected derivation is the one supplied by the final build report. -/
  terminal : result.terminal = transcript.terminal.derivationPath
  /-- Each name and path occurs in that same build report. -/
  terminalOutputs : ∀ name, transcript.terminal.output? name.1 = some (result.output name).path
  /-- The origin capture used the transcript's configured store selector. -/
  originSelector : origin.selector = transcript.observed.client.store
  /-- The origin capture used the transcript's store namespace. -/
  originNamespace : origin.scope.storeDir = transcript.observed.storeDir

/-- Check the exact identities for the requested outputs. The origin capture
must also supply the identity of each generated derivation followed by the
chain. A name supplied only by an earlier report cannot fill a missing
selection in the terminal report. -/
public def select (request : Request String String) (transcript : Realization.ChainObservation)
    (origin : Receipt) : Option (Selected request transcript origin) := do
  if scope : origin.selector = transcript.observed.client.store ∧
      origin.scope.storeDir = transcript.observed.storeDir then
    match checked : request.select (exactView transcript.observed origin.table) with
    | none => none
    | some selected =>
      if names : selected.terminal = transcript.terminal.derivationPath ∧
          ∀ name, ∀ included : name ∈ request.names,
            transcript.terminal.output? name = some (selected.output ⟨name, included⟩).path then
        some ⟨selected, checked, names.1, fun name => names.2 name.1 name.2, scope.1, scope.2⟩
      else none
  else none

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

/-- Compare every receiving row with its complete metadata at the origin.
The origin table may also include intermediate generated derivations and
their references, which the destination need not serve. -/
public def agreesOnRows (origin destination : Table) : Bool :=
  destination.toList.all fun (path, metadata) => decide (origin[path]? = some metadata)

/-- A passing comparison preserves the complete metadata of each receiving
address, including its reference addresses. -/
public theorem agreesOnRows_lookup {origin destination : Table}
    (checked : agreesOnRows origin destination = true) {path : String} {metadata : Metadata}
    (found : destination[path]? = some metadata) : origin[path]? = some metadata :=
  of_decide_eq_true ((List.all_eq_true.mp checked) (path, metadata)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found))

/-- Compare the receiving capture with the expected destination scope and
selector, the complete selected root set, and the origin metadata. -/
public def checkDestination {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) (expected : Scope) (selector : String)
    (receiving : Receipt) : Bool :=
  receiving.scope.destination == expected.destination &&
    receiving.scope.observation == expected.observation &&
    receiving.scope.storeDir == expected.storeDir &&
    receiving.scope.storeDir == origin.scope.storeDir &&
    receiving.selector == selector &&
    decide (receiving.roots.toList.toFinset = selected.result.roots) &&
    agreesOnRows origin.table receiving.table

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

end Hydra.Store.PublicationRefinement
