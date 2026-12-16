module

public import HydraStore.RealizationObservations
public import HydraStoreApi.Capabilities
public import HydraStore.PublicationEvidence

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

/-- Compare every receiving row with its complete metadata at the origin.
The origin table may also include intermediate generated derivations and
their references, which the destination need not serve. -/
public def agreesOnRows (origin destination : Table) : Bool :=
  destination.toList.all fun (path, metadata) => decide (origin[path]? = some metadata)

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

end Hydra.Store.PublicationRefinement
