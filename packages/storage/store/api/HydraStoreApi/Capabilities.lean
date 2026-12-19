module

public import HydraStoreApi.AdmissibleRealization
public import HydraStoreApi.AddressedClosure
public import Init.System.IO
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image

/-!
# Realization and destination capabilities

A realization answers a generated-derivation lookup and a finite set of output
names in one interpretation. Usability of those exact artifacts is a separate
observation by the named destination. These interfaces carry the bridge between
the two observations. Each adapter must establish the provenance and acceptance
of its evidence, including whether a store read represents one coherent view.
-/

namespace Hydra.Store.Capabilities

/-- An unsuccessful response from a capability. -/
public inductive Failure (Diagnostic : Type) where
  /-- The backend refused before performing the requested effect for this call. -/
  | refused (diagnostic : Diagnostic)
  /-- The caller could not establish what effects the call made. -/
  | uncertain (diagnostic : Diagnostic)
  /-- An I/O interruption left the call's effect unobserved. -/
  | interrupted (cause : IO.Error)

/-- Follow the generated chain from a resolved root, then select named outputs. -/
public structure Request (Derivation Name : Type*) where
  /-- The starting derivation. -/
  root : Derivation
  /-- The output names used to reach the terminal derivation, in lookup order. -/
  chain : List Name
  /-- The names selected from the terminal derivation. -/
  names : Finset Name

/-- One joint interpretation of named outputs and generated derivation identity. -/
public structure RealizationView (Derivation Name Artifact : Type*) where
  /-- The output bundles selected together in one interpretation. -/
  outputs : Hydra.Realization.Interpretation Derivation Name Artifact
  /-- The derivation denoted by an artifact, when it can be followed as one. -/
  asDerivation : Artifact → Option Derivation

/-- The selected terminal derivation and an exact identity for every requested name. -/
public structure Selection {Derivation Name : Type*} (request : Request Derivation Name)
    (Artifact : Type*) where
  /-- The derivation reached by the complete request chain. -/
  terminal : Derivation
  /-- An exact artifact identity for each named output in this selection. -/
  output : {name : Name // name ∈ request.names} → Artifact

variable {Derivation Name Artifact : Type*}

/-- Read all selected names from one terminal bundle. The chain must resolve
even for an empty terminal selection. -/
public def Request.select (request : Request Derivation Name)
    (view : RealizationView Derivation Name Artifact) : Option (Selection request Artifact) :=
  match view.outputs.resolveChain view.asDerivation request.root request.chain with
  | none => none
  | some terminal =>
    if complete : ∀ name ∈ request.names, (view.outputs.output terminal name).isSome = true then
      some ⟨terminal, fun name => (view.outputs.output terminal name.1).get (complete name.1 name.2)⟩
    else
      none

/-- The joint set of exact artifact identities that the destination needs. -/
public def Selection.roots [DecidableEq Artifact] {request : Request Derivation Name}
    (selection : Selection request Artifact) : Finset Artifact :=
  request.names.attach.image fun name => selection.output ⟨name.1, name.2⟩

/-- A realization backend supplies one candidate interpretation for the
complete request in the caller's acceptance context. The caller can read the
selection or reject incomplete evidence. Reuse and new work can supply the same
interpretation. I/O exceptions leave past effects uncertain. -/
public structure Realizer (Context Derivation Name Artifact Diagnostic : Type) where
  /-- Obtain a realization view, subject to the adapter's provenance and
acceptance correspondence under the requested context. -/
  realize : Context → Request Derivation Name →
    IO (Except (Failure Diagnostic) (RealizationView Derivation Name Artifact))

/-- An identified immutable view of one logical destination. Its identity is
in that destination's namespace and cites the capture, independent of which
endpoint served it. -/
public structure DestinationView {Destination : Type*} (destination : Destination)
    (Revision Artifact Address : Type*) where
  /-- Identity of this observation in the destination's namespace. -/
  revision : Revision
  /-- The complete reference addresses declared by each observed artifact. -/
  declared : Artifact → Set Address
  /-- Address resolution within this same observation. -/
  resolve : Address → Option Artifact
  /-- Exact artifacts available together under the caller's acceptance policy. -/
  accepted : Set Artifact

/-- A destination view and a certificate covering the selected roots and
every reachable reference. -/
public structure CertifiedView {Destination : Type*} (destination : Destination)
    (Revision Artifact Address : Type*) (roots : Set Artifact) where
  /-- The exact store observation that supplies all the accepted objects. -/
  view : DestinationView destination Revision Artifact Address
  /-- The artifacts certifying the selected roots and all their references. -/
  artifacts : Set Artifact
  /-- Every requested root appears in the certificate. -/
  covers : roots ⊆ artifacts
  /-- Every certified artifact is accepted in this observation. -/
  included : artifacts ⊆ view.accepted
  /-- Every declared reference has an exact certified resolution of its own. -/
  closed : ∀ ⦃source⦄, source ∈ artifacts → ∀ ⦃address⦄, address ∈ view.declared source →
    ∃ target ∈ artifacts, view.resolve address = some target

/-- Read a certified observation for exact identities at one named destination
under the caller's acceptance context. Adapters establish that the data denotes
one coherent observation, including availability and complete declared
references. The caller obtains evidence about this capture. Retention requires
a separate capability. -/
public structure DestinationReader (Context Destination Revision Artifact Address Diagnostic : Type) where
  /-- Obtain a usable closure for the requested roots in the identified view. -/
  read : Context → (destination : Destination) → (roots : Finset Artifact) →
    IO (Except (Failure Diagnostic) (CertifiedView destination Revision Artifact Address roots))

/-- The interpretation and outputs selected by checking one realization reply. -/
public structure Realized {Derivation Name : Type} (request : Request Derivation Name) (Artifact : Type) where
  /-- The one candidate interpreted from the backend's reply. -/
  view : RealizationView Derivation Name Artifact
  /-- The agreed terminal derivation and selected outputs. -/
  selection : Selection request Artifact
  /-- The complete chain and all named outputs were checked in that view. -/
  checked : request.select view = some selection

/-- One workflow beginning with realization, retaining a known joint selection
even when publication remains unobserved. -/
public inductive PublicationReply {Derivation Name Destination : Type} (request : Request Derivation Name)
    (destination : Destination) (Revision Artifact Address BuildDiagnostic StoreDiagnostic : Type)
    [DecidableEq Artifact] where
  /-- No successful realization reply was observed. -/
  | realizationFailed (cause : Failure BuildDiagnostic)
  /-- The reply left the derivation chain or a requested output unresolved. -/
  | incomplete (view : RealizationView Derivation Name Artifact)
  /-- The selection was observed, together with the result of reading its closure. -/
  | realized (result : Realized request Artifact)
      (capture : Except (Failure StoreDiagnostic)
        (CertifiedView destination Revision Artifact Address result.selection.roots))

private def observeCall {Diagnostic Result : Type}
    (call : IO (Except (Failure Diagnostic) Result)) : IO (Except (Failure Diagnostic) Result) :=
  try call catch error => pure (.error (.interrupted error))

private def Request.realized? {Derivation Name Artifact : Type} (request : Request Derivation Name)
    (view : RealizationView Derivation Name Artifact) : Option (Realized request Artifact) :=
  match checked : request.select view with
  | none => none
  | some selection => some ⟨view, selection, checked⟩

/-- Obtain one build view and read the full set of selected roots together. A
missing selection prevents the read. An unsuccessful read keeps the checked
realization intact. -/
public def observePublication
    {BuildContext StoreContext Derivation Name Artifact Destination Revision Address
      BuildDiagnostic StoreDiagnostic : Type} [DecidableEq Artifact]
    (realizer : Realizer BuildContext Derivation Name Artifact BuildDiagnostic)
    (reader : DestinationReader StoreContext Destination Revision Artifact Address StoreDiagnostic)
    (buildContext : BuildContext) (storeContext : StoreContext)
    (request : Request Derivation Name) (destination : Destination) :
    IO (PublicationReply request destination Revision Artifact Address BuildDiagnostic StoreDiagnostic) := do
  match ← observeCall (realizer.realize buildContext request) with
  | .error cause => return .realizationFailed cause
  | .ok view =>
    match request.realized? view with
    | none => return .incomplete view
    | some result =>
      return .realized result
        (← observeCall (reader.read storeContext destination result.selection.roots))

end Hydra.Store.Capabilities
