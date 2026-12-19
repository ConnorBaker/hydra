module

public import HydraStoreApi.Capabilities
import all HydraStoreApi.Capabilities

/-! Selection, usability, and combined capability laws for realization and destination views. -/

namespace Hydra.Store.Capabilities

variable {Derivation Name Artifact : Type*}

/-- The same chain resolves under an interpretation that agrees with every
successful generated-artifact classification in the supplied view. -/
public theorem RealizationView.resolveChain_of_classified
    (view : RealizationView Derivation Name Artifact) (asDerivation : Artifact → Option Derivation)
    (classified : ∀ artifact derivation, view.asDerivation artifact = some derivation →
      asDerivation artifact = some derivation)
    {root terminal : Derivation} {chain : List Name}
    (reached : view.outputs.resolveChain view.asDerivation root chain = some terminal) :
    view.outputs.resolveChain asDerivation root chain = some terminal := by
  induction chain generalizing root with
  | nil => simpa only [Hydra.Realization.Interpretation.resolveChain_nil] using reached
  | cons name chain inductionStep =>
    rw [Hydra.Realization.Interpretation.resolveChain_cons] at reached ⊢
    obtain ⟨next, first, remainder⟩ := Option.bind_eq_some_iff.mp reached
    obtain ⟨artifact, output, generated⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr
      ⟨next, Option.bind_eq_some_iff.mpr ⟨artifact, output, classified artifact next generated⟩,
        inductionStep remainder⟩

/-- Selection establishes the complete chain and joint named answer exactly in
the supplied view. -/
public theorem Request.select_eq_some_iff {request : Request Derivation Name}
    {view : RealizationView Derivation Name Artifact} {selection : Selection request Artifact} :
    request.select view = some selection ↔
      view.outputs.resolveChain view.asDerivation request.root request.chain = some selection.terminal ∧
        ∀ name, view.outputs.output selection.terminal name.1 = some (selection.output name) := by
  cases reached : view.outputs.resolveChain view.asDerivation request.root request.chain with
  | none => simp [Request.select, reached]
  | some terminal =>
    by_cases complete : ∀ name ∈ request.names, (view.outputs.output terminal name).isSome = true
    · simp only [Request.select, reached, dite_eq_left complete, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, fun name => (Option.some_get (complete name.1 name.2)).symm⟩
      · obtain ⟨selectedTerminal, outputs⟩ := selection
        rintro ⟨rfl, supplies⟩
        congr 1
        funext name
        exact Option.some.inj ((Option.some_get (complete name.1 name.2)).trans (supplies name))
    · simp only [Request.select, reached, dite_eq_right complete, reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, supplies⟩
      apply complete
      intro name included
      rw [supplies ⟨name, included⟩]
      rfl

public theorem Selection.coe_roots [DecidableEq Artifact] {request : Request Derivation Name}
    (selection : Selection request Artifact) :
    (selection.roots : Set Artifact) = Set.range selection.output := by
  ext artifact
  simp only [Selection.roots, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
    Set.mem_range]

/-- A certified destination view establishes usability at that observation. -/
public theorem CertifiedView.usable {Destination Revision Address : Type*}
    {destination : Destination} {roots : Set Artifact}
    (certificate : CertifiedView destination Revision Artifact Address roots) :
    AddressedClosure.usable certificate.view.declared certificate.view.resolve certificate.view.accepted roots :=
  (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
    ⟨certificate.artifacts, certificate.covers, certificate.included, certificate.closed⟩

/-- A selected admissible realization and a certified destination observation
establish usability for the very same joint set of exact roots. The caller
establishes that the interpretation is allowed and that its successful
generated-derivation classifications agree with the request context.
The store's evidence applies at the captured revision. -/
public theorem selected_and_usable {Fact Destination Revision Address : Type*}
    [DecidableEq Artifact] {request : Request Derivation Name}
    {view : RealizationView Derivation Name Artifact} {selection : Selection request Artifact}
    (allowed : Hydra.Demand Fact (Hydra.Realization.Interpretation Derivation Name Artifact))
    (facts : Set Fact) (accepted : view.outputs ∈ allowed facts) (asDerivation : Artifact → Option Derivation)
    (classified : ∀ artifact derivation, view.asDerivation artifact = some derivation →
      asDerivation artifact = some derivation)
    (selected : request.select view = some selection) {destination : Destination}
    (certificate : CertifiedView destination Revision Artifact Address selection.roots) :
    selection.output ∈ Hydra.Realization.admissibleResults allowed asDerivation request.root
      request.chain request.names facts ∧
    AddressedClosure.usable certificate.view.declared certificate.view.resolve certificate.view.accepted
      (Set.range selection.output) := by
  obtain ⟨reached, supplies⟩ := Request.select_eq_some_iff.mp selected
  refine ⟨(Hydra.Realization.mem_admissibleResults_iff ..).mpr
    ⟨view.outputs, accepted, selection.terminal,
      view.resolveChain_of_classified asDerivation classified reached, supplies⟩, ?_⟩
  rw [← selection.coe_roots]
  exact certificate.usable

end Hydra.Store.Capabilities
