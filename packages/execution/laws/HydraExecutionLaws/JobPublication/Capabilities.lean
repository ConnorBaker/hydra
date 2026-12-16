module

public import HydraExecutionLaws.JobPublication.Retained
public import HydraStoreApi.Capabilities
import HydraExecutionLaws.PublicationCompletion
import all HydraExecutionLaws.JobPublication
import all HydraStoreApi.Capabilities
import all HydraStoreApi.Realization
import all Init.System.IO
import all Init.System.ST

/-! A checked selection at one cited job and a single destination read.
The provider's certificate can include unrelated artifacts. Only the
declarations and resolutions reachable from the selected family matter. -/

namespace Hydra.JobPublication

open Store.Capabilities Availability Evaluation

local notation "World" => ST.Internal.Void IO.RealWorld

variable {BuildContext StoreContext Derivation Name Artifact Destination Revision Address
    BuildDiagnostic StoreDiagnostic : Type} [DecidableEq Artifact]
  {realizer : Realizer BuildContext Derivation Name Artifact BuildDiagnostic}
  {reader : DestinationReader StoreContext Destination Revision Artifact Address StoreDiagnostic}
  {build : BuildContext} {store : StoreContext}
  {request : Request Derivation Name} {destination : Destination}
  {result : Realized request Artifact}
  {capture : CertifiedView destination Revision Artifact Address result.selection.roots}
  {s t : World}

/-- A successful publication performed the specified realization call
and passed the checked selection's exact roots to the destination reader. -/
public theorem publication_calls
    (ok : observePublication realizer reader build store request destination s =
      .ok (.realized result (.ok capture)) t) :
    ∃ u, realizer.realize build request s = .ok (.ok result.view) u ∧
      reader.read store destination result.selection.roots u = .ok (.ok capture) t := by
  unfold observePublication at ok
  change EST.bind _ _ s = _ at ok
  unfold EST.bind at ok
  split at ok
  case h_2 => cases ok
  rename_i answer u call
  rcases answer with _ | view
  · cases ok
  change EST.tryCatch _ _ s = _ at call
  unfold EST.tryCatch at call
  split at call
  case h_2 => cases call
  rename_i first
  cases call
  dsimp only at ok
  cases checked : request.realized? view with
  | none => rw [checked] at ok; cases ok
  | some selected =>
    rw [checked] at ok
    have same : selected.view = view := by
      unfold Request.realized? at checked
      split at checked
      · cases checked
      cases checked
      rfl
    change EST.bind _ _ _ = _ at ok
    unfold EST.bind at ok
    split at ok
    case h_2 => cases ok
    rename_i reply v read
    cases ok
    change EST.tryCatch _ _ _ = _ at read
    unfold EST.tryCatch at read
    split at read
    · rename_i found
      cases read
      exact ⟨_, by rw [same]; exact first, found⟩
    · cases read

omit [DecidableEq Artifact] in
/-- The whole family's reachable artifacts are the union of each named
root's closure, with aliases and shared dependencies counted once. -/
public theorem family_closure {Index : Type} (edge : Artifact → Artifact → Prop)
    (answer : Index → Artifact) :
    referenceClosure edge (Set.range answer) =
      ⋃ n, referenceClosure edge {answer n} := by
  ext a
  simp only [mem_referenceClosure, Set.mem_iUnion, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, path⟩
    exact ⟨n, _, rfl, path⟩
  · rintro ⟨n, _, rfl, path⟩
    exact ⟨_, ⟨n, rfl⟩, path⟩

omit [DecidableEq Artifact] in
/-- At a fixed receiving cut, compare declarations and address resolutions
only on the reachable part of the recorded graph. Even a certificate with
extra rows needs physical acceptance only for this reachable set. -/
public theorem usable_at_cut_iff
    {recorded receiver : DestinationObservation Artifact Address} {roots : Set Artifact}
    (usable : AddressedClosure.usable recorded.references recorded.resolve recorded.accepted roots)
    (agree : ∀ x ∈ referenceClosure recorded.resolved.refersTo roots,
      recorded.references x = receiver.references x ∧
      ∀ p ∈ recorded.references x, recorded.resolve p = receiver.resolve p) :
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ↔
      referenceClosure recorded.resolved.refersTo roots ⊆ receiver.accepted := by
  let needed := referenceClosure recorded.resolved.refersTo roots
  have total := ((AddressedClosure.usable_iff_resolved_usable_and_total
    _ _ _ _ recorded.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).2
  have transfer : Transfer recorded { receiver with accepted := needed } roots := by
    refine ⟨needed, fun a included => (mem_referenceClosure ..).mpr ⟨a, included, .refl⟩,
      Set.Subset.rfl, ?_⟩
    intro a member
    obtain ⟨same, resolutions⟩ := agree a member
    refine ⟨same, ?_⟩
    intro p edge
    obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp (total a member p edge)
    obtain ⟨root, start, path⟩ := (mem_referenceClosure ..).mp member
    exact ⟨b, (mem_referenceClosure ..).mpr ⟨root, start, path.tail ⟨p, edge, found⟩⟩,
      found, (resolutions p edge).symm.trans found⟩
  have exactGraph : referenceClosure receiver.resolved.refersTo roots = needed :=
    transfer.exact.2.1
  constructor
  · intro accepted
    have all := ((AddressedClosure.usable_iff_resolved_usable_and_total
      _ _ _ _ receiver.resolved.refersTo (fun _ _ => Iff.rfl)).mp accepted).1
    change needed ⊆ receiver.accepted
    rw [← exactGraph]
    exact (usable_iff ..).mp all
  · intro accepted
    exact AddressedClosure.usable_of_eqOn transfer.exact.1 accepted
      (fun _ _ => rfl) (fun _ _ => rfl)

/-- Interpret a certified reader's declarations, resolutions and acceptance
as one recorded observation, before comparison with the physical receiver. -/
@[expose] public def recordedDestination {destination : Destination}
    (view : DestinationView destination Revision Artifact Address) :
    DestinationObservation Artifact Address :=
  ⟨view.declared, view.resolve, view.accepted⟩

/-- Bind the complete request to its historical source and job. Interpret
the two successful calls under that source's policy and at one receiving
cut. The original named answer is published there exactly when every
artifact reachable from any selected name remains acceptable there. -/
public theorem observed_family_iff {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {name : JobName} {source : InputObservation Id Key Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job))
    (demand : InputObservation Id Key Provenance → Job → Request Derivation Name)
    (requested : request = demand source job)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Name Artifact))
    (classify : InputObservation Id Key Provenance → Job → Artifact → Option Derivation)
    (facts : Set Fact)
    (ok : observePublication realizer reader build store request destination s =
      .ok (.realized result (.ok capture)) t)
    (admit : ∀ u, realizer.realize build request s = .ok (.ok result.view) u →
      result.view.outputs ∈ allowed source job facts ∧
      ∀ a d, result.view.asDerivation a = some d → classify source job a = some d)
    (receiver : DestinationObservation Artifact Address)
    (interpret : ∀ u, reader.read store destination result.selection.roots u = .ok (.ok capture) t →
      ∀ x ∈ referenceClosure (recordedDestination capture.view).resolved.refersTo
        (Set.range result.selection.output),
      capture.view.declared x = receiver.references x ∧
        ∀ p ∈ capture.view.declared x, capture.view.resolve p = receiver.resolve p) :
    (source, result.selection.output) ∈ citedResults history invocation name
      (fun input j => directResults (allowed input j) (classify input j) (demand input j).root
        request.chain request.names receiver) facts ↔
    (⋃ n, referenceClosure (recordedDestination capture.view).resolved.refersTo
      {result.selection.output n}) ⊆ receiver.accepted := by
  obtain ⟨u, realized, read⟩ := publication_calls ok
  obtain ⟨accepted, classified⟩ := admit u realized
  obtain ⟨authorized, usable⟩ := selected_and_usable (allowed source job) facts accepted
    (classify source job) classified result.checked capture
  rw [← family_closure, ← usable_at_cut_iff (recorded := recordedDestination capture.view)
    (receiver := receiver) usable (interpret u read)]
  constructor
  · rintro ⟨_, _, _, available⟩
    exact available
  · intro available
    refine ⟨job, member, ?_, available⟩
    rw [← congrArg Request.root requested]
    exact authorized

/-- Changing which derivation a generated artifact denotes can swap both
output names without changing their root set. A reader of those roots alone
cannot establish the source's classification. -/
public theorem swapped_generated_outputs :
    ∃ (request : Request Bool Bool) (graph : Realization.Interpretation Bool Bool Bool)
      (answer : Bool → Selection request Bool),
      request.chain = [false] ∧ request.names = {false, true} ∧
      (∀ source, request.select ⟨graph, fun _ => some source⟩ = some (answer source)) ∧
      (answer false).roots = (answer true).roots ∧
      (∀ n, (answer false).output n = n.val ∧ (answer true).output n = !n.val) ∧
      (answer false).output ∉ Realization.admissibleResults
        (fun _ : Set Unit => {graph}) (fun _ => some true) request.root request.chain
          request.names ∅ := by
  let graph : Realization.Interpretation Bool Bool Bool :=
    fun drv => some fun name => some (if drv then !name else name)
  let request : Request Bool Bool := ⟨false, [false], {false, true}⟩
  let answer (source : Bool) : Selection request Bool :=
    ⟨source, fun n => if source then !n.val else n.val⟩
  refine ⟨request, graph, answer, rfl, rfl, ?_, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · intro source
    apply Request.select_eq_some_iff.mpr
    cases source <;> exact ⟨rfl, fun _ => rfl⟩
  · apply Finset.coe_injective
    rw [Selection.coe_roots, Selection.coe_roots]
    ext b
    constructor
    · intro _
      exact ⟨⟨!b, by cases b <;> simp [request]⟩, by cases b <;> rfl⟩
    · intro _
      exact ⟨⟨b, by cases b <;> simp [request]⟩, rfl⟩
  · rw [Realization.mem_admissibleResults_iff]
    rintro ⟨g, eq, term, reached, supplies⟩
    have same : g = graph := eq
    subst g
    have terminal : true = term := Option.some.inj reached
    subst term
    have wrong : some true = some false := supplies ⟨false, by simp [request]⟩
    contradiction

end Hydra.JobPublication
