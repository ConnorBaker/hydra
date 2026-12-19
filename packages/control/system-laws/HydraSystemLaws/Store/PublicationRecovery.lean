module

public import HydraSystemLaws.Store.PublicationRefinement
public import HydraStore.Retention
public import HydraStoreNixLaws.Retention
public import HydraStoreLaws.Execution.PublicationCompletion
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement

/-!
# Rechecking a receiving store after a lost reply

The caller preserves the receiving capture and reference from reservation
or recovers the reference by exact key lookup. The caller supplies a fresh
observation after reply loss. A matching observation certifies the selection
at a new observation, even when the origin is no longer available. This
uses a stable authority for the reference and a coherent receiving view.
It neither grants permission to release a root nor proves continuity of
the pin between the two observations.
-/

namespace Hydra.Store.PublicationRecovery

open Capabilities PublicationEvidence PublicationRefinement

/-- Compare a fresh observation with the expected operation and its receiving
capture. Compare the original receiving rows, since an origin may also
contain intermediate derivations. Check only the paths of the selected
roots here. The two closure checks determine their exact NAR identities. -/
public def checkRecovery (previous : Receipt) (key : String) (reference : ByteArray)
    (tag : String) (pin : Retention.Retained) : Bool :=
  decide (pin.handle.key = key ∧ pin.handle.reference = reference ∧
    pin.handle.destination = previous.scope.destination ∧
    pin.observation.scope.destination = previous.scope.destination ∧
    pin.observation.scope.observation = tag ∧
    pin.observation.scope.storeDir = previous.scope.storeDir ∧
    pin.observation.selector = previous.selector ∧
    pin.observation.roots.map Artifact.path = previous.roots.map Artifact.path ∧
    sameMetadata previous.table pin.original = true)

private theorem root_resolves (receipt : Receipt) {root : Artifact} (member : root ∈ receipt.roots) :
    resolve receipt.table root.path = some root := by
  have checked := receipt.checked
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at checked
  exact of_decide_eq_true (checked.1.2 root member)

private theorem roots_eq (live previous : Receipt)
    (paths : live.roots.map Artifact.path = previous.roots.map Artifact.path)
    (rows : live.table.toList = previous.table.toList) :
    live.roots = previous.roots := by
  refine Array.ext (by simpa using congrArg Array.size paths) ?_
  intro i left right
  have path : live.roots[i].path = previous.roots[i].path := by
    simpa [Array.getElem?_eq_getElem left, Array.getElem?_eq_getElem right] using
      congrArg (fun a => a[i]?) paths
  apply Option.some.inj
  rw [← root_resolves live (Array.getElem_mem left),
      ← root_resolves previous (Array.getElem_mem right), path]
  unfold resolve
  rw [sameMetadata_lookup (first := live.table) (second := previous.table)
    (decide_eq_true rows)]

variable {request : Request String String} {transcript : Realization.ChainObservation}
  {origin previous : Receipt} {expected : Scope} {selector key tag : String}
  {reference : ByteArray} {pin : Retention.Retained}

/-- An exact recovered reference and matching receiving metadata suffice to
rerun the destination check on the original selection. Only the observation
label changes. The tag identifies the requested view, without asserting
when that observation occurred. -/
public theorem checkRecovery_destination (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true)
    (recovered : checkRecovery previous key reference tag pin = true) :
    pin.handle.key = key ∧ pin.handle.reference = reference ∧
    pin.handle.destination = expected.destination ∧
    checkDestination selected { expected with observation := tag } selector pin.observation = true := by
  obtain ⟨bound, exactRef, owner, destination, observation, directory, store, paths, metadata⟩ :=
    of_decide_eq_true recovered
  have rows : pin.observation.table.toList = previous.table.toList :=
    ((of_decide_eq_true metadata).trans (of_decide_eq_true pin.exactMetadata)).symm
  have roots := roots_eq _ _ paths rows
  refine ⟨bound, exactRef, owner.trans (checkDestination_scope selected historical).1, ?_⟩
  simp only [checkDestination, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    agreesOnRows, roots, rows, destination, observation, directory, store] at historical ⊢
  obtain ⟨⟨⟨⟨⟨⟨dest, _⟩, dir⟩, namespaceEq⟩, sel⟩, outputs⟩, metadataEq⟩ := historical
  exact ⟨⟨⟨⟨⟨⟨dest, trivial⟩, dir⟩, namespaceEq⟩, sel⟩, outputs⟩, metadataEq⟩

/-- At a coherent observation of the recovered pin, the exact selected
roots survive a loss of availability precisely when the loss misses their
joint dependency closure. Declarations and resolutions stay fixed. Extra
rows in the receiving certificate need not survive. This criterion concerns
the receiver alone, independently of the origin's current availability. -/
public theorem usable_after_collection_iff (selected : Selected request transcript origin)
    (historical : checkDestination selected expected selector previous = true)
    (recovered : checkRecovery previous key reference tag pin = true)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted)
    (collected : Set Artifact) :
    AddressedClosure.usable view.references view.resolve (view.accepted \ collected)
      (Set.range selected.result.output) ↔
    Disjoint (Availability.referenceClosure
      (fun source target => ∃ address ∈ view.references source, view.resolve address = some target)
      (Set.range selected.result.output)) collected := by
  have checked := (checkRecovery_destination selected historical recovered).2.2.2
  have usable := checkDestination_usable selected (observation := view) checked coherent
  let edges := fun source target => ∃ address ∈ view.references source, view.resolve address = some target
  have criterion := fun accepted => AddressedClosure.usable_iff_resolved_usable_and_total
    view.references view.resolve accepted (Set.range selected.result.output) edges (fun _ _ => Iff.rfl)
  obtain ⟨present, total⟩ := (criterion _).mp usable
  rw [criterion, Availability.usable_iff, Set.subset_sdiff]
  exact ⟨fun reached => reached.1.2,
    fun disjoint => ⟨⟨(Availability.usable_iff ..).mp present, disjoint⟩, total⟩⟩

/-- Even a successful recheck permits a gap in availability. With the
same declarations and resolutions throughout, both receiving tables can
be coherent at their respective endpoints and all roots can be usable at
both endpoints, while even a single requested root fails in between. -/
public theorem endpoint_checks_allow_gap
    (recovered : checkRecovery previous key reference tag pin = true)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted) :
    ∃ accepted : ℕ → Set Artifact,
      accepted 0 = view.accepted ∧ accepted 2 = view.accepted ∧
      Coherent previous.table view.references view.resolve (accepted 0) ∧
      Coherent pin.observation.table view.references view.resolve (accepted 2) ∧
      ¬ ∀ t ∈ Set.Icc 0 2, AddressedClosure.usable view.references view.resolve
        (accepted t) {root | root ∈ pin.observation.roots} := by
  obtain ⟨_, _, _, _, _, _, _, _, metadata⟩ := of_decide_eq_true recovered
  refine ⟨fun t => if t = 1 then ∅ else view.accepted, rfl, rfl, ?_, coherent, ?_⟩
  · intro path data found
    rw [sameMetadata_lookup metadata, pin.metadata_eq] at found
    exact coherent found
  · intro continuous
    have usable := continuous 1 ⟨by decide, by decide⟩
    obtain ⟨_, roots, accepted, _⟩ :=
      (AddressedClosure.usable_iff_exists_closed_subset ..).mp usable
    have nonempty : pin.observation.roots ≠ #[] := by
      have checked := pin.observation.checked
      intro empty
      simp [checkClosure, empty] at checked
    obtain ⟨_, member⟩ := Array.exists_mem_of_ne_empty _ nonempty
    exact accepted (roots member)

end Hydra.Store.PublicationRecovery
