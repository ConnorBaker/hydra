module

public import HydraStore.NamedReceipt
public import HydraExecutionLaws.JobPublication.Retained
public import HydraStoreLaws.PublicationRefinement
import all HydraStore.PublicationEvidence
import all HydraStoreLaws.PublicationRefinement

/-!
# From checked Nix receipts to job output transfer

The caller associates both captures with their respective stores and
observations. Every receiving row must match the origin. The origin can
additionally hold intermediate derivations used for the selection.
-/

namespace Hydra.Store.PublicationRefinement

open PublicationEvidence JobPublication

/-- Equal metadata, as checked for a named receipt, suffices for the
one-sided comparison used by the general selection adapter. -/
public theorem agreesOnRows_of_sameMetadata {origin receiving : Table}
    (same : sameMetadata origin receiving = true) : agreesOnRows origin receiving = true := by
  apply List.all_eq_true.mpr
  rintro ⟨path, metadata⟩ found
  exact decide_eq_true ((sameMetadata_lookup same).trans
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found))

/-- A checked receipt and row comparison justify an address-total transfer
between coherent views. Only the receiving selection needs to be closed. -/
public theorem transfer_of_receipt {origin : Table} (receiving : Receipt)
    {worker receiver : DestinationObservation Artifact String}
    (same : agreesOnRows origin receiving.table = true)
    (source : Coherent origin worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {a | a ∈ receiving.roots} := by
  let paired : Set Artifact := {a | a ∈ receiver.accepted ∧
    worker.references a = receiver.references a ∧
    worker.resolve a.path = some a ∧ receiver.resolve a.path = some a}
  have certified : Coherent receiving.table worker.references (resolve receiving.table) paired := by
    intro p m row
    have left := source (agreesOnRows_lookup same row)
    have right := target row
    exact ⟨by simp [resolve, row],
      ⟨right.2.1, left.2.2.trans right.2.2.symm, left.1, right.1⟩, left.2.2⟩
  obtain ⟨objects, covered, rows, closed⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp
    (checkClosure_sound receiving.checked certified)
  refine ⟨objects, covered, fun _ hx => (rows hx).1, ?_⟩
  intro x hx
  refine ⟨(rows hx).2.1, ?_⟩
  intro p required
  obtain ⟨y, hy, resolved⟩ := closed hx required
  exact ⟨y, hy, resolve_path resolved ▸ (rows hy).2.2⟩

/-- A fresh confirmation of a named worker claim transfers its one exact
root. The caller authenticates the worker claim and identifies the two
observations. A later time requires its own coherent receiving evidence. -/
public theorem named_receipt_transfer {claim : NamedReceipt.Claim}
    (confirmation : NamedReceipt.Confirmed claim)
    {worker receiver : DestinationObservation Artifact String}
    (source : Coherent claim.table worker.references worker.resolve worker.accepted)
    (target : Coherent confirmation.retained.observation.table
      receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {claim.root} := by
  have copy := transfer_of_receipt confirmation.retained.observation
    (agreesOnRows_of_sameMetadata confirmation.exactMetadata) source target
  convert copy using 1
  rw [confirmation.roots]
  ext
  simp

private theorem resolves_in_view {table : Table} {view : DestinationObservation Artifact String}
    {x : Artifact} (coherent : Coherent table view.references view.resolve view.accepted)
    (resolved : resolve table x.path = some x) : view.resolve x.path = some x := by
  unfold resolve at resolved
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp resolved
  exact (coherent found).1.trans (congrArg some eq)

/-- At one worker observation the selected output and a named receipt for
its path must designate the same exact artifact. At one receiving observation
the confirmations together transfer the selected answer. Both observations
and the attribution of each claim to a name are supplied by the caller. -/
public theorem Selected.named_transfer {request : Capabilities.Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin)
    {worker receiver : DestinationObservation Artifact String}
    (source : Coherent origin.table worker.references worker.resolve worker.accepted)
    (confirmed : ∀ i, ∃ (claim : NamedReceipt.Claim) (result : NamedReceipt.Confirmed claim),
      claim.root.path = (selected.result.output i).path ∧
      Coherent claim.table worker.references worker.resolve worker.accepted ∧
      Coherent result.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver (Set.range selected.result.output) := by
  apply (Transfer.range_iff _).mpr
  intro i
  obtain ⟨claim, result, path, atWorker, atReceiver⟩ := confirmed i
  have checked := claim.checked
  simp only [checkClosure, Bool.and_eq_true] at checked
  have root : resolve claim.table claim.root.path = some claim.root :=
    of_decide_eq_true (Array.all_eq_true.mp checked.1.2 0 (by simp))
  have exactRoot : claim.root = selected.result.output i := by
    apply Option.some.inj
    rw [← resolves_in_view atWorker root, path, resolves_in_view source (selected.output_origin i)]
  rw [← exactRoot]
  exact named_receipt_transfer result atWorker atReceiver

/-- Interpret a binding's recorded rows as a graph of exact artifacts.
Membership here describes a certificate, not current store availability. -/
@[expose] public def recordedView (table : Table) : DestinationObservation Artifact String where
  references source := {address | ∃ row, table[source.path]? = some row ∧
    row.artifact source.path = source ∧ address ∈ row.references}
  resolve := resolve table
  accepted := {a | resolve table a.path = some a}

private theorem recorded_coherent (table : Table) :
    Coherent table (recordedView table).references (recordedView table).resolve
      (recordedView table).accepted := by
  intro path row found
  simp [recordedView, resolve, Metadata.artifact, found]

open Availability

/-- Even a root with no incoming edges resolves at its own path. A coherent
confirmation preserves every reachable direct reference set. The comparison
is with the recorded claim, without a live worker premise. -/
public theorem named_receipt_graph {claim : NamedReceipt.Claim}
    (confirmation : NamedReceipt.Confirmed claim)
    {receiver : DestinationObservation Artifact String}
    (target : Coherent confirmation.retained.observation.table
      receiver.references receiver.resolve receiver.accepted) :
    let recorded := recordedView claim.table
    let reachable := referenceClosure recorded.resolved.refersTo {claim.root}
    referenceClosure receiver.resolved.refersTo {claim.root} = reachable ∧
      reachable ⊆ receiver.accepted ∧
      Set.EqOn (fun x => receiver.resolve x.path) some reachable ∧
      Set.EqOn receiver.references recorded.references reachable := by
  intro recorded reachable
  have source := recorded_coherent claim.table
  have exactGraph := (named_receipt_transfer confirmation source target).exact.2
  have saved := recorded_coherent confirmation.retained.observation.table
  have rows := (named_receipt_transfer confirmation source saved).exact.2.2
  have matched (x : Artifact) (hx : x ∈ reachable) :
      receiver.resolve x.path = some x ∧ receiver.references x = recorded.references x := by
    obtain ⟨row, present, identity⟩ := Option.map_eq_some_iff.mp (rows hx)
    have current := target present
    have original := source ((confirmation.metadata_eq x.path).trans present)
    exact ⟨current.1.trans (congrArg some identity), identity ▸ current.2.2.trans original.2.2.symm⟩
  exact ⟨exactGraph.1, exactGraph.2, fun x hx => (matched x hx).1, fun x hx => (matched x hx).2⟩

/-- A transfer alone need not register a root. There may be no incoming
edge to constrain the lookup, even when the receiver accepts the artifact. -/
public theorem transfer_without_root_lookup (root : Artifact) :
    ∃ worker receiver : DestinationObservation Artifact String,
      worker.resolve root.path = some root ∧ Transfer worker receiver {root} ∧
      receiver.resolve root.path = none := by
  let worker : DestinationObservation Artifact String :=
    ⟨fun _ => ∅, fun p => if p = root.path then some root else none, {root}⟩
  exact ⟨worker, {worker with resolve := fun _ => none}, by simp [worker],
    ⟨{root}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ => ⟨rfl, fun _ h => False.elim h⟩⟩, rfl⟩

/-- A coherent receiving observation and the original binding agree on
everything reachable from the retained roots. The table can contain other
closed components that are unreachable from those roots. -/
public theorem retained_closure (pin : Retention.Retained)
    {view : DestinationObservation Artifact String}
    (coherent : Coherent pin.observation.table view.references view.resolve view.accepted) :
    let roots := {a | a ∈ pin.observation.roots}
    referenceClosure view.resolved.refersTo roots =
      referenceClosure (recordedView pin.original).resolved.refersTo roots ∧
    referenceClosure (recordedView pin.original).resolved.refersTo roots ⊆ view.accepted :=
  (transfer_of_receipt pin.observation (agreesOnRows_of_sameMetadata pin.exactMetadata)
    (recorded_coherent pin.original) coherent).exact.2

/-- At a single coherent view, the roots of every active hold survive
an availability loss exactly when that loss misses all their recorded
reachable artifacts. The caller supplies the active holds at the effect,
including any admitted after another binding was retired. -/
public theorem retained_after_collection_iff {Hold : Type*} (pins : Hold → Retention.Retained)
    (active : Set Hold) {view : DestinationObservation Artifact String}
    (coherent : ∀ i ∈ active, Coherent (pins i).observation.table
      view.references view.resolve view.accepted) (lost : Set Artifact) :
    let roots : SetRel Hold Artifact := {p | p.2 ∈ (pins p.1).observation.roots}
    usable view.resolved.refersTo (view.accepted \ lost) (roots.image active) ↔
      Disjoint (⋃ i ∈ active, referenceClosure (recordedView (pins i).original).resolved.refersTo
        {a | a ∈ (pins i).observation.roots}) lost := by
  intro roots
  rw [RetentionRelease.usable_after_collection_iff, RetentionRelease.protects_image, usable_iff]
  have joint : referenceClosure view.resolved.refersTo (roots.image active) =
      ⋃ i ∈ active, referenceClosure (recordedView (pins i).original).resolved.refersTo
        {a | a ∈ (pins i).observation.roots} := by
    ext a
    rw [mem_referenceClosure]
    simp only [Set.mem_iUnion, SetRel.mem_image]
    constructor
    · rintro ⟨root, ⟨i, hold, member⟩, path⟩
      refine ⟨i, hold, ?_⟩
      rw [← (retained_closure (pins i) (coherent i hold)).1]
      exact (mem_referenceClosure ..).mpr ⟨root, member, path⟩
    · rintro ⟨i, hold, reached⟩
      rw [← (retained_closure (pins i) (coherent i hold)).1] at reached
      obtain ⟨root, member, path⟩ := (mem_referenceClosure ..).mp reached
      exact ⟨root, ⟨i, hold, member⟩, path⟩
  rw [joint, and_iff_right]
  exact Set.iUnion_subset fun i => Set.iUnion_subset fun hold =>
    (retained_closure (pins i) (coherent i hold)).2

end Hydra.Store.PublicationRefinement
