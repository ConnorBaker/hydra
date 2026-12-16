module

public import HydraStore.DestinationReader
public import HydraStoreLaws.ArtifactTransfer
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
import all HydraStore.DestinationReader
import all HydraStore.PublicationEvidence
import all HydraStoreLaws.PublicationTransfer
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST
import Std.Data.TreeMap.Lemmas

/-!
# The evidence returned by the retained destination capability

A single physical observation must account for the receiving registrations,
verified identities and all direct queries. The selection audit supplies
the exact closure without any recursive traversal assumption.
-/

namespace Hydra.Store.Retention

open PublicationEvidence PublicationRefinement Capabilities JobPublication
local notation "World" => ST.Internal.Void IO.RealWorld
local notation "View" => DestinationObservation Artifact String

variable {context : ReadContext} {destination : String} {roots : Finset Artifact}
  {answer : CertifiedView destination Receipt Artifact String roots} {s t : World}

/-- A successful provider call reports precisely the captured registrations
and ran the full audit on the same selector after the registry read. -/
public theorem destinationReader_result
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    let receipt := answer.view.revision
    context.registry.destination = destination ∧
    {a | a ∈ receipt.roots} = (roots : Set Artifact) ∧
    answer.view.declared = (recordedView receipt.table).references ∧
    answer.view.resolve = (recordedView receipt.table).resolve ∧
    answer.view.accepted = (recordedView receipt.table).accepted ∧
    answer.artifacts = answer.view.accepted ∧
    (∀ x ∈ receipt.table.keys, (Nix.pathName? receipt.scope.storeDir x).isSome) ∧
    ∃ u attachments, context.registry.observeSelectedWithAttachments context.handles
      context.observation s = .ok (some (receipt, attachments)) u ∧
      receipt.auditSelection context.registry.client u = .ok () t := by
  unfold destinationReader at ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i addressed
  obtain ⟨received, u, read, rest⟩ := EST.bind_ok.mp ok
  rcases received with _ | ⟨receipt, attachments⟩
  · cases rest
  dsimp only at rest
  split at rest
  case isFalse => cases rest
  rename_i same
  split at rest
  case isFalse => cases rest
  rename_i canonical
  obtain ⟨_, _, audit, out⟩ := EST.bind_ok.mp rest
  cases out
  exact ⟨addressed, by change {a | a ∈ receipt.roots} = _; ext; simp [← same],
    rfl, rfl, rfl, rfl, List.all_eq_true.mp canonical, u, attachments, read, audit⟩

/-- An outgoing address is an edge of the artifact actually registered at
the source path in this physical store observation. -/
@[expose] public def outgoing (view : View) (path address : String) : Prop :=
  ∃ a, view.resolve path = some a ∧ address ∈ view.references a

/-- Interpret all the direct queries at the same receiving cut as the
verified objects and the final observed registrations. The direct calls
supply completeness of outgoing edges. -/
public theorem destinationReader_transfer
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    let receipt := answer.view.revision
    let registry := context.registry
    receipt.scope = ⟨destination, context.observation, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v w stdout live a b during,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      Nix.RequisiteCalls registry.client receipt.table receipt.roots.toList a b ∧
      Nix.DirectCalls registry.client receipt.table receipt.table.keys b t during ∧
      ∀ receiver : View,
        (∀ p row, live[p]? = some row → receiver.resolve p = some (row.artifact p)) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
          receiver.resolve p = some artifact → artifact ∈ receiver.accepted) →
        Nix.DirectObservation registry.client receipt.scope.storeDir (outgoing receiver) during →
        Coherent receipt.table receiver.references receiver.resolve receiver.accepted ∧
        ∀ (worker : View) (origin : Receipt),
          sameObservation receipt.table origin.table = true →
          Coherent origin.table worker.references worker.resolve worker.accepted →
          Transfer worker receiver (roots : Set Artifact) := by
  obtain ⟨dest, exactRoots, _, _, _, _, canonical, _, _, read, audited⟩ :=
    destinationReader_result ok
  obtain ⟨_, _, _, _, captured⟩ := Joint.selected_capture read
  obtain ⟨scope, selector, _, _, _, _, _, _, live, _, _, verify, last, same⟩ :=
    capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited
  rw [← scope] at last
  refine ⟨by rw [scope, dest], selector, _, _, _, _, live, _, _, during,
    verify, last, same, recursive, direct, ?_⟩
  intro receiver registered trusted faithful
  have refs := direct.references faithful canonical
  let receipt := answer.view.revision
  have target : Coherent receipt.table receiver.references receiver.resolve receiver.accepted := by
    intro path row found
    obtain ⟨current, present, identity, _⟩ := Joint.live_row same found
    have resolved := registered path current present
    rw [identity] at resolved
    have sent : path ∈ receipt.table.toList.map Prod.fst :=
      List.mem_map.mpr ⟨(path, row), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
    have key : path ∈ receipt.table.keys :=
      Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found]))
    refine ⟨resolved, trusted path sent _ resolved, ?_⟩
    ext address
    simpa [referencesAt, receipt, outgoing, resolved, found] using (refs path key address).symm
  refine ⟨target, ?_⟩
  intro worker origin matchesOrigin source
  have initial : Coherent receipt.table worker.references worker.resolve worker.accepted := by
    intro path row found
    obtain ⟨current, present, identity, refs⟩ := Joint.live_row matchesOrigin found
    obtain ⟨resolved, accepted, edges⟩ := source present
    rw [identity] at resolved accepted edges
    exact ⟨resolved, accepted, edges.trans (Set.ext refs)⟩
  rw [← exactRoots]
  exact transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata]))
    initial target

end Hydra.Store.Retention
