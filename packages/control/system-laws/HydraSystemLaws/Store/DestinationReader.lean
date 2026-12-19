module

public import HydraStore.DestinationReader
public import HydraStoreNixLaws.ArtifactTransfer
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
import all HydraStore.DestinationReader
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationTransfer
import HydraFoundationProof.WP
import Std.Data.TreeMap.Lemmas

/-!
# The evidence returned by the retained destination capability

A single physical observation must account for the receiving registrations,
verified identities and all direct queries. The selection audit supplies
the exact closure without any recursive traversal assumption.
-/

namespace Hydra.Store.Retention

open PublicationEvidence PublicationRefinement Capabilities JobPublication
open Hydra.WP Std.WP
local notation "World" => ST.Internal.Void IO.RealWorld
local notation "View" => DestinationObservation Artifact String

variable {context : ReadContext} {destination : String} {roots : Finset Artifact}
  {answer : CertifiedView destination Receipt Artifact String roots} {s t : World}

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro
  apply Exists.intro
  constructor
  · assumption
  · assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

/-- Invert a successful joint read through its capture and audit under
the same directory lock. -/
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
    ∃ lock opened held before received audited expected attachments,
      IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened ∧
      lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings context.registry context.handles
        receipt.roots attachments expected held before ∧
      capture context.registry.nix context.registry.client
        ⟨context.registry.destination, context.observation, context.registry.storeDir⟩
        receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧
      lock.unlock audited = .ok () t := by
  unfold destinationReader at ok
  dsimp only at ok
  split at ok
  case isFalse =>
    exfalso
    apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen
    contradiction
  case isTrue addressed =>
    obtain ⟨result, w, selected, returned⟩ := eio_bind_ok ok
    rcases result with _ | answer'
    · exfalso
      apply Triple.of_ok returned
      set_option experimental.vcgen true in vcgen
      contradiction
    · have h_eq : answer' = .ok answer ∧ w = t := by
        apply Triple.of_ok returned
        set_option experimental.vcgen true in vcgen <;> assumption
      cases h_eq.1
      cases h_eq.2
      obtain ⟨_, _, _, _, _, _, _, expected, receipt, attachments, opened, enter, bindings, captured, acted, leave⟩ :=
        Joint.selected_observation selected
      split at acted
      case isFalse =>
        exfalso
        apply Triple.of_ok acted
        set_option experimental.vcgen true in vcgen
        contradiction
      case isTrue same =>
        split at acted
        case isFalse =>
          exfalso
          apply Triple.of_ok acted
          set_option experimental.vcgen true in vcgen
          contradiction
        case isTrue canonical =>
          obtain ⟨_, w2, audit, out⟩ := eio_bind_ok acted
          obtain ⟨h_ans, h_out⟩ := eio_pure_ok out
          cases h_ans
          subst h_out
          exact ⟨addressed, by change {a | a ∈ receipt.roots} = _; ext; simp [← same],
            rfl, rfl, rfl, rfl, List.all_eq_true.mp canonical, _, _, _, _, _, _, expected, attachments,
            opened, enter, bindings, captured, audit, leave⟩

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
    ∃ u v w stdout live b audited during, ∃ lock : IO.FS.Handle,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      Nix.RequisiteCalls registry.client receipt.table receipt.roots.toList w b ∧
      Nix.DirectCalls registry.client receipt.table receipt.table.keys b audited during ∧
      lock.unlock audited = .ok () t ∧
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
  obtain ⟨dest, exactRoots, _, _, _, _, canonical, _, _, _, _, _, _, _, _, _, _, _, captured, audited, leave⟩ :=
    destinationReader_result ok
  obtain ⟨scope, selector, _, _, _, _, _, _, live, _, _, verify, last, same⟩ :=
    capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited
  rw [← scope] at last
  refine ⟨by rw [scope, dest], selector, _, _, _, _, live, _, _, during, _,
    verify, last, same, recursive, direct, leave, ?_⟩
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
