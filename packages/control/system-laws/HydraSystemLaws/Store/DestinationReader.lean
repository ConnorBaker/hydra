module

public import HydraStore.DestinationReader
public import HydraStoreNixLaws.ArtifactTransfer
public import HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraStore.DestinationReader
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP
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
local notation "View" => DestinationObservation Artifact String

variable {context : ReadContext} {destination : String} {roots : Finset Artifact}
  {answer : CertifiedView destination Receipt Artifact String roots} {s t : World}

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
  have hobs : ∀ (P : Prop),
      (∀ (expected : Std.TreeMap String Metadata compare) (receipt : Receipt)
        (attachments : Array (Option String)) (lock : IO.FS.Handle)
        (opened held before received audited : World) (same : receipt.roots.toList.toFinset = roots),
        context.registry.destination = destination →
        ((Std.TreeMap.keys receipt.table).all fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) = true →
        IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened →
        lock.lock true opened = .ok () held →
        Joint.SelectedBindings context.registry context.handles receipt.roots attachments expected held before →
        capture context.registry.nix context.registry.client
          ⟨context.registry.destination, context.observation, context.registry.storeDir⟩
          receipt.roots (some expected) before = .ok receipt received →
        receipt.auditSelection context.registry.client received = .ok () audited →
        lock.unlock audited = .ok () t → answer = certificate receipt destination roots same → P) → P := by
    intro P k; apply Triple.of_ok ok; unfold destinationReader; set_option experimental.vcgen true in vcgen
    all_goals try cases (by assumption : Except.error (Capabilities.Failure.refused ReadFailure.wrongDestination) = Except.ok answer)
    cases ‹Option _›
    · cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.noJointBinding) = Except.ok answer)
    dsimp only [Option.getD] at *; cases ‹_ = Except.ok answer›; cases ‹_ = t›
    obtain ⟨_, _, _, _, _, received, used, expected, receipt, attachments, hmk, hlock, bindings, captured, acted, leave⟩ :=
      Joint.selected_observation ‹Retention.Registry.withSelectedObservation _ _ _ _ _ = _›
    have hact : ∀ (Q : Prop), (∀ (same : receipt.roots.toList.toFinset = roots) audited,
        ((Std.TreeMap.keys receipt.table).all fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) = true →
        receipt.auditSelection context.registry.client received = .ok () audited → audited = used →
        answer = certificate receipt destination roots same → Q) → Q := by
      intro Q k'; apply Triple.of_ok acted; set_option experimental.vcgen true in vcgen
      all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.invalidAddress) = Except.ok answer)
      all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.differentRoots) = Except.ok answer)
      obtain ⟨⟩ := (by assumption : PUnit)
      have hcert : answer = certificate receipt destination roots ‹_› := by
        cases Except.ok.inj (by assumption : Except.ok (certificate receipt destination roots _) = Except.ok answer); rfl
      exact k' ‹_› _ ‹_ = true› ‹Receipt.auditSelection _ _ _ = _› (by assumption) hcert
    refine hact _ fun same audited canonical haud heq hcert =>
      k expected receipt attachments _ _ _ _ _ audited same ‹context.registry.destination = destination›
        canonical hmk hlock bindings captured haud (heq ▸ leave) hcert
  refine hobs _ fun expected receipt attachments lock opened held before received audited same
    hdest canonical hmk hlock hbind hcap haud hunlock hcert => ?_
  subst hcert
  exact ⟨hdest, by ext a; simp [certificate, ← same], rfl, rfl, rfl, rfl, List.all_eq_true.mp canonical,
    lock, opened, held, before, received, audited, expected, attachments, hmk, hlock, hbind, hcap, haud, hunlock⟩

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
  obtain ⟨scope, selector, _, _, _, _, _, _, live, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited
  rw [← scope] at last
  refine ⟨by rw [scope, dest], selector, _, _, _, _, live, _, _, during, _,
    verify, last, same, recursive, direct, leave, fun receiver registered trusted faithful => ?_⟩
  have refs := direct.references faithful canonical; let receipt := answer.view.revision
  have target : Coherent receipt.table receiver.references receiver.resolve receiver.accepted := fun path row found => by
    obtain ⟨current, present, identity, _⟩ := Joint.live_row same found
    have resolved := registered path current present; rw [identity] at resolved
    have sent : path ∈ receipt.table.toList.map Prod.fst :=
      List.mem_map.mpr ⟨(path, row), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
    have key : path ∈ receipt.table.keys :=
      Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found]))
    refine ⟨resolved, trusted path sent _ resolved, ?_⟩
    ext address; simpa [referencesAt, receipt, outgoing, resolved, found] using (refs path key address).symm
  refine ⟨target, fun worker origin matchesOrigin source => ?_⟩
  have initial : Coherent receipt.table worker.references worker.resolve worker.accepted := fun path row found => by
    obtain ⟨current, present, identity, refs⟩ := Joint.live_row matchesOrigin found
    obtain ⟨resolved, accepted, edges⟩ := source present; rw [identity] at resolved accepted edges
    exact ⟨resolved, accepted, edges.trans (Set.ext refs)⟩
  rw [← exactRoots]
  exact transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata])) initial target

end Hydra.Store.Retention
