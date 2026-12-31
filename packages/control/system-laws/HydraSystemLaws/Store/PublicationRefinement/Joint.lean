module

public import HydraSemantics.FencedCell
public import HydraAuthority.Fencing.Publication
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Core
import all HydraStore.DestinationReader
import all HydraSystemLaws.Store.PublicationRefinement.Joint.Core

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
private theorem destinationReader_result
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    ∃ expected receipt attachments lock opened held before received audited,
      ∃ same : receipt.roots.toList.toFinset = roots,
      context.registry.destination = destination ∧
      ((Std.TreeMap.keys receipt.table).all fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) = true ∧
      IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened ∧
      lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings context.registry context.handles receipt.roots attachments expected held before ∧
      PublicationEvidence.capture context.registry.nix context.registry.client
        ⟨context.registry.destination, context.observation, context.registry.storeDir⟩
        receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧
      lock.unlock audited = .ok () t ∧ answer = certificate receipt destination roots same := by
  apply Triple.of_ok ok; unfold destinationReader; set_option experimental.vcgen true in vcgen
  all_goals try cases (by assumption : Except.error (Capabilities.Failure.refused ReadFailure.wrongDestination) = Except.ok answer)
  cases ‹Option _›; · cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.noJointBinding) = Except.ok answer)
  dsimp only [Option.getD] at *; cases ‹_ = Except.ok answer›; cases ‹_ = t›
  obtain ⟨_, _, _, _, _, received, used, expected, receipt, attachments, hmk, hlock, bindings, captured, acted, leave⟩ :=
    Joint.selected_observation ‹Retention.Registry.withSelectedObservation _ _ _ _ _ = _›
  apply Triple.of_ok acted; set_option experimental.vcgen true in vcgen
  all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.invalidAddress) = Except.ok answer)
  all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.differentRoots) = Except.ok answer)
  obtain ⟨⟩ := (by assumption : PUnit)
  have hcert : answer = certificate receipt destination roots ‹_› :=
    (Except.ok.inj (by assumption : Except.ok (certificate receipt destination roots _) = Except.ok answer)).symm
  exact ⟨expected, receipt, attachments, _, _, _, _, received, _, ‹_›, ‹context.registry.destination = destination›,
    ‹_ = true›, hmk, hlock, bindings, captured, ‹Receipt.auditSelection _ _ _ = _›, ‹_ = used› ▸ leave, hcert⟩

/-- An outgoing address is an edge of the artifact actually registered at
the source path in this physical store observation. -/
@[expose] public def outgoing (view : View) (path address : String) : Prop :=
  ∃ a, view.resolve path = some a ∧ address ∈ view.references a

/-- Interpret all the direct queries at the same receiving cut as the
verified objects and the final observed registrations. The direct calls
supply completeness of outgoing edges. One locked audit works for every
receiver and matching origin. `Joint.kept_iff` uses the same coherence
independently of the choice or availability of any origin. -/
public theorem destinationReader_transfer
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    let receipt := answer.view.revision
    let registry := context.registry
    receipt.scope = ⟨destination, context.observation, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    {a | a ∈ receipt.roots} = (roots : Set Artifact) ∧
    answer.view.declared = (recordedView receipt.table).references ∧
    answer.view.resolve = (recordedView receipt.table).resolve ∧
    answer.view.accepted = (recordedView receipt.table).accepted ∧
    answer.artifacts = answer.view.accepted ∧
    (∀ x ∈ receipt.table.keys, (Nix.pathName? receipt.scope.storeDir x).isSome) ∧
    ∃ lock opened held before expected attachments first u v w stdout live b audited during,
      IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock opened ∧
      lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings registry context.handles receipt.roots attachments expected held before ∧
      PublicationEvidence.capture registry.nix registry.client receipt.scope receipt.roots
        (some expected) before = .ok receipt w ∧
      Query registry.nix registry.client receipt.scope receipt.roots first before u ∧
      sameObservation first receipt.table = true ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      receipt.auditSelection registry.client w = .ok () audited ∧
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
  obtain ⟨_, receipt, _, _, _, _, _, _, _, rootsEq, dest, paths, opened, locked,
    bindings, captured, audited, leave, rfl⟩ := destinationReader_result ok
  have exactRoots : {a | a ∈ receipt.roots} = (roots : Set Artifact) := by
    ext a; simp [← rootsEq]
  have canonical := List.all_eq_true.mp paths
  obtain ⟨scope, selector, _, _, _, _, _, _, live, first, agrees, verify, last, same⟩ := capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited
  rw [← scope] at captured first last
  refine ⟨scope.trans (by rw [dest]), selector, exactRoots, rfl, rfl, rfl, rfl, canonical,
    _, _, _, _, _, _, _, _, _, _, _, live, _, _, during,
    opened, locked, bindings, captured, first, agrees, verify, last, same, audited, recursive, direct, leave,
    fun receiver registered trusted faithful => ?_⟩
  have target : Coherent receipt.table receiver.references receiver.resolve receiver.accepted := by
    refine Joint.verified_rows same ?_ trusted
    have reverse : sameObservation live receipt.table = true :=
      (sameObservation_iff ..).mpr fun p => ((sameObservation_iff ..).mp same p).symm
    intro path row present
    have resolved := registered path row present
    obtain ⟨_, entry, _, edges⟩ := Joint.live_row reverse present
    have key := Std.TreeMap.mem_keys.mpr (Std.TreeMap.getElem?_eq_some_iff.mp entry).choose
    refine ⟨resolved, Set.ext fun address => ?_⟩
    simpa [referencesAt, outgoing, resolved, entry, edges] using
      (direct.references faithful canonical path key address).symm
  refine ⟨target, fun worker origin matchesOrigin source => ?_⟩
  have initial := Joint.Coherent.of_sameObservation matchesOrigin source
  rw [← exactRoots]
  exact transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (decide_eq_true rfl)) initial target

end Hydra.Store.Retention

namespace Hydra.Fencing

open Hydra.Semantics.FencedCell (Cell)

/-- No delayed update can lower the release. A changed incumbent or a
superseded epoch leaves the whole state unchanged. -/
public theorem Update.delayed {Value : Type*} [DecidableEq Value]
    (q : Update Value) (atName : Destination) (rank : Value → Nat)
    (before after : Cell (Option Value)) (steps : Relation.ReflTransGen Cell.Step before after)
    (old : Value) (visible : after.observation = some old) :
    q.apply atName rank after = after ∨
      (q.epoch ≥ before.epoch ∧ q.incumbent = some old ∧ rank old < rank q.next ∧
        q.apply atName rank after = ⟨after.epoch, some q.next⟩) := by
  by_cases ok : q.accept atName rank after
  · obtain ⟨_, epoch, incumbent, newer⟩ := (accept_iff ..).mp ok
    exact .inr ⟨epoch.symm ▸ Cell.epoch_le_of_steps steps, incumbent.trans visible, newer old visible, (committed ok).1⟩
  exact .inl (by simp [apply, ok])

end Hydra.Fencing
