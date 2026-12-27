module

public import HydraSemantics.FencedCell
public import HydraAuthority.Fencing.Publication
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Core
import HydraEvaluationLaws.Execution.JobPublication.Reads
import all HydraSystemLaws.Store.PublicationRefinement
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
      PublicationEvidence.capture context.registry.nix context.registry.client
        ⟨context.registry.destination, context.observation, context.registry.storeDir⟩
        receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧
      lock.unlock audited = .ok () t := by
  have hobs : ∃ expected receipt attachments lock opened held before received audited, ∃ same : receipt.roots.toList.toFinset = roots,
      context.registry.destination = destination ∧ ((Std.TreeMap.keys receipt.table).all fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) = true ∧
      IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened ∧ lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings context.registry context.handles receipt.roots attachments expected held before ∧
      PublicationEvidence.capture context.registry.nix context.registry.client ⟨context.registry.destination, context.observation, context.registry.storeDir⟩ receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧ lock.unlock audited = .ok () t ∧ answer = certificate receipt destination roots same := by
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
    have hcert : answer = certificate receipt destination roots ‹_› := by cases Except.ok.inj (by assumption : Except.ok (certificate receipt destination roots _) = Except.ok answer); rfl
    exact ⟨expected, receipt, attachments, _, _, _, _, received, _, ‹_›, ‹context.registry.destination = destination›,
      ‹_ = true›, hmk, hlock, bindings, captured, ‹Receipt.auditSelection _ _ _ = _›, ‹_ = used› ▸ leave, hcert⟩
  obtain ⟨expected, receipt, attachments, lock, opened, held, before, received, audited, same, hdest, canonical, hmk, hlock, hbind, hcap, haud, hunlock, rfl⟩ := hobs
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
  obtain ⟨dest, exactRoots, _, _, _, _, canonical, _, _, _, _, _, _, _, _, _, _, _, captured, audited, leave⟩ := destinationReader_result ok
  obtain ⟨scope, selector, _, _, _, _, _, _, live, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited; rw [← scope] at last
  refine ⟨by rw [scope, dest], selector, _, _, _, _, live, _, _, during, _, verify, last, same, recursive, direct, leave, fun receiver registered trusted faithful => ?_⟩
  have refs := direct.references faithful canonical; let receipt := answer.view.revision
  have targetLive : Coherent live receiver.references receiver.resolve receiver.accepted := fun path current present => by
    have resolved := registered path current present
    have hmem : answer.view.revision.table[path]?.isSome := by
      have matched := (sameObservation_iff ..).mp same path
      rw [present, Option.map_some] at matched
      cases h : answer.view.revision.table[path]? <;> simp_all
    obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp hmem
    have hkey : path ∈ answer.view.revision.table.keys :=
      Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr hmem)
    refine ⟨resolved, trusted path (List.mem_map.mpr ⟨(path, row),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩) _ resolved, ?_⟩
    ext address
    have hmem' := (refs path hkey address).symm
    have hnorm := (sameObservation_iff ..).mp same path
    rw [found, present, Option.map_some, Option.map_some] at hnorm
    have hrefs := ((Metadata.normalized_eq_iff row current).mp (Option.some.inj hnorm)).2.2 address
    simpa [referencesAt, receipt, outgoing, resolved, found, hrefs] using hmem'
  have target := Joint.Coherent.of_sameObservation same targetLive
  refine ⟨target, fun worker origin matchesOrigin source => ?_⟩
  have initial := Joint.Coherent.of_sameObservation matchesOrigin source
  rw [← exactRoots]; exact transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata, receipt])) initial target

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

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence Retention JobPublication Availability
open Hydra.WP

/-- Joint refinement of the Nix artifact store adapter: under faithful
direct-reference observations, accepted verified paths, and coherent origin
at the initial cut, a successful retained destination read certifies exact
root transfer; with per-transition root protection across cuts `0 .. last`,
the recorded closure stays present at every cut and the interval promise
holds if and only if no reachable artifact loses acceptance. -/
public theorem nix_store_refinement
    {context : ReadContext} {destination : String} {roots : Finset Artifact}
    {answer : Capabilities.CertifiedView destination Receipt Artifact String roots}
    {s t : World}
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t)
    {views : String → Nat → DestinationObservation Artifact String}
    {last : Nat} {active : Nat → Set Artifact}
    (protect : let atCut := views destination
      ∀ i < last, Protected {a | a ∈ answer.view.revision.roots} (active i) (atCut i) (atCut (i + 1)))
    {worker : DestinationObservation Artifact String} {origin : Receipt}
    (originMatch : sameObservation answer.view.revision.table origin.table = true)
    (source : Coherent origin.table worker.references worker.resolve worker.accepted) :
    let receipt := answer.view.revision
    let registry := context.registry
    receipt.scope = ⟨destination, context.observation, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v w stdout live b audited during, ∃ lock : IO.FS.Handle,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      Nix.RequisiteCalls registry.client receipt.table receipt.roots.toList w b ∧
      Nix.DirectCalls registry.client receipt.table receipt.table.keys b audited during ∧
      lock.unlock audited = .ok () t ∧
      ((∀ p row, live[p]? = some row → (views destination 0).resolve p = some (row.artifact p)) →
       (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
         (views destination 0).resolve p = some artifact → artifact ∈ (views destination 0).accepted) →
       Nix.DirectObservation registry.client receipt.scope.storeDir
         (Retention.outgoing (views destination 0)) during →
       Transfer worker (views destination 0) (roots : Set Artifact) ∧
       (∀ i ≤ last, Present receipt (views destination i)) ∧
       ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
         ∀ i < last, ∀ a ∈ required receipt,
           a ∈ (views destination i).accepted → a ∈ (views destination (i + 1)).accepted)) := by
  intro receipt registry
  obtain ⟨scope, selector, u, v, w, stdout, live, b, audited, during, lock,
    verify, lastQuery, sameLive, recursive, direct, unlocked, interpret⟩ :=
    destinationReader_transfer ok
  have destEq : receipt.scope.destination = destination := congrArg Scope.destination scope
  refine ⟨scope, selector, u, v, w, stdout, live, b, audited, during, lock,
    verify, lastQuery, sameLive, recursive, direct, unlocked,
    fun registered trusted faithful => ?_⟩
  obtain ⟨coh, xfer⟩ := interpret (views destination 0) registered trusted faithful
  have transfer0 := xfer worker origin originMatch source
  have protect' : ∀ i < last,
      Protected {a | a ∈ receipt.roots} (active i)
        (views receipt.scope.destination i) (views receipt.scope.destination (i + 1)) := by
    simpa only [destEq] using protect
  have coh' : Coherent receipt.table (views receipt.scope.destination 0).references
      (views receipt.scope.destination 0).resolve (views receipt.scope.destination 0).accepted := by
    simpa only [destEq] using coh
  obtain ⟨presentAll, keptIff⟩ := kept_iff (receipt := receipt) views last active coh' protect'
  exact ⟨transfer0, by simpa only [destEq] using presentAll, by simpa only [destEq] using keptIff⟩

end Hydra.Store.PublicationRefinement.Joint
