module

public import HydraDeliveryNix.ManagedPublication
public import HydraStoreLaws.Execution.RetentionRelease.History
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraCompletionApi.ManagedRetention
import all HydraDeliveryNix.ManagedPublication
import all HydraDelivery.RetainedPublication
public import HydraFoundationProof.WP
import all HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraStore.Retention
import Std.Data.String.ToNat

namespace Hydra.Completion.ManagedRetention

open Hydra.WP

variable {Op Claimant Descriptor Ref : Type}
    {authority : Authority Op Claimant Descriptor Ref}
    {backend : Releaser Op Ref} {ref : Ref} {owner : Owner Op} {s t : World}

/-- Returning ready from reclaim acknowledges both retirement and
the release of precisely its owner and reference, in that order. -/
public theorem reclaim_ready_iff :
    reclaim authority backend ref s = .ok (.ready owner) t ↔
      ∃ u, authority.retire ref s = .ok (.ready owner) u ∧
        backend.release owner ref u = .ok () t := by
  unfold reclaim
  refine ⟨fun ok => ?_, fun ⟨u, reply, rel⟩ =>
    (EIO.bind_of_ok _ reply).trans ((EIO.bind_of_ok _ rel).trans (EIO.pure_eq _ t))⟩
  apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen
  · subst_vars; cases Retirement.ready.inj ‹_ = Retirement.ready owner›; exact ⟨_, ‹_›, ‹_›⟩
  · subst_vars; simp_all

/-- Ordered retirement calls on one binding, threading the world from the
first retirement to the point immediately before physical release. -/
public def ReadyCalls (owner : Owner Op) (ref : Ref) :
    List (Authority Op Claimant Descriptor Ref) → World → World → Prop
  | [], s, t => s = t
  | a :: rest, s, t => ∃ u, a.retire ref s = .ok (.ready owner) u ∧ ReadyCalls owner ref rest u t

variable {others : List (Authority Op Claimant Descriptor Ref)}

private theorem retireTogether_ready_iff [DecidableEq Op] {actual : Owner Op} :
    retireTogether owner ref others s = .ok (.ready actual) t ↔
      actual = owner ∧ ReadyCalls owner ref others s t := by
  induction others generalizing s with
  | nil =>
    rw [retireTogether, ReadyCalls]
    refine ⟨fun ok => ?_, fun ⟨h1, h2⟩ => by subst h1 h2; exact EIO.pure_eq _ _⟩
    obtain ⟨h1, h2⟩ := EIO.pure_ok ok; cases h1; exact ⟨rfl, h2⟩
  | cons a rest ih =>
    rw [retireTogether, ReadyCalls]
    refine ⟨fun ok => ?_, fun ⟨h1, u, r, c⟩ => by
      subst h1; exact (EIO.bind_of_ok _ r).trans (by simpa using ih.mpr ⟨rfl, c⟩)⟩
    apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen
    · subst_vars; exact (ih.mp ‹_›).1
    · subst_vars; exact ⟨_, ‹_›, (ih.mp ‹_›).2⟩
    all_goals (subst_vars; simp_all)

/-- Acknowledgment is equivalent to exact agreement in roster order
followed by a successful release of the same owner and reference. -/
public theorem reclaimTogether_ready_iff [DecidableEq Op] {actual : Owner Op} :
    reclaimTogether authority others backend owner ref s = .ok (.ready actual) t ↔
      actual = owner ∧ ∃ u, ReadyCalls owner ref (authority :: others) s u ∧
        backend.release owner ref u = .ok () t := by
  unfold reclaimTogether; rw [reclaim_ready_iff]
  refine ⟨fun ⟨u, retired, rel⟩ => ?_, fun ⟨h, u, calls, rel⟩ => by
    subst h; exact ⟨u, retireTogether_ready_iff.mpr ⟨rfl, calls⟩, rel⟩⟩
  obtain ⟨rfl, calls⟩ := retireTogether_ready_iff.mp retired; exact ⟨rfl, u, calls, rel⟩

/-- Once all retirements have agreed, the exact backend error propagates.
This permits reply loss after a physical effect. -/
public theorem reclaimTogether_error_of_ready [DecidableEq Op] {u : World} {e : IO.Error}
    (calls : ReadyCalls owner ref (authority :: others) s u) :
    reclaimTogether authority others backend owner ref s = .error e t ↔
      backend.release owner ref u = .error e t := by
  have ready := retireTogether_ready_iff.mpr ⟨rfl, calls⟩
  unfold reclaimTogether reclaim
  refine ⟨fun failed => ?_, fun failed => (EIO.bind_of_ok _ ready).trans (EIO.bind_of_error _ failed)⟩
  rcases EIO.bind_error_iff.mp failed with early | ⟨_, _, reply, rest⟩
  · cases ready.symm.trans early
  cases ready.symm.trans reply
  rcases EIO.bind_error_iff.mp rest with rel | ⟨_, _, _, impossible⟩
  · exact rel
  · exact (EIO.pure_error_absurd impossible).elim

private theorem ReadyCalls.member (calls : ReadyCalls owner ref others s t)
    (mem : authority ∈ others) :
    ∃ before after u v, others = before ++ authority :: after ∧
      ReadyCalls owner ref before s u ∧ authority.retire ref u = .ok (.ready owner) v ∧
      ReadyCalls owner ref after v t := by
  induction others generalizing s with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨u, reply, more⟩ := calls
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨[], rest, s, u, rfl, rfl, reply, more⟩
    obtain ⟨xs, ys, v, w, eq, pre, call, post⟩ := ih more tail
    exact ⟨a :: xs, ys, v, w, by rw [eq]; rfl, ⟨u, reply, pre⟩, call, post⟩

/-- Project each enrolled history's actual retirement point onto its
ledger and follow it to the common backend effect. The roster must
cover every history capable of using the binding. -/
public theorem reclaimTogether_at_effect [DecidableEq Op] {History : Type*}
    {enrolled : History → Authority Op Claimant Descriptor Ref} {cut effect : History → Ledger}
    (cover : ∀ h, enrolled h ∈ authority :: others)
    (project : ∀ h before after u,
      authority :: others = before ++ enrolled h :: after →
      ReadyCalls owner ref before s u →
      ∃ v, (enrolled h).retire ref u = .ok ((cut h).retire owner).1 v)
    (steps : ∀ h, Relation.ReflTransGen Ledger.Step ((cut h).retire owner).2 (effect h))
    (done : reclaimTogether authority others backend owner ref s = .ok (.ready owner) t) :
    ∃ u, backend.release owner ref u = .ok () t ∧
      ∀ h, (effect h).closed ∧ ¬(effect h).pending ∧
        (effect h).accepted = (cut h).accepted ∧ (effect h).active = ∅ := by
  obtain ⟨_, u, calls, rel⟩ := reclaimTogether_ready_iff.mp done
  refine ⟨u, rel, Ledger.ready_at_effect (owner := fun _ => owner) (fun h => ?_) steps⟩
  obtain ⟨before, after, v, w, eq, pre, reply, _⟩ := calls.member (cover h)
  obtain ⟨_, modeled⟩ := project h before after v eq pre
  exact (EST.Out.ok.inj (reply.symm.trans modeled)).1.symm

/-- The selected history supplies its decision through actual reclamation.
Account separately for every other history capable of using this binding.
The suffix in each history ends at the backend effect, even if delayed. -/
public theorem reclaim_at_effect {History : Type*} {selected : History}
    {cut effect : History → Ledger} {owners : History → Owner Op} {u : World}
    (reply : authority.retire ref s =
      .ok ((cut selected).retire (owners selected)).1 u)
    (others : ∀ h, h ≠ selected → ((cut h).retire (owners h)).1 = .ready (owners h))
    (steps : ∀ h, Relation.ReflTransGen Ledger.Step
      ((cut h).retire (owners h)).2 (effect h))
    (done : reclaim authority backend ref s = .ok (.ready (owners selected)) t) :
    backend.release (owners selected) ref u = .ok () t ∧
      ∀ h, (effect h).closed ∧ ¬(effect h).pending ∧
        (effect h).accepted = (cut h).accepted ∧ (effect h).active = ∅ := by
  obtain ⟨w, ready, rel⟩ := reclaim_ready_iff.mp done
  obtain ⟨hEq, rfl⟩ := EST.Out.ok.inj (reply.symm.trans ready)
  refine ⟨rel, Ledger.ready_at_effect (fun h => ?_) steps⟩
  by_cases same : h = selected
  · subst h; exact hEq
  · exact others h same

/-- At one immutable reference, hold names reflect drain at every pair of
admission and end cuts precisely when they distinguish the roster's uses.
The roster includes uncertain uses that may end before acquisition. -/
public theorem drain_iff_injOn {Use : Type*} (name : Use → HoldId) (roster : Set Use) :
    (∀ admitted ⊆ roster, ∀ ended ⊆ roster,
      name '' admitted \ name '' ended = ∅ ↔ admitted ⊆ ended) ↔ Set.InjOn name roster := by
  simp only [Set.sdiff_eq_empty]
  refine ⟨fun exactCuts x hx y hy same => ?_, fun inj _ joined _ ended => inj.image_subset_image_iff joined ended⟩
  simpa [same] using exactCuts {x} (Set.singleton_subset_iff.mpr hx) {y} (Set.singleton_subset_iff.mpr hy)

/-- For a known binding, assume retirement fenced every fresh commitment
and use before reporting readiness, and accounted for every active hold
at that cut. Logical drain and the actual release reply are separate tests.
An end marker requires evidence of stopped use, even after withdrawal. -/
public theorem reclaim_drained_iff {Use : Type*} {name : Use → HoldId}
    {roster admitted ended : Set Use} (unique : Set.InjOn name roster)
    (joins : admitted ⊆ roster) (ends : ended ⊆ roster)
    {active : Set HoldId} (rows : active = name '' admitted \ name '' ended)
    {status : Retirement Op} {u : World} (reply : authority.retire ref s = .ok status u)
    {fenced : Prop} (cut : status = .ready owner ↔ fenced ∧ active = ∅) :
    reclaim authority backend ref s = .ok (.ready owner) t ↔
      fenced ∧ admitted ⊆ ended ∧ backend.release owner ref u = .ok () t := by
  rw [reclaim_ready_iff]; rw [rows, (drain_iff_injOn name roster).mpr unique admitted joins ended ends] at cut
  refine ⟨fun ⟨w, ready, rel⟩ => ?_, fun ⟨closed, drained, rel⟩ => ⟨u, by rw [reply, cut.mpr ⟨closed, drained⟩], rel⟩⟩
  cases reply.symm.trans ready
  exact ⟨(cut.mp rfl).1, (cut.mp rfl).2, rel⟩

/-- Without permission to release, the composite call returns the
retirement result with the same final state. -/
public theorem reclaim_blocked {status : Retirement Op} (denied : ∀ o, status ≠ .ready o)
    (reply : authority.retire ref s = .ok status t) :
    reclaim authority backend ref s = .ok status t := by
  unfold reclaim
  refine (EIO.bind_of_ok _ reply).trans ?_
  cases status with
  | ready o => exact (denied o rfl).elim
  | _ => exact EIO.pure_eq _ t

end Hydra.Completion.ManagedRetention

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion.ManagedRetention
open Hydra.WP Std.WP

variable {Claimant Descriptor : Type} {release : Store.Retention.ReleaseAuthority}
    {namespaceId : UInt64} {reference : ByteArray} {owner : Owner UInt64} {s t : World}

/-- Validation accepts exactly the canonical handles for this dispatch. -/
public theorem checkOwner_iff {handle : Store.Retention.Handle} :
    (∃ checked, checkOwner namespaceId owner reference = .ok checked ∧ checked.val = handle) ↔
      Store.Retention.Handle.decodeReference reference = .ok handle ∧
      handle.reference = reference ∧
      handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation := by
  refine ⟨fun ⟨checked, _, h⟩ => h ▸ checked.property, fun ⟨decoded, valid⟩ => ?_⟩
  unfold checkOwner; split
  · grind
  · rename_i actual h; cases Except.ok.inj (h.symm.trans decoded); exact ⟨_, dite_eq_left valid, rfl⟩

private theorem nix_release_iff :
    (nixReleaser release namespaceId).release owner reference s = .ok () t ↔
      ∃ handle, Store.Retention.Handle.decodeReference reference = .ok handle ∧
        handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
        release.release handle s = .ok true t := by
  unfold nixReleaser
  refine ⟨fun ok => ?_, fun ⟨handle, decoded, canonical, key, done⟩ => ?_⟩
  · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; simp_all
    obtain ⟨decoded, canonical, key⟩ := ‹Owned namespaceId owner reference›.property
    exact ⟨_, decoded, canonical, key, ‹release.release _ s = .ok true t›⟩
  · obtain ⟨checked, ok, rfl⟩ := checkOwner_iff.mpr ⟨decoded, canonical, key⟩
    simp only [EIO.bind_ok_iff]
    exact ⟨checked, s, by rw [ok, IO.ofExcept_ok_eq, EIO.pure_eq], true, t, done,
      EIO.pure_ok_iff.mpr ⟨rfl, rfl⟩⟩

/-- The managed Nix call acknowledges reclamation exactly when retirement
identified this dispatch and the release authority acknowledged this
decoded handle under its expected key. This is not a collection receipt. -/
public theorem nix_reclaim_iff {authority : Authority UInt64 Claimant Descriptor ByteArray} :
    reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t ↔
      ∃ u handle,
        authority.retire reference s = .ok (.ready owner) u ∧
        Store.Retention.Handle.decodeReference reference = .ok handle ∧
        handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
        release.release handle u = .ok true t := by
  rw [reclaim_ready_iff]
  refine ⟨fun ⟨u, ret, ok⟩ => let ⟨h, c⟩ := nix_release_iff.mp ok; ⟨u, h, ret, c⟩,
    fun ⟨u, h, ret, c⟩ => ⟨u, ret, nix_release_iff.mpr ⟨h, c⟩⟩⟩


open Store.Retention

/-- A successful managed use combines a terminal read, durable admission
and an observation of the same canonical reference. Its callback runs
inside the shared lock obtained after a second check of the binding.
The operator supplies trusted staging and independent use identities. -/
public theorem withNixUse_checked {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {registry : Registry} {id : HoldId} {tag : String} {action : Retained → IO Unit}
    (ok : withNixUse authority registry namespaceId owner reference id tag action s = .ok () t) :
    ∃ (pin : Retained) (u v w y : World),
      Handle.decodeReference reference = .ok pin.handle ∧ pin.handle.reference = reference ∧
      pin.handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
      authority.completion.read owner.key s = .ok (.terminal (.succeeded reference)) u ∧
      authority.acquire reference id u = .ok .held v ∧
      registry.observeReference reference tag v = .ok (.retained pin) w ∧
      Store.PublicationRefinement.Joint.VerifiedRead registry tag pin y ∧
      UsedBy registry pin.handle.key pin (fun a b => action pin a = .ok () b) w t := by
  apply Triple.of_ok ok; unfold withNixUse; set_option experimental.vcgen true in vcgen; subst_vars
  obtain ⟨decoded, canonical, key⟩ := ‹Owned namespaceId owner _›.property
  obtain ⟨_, used⟩ := Registry.withUse_checked ‹_›
  obtain ⟨actual, _, y, capture⟩ :=
    Store.NamedReceipt.Handoff.active_capture ‹registry.observeReference _ tag _ = _›
  have identity := Except.ok.inj (decoded.symm.trans actual)
  rw [identity] at canonical key used
  exact ⟨_, _, _, _, _, actual, canonical, key, ‹authority.completion.read owner.key s = _›,
    ‹authority.acquire _ id _ = _›, ‹registry.observeReference _ tag _ = _›,
    Store.PublicationRefinement.Joint.retained_read capture, used⟩

/-- Fix the request, generation and operation. A successful reclamation
under a different namespace used a distinct canonical reference and
recorded release under a different registry key. The filesystem must
preserve distinct names. This does not coordinate independent histories
which reuse the same namespace. -/
public theorem nix_reclaim_distinct_namespace
    {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {other : UInt64} {pin : ByteArray}
    (different : namespaceId ≠ other) (checked : Owned other owner pin)
    (ok : reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t) :
    reference ≠ pin ∧ ∃ u handle,
      authority.retire reference s = .ok (.ready owner) u ∧
      Handle.decodeReference reference = .ok handle ∧
      handle.key ≠ checked.val.key ∧ RecordedRelease release handle u t := by
  obtain ⟨u, handle, retired, decoded, _, key, rel⟩ := nix_reclaim_iff.mp ok
  obtain ⟨bound, _, name⟩ := checked.property
  have apart : handle.key ≠ checked.val.key := fun same => by
    rw [key, name] at same; unfold RetainedPublication.nixKey at same
    simp only [String.append_left_inj, String.append_right_inj] at same
    exact different (UInt64.toNat_inj.mp (Nat.repr_injective same))
  exact ⟨fun same => apart (congrArg Handle.key (Except.ok.inj (decoded.symm.trans (same ▸ bound)))),
    u, handle, retired, decoded, apart, ReleaseAuthority.release_recorded rel⟩

private theorem marker {registry : Registry} {handle : Handle}
    (ok : registry.checkHandle handle s = .ok () t) :
    registry.tombstone handle.key = System.FilePath.mk handle.directory / (handle.key ++ ".released") := by
  apply Triple.of_ok ok; unfold Registry.checkHandle
  set_option experimental.vcgen true in vcgen; simp_all [Registry.tombstone]

private theorem marker_read {registry : Registry} {key : String} {present : Bool}
    (ok : released registry key s = .ok present t) :
    if present then ∃ data, (registry.tombstone key).symlinkMetadata s = .ok data t
    else ∃ name code detail, (registry.tombstone key).symlinkMetadata s =
      .error (.noFileOrDirectory name code detail) t := by
  cases present <;> (apply Triple.of_ok ok; unfold released; set_option experimental.vcgen true in vcgen <;> simp_all)

/-- The filesystem calls that witness a previously recorded marker or
publication of the marker by same-directory rename. -/
public def MarkerCall (path : System.FilePath) : Prop :=
  (∃ s t data, path.symlinkMetadata s = .ok data t) ∨
    (∃ s t, IO.FS.rename (System.FilePath.mk (path.toString ++ ".new")) path s = .ok () t)

private theorem marked {handle : Handle} (ok : release.release handle s = .ok true t) :
    MarkerCall (System.FilePath.mk handle.directory / (handle.key ++ ".released")) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, checked, _, _, _, _, _, _, _, recorded, _, _⟩ :=
    ReleaseAuthority.release_recorded ok
  rw [← marker checked]
  rcases recorded with seen | ⟨_, _, written⟩
  · exact .inl ⟨_, _, marker_read seen⟩
  · unfold writeRecord at written
    obtain ⟨_, _, _, renamed⟩ := EIO.bind_ok written
    exact .inr ⟨_, _, renamed⟩

private theorem resumed {registry : Registry} {tag : String} {current : Retained} {hdl : Handle}
    (decoded : Handle.decodeReference reference = .ok hdl)
    (ok : registry.resumeReference reference tag none s = .ok (.retained current) t) :
    ∃ a b name code detail,
      (System.FilePath.mk hdl.directory / (hdl.key ++ ".released")).symlinkMetadata a =
        .error (.noFileOrDirectory name code detail) b := by
  apply Triple.of_ok ok; unfold Registry.resumeReference Registry.withLock readForHandle
  simp only [IO.FS.withFile_eq]; set_option experimental.vcgen true in vcgen
  all_goals cases ‹_ = Observation.retained current›
  cases ‹PUnit›; cases ‹PUnit›
  cases (‹Handle.decodeReference reference = .ok _›.symm.trans decoded)
  rw [← marker ‹Registry.checkHandle _ _ _ = _›]
  obtain ⟨b, hrel, hb⟩ : ∃ b, released registry hdl.key _ = .ok b _ ∧ b ≠ true :=
    ⟨_, ‹released _ _ _ = _›, by assumption⟩
  rw [Bool.eq_false_iff.mpr hb] at hrel; exact ⟨_, _, marker_read hrel⟩

/-- Compare managed reclamation and retention of exactly the same bytes.
A positive retry requires a missing-file reply for the very marker pathname
that release observed or renamed. The calls can use reopened registries.
The deployment orders the calls and preserves the marker across recovery,
including during the supplied observation action. -/
public theorem nix_reclaim_retain {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {registry : Registry} {retryNamespace : UInt64} {observation : IO String}
    {key : Completion.Key} {dispatch : Completion.GrantRecovery.Dispatch UInt64 Claimant Descriptor}
    {u v : World}
    (ready : reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t)
    (retry : (nixPreparation registry retryNamespace observation).retain key dispatch reference u =
      .ok true v) :
    ∃ handle, Handle.decodeReference reference = .ok handle ∧ handle.reference = reference ∧
      handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
      handle.key = RetainedPublication.nixKey retryNamespace key dispatch.operation ∧
      let path := System.FilePath.mk handle.directory / (handle.key ++ ".released")
      MarkerCall path ∧ ∃ a b name code detail,
        path.symlinkMetadata a = .error (.noFileOrDirectory name code detail) b := by
  obtain ⟨_, handle, _, decoded, canonical, original, done⟩ := nix_reclaim_iff.mp ready
  apply Triple.of_ok retry; unfold nixPreparation; set_option experimental.vcgen true in vcgen; simp_all
  obtain ⟨same, exactRef, hkey⟩ := (‹Owned retryNamespace { key := key, operation := dispatch.operation } reference›).property
  have seen := ‹Registry.resumeReference registry _ _ _ _ = _›; rw [exactRef] at seen
  rw [← Except.ok.inj (decoded.symm.trans same)] at hkey
  have hm := marked done; have hr := resumed decoded seen; rw [original] at hm hr
  exact ⟨original.symm.trans hkey, hm, hr⟩

/-- The managed observation uses the exact canonical reference and dispatch
key. Its retained result comes from a fresh verification in the configured
registry. Admission, current generation and later protection need independent
authority and store evidence. -/
public theorem nix_observe {registry : Registry} {observation : IO String}
    {key : Completion.Key} {dispatch : Completion.GrantRecovery.Dispatch UInt64 Claimant Descriptor}
    {pin : Retained}
    (ok : (nixPreparation registry namespaceId observation).observe key dispatch reference s =
      .ok (some pin) t) :
    Handle.decodeReference reference = .ok pin.handle ∧ pin.handle.reference = reference ∧
    pin.handle.key = RetainedPublication.nixKey namespaceId key dispatch.operation ∧
    pin.handle.destination = registry.destination ∧
    pin.handle.directory = registry.directory.toString ∧
    ∃ tag u a b, observation s = .ok tag u ∧
      registry.observe pin.handle tag u = .ok (.retained pin) t ∧
      pin.observation.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
      pin.observation.selector = registry.client.store ∧
      Store.PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots
        (some pin.original) a = .ok pin.observation b ∧
      Store.PublicationRefinement.Joint.VerifiedRead registry tag pin b := by
  have hraw : ∀ (P : Prop), (∀ handle tag u,
      checkOwner namespaceId ⟨key, dispatch.operation⟩ reference = .ok handle →
      observation s = .ok tag u → registry.observe handle.1 tag u = .ok (.retained pin) t → P) → P := by
    intro P k; apply Triple.of_ok ok; unfold nixPreparation; set_option experimental.vcgen true in vcgen
    all_goals try cases ‹none = some pin›
    cases ‹_ = some pin›; cases ‹_ = Observation.retained _›; cases ‹_ = t›; exact k _ _ _ ‹_› ‹_› ‹_›
  refine hraw _ fun handle tag u _ hobs hreg => ?_
  obtain ⟨decoded, canonical, named⟩ := handle.property
  have read : registry.observeReference reference tag u = .ok (.retained pin) t := by
    unfold Registry.observeReference
    exact EIO.bind_ok_iff.mpr ⟨_, _, ((congrFun (congrArg (IO.ofExcept (ε := String)) decoded) u).trans
      (congrFun (IO.ofExcept_ok_eq (ε := String) handle.1) u)).trans (EIO.pure_eq handle.1 u), hreg⟩
  obtain ⟨actual, a, b, captured⟩ := Store.NamedReceipt.Handoff.active_capture read
  have same := Except.ok.inj (decoded.symm.trans actual)
  rw [same] at canonical named hreg
  obtain ⟨scope, selector, _⟩ := Store.PublicationEvidence.capture_result captured
  have matched : pin.handle.destination = registry.destination ∧ pin.handle.directory = registry.directory.toString := by
    unfold Registry.observe at hreg; obtain ⟨_, _, checked, _⟩ := EIO.bind_ok hreg
    apply Triple.of_ok checked; unfold Registry.checkHandle requireKey
    set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  exact ⟨actual, canonical, named, matched.1, matched.2, tag, u, a, b, hobs, hreg,
    scope, selector, captured, Store.PublicationRefinement.Joint.retained_read captured⟩

private theorem unchanged {binding : Binding} {roots : Array Store.PublicationEvidence.Artifact}
    (ok : binding.roots s = .ok roots t) : s = t := by
  unfold Binding.roots at ok; rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList] at ok
  generalize binding.rootPaths.toList = paths at ok; generalize (#[] : Array Store.PublicationEvidence.Artifact) = init at ok
  induction paths generalizing init with
  | nil => exact (EIO.pure_ok ok).2
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok; obtain ⟨_, w, step, more⟩ := EIO.bind_ok ok
    have : s = w := by apply Triple.of_ok step; set_option experimental.vcgen true in vcgen; subst_vars; rfl
    subst this; exact ih _ more

private theorem single {registry : Registry} {binding : Binding} {root : Store.PublicationEvidence.Artifact}
    {a : World} (roots : binding.roots a = .ok #[root] s)
    (ok : rootsRegistered registry binding s = .ok true t) :
    registered registry (registry.link binding.key 0) root s = .ok true t := by
  cases unchanged roots; unfold rootsRegistered at ok
  obtain ⟨rs, _, got, rest⟩ := EIO.bind_ok ok; cases roots.symm.trans got
  simp only [show (#[root]).zipIdx = #[(root, 0)] from rfl, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil, bind_assoc] at rest
  apply Triple.of_ok rest; set_option experimental.vcgen true in vcgen; simp_all

/-- The exact link was a symlink and the provisioned store command
reported this link to this path. The deployment interprets that report. -/
public def RootReport (registry : Registry) (key : String) (path : String) (s t : World) : Prop :=
  let link := registry.directory / s!"{key}.root-{(0 : Nat)}"
  ∃ metadata u result,
    link.symlinkMetadata s = .ok metadata u ∧ metadata.type = .symlink ∧
    IO.Process.output {
      cmd := registry.client.executable.toString
      args := #["--store", registry.client.store] ++ #["--query", "--roots", "--", path]} none u =
        .ok result t ∧ result.exitCode = 0 ∧
    s!"{link} -> {path}" ∈ result.stdout.splitOn "\n"

private theorem report {registry : Registry} {key : String} {root : Store.PublicationEvidence.Artifact}
    (ok : registered registry (registry.link key 0) root s = .ok true t) :
    RootReport registry key root.path s t := by
  apply Triple.of_ok ok; unfold registered invoke; set_option experimental.vcgen true in (vcgen; simp_all)
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Release one namespace, then guard a singleton in another namespace
of that same registry. Even when both publish the very same artifact,
the action follows a fresh report for the surviving binding's own link.
The caller must ensure physical exclusion and faithful GC registration. -/
public theorem nix_reclaim_guard
    {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {registry : Registry} {other : UInt64} {pin : ByteArray}
    {retained : Retained} {root : Store.PublicationEvidence.Artifact}
    {act : IO Unit} {finish : World}
    {nix directory storeDir : System.FilePath} {client : Store.Nix.Client} {destination : String}
    {before after : World}
    (opened : openLocal nix client directory destination storeDir before = .ok (registry, release) after)
    (different : namespaceId ≠ other) (checked : Owned other owner pin)
    (same : retained.handle = checked.val) (one : retained.observation.roots = #[root])
    (ready : reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t)
    (guard : registry.withRetained retained.handle.key retained act t = .ok () finish) :
    release.Provisioned registry client storeDir destination ∧ reference ≠ pin ∧
    (∃ u handle, authority.retire reference s = .ok (.ready owner) u ∧
      Handle.decodeReference reference = .ok handle ∧ handle.key ≠ retained.handle.key ∧
      RecordedRelease release handle u t) ∧
    GuardedBy registry retained.handle.key retained
      (fun z a => (∃ y, RootReport registry retained.handle.key root.path y z) ∧
        act z = .ok () a) t finish := by
  obtain ⟨apart, rel⟩ := nix_reclaim_distinct_namespace different checked ready
  refine ⟨openLocal_release opened, apart, by rw [same]; exact rel, ?_⟩
  obtain ⟨_, lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read,
    bound, active, roots, table, registered, action, left⟩ := Registry.withRetained_guarded guard
  have hroots := roots; rw [one] at hroots
  have hr := report (single hroots registered)
  have hk : binding.key = retained.handle.key := congrArg Handle.key bound
  rw [hk] at hr
  exact ⟨lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read, bound, active,
    roots, table, registered, ⟨⟨y, hr⟩, action⟩, left⟩

end Hydra.Controller.ManagedPublication
