module

public import HydraDeliveryNix.ManagedPublication
public import HydraStoreLaws.Execution.RetentionRelease.History
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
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
  constructor
  · intro ok
    obtain ⟨result, u, reply, rest⟩ := EST.bind_ok ok
    cases result with
    | ready owner' =>
      obtain ⟨_, v, released, done⟩ := EST.bind_ok rest
      obtain ⟨hEq, rfl⟩ := EST.pure_ok done
      cases hEq
      exact ⟨u, reply, released⟩
    | _ =>
      cases (EST.pure_ok rest).1
  · rintro ⟨u, reply, released⟩
    exact (EST.bind_of_ok _ reply).trans ((EST.bind_of_ok _ released).trans (EST.pure_eq _ t))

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
    constructor
    · intro ok
      obtain ⟨h1, h2⟩ := EST.pure_ok ok
      cases h1
      exact ⟨rfl, h2⟩
    · rintro ⟨rfl, rfl⟩
      exact EST.pure_eq (Retirement.ready actual) s
  | cons a rest ih =>
    rw [retireTogether, ReadyCalls]
    constructor
    · intro ok
      obtain ⟨status, u, reply, done⟩ := EST.bind_ok ok
      cases status with
      | ready actual' =>
        simp only at done
        split at done
        · rename_i same
          subst_vars
          exact ⟨(ih.mp done).1, u, reply, (ih.mp done).2⟩
        · exact (EST.throw_ok_absurd done).elim
      | _ =>
        simp only at done
        cases (EST.pure_ok done).1
    · rintro ⟨rfl, u, reply, calls⟩
      exact (EST.bind_of_ok _ reply).trans (by simpa using ih.mpr ⟨rfl, calls⟩)

/-- Acknowledgment is equivalent to exact agreement in roster order
followed by a successful release of the same owner and reference. -/
public theorem reclaimTogether_ready_iff [DecidableEq Op] {actual : Owner Op} :
    reclaimTogether authority others backend owner ref s = .ok (.ready actual) t ↔
      actual = owner ∧ ∃ u, ReadyCalls owner ref (authority :: others) s u ∧
        backend.release owner ref u = .ok () t := by
  unfold reclaimTogether
  rw [reclaim_ready_iff]
  constructor
  · rintro ⟨u, retired, released⟩
    obtain ⟨rfl, calls⟩ := retireTogether_ready_iff.mp retired
    exact ⟨rfl, u, calls, released⟩
  · rintro ⟨rfl, u, calls, released⟩
    exact ⟨u, retireTogether_ready_iff.mpr ⟨rfl, calls⟩, released⟩

/-- Once all retirements have agreed, the exact backend error propagates.
This permits reply loss after a physical effect. -/
public theorem reclaimTogether_error_of_ready [DecidableEq Op] {u : World} {e : IO.Error}
    (calls : ReadyCalls owner ref (authority :: others) s u) :
    reclaimTogether authority others backend owner ref s = .error e t ↔
      backend.release owner ref u = .error e t := by
  have ready := retireTogether_ready_iff.mpr ⟨rfl, calls⟩
  unfold reclaimTogether reclaim
  constructor
  · intro failed
    rcases EST.bind_error_iff.mp failed with early | ⟨_, _, reply, rest⟩
    · cases ready.symm.trans early
    cases ready.symm.trans reply
    rcases EST.bind_error_iff.mp rest with released | ⟨_, _, _, impossible⟩
    · exact released
    · exact (EST.pure_error_absurd impossible).elim
  · intro failed
    exact (EST.bind_of_ok _ ready).trans (EST.bind_of_error _ failed)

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
  obtain ⟨_, u, calls, released⟩ := reclaimTogether_ready_iff.mp done
  refine ⟨u, released, Ledger.ready_at_effect (owner := fun _ => owner) ?_ steps⟩
  intro h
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
  obtain ⟨w, ready, released⟩ := reclaim_ready_iff.mp done
  obtain ⟨hEq, rfl⟩ := EST.Out.ok.inj (reply.symm.trans ready)
  refine ⟨released, Ledger.ready_at_effect ?_ steps⟩
  intro h
  by_cases same : h = selected
  · subst h
    exact hEq
  · exact others h same

/-- At one immutable reference, hold names reflect drain at every pair of
admission and end cuts precisely when they distinguish the roster's uses.
The roster includes uncertain uses that may end before acquisition. -/
public theorem drain_iff_injOn {Use : Type*} (name : Use → HoldId) (roster : Set Use) :
    (∀ admitted ⊆ roster, ∀ ended ⊆ roster,
      name '' admitted \ name '' ended = ∅ ↔ admitted ⊆ ended) ↔ Set.InjOn name roster := by
  simp only [Set.sdiff_eq_empty]
  constructor
  · intro exactCuts x hx y hy same
    have one := exactCuts {x} (Set.singleton_subset_iff.mpr hx)
      {y} (Set.singleton_subset_iff.mpr hy)
    simpa [same] using one
  · exact fun inj _ joined _ ended => inj.image_subset_image_iff joined ended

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
  rw [reclaim_ready_iff]
  rw [rows, (drain_iff_injOn name roster).mpr unique admitted joins ended ends] at cut
  constructor
  · rintro ⟨w, ready, released⟩
    cases reply.symm.trans ready
    exact ⟨(cut.mp rfl).1, (cut.mp rfl).2, released⟩
  · rintro ⟨closed, drained, released⟩
    exact ⟨u, by rw [reply, cut.mpr ⟨closed, drained⟩], released⟩

/-- Without permission to release, the composite call returns the
retirement result with the same final state. -/
public theorem reclaim_blocked {status : Retirement Op} (denied : ∀ o, status ≠ .ready o)
    (reply : authority.retire ref s = .ok status t) :
    reclaim authority backend ref s = .ok status t := by
  unfold reclaim
  refine (EST.bind_of_ok _ reply).trans ?_
  cases status with
  | ready o => exact (denied o rfl).elim
  | _ => exact EST.pure_eq _ t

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
  constructor
  · rintro ⟨checked, _, rfl⟩
    exact checked.property
  · rintro ⟨decoded, valid⟩
    unfold checkOwner
    split
    · grind
    · rename_i actual h
      cases Except.ok.inj (h.symm.trans decoded)
      exact ⟨_, dite_eq_left valid, rfl⟩

private theorem nix_release_iff :
    (nixReleaser release namespaceId).release owner reference s = .ok () t ↔
      ∃ handle, Store.Retention.Handle.decodeReference reference = .ok handle ∧
        handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
        release.release handle s = .ok true t := by
  unfold nixReleaser
  simp only [EIO.bind_ok_iff]
  constructor
  · rintro ⟨checked, u, ok, b, v, done, rest⟩
    obtain ⟨hOk, rfl⟩ := IO.ofExcept_ok ok
    cases h : checkOwner namespaceId owner reference with
    | error e => rw [h] at hOk; cases hOk
    | ok val =>
      rw [h] at hOk
      rcases Except.ok.inj hOk with rfl
      obtain ⟨decoded, canonical, key⟩ := val.property
      cases b
      · exact (EIO.throw_ok_absurd rest).elim
      · obtain ⟨_, rfl⟩ := EIO.pure_ok rest
        exact ⟨_, decoded, canonical, key, done⟩
  · rintro ⟨handle, decoded, canonical, key, done⟩
    obtain ⟨checked, ok, rfl⟩ := checkOwner_iff.mpr ⟨decoded, canonical, key⟩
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
  constructor
  · rintro ⟨u, retired, ok⟩
    obtain ⟨handle, checked⟩ := nix_release_iff.mp ok
    exact ⟨u, handle, retired, checked⟩
  · rintro ⟨u, handle, retired, checked⟩
    exact ⟨u, retired, nix_release_iff.mpr ⟨handle, checked⟩⟩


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
  unfold withNixUse at ok
  obtain ⟨handle, _, checked, ok⟩ := EIO.bind_ok ok
  obtain ⟨hChecked, rfl⟩ := IO.ofExcept_ok checked
  cases h : checkOwner namespaceId owner reference with
  | error e => rw [h] at hChecked; cases hChecked
  | ok valid =>
    rw [h] at hChecked
    cases hChecked
    obtain ⟨status, u, read, ok⟩ := EIO.bind_ok ok
    cases status <;> try exact (EIO.throw_ok_absurd ok).elim
    rename_i decision
    cases decision <;> try exact (EIO.throw_ok_absurd ok).elim
    rename_i accepted
    dsimp +zetaHave only at ok
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
    subst accepted
    obtain ⟨hold, v, acquired, ok⟩ := EIO.bind_ok ok
    cases hold <;> try exact (EIO.throw_ok_absurd ok).elim
    obtain ⟨observed, w, observedAt, ok⟩ := EIO.bind_ok ok
    cases observed <;> try exact (EIO.throw_ok_absurd ok).elim
    obtain ⟨_, used⟩ := Registry.withUse_checked ok
    obtain ⟨decoded, canonical, key⟩ := handle.property
    obtain ⟨actual, _, y, capture⟩ := Store.NamedReceipt.Handoff.active_capture observedAt
    have identity := Except.ok.inj (decoded.symm.trans actual)
    rw [identity] at canonical key used
    exact ⟨_, u, v, w, y, actual, canonical, key, read, acquired, observedAt,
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
  obtain ⟨u, handle, retired, decoded, _, key, released⟩ := nix_reclaim_iff.mp ok
  obtain ⟨bound, _, name⟩ := checked.property
  have apart : handle.key ≠ checked.val.key := by
    rw [key, name]
    intro same
    unfold RetainedPublication.nixKey at same
    simp only [String.append_left_inj, String.append_right_inj] at same
    exact different (UInt64.toNat_inj.mp (Nat.repr_injective same))
  refine ⟨?_, u, handle, retired, decoded, apart, ReleaseAuthority.release_recorded released⟩
  rintro rfl
  exact apart (congrArg Handle.key (Except.ok.inj (decoded.symm.trans bound)))

private theorem marker {registry : Registry} {handle : Handle}
    (ok : registry.checkHandle handle s = .ok () t) :
    registry.tombstone handle.key = System.FilePath.mk handle.directory / (handle.key ++ ".released") := by
  unfold Registry.checkHandle at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => exact (EIO.throw_ok_absurd ok).elim
  rename_i checked
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at checked
  rw [checked.2]
  rfl

private theorem probe {p : System.FilePath} {value : Option IO.FS.Metadata}
    (ok : absentOr p.symlinkMetadata s = .ok value t) :
    match value with
    | some data => p.symlinkMetadata s = .ok data t
    | none => ∃ name code detail, p.symlinkMetadata s = .error (.noFileOrDirectory name code detail) t := by
  have hthrow {α β : Type} (e : α) (u : World) :
      (throw e : ExceptT α IO β) u = (pure (Except.error e) : IO _) u := rfl
  cases value <;> (
    apply Triple.of_ok ok
    unfold absentOr
    set_option experimental.vcgen true in vcgen
    all_goals simp only [hthrow, EIO.pure_ok_iff] at *
    all_goals try (exfalso; exact EIO.pure_error_absurd (by assumption))
    all_goals (rename_i hpair; rcases hpair with ⟨rfl, rfl⟩; simp_all [EIO.pure_eq]))

private theorem marker_read {registry : Registry} {key : String} {present : Bool}
    (ok : released registry key s = .ok present t) :
    if present then ∃ data, (registry.tombstone key).symlinkMetadata s = .ok data t
    else ∃ name code detail, (registry.tombstone key).symlinkMetadata s =
      .error (.noFileOrDirectory name code detail) t := by
  unfold released at ok
  obtain ⟨seen, _, read, done⟩ := EIO.bind_ok ok
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
  subst hEq
  cases seen
  · exact probe read
  · exact ⟨_, probe read⟩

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

private theorem resumed {registry : Registry} {tag : String} {current : Retained} {handle : Handle}
    (decoded : Handle.decodeReference reference = .ok handle)
    (ok : registry.resumeReference reference tag none s = .ok (.retained current) t) :
    ∃ a b name code detail,
      (System.FilePath.mk handle.directory / (handle.key ++ ".released")).symlinkMetadata a =
        .error (.noFileOrDirectory name code detail) b := by
  unfold Registry.resumeReference at ok
  obtain ⟨_, _, decode, ok⟩ := EIO.bind_ok ok
  obtain ⟨decodeEq, rfl⟩ := IO.ofExcept_ok decode
  cases decodeEq.symm.trans decoded
  obtain ⟨_, _, checked, ok⟩ := EIO.bind_ok ok
  rw [← marker checked]
  obtain ⟨_, _, _, _, _, _, body, _⟩ := lock_ok ok
  obtain ⟨prior, _, _, body⟩ := EIO.bind_ok body
  cases prior
  · cases (EIO.pure_ok body).1
  obtain ⟨ended, _, seen, body⟩ := EIO.bind_ok body
  cases ended
  · exact ⟨_, _, marker_read seen⟩
  · cases (EIO.pure_ok body).1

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
  unfold nixPreparation at retry
  obtain ⟨checked, _, _, retry⟩ := EIO.bind_ok retry
  obtain ⟨_, _, _, retry⟩ := EIO.bind_ok retry
  obtain ⟨reply, _, seen, retry⟩ := EIO.bind_ok retry
  cases reply with
  | retained _ =>
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok retry
    cases hEq
    obtain ⟨same, exactRef, key⟩ := checked.property
    rw [exactRef] at seen
    have eq := Except.ok.inj (same.symm.trans decoded)
    exact ⟨handle, decoded, canonical, original, eq ▸ key, marked done, resumed decoded seen⟩
  | _ => cases (EIO.pure_ok retry).1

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
  unfold nixPreparation at ok
  obtain ⟨checked, _, check, ok⟩ := EIO.bind_ok ok
  obtain ⟨hCheck, rfl⟩ := IO.ofExcept_ok check
  cases h : checkOwner namespaceId ⟨key, dispatch.operation⟩ reference with
  | error e => rw [h] at hCheck; cases hCheck
  | ok handle =>
    rw [h] at hCheck
    rcases Except.ok.inj hCheck with rfl
    obtain ⟨tag, u, tagged, ok⟩ := EIO.bind_ok ok
    obtain ⟨reply, _, seen, done⟩ := EIO.bind_ok ok
    cases reply with
    | retained _ =>
      obtain ⟨hEq, hT⟩ := EIO.pure_ok done
      cases hEq
      obtain ⟨decoded, canonical, named⟩ := handle.property
      have read : registry.observeReference reference tag u = .ok (.retained pin) t := by
        unfold Registry.observeReference
        exact EIO.bind_ok_iff.mpr ⟨_, u, by rw [decoded, IO.ofExcept_ok_eq, EIO.pure_eq],
          by rw [← hT]; exact seen⟩
      obtain ⟨actual, a, b, captured⟩ := Store.NamedReceipt.Handoff.active_capture read
      have same := Except.ok.inj (decoded.symm.trans actual)
      rw [same] at canonical named seen
      obtain ⟨scope, selector, _⟩ := Store.PublicationEvidence.capture_result captured
      have valid := seen
      unfold Registry.observe at valid
      obtain ⟨_, _, checked, _⟩ := EIO.bind_ok valid
      unfold Registry.checkHandle at checked
      obtain ⟨_, _, _, checked⟩ := EIO.bind_ok checked
      split at checked
      case isFalse => exact (EIO.throw_ok_absurd checked).elim
      rename_i matched
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      exact ⟨actual, canonical, named, matched.1, matched.2, tag, u, a, b, tagged,
        by rw [← hT]; exact seen, scope, selector, captured,
        Store.PublicationRefinement.Joint.retained_read captured⟩
    | _ => cases (EIO.pure_ok done).1

private theorem unchanged {binding : Binding} {roots : Array Store.PublicationEvidence.Artifact}
    (ok : binding.roots s = .ok roots t) : s = t := by
  unfold Binding.roots at ok
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList] at ok
  generalize binding.rootPaths.toList = paths at ok
  generalize (#[] : Array Store.PublicationEvidence.Artifact) = init at ok
  induction paths generalizing init with
  | nil => exact (EIO.pure_ok ok).2
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_, _, step, more⟩ := EIO.bind_ok ok
    obtain ⟨_, _, hAct, hMap⟩ := EIO.bind_ok step
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok hMap
    cases hRes : Store.PublicationEvidence.resolve binding.table x <;> rw [hRes] at hAct
    · exact (EIO.throw_ok_absurd hAct).elim
    · obtain ⟨_, rfl⟩ := EIO.pure_ok hAct
      exact ih _ more

private theorem single {registry : Registry} {binding : Binding} {root : Store.PublicationEvidence.Artifact}
    {a : World} (roots : binding.roots a = .ok #[root] s)
    (ok : rootsRegistered registry binding s = .ok true t) :
    registered registry (registry.link binding.key 0) root s = .ok true t := by
  cases unchanged roots
  unfold rootsRegistered at ok
  obtain ⟨rs, _, got, rest⟩ := EIO.bind_ok ok
  cases roots.symm.trans got
  simp only [show (#[root]).zipIdx = #[(root, 0)] from rfl, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil, bind_assoc] at rest
  obtain ⟨b, v, check, tail⟩ := EIO.bind_ok rest
  obtain ⟨_, _, hStep, hRest⟩ := EIO.bind_ok tail
  cases b
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok hStep
    obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hRest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1
    dsimp only at h2
    cases (EIO.pure_ok h2).1
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok hStep
    obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hRest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1
    dsimp only at h2
    obtain ⟨_, rfl⟩ := EIO.pure_ok h2
    exact check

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
  unfold registered at ok
  obtain ⟨seen, u, read, rest⟩ := EIO.bind_ok ok
  cases seen
  · cases (EIO.pure_ok rest).1
  rename_i data
  dsimp only at rest
  cases h : data.type <;> rw [h] at rest <;> dsimp only at rest
  · exact (EIO.throw_ok_absurd rest).elim
  · exact (EIO.throw_ok_absurd rest).elim
  · obtain ⟨_, _, query, line⟩ := EIO.bind_ok rest
    unfold invoke at query
    obtain ⟨result, _, call, done⟩ := EIO.bind_ok query
    dsimp +zetaHave only at done
    split at done
    case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok done; exact (EIO.throw_ok_absurd bad).elim
    rename_i success
    obtain ⟨hOut, rfl⟩ := EIO.pure_ok done
    obtain ⟨matched, rfl⟩ := EIO.pure_ok line
    rw [← hOut] at matched
    exact ⟨data, u, result, probe read, h, call, beq_iff_eq.mp success,
      List.contains_iff_mem.mp matched⟩
  · exact (EIO.throw_ok_absurd rest).elim

private structure GuardedWitness (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) (s t : World) where
  lock : IO.FS.Handle
  start : World
  u : World
  v : World
  w : World
  x : World
  y : World
  z : World
  a : World
  binding : Binding
  valid : registry.checkHandle retained.handle s = .ok () start
  opened : IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u
  entered : lock.lock true u = .ok () v
  read : readBinding registry retained.handle.key v = .ok (some binding) w
  bound : binding.handle = retained.handle
  active : released registry key w = .ok false x
  roots : binding.roots x = .ok retained.observation.roots y
  table : Store.PublicationEvidence.sameMetadata binding.table retained.original = true
  registered : rootsRegistered registry binding y = .ok true z
  action : handoff z = .ok () a
  left : lock.unlock a = .ok () t

private theorem guarded_witness {registry : Registry} {key : String} {retained : Retained}
    {handoff : IO Unit} {s t : World}
    (guard : registry.withRetained key retained handoff s = .ok () t) :
    Nonempty (GuardedWitness registry key retained handoff s t) := by
  obtain ⟨_, lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read,
    bound, active, roots, table, registered, action, left⟩ :=
    Registry.withRetained_guarded guard
  exact ⟨⟨lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read,
    bound, active, roots, table, registered, action, left⟩⟩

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
  obtain ⟨apart, released⟩ := nix_reclaim_distinct_namespace different checked ready
  refine ⟨openLocal_release opened, apart, by rw [same]; exact released, ?_⟩
  obtain ⟨gw⟩ := guarded_witness guard
  have hroots := gw.roots
  rw [one] at hroots
  refine ⟨gw.lock, gw.start, gw.u, gw.v, gw.w, gw.x, gw.y, gw.z, gw.a, gw.binding, gw.valid,
    gw.opened, gw.entered, gw.read, gw.bound, gw.active, gw.roots, gw.table, gw.registered,
    ⟨⟨gw.y, ?_⟩, gw.action⟩, gw.left⟩
  have hr := report (single hroots gw.registered)
  have hkey : gw.binding.key = retained.handle.key := congrArg Handle.key gw.bound
  rwa [hkey] at hr

end Hydra.Controller.ManagedPublication
