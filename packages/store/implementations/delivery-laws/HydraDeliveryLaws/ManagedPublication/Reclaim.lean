module

public import HydraDelivery.ManagedPublication
public import HydraExecutionLaws.RetentionRelease.History
public import HydraStoreLaws.NamedReceipt.Guard
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
import all HydraCompletionApi.ManagedRetention
import all HydraDelivery.ManagedPublication
import all HydraDelivery.RetainedPublication.Nix
import HydraFoundation.EST
import all HydraStoreLaws.NamedReceipt.Guard
import all HydraStore.Retention
import all Init.System.IO
import all Init.System.ST
import Std.Data.String.ToNat

namespace Hydra.Completion.ManagedRetention

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Op Claimant Descriptor Ref : Type}
    {authority : Authority Op Claimant Descriptor Ref}
    {backend : Releaser Op Ref} {ref : Ref} {owner : Owner Op} {s t : Token}

/-- Returning ready from reclaim acknowledges both retirement and
the release of precisely its owner and reference, in that order. -/
public theorem reclaim_ready_iff :
    reclaim authority backend ref s = .ok (.ready owner) t ↔
      ∃ u, authority.retire ref s = .ok (.ready owner) u ∧
        backend.release owner ref u = .ok () t := by
  unfold reclaim
  constructor
  · intro ok
    obtain ⟨result, u, reply, rest⟩ := Hydra.EST.bind_ok.mp ok
    cases result <;> try cases rest
    obtain ⟨_, v, released, done⟩ := Hydra.EST.bind_ok.mp rest
    cases done
    exact ⟨u, reply, released⟩
  · rintro ⟨u, reply, released⟩
    exact Hydra.EST.bind_ok.mpr ⟨_, u, reply, Hydra.EST.bind_ok.mpr ⟨(), t, released, rfl⟩⟩

/-- Ordered retirement calls on one binding, threading the world from the
first retirement to the point immediately before physical release. -/
public def ReadyCalls (owner : Owner Op) (ref : Ref) :
    List (Authority Op Claimant Descriptor Ref) → Token → Token → Prop
  | [], s, t => s = t
  | a :: rest, s, t => ∃ u, a.retire ref s = .ok (.ready owner) u ∧ ReadyCalls owner ref rest u t

variable {others : List (Authority Op Claimant Descriptor Ref)}

private theorem retireTogether_ready_iff [DecidableEq Op] {actual : Owner Op} :
    retireTogether owner ref others s = .ok (.ready actual) t ↔
      actual = owner ∧ ReadyCalls owner ref others s t := by
  induction others generalizing s with
  | nil =>
    change EST.Out.ok (ε := IO.Error) (.ready owner : Retirement Op) s =
      .ok (.ready actual) t ↔ actual = owner ∧ s = t
    simp [eq_comm (a := owner)]
  | cons a rest ih =>
    rw [retireTogether, ReadyCalls]
    constructor
    · intro ok
      obtain ⟨status, u, reply, done⟩ := Hydra.EST.bind_ok.mp ok
      cases status <;> try cases done
      simp only at done
      split at done
      · rename_i same
        subst_vars
        exact ⟨(ih.mp done).1, u, reply, (ih.mp done).2⟩
      · cases done
    · rintro ⟨rfl, u, reply, calls⟩
      exact Hydra.EST.bind_ok.mpr ⟨_, u, reply, by simpa using ih.mpr ⟨rfl, calls⟩⟩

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
public theorem reclaimTogether_error_of_ready [DecidableEq Op] {u : Token} {e : IO.Error}
    (calls : ReadyCalls owner ref (authority :: others) s u) :
    reclaimTogether authority others backend owner ref s = .error e t ↔
      backend.release owner ref u = .error e t := by
  have ready := retireTogether_ready_iff.mpr ⟨rfl, calls⟩
  unfold reclaimTogether reclaim
  constructor
  · intro failed
    rcases Hydra.EST.bind_error.mp failed with early | ⟨_, _, reply, rest⟩
    · cases ready.symm.trans early
    cases ready.symm.trans reply
    rcases Hydra.EST.bind_error.mp rest with released | ⟨_, _, _, impossible⟩
    · exact released
    · cases impossible
  · intro failed
    exact Hydra.EST.bind_error.mpr (.inr ⟨_, u, ready, Hydra.EST.bind_error.mpr (.inl failed)⟩)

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
  exact (EST.Out.ok.inj (modeled.symm.trans reply)).1

/-- The selected history supplies its decision through actual reclamation.
Account separately for every other history capable of using this binding.
The suffix in each history ends at the backend effect, even if delayed. -/
public theorem reclaim_at_effect {History : Type*} {selected : History}
    {cut effect : History → Ledger} {owners : History → Owner Op} {u : Token}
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
  have eq := EST.Out.ok.inj (reply.symm.trans ready)
  cases eq.2
  refine ⟨released, Ledger.ready_at_effect ?_ steps⟩
  intro h
  by_cases same : h = selected
  · subst h
    exact eq.1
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
    {status : Retirement Op} {u : Token} (reply : authority.retire ref s = .ok status u)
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
  apply Hydra.EST.bind_ok.mpr
  refine ⟨status, t, reply, ?_⟩
  cases status with
  | ready o => exact (denied o rfl).elim
  | _ => rfl

end Hydra.Completion.ManagedRetention

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion.ManagedRetention

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Claimant Descriptor : Type} {release : Store.Retention.ReleaseAuthority}
    {namespaceId : UInt64} {reference : ByteArray} {owner : Owner UInt64} {s t : Token}

private theorem io_bind {α β : Type} {x : IO α} {f : α → IO β} {b : β} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  Hydra.EST.bind_ok

private theorem io_pure {α : Type} {a b : α} :
    (pure a : IO α) s = .ok b t ↔ a = b ∧ s = t := EST.Out.ok.injEq .. |>.to_iff

private theorem io_throw {α : Type} {e : IO.Error} {b : α} :
    ¬ (throw e : IO α) s = .ok b t := fun h => by cases h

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
  simp only [io_bind]
  constructor
  · rintro ⟨checked, u, ok, b, v, done, rest⟩
    cases h : checkOwner namespaceId owner reference with
    | error e => simp [h, IO.ofExcept, io_throw] at ok
    | ok handle =>
      simp [h, IO.ofExcept, io_pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      obtain ⟨decoded, canonical, key⟩ := handle.property
      cases b
      · cases rest
      · cases rest
        exact ⟨_, decoded, canonical, key, done⟩
  · rintro ⟨handle, decoded, canonical, key, done⟩
    obtain ⟨checked, ok, rfl⟩ := checkOwner_iff.mpr ⟨decoded, canonical, key⟩
    exact ⟨checked, s, by rw [ok]; rfl, true, t, done, rfl⟩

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
    ∃ (pin : Retained) (u v w y : Token),
      Handle.decodeReference reference = .ok pin.handle ∧ pin.handle.reference = reference ∧
      pin.handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
      authority.completion.read owner.key s = .ok (.terminal (.succeeded reference)) u ∧
      authority.acquire reference id u = .ok .held v ∧
      registry.observeReference reference tag v = .ok (.retained pin) w ∧
      Store.PublicationRefinement.Joint.VerifiedRead registry tag pin y ∧
      UsedBy registry pin.handle.key pin (fun a b => action pin a = .ok () b) w t := by
  unfold withNixUse at ok
  obtain ⟨handle, _, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases h : checkOwner namespaceId owner reference with
  | error e => simp [h, IO.ofExcept, io_throw] at checked
  | ok valid =>
    simp [h, IO.ofExcept, io_pure] at checked
    obtain ⟨rfl, rfl⟩ := checked
    obtain ⟨status, u, read, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases status <;> try cases ok
    rename_i decision
    cases decision <;> try cases ok
    rename_i accepted
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    subst accepted
    obtain ⟨hold, v, acquired, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases hold <;> try cases ok
    obtain ⟨observed, w, observedAt, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases observed <;> try cases ok
    obtain ⟨_, used⟩ := Registry.withUse_checked ok
    obtain ⟨decoded, canonical, key⟩ := valid.property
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
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i checked
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at checked
  rw [checked.2]
  rfl

private theorem probe {p : System.FilePath} {value : Option IO.FS.Metadata}
    (ok : absentOr p.symlinkMetadata s = .ok value t) :
    match value with
    | some data => p.symlinkMetadata s = .ok data t
    | none => ∃ name code detail, p.symlinkMetadata s = .error (.noFileOrDirectory name code detail) t := by
  unfold absentOr at ok
  obtain ⟨_, _, act, tail⟩ := Hydra.EST.bind_ok.mp ok
  conv at act => lhs; whnf; pattern ((p.symlinkMetadata >>= _) s); whnf
  cases h : p.symlinkMetadata s <;> rw [h] at act
  · cases act; cases tail; rfl
  · rename_i error _
    cases error <;> cases act
    cases tail
    exact ⟨_, _, _, rfl⟩

private theorem marker_read {registry : Registry} {key : String} {present : Bool}
    (ok : released registry key s = .ok present t) :
    if present then ∃ data, (registry.tombstone key).symlinkMetadata s = .ok data t
    else ∃ name code detail, (registry.tombstone key).symlinkMetadata s =
      .error (.noFileOrDirectory name code detail) t := by
  unfold released at ok
  obtain ⟨seen, _, read, done⟩ := Hydra.EST.bind_ok.mp ok
  cases seen <;> cases done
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
    obtain ⟨_, _, _, renamed⟩ := Hydra.EST.bind_ok.mp written
    exact .inr ⟨_, _, renamed⟩

private theorem resumed {registry : Registry} {tag : String} {current : Retained} {handle : Handle}
    (decoded : Handle.decodeReference reference = .ok handle)
    (ok : registry.resumeReference reference tag none s = .ok (.retained current) t) :
    ∃ a b name code detail,
      (System.FilePath.mk handle.directory / (handle.key ++ ".released")).symlinkMetadata a =
        .error (.noFileOrDirectory name code detail) b := by
  unfold Registry.resumeReference at ok
  obtain ⟨_, _, decode, ok⟩ := Hydra.EST.bind_ok.mp ok
  unfold IO.ofExcept at decode
  rw [decoded] at decode
  cases decode
  obtain ⟨_, _, checked, ok⟩ := Hydra.EST.bind_ok.mp ok
  rw [← marker checked]
  obtain ⟨_, _, _, _, _, _, body, _⟩ := lock_ok ok
  obtain ⟨prior, _, _, body⟩ := Hydra.EST.bind_ok.mp body
  cases prior
  · cases body
  obtain ⟨ended, _, seen, body⟩ := Hydra.EST.bind_ok.mp body
  cases ended
  · exact ⟨_, _, marker_read seen⟩
  · cases body

/-- Compare managed reclamation and retention of exactly the same bytes.
A positive retry requires a missing-file reply for the very marker pathname
that release observed or renamed. The calls can use reopened registries.
The deployment orders the calls and preserves the marker across recovery,
including during the supplied observation action. -/
public theorem nix_reclaim_retain {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {registry : Registry} {retryNamespace : UInt64} {observation : IO String}
    {key : Completion.Key} {dispatch : Completion.GrantRecovery.Dispatch UInt64 Claimant Descriptor}
    {u v : Token}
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
  obtain ⟨checked, _, _, retry⟩ := Hydra.EST.bind_ok.mp retry
  obtain ⟨_, _, _, retry⟩ := Hydra.EST.bind_ok.mp retry
  obtain ⟨reply, _, seen, retry⟩ := Hydra.EST.bind_ok.mp retry
  cases reply <;> cases retry
  obtain ⟨same, exactRef, key⟩ := checked.property
  rw [exactRef] at seen
  have eq := Except.ok.inj (same.symm.trans decoded)
  exact ⟨handle, decoded, canonical, original, eq ▸ key, marked done, resumed decoded seen⟩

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
  obtain ⟨checked, _, check, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases h : checkOwner namespaceId ⟨key, dispatch.operation⟩ reference with
  | error e => simp [h, IO.ofExcept, io_throw] at check
  | ok handle =>
    simp [h, IO.ofExcept, io_pure] at check
    obtain ⟨rfl, rfl⟩ := check
    obtain ⟨tag, u, tagged, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨reply, _, seen, done⟩ := Hydra.EST.bind_ok.mp ok
    cases reply <;> cases done
    obtain ⟨decoded, canonical, named⟩ := handle.property
    have read : registry.observeReference reference tag u = .ok (.retained pin) t := by
      unfold Registry.observeReference
      exact Hydra.EST.bind_ok.mpr ⟨_, u, by simp [IO.ofExcept, decoded, io_pure], seen⟩
    obtain ⟨actual, a, b, captured⟩ := Store.NamedReceipt.Handoff.active_capture read
    have same := Except.ok.inj (decoded.symm.trans actual)
    rw [same] at canonical named seen
    obtain ⟨scope, selector, _⟩ := Store.PublicationEvidence.capture_result captured
    have valid := seen
    unfold Registry.observe at valid
    obtain ⟨_, _, checked, _⟩ := Hydra.EST.bind_ok.mp valid
    unfold Registry.checkHandle at checked
    obtain ⟨_, _, _, checked⟩ := Hydra.EST.bind_ok.mp checked
    split at checked
    case isFalse => cases checked
    rename_i matched
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    exact ⟨actual, canonical, named, matched.1, matched.2, tag, u, a, b, tagged, seen, scope, selector,
      captured,
      Store.PublicationRefinement.Joint.retained_read captured⟩

local instance : LawfulMonad IO := LawfulMonad.mk' _
  (by
    intro α x
    funext w
    change EST.bind x (fun a => EST.pure a) w = _
    unfold EST.bind; cases x w <;> rfl)
  (by intros; rfl)
  (by
    intro α β γ x f g
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    unfold EST.bind; cases x w <;> rfl)

private theorem unchanged {binding : Binding} {roots : Array Store.PublicationEvidence.Artifact}
    (ok : binding.roots s = .ok roots t) : s = t := by
  unfold Binding.roots at ok
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList] at ok
  generalize binding.rootPaths.toList = paths at ok
  generalize (#[] : Array Store.PublicationEvidence.Artifact) = init at ok
  induction paths generalizing init with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_, _, step, more⟩ := Hydra.EST.bind_ok.mp ok
    split at step <;> cases step
    exact ih _ more

private theorem single {registry : Registry} {binding : Binding} {root : Store.PublicationEvidence.Artifact}
    {a : Token} (roots : binding.roots a = .ok #[root] s)
    (ok : rootsRegistered registry binding s = .ok true t) :
    registered registry (registry.link binding.key 0) root s = .ok true t := by
  cases unchanged roots
  unfold rootsRegistered at ok
  obtain ⟨rs, _, got, rest⟩ := Hydra.EST.bind_ok.mp ok
  cases roots.symm.trans got
  simp only [show (#[root]).zipIdx = #[(root, 0)] from rfl, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil, bind_assoc] at rest
  obtain ⟨b, v, check, tail⟩ := Hydra.EST.bind_ok.mp rest
  cases b <;> cases tail
  exact check

/-- The exact link was a symlink and the provisioned store command
reported this link to this path. The deployment interprets that report. -/
public def RootReport (registry : Registry) (key : String) (path : String) (s t : Token) : Prop :=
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
  obtain ⟨seen, u, read, rest⟩ := Hydra.EST.bind_ok.mp ok
  cases seen
  · cases rest
  rename_i data
  dsimp only at rest
  cases h : data.type <;> rw [h] at rest <;> try cases rest
  obtain ⟨_, _, query, line⟩ := Hydra.EST.bind_ok.mp rest
  unfold invoke at query
  obtain ⟨result, _, call, done⟩ := Hydra.EST.bind_ok.mp query
  split at done
  case isFalse => cases done
  rename_i success
  cases done
  obtain ⟨matched, rfl⟩ := io_pure.mp line
  exact ⟨data, u, result, probe read, h, call, beq_iff_eq.mp success,
    List.contains_iff_mem.mp matched⟩

/-- Release one namespace, then guard a singleton in another namespace
of that same registry. Even when both publish the very same artifact,
the action follows a fresh report for the surviving binding's own link.
The caller must ensure physical exclusion and faithful GC registration. -/
public theorem nix_reclaim_guard
    {authority : Authority UInt64 Claimant Descriptor ByteArray}
    {registry : Registry} {other : UInt64} {pin : ByteArray}
    {retained : Retained} {root : Store.PublicationEvidence.Artifact}
    {act : IO Unit} {finish : Token}
    {nix directory storeDir : System.FilePath} {client : Store.Nix.Client} {destination : String}
    {before after : Token}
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
  obtain ⟨_, lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read,
    bound, active, roots, table, registered, action, left⟩ :=
    Registry.withRetained_guarded guard
  refine ⟨lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read,
    bound, active, roots, table, registered, ⟨⟨y, ?_⟩, action⟩, left⟩
  rw [one] at roots
  rw [← bound]
  exact report (single roots registered)

end Hydra.Controller.ManagedPublication
