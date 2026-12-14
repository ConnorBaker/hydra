module

public import HydraDelivery.ManagedPublication
import all HydraCompletionApi.ManagedRetention
import all HydraDelivery.ManagedPublication
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

end Hydra.Controller.ManagedPublication
