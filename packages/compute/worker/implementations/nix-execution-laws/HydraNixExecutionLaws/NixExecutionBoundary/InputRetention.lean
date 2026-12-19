module

public import HydraNixExecution.LaunchScope.InputRetention
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraFoundationProof.WP
import all HydraNixExecution.LaunchScope.InputRetention

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.Recovery (ExecutionIdentity Journal ManagedCursor)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False := by
  have hwp := (Spec.throw_EIO (ε := IO.Error) (α := α) e
    (fun _ _ => False) (fun _ _ => True)).le_wp s trivial
  rw [EIO.wp_apply_eq] at hwp
  dsimp only [throw, MonadExcept.throw, throwThe] at h
  rw [h] at hwp
  exact hwp

section
set_option experimental.vcgen true

variable {nix : System.FilePath} {s t : Token}

/-- A successful maintenance call used the requested cursor and owner
to reconstruct the exact attachment checked at release. -/
public theorem retry_closed {journal : Journal UInt64 UInt64 String}
    {directory : System.FilePath} {profile : ProvisionedScope} {route : Route}
    {history : String} {cursor : ManagedCursor}
    (released : InputRetention.retry directory nix profile route history journal cursor s = .ok .released t) :
    ∃ h : DispatchHandle, ∃ id : ExecutionIdentity, ∃ registry authority lineage root x y a b c,
      journal.lineage = some lineage ∧ lineage.identity = history ∧
      Store.Retention.Registry.tryReadSingleAttachment registry id.occurrence x =
        .ok (some (InputRetention.encode route.history route.scope id h, root)) y ∧
      h.key = cursor.key ∧ h.dispatch.assignment = cursor.assignment ∧
      h.dispatch.claimant = route.claimant ∧ InputClosed journal h id a b ∧
      Store.Retention.ReleaseAuthority.tryReleaseAttached authority id.occurrence
        (InputRetention.encode route.history route.scope id h) c = .ok .released t := by
  unfold InputRetention.retry at released
  cases policy : profile.cache <;> rw [policy] at released <;>
    try (exfalso; apply Triple.of_ok released; vcgen; all_goals (simp_all; done))
  cases pin : journal.lineage <;> rw [pin] at released <;>
    try (exfalso; apply Triple.of_ok released; vcgen; all_goals (simp_all; done))
  dsimp only at released
  split at released
  case isFalse => exfalso; apply Triple.of_ok released; vcgen
  rename_i native
  obtain ⟨boundary, _, _, released⟩ := eio_bind_ok released
  obtain ⟨_, _, _, released⟩ := eio_bind_ok released
  obtain ⟨present, _, _, released⟩ := eio_bind_ok released
  cases present
  · cases (eio_pure_ok released).1
  obtain ⟨⟨registry, authority⟩, x, _, released⟩ := eio_bind_ok released
  obtain ⟨attachment, y, loaded, released⟩ := eio_bind_ok released
  cases attachment with
  | none => cases (eio_pure_ok released).1
  | some pair =>
    obtain ⟨bytes, root⟩ := pair
    obtain ⟨json, _, _, released⟩ := eio_bind_ok released
    obtain ⟨operation, _, _, released⟩ := eio_bind_ok released
    obtain ⟨descriptor, _, _, released⟩ := eio_bind_ok released
    dsimp only at released
    split at released
    case isFalse => cases (eio_pure_ok released).1
    rename_i same
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨_, _, _, released⟩ := eio_bind_ok released
    obtain ⟨⟨expected, launch⟩, _, _, released⟩ := eio_bind_ok released
    dsimp only at released
    split at released
    case isFalse => cases (eio_pure_ok released).1
    obtain ⟨_, a, _, released⟩ := eio_bind_ok released
    obtain ⟨passed, b, checked, released⟩ := eio_bind_ok released
    cases passed
    · obtain ⟨_, _, herr, _⟩ := eio_bind_ok released
      exact False.elim (eio_throw_absurd herr)
    obtain ⟨_, c, _, released⟩ := eio_bind_ok released
    obtain ⟨address, attached⟩ := same
    refine ⟨_, _, registry, authority, _, root, x, y, a, b, c, rfl, beq_iff_eq.mp native,
      ?_, rfl, rfl, rfl, input_finished checked, ?_⟩
    · rw [address, attached]
      exact loaded
    · rw [address, attached]
      exact released

end

end Hydra.Protocol.NamedAuthority
