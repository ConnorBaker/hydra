module

public import HydraNixExecution.LaunchScope.InputRetention
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
public import HydraFoundationProof.WP
import all HydraNixExecution.LaunchScope.InputRetention

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.Recovery (ExecutionIdentity Journal ManagedCursor)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

variable {nix : System.FilePath} {s t : World}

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
  obtain ⟨boundary, _, _, released⟩ := EIO.bind_ok released
  obtain ⟨_, _, _, released⟩ := EIO.bind_ok released
  obtain ⟨present, _, _, released⟩ := EIO.bind_ok released
  cases present
  · cases (EIO.pure_ok released).1
  obtain ⟨⟨registry, authority⟩, x, _, released⟩ := EIO.bind_ok released
  obtain ⟨attachment, y, loaded, released⟩ := EIO.bind_ok released
  cases attachment with
  | none => cases (EIO.pure_ok released).1
  | some pair =>
    obtain ⟨bytes, root⟩ := pair
    obtain ⟨json, _, _, released⟩ := EIO.bind_ok released
    obtain ⟨operation, _, _, released⟩ := EIO.bind_ok released
    obtain ⟨descriptor, _, _, released⟩ := EIO.bind_ok released
    dsimp only at released
    split at released
    case isFalse => cases (EIO.pure_ok released).1
    rename_i same
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨_, _, _, released⟩ := EIO.bind_ok released
    obtain ⟨⟨expected, launch⟩, _, _, released⟩ := EIO.bind_ok released
    dsimp only at released
    split at released
    case isFalse => cases (EIO.pure_ok released).1
    obtain ⟨_, a, _, released⟩ := EIO.bind_ok released
    obtain ⟨passed, b, checked, released⟩ := EIO.bind_ok released
    cases passed
    · obtain ⟨_, _, herr, _⟩ := EIO.bind_ok released
      exact False.elim (EIO.throw_ok_absurd herr)
    obtain ⟨_, c, _, released⟩ := EIO.bind_ok released
    obtain ⟨address, attached⟩ := same
    refine ⟨_, _, registry, authority, _, root, x, y, a, b, c, rfl, beq_iff_eq.mp native,
      ?_, rfl, rfl, rfl, input_finished checked, ?_⟩
    · rw [address, attached]
      exact loaded
    · rw [address, attached]
      exact released

end

end Hydra.Protocol.NamedAuthority
