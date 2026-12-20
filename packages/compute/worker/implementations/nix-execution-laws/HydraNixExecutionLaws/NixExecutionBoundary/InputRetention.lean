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
  apply Triple.of_ok (P := ∃ h : DispatchHandle, ∃ id : ExecutionIdentity,
      ∃ registry authority lineage root x y a b c,
        journal.lineage = some lineage ∧ lineage.identity = history ∧
        Store.Retention.Registry.tryReadSingleAttachment registry id.occurrence x =
          .ok (some (InputRetention.encode route.history route.scope id h, root)) y ∧
        h.key = cursor.key ∧ h.dispatch.assignment = cursor.assignment ∧
        h.dispatch.claimant = route.claimant ∧ InputClosed journal h id a b ∧
        Store.Retention.ReleaseAuthority.tryReleaseAttached authority id.occurrence
          (InputRetention.encode route.history route.scope id h) c = .ok .released t) released
  unfold InputRetention.retry
  vcgen
  all_goals try contradiction
  cases ‹Option _› with
  | none => contradiction
  | some pair =>
    subst_vars
    simp_all only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    obtain ⟨address, attached⟩ := ‹_ = _ ∧ _ = _›
    exact ⟨h, id, registry, authority, _, _, _, _, _, _, _, rfl, ‹_›,
      by rw [address, attached]; exact ‹Store.Retention.Registry.tryReadSingleAttachment _ _ _ = _›,
      rfl, rfl, rfl, input_finished ‹_›,
      by rw [address, attached]; exact ‹Store.Retention.ReleaseAuthority.tryReleaseAttached _ _ _ _ = _›⟩

end

end Hydra.Protocol.NamedAuthority
