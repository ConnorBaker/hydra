module

public import HydraNixExecution.LaunchScope.InputRetention
public import HydraWorkerLaws.Protocol.NamedAuthority.Staging
import HydraFoundation.EST
import all HydraNixExecution.LaunchScope.InputRetention
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.Recovery (ExecutionIdentity Journal ManagedCursor)

local notation "Token" => ST.Internal.Void IO.RealWorld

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
  cases policy : profile.cache <;> rw [policy] at released <;> try cases released
  cases pin : journal.lineage <;> rw [pin] at released <;> try cases released
  dsimp only at released
  split at released
  case isFalse => cases released
  rename_i native
  obtain ⟨boundary, _, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨_, _, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨present, _, _, released⟩ := EST.bind_ok.mp released
  cases present
  · cases released
  obtain ⟨⟨registry, authority⟩, x, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨attachment, y, loaded, released⟩ := EST.bind_ok.mp released
  cases attachment with
  | none => cases released
  | some pair =>
    obtain ⟨bytes, root⟩ := pair
    obtain ⟨json, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨operation, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨descriptor, _, _, released⟩ := EST.bind_ok.mp released
    dsimp only at released
    split at released
    case isFalse => cases released
    rename_i same
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨_, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨⟨expected, launch⟩, _, _, released⟩ := EST.bind_ok.mp released
    dsimp only at released
    split at released
    case isFalse => cases released
    obtain ⟨_, a, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨passed, b, checked, released⟩ := EST.bind_ok.mp released
    cases passed
    · cases released
    obtain ⟨_, c, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨address, attached⟩ := same
    refine ⟨_, _, registry, authority, _, root, x, y, a, b, c, rfl, beq_iff_eq.mp native,
      ?_, rfl, rfl, rfl, input_finished checked, ?_⟩
    · rw [address, attached]
      exact loaded
    · rw [address, attached]
      exact released

end Hydra.Protocol.NamedAuthority
