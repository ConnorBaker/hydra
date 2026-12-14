module

public import HydraStore.ArtifactTransfer
public import HydraStoreLaws.PublicationEvidence.Capture
import all HydraStore.ArtifactTransfer
import all HydraNix.Nix
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Relate the receipt for an independently identified artifact to the
two Nix observations and the copy request between them. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {origin destination : Nix.Client}
    {originScope destinationScope : Scope} {root : Artifact}
    {receipt : ArtifactReceipt root} {s t : Token}

/-- Both captures returned the observations in the receipt. The receiver
checked the table from the same origin capture that preceded the copy. -/
public theorem copyArtifact_trace
    (ok : copyArtifact nix origin originScope destination destinationScope root s = .ok receipt t) :
    originScope.storeDir = destinationScope.storeDir ∧
    ∃ a b, capture nix origin originScope #[root] none s = .ok receipt.origin a ∧
      origin.copyTo nix destination root.path a = .ok () b ∧
      capture nix destination destinationScope #[root] (some receipt.origin.table) b =
        .ok receipt.destination t := by
  unfold copyArtifact at ok
  split at ok
  case isFalse => cases ok
  rename_i same
  obtain ⟨_, a, first, rest⟩ := EST.bind_ok.mp ok
  unfold transferCaptured at rest
  obtain ⟨_, b, copy, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨_, _, last, done⟩ := EST.bind_ok.mp rest
  split at done <;> cases done
  exact ⟨eq_of_beq same, a, b, first, copy, last⟩

/-- The receipt records caller-supplied scopes and the store selectors used
by the clients. A successful copy command need not move any bytes. -/
public theorem copyArtifact_checks
    (ok : copyArtifact nix origin originScope destination destinationScope root s = .ok receipt t) :
    receipt.origin.scope = originScope ∧ receipt.origin.selector = origin.store ∧
    receipt.destination.scope = destinationScope ∧ receipt.destination.selector = destination.store ∧
    receipt.destination.table.toList = receipt.origin.table.toList ∧
    ∃ a b result, capture nix origin originScope #[root] none s = .ok receipt.origin a ∧
      IO.Process.output {
        cmd := nix.toString
        args := #["--extra-experimental-features", "nix-command", "copy", "--from", origin.store,
          "--to", destination.store, "--", root.path]
      } none a = .ok result b ∧ result.exitCode = 0 ∧
      capture nix destination destinationScope #[root] (some receipt.origin.table) b =
        .ok receipt.destination t := by
  obtain ⟨_, a, b, first, copy, last⟩ := copyArtifact_trace ok
  obtain ⟨source, fromStore, _⟩ := capture_result first
  obtain ⟨target, toStore, _, same, _⟩ := capture_calls last
  unfold Nix.Client.copyTo Nix.Client.copy at copy
  obtain ⟨result, _, run, done⟩ := EST.bind_ok.mp copy
  split at done
  · cases done
  · rename_i success
    cases done
    exact ⟨source, fromStore, target, toStore, same _ rfl, a, b, result, first, run,
      by simpa using success, last⟩

/-- Even if the recipient already has the closure, a failed copy ends the
operation with the same error and state. This gives no rollback guarantee. -/
public theorem copyArtifact_copy_error {captured : PublicationEvidence.Receipt} {a : Token}
    {error : IO.Error} (same : originScope.storeDir = destinationScope.storeDir)
    (first : capture nix origin originScope #[root] none s = .ok captured a)
    (failed : origin.copyTo nix destination root.path a = .error error t) :
    copyArtifact nix origin originScope destination destinationScope root s = .error error t := by
  unfold copyArtifact
  split
  · refine EST.bind_error.mpr (.inr ⟨captured, a, first, ?_⟩)
    unfold transferCaptured
    exact EST.bind_error.mpr (.inl failed)
  · simp_all

end Hydra.Store.VerifiedTransfer
