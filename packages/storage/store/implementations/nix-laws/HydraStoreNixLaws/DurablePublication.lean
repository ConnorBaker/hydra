module

public import HydraStore.DurablePublication
public import HydraStoreNixLaws.PublicationEvidence
import all HydraStore.DurablePublication
import all HydraStore.PublicationEvidence
public import HydraFoundationProof.WP

/-!
Formal laws for durable worker-side binary cache publication and cold recovery.
-/

namespace Hydra.Store.DurablePublication

open Hydra.Store.PublicationEvidence (Artifact Metadata Table Scope Receipt checkClosure sameObservation closureSha256)
open Hydra.WP Std.WP

/-- The destination cache carries the exact same closure digest as the worker's
local capture. -/
public theorem PublishedReceipt.closureSha256_eq {origin : Receipt}
    (receipt : PublishedReceipt origin) :
    closureSha256 origin.table = closureSha256 receipt.destinationTable :=
  PublicationEvidence.closureSha256_eq receipt.exactMetadata

/-- Every store path's normalized metadata agrees between the worker's local
store and the verified durable cache. -/
public theorem PublishedReceipt.metadata_eq {origin : Receipt}
    (receipt : PublishedReceipt origin) (path : String) :
    origin.table[path]?.map Metadata.normalized =
      receipt.destinationTable[path]?.map Metadata.normalized :=
  (PublicationEvidence.sameObservation_iff origin.table receipt.destinationTable).mp
    receipt.exactMetadata path

/-- Under a coherent view of the destination cache, all selected roots are
usable from that cache. -/
public theorem PublishedReceipt.usable {origin : Receipt}
    (receipt : PublishedReceipt origin)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact}
    (coherent : PublicationEvidence.Coherent receipt.destinationTable declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {r | r ∈ origin.roots} :=
  PublicationEvidence.checkClosure_sound receipt.destinationChecked coherent

section
set_option experimental.vcgen true

/-- A successful durable publication validated the target's read selector,
observed a destination closure table matching the worker's exact captured
closure (including its SHA-256 digest), and checked closure completeness for
every selected root. -/
public theorem publish_checked {nix : System.FilePath} {originClient : Nix.Client}
    {origin : Receipt} {target : Target} {receipt : PublishedReceipt origin} {s t : World}
    (ok : publish nix originClient origin target s = .ok receipt t) :
    target.policy.readSelector = .ok receipt.destinationSelector ∧
    sameObservation origin.table receipt.destinationTable = true ∧
    checkClosure receipt.destinationTable origin.roots = true ∧
    closureSha256 origin.table = closureSha256 receipt.destinationTable := by
  apply Triple.of_ok ok
  unfold publish Target.selectors
  vcgen
  all_goals subst_vars
  all_goals try grind
  · have ⟨w, h⟩ : ∃ w, (do
        let r ← target.policy.readSelector
        let w ← target.policy.writeSelector target.signingKey
        pure (r, w)) = Except.ok (readSel, w) := ⟨_, by assumption⟩
    cases hRead : target.policy.readSelector <;> simp [hRead, bind, Except.bind] at h
    cases hWrite : target.policy.writeSelector target.signingKey <;>
      simp [hWrite, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact congrArg Except.ok h.1
  · exact PublishedReceipt.closureSha256_eq _

end

end Hydra.Store.DurablePublication
