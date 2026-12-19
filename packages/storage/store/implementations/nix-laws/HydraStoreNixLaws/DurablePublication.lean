module

public import HydraStore.DurablePublication
public import HydraStoreNixLaws.PublicationEvidence
import all HydraStore.DurablePublication
import all HydraStore.PublicationEvidence
import HydraFoundationProof.WP

/-!
Formal laws for durable worker-side binary cache publication and cold recovery.
-/

namespace Hydra.Store.DurablePublication

open Hydra.Store.PublicationEvidence (Artifact Metadata Table Scope Receipt checkClosure sameObservation closureSha256)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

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
    {origin : Receipt} {target : Target} {receipt : PublishedReceipt origin} {s t : Token}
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
  · cases hRead : target.policy.readSelector with
    | error e =>
      exfalso
      have ⟨w, h⟩ : ∃ w, (do let r ← target.policy.readSelector; let w ← target.policy.writeSelector target.signingKey; pure (r, w)) = Except.ok (readSel, w) :=
        ⟨_, by assumption⟩
      simp [hRead, bind, Except.bind] at h
    | ok r =>
      have ⟨w, h⟩ : ∃ w, (do let r ← target.policy.readSelector; let w ← target.policy.writeSelector target.signingKey; pure (r, w)) = Except.ok (readSel, w) :=
        ⟨_, by assumption⟩
      simp only [hRead, bind, Except.bind] at h
      cases hWrite : target.policy.writeSelector target.signingKey with
      | error e => simp [hWrite] at h
      | ok w' =>
        simp only [hWrite, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact congrArg Except.ok h.1
  · exact PublishedReceipt.closureSha256_eq _

/-- A successful cold recovery from a binary cache checked the recorded root
and optional closure digest against the remote advertisement, transferred the
closure into the receiving store, and locally verified the exact closure. -/
public theorem recover_checked {nix : System.FilePath} {cache destination : Nix.Client}
    {scope : PublicationEvidence.Scope} {root : Artifact}
    {expectedSha256 trustedKey : Option String} {received : Receipt} {s t : Token}
    (ok : recover nix cache destination scope root expectedSha256 trustedKey s = .ok received t) :
    received.roots = #[root] ∧
    expectedSha256.all (· == closureSha256 received.table) = true ∧
    ∀ {declared : Artifact → Set String} {resolution : String → Option Artifact}
      {accepted : Set Artifact},
      PublicationEvidence.Coherent received.table declared resolution accepted →
      AddressedClosure.usable declared resolution accepted {root} := by
  apply Triple.of_ok ok
  unfold recover verifyTrustOptions verifyTrustArgs
    PublicationEvidence.captureWithVerifyOptions PublicationEvidence.verifyCapturedWith
  vcgen
  all_goals try grind
  · rename_i hrec _ _ _ _ coherent
    have hUsable := received.usable coherent
    have sameSet : {r | r ∈ received.roots} = ({root} : Set Artifact) := by
      apply Set.ext
      intro a
      change a ∈ received.roots ↔ a ∈ ({root} : Set Artifact)
      subst hrec
      simp
    exact sameSet ▸ hUsable
  · rename_i hrec _ _ _ _ coherent
    have hUsable := received.usable coherent
    have sameSet : {r | r ∈ received.roots} = ({root} : Set Artifact) := by
      apply Set.ext
      intro a
      change a ∈ received.roots ↔ a ∈ ({root} : Set Artifact)
      subst hrec
      simp
    exact sameSet ▸ hUsable

end

end Hydra.Store.DurablePublication
