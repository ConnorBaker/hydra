module

public import HydraStoreNixLaws.DurablePublication
import all HydraStore.DurablePublication
import all HydraStore.PublicationEvidence

/-! A signed cache can be mounted at different paths by publisher and reader.
Equal path strings do not identify an account, object namespace, generation,
or principal. File-system observations here are the provider's obligation. -/
namespace Hydra.Store.DurablePublication

open PublicationEvidence Hydra.WP Std.WP

/-- The exact upload and verification made at the writer. The observation
is local to that client, *not* an independent read of every NAR. -/
public def WriterReadback (nix : System.FilePath) (client : Nix.Client) (origin : Receipt)
    (target : Target) (remote : PublishedReceipt origin) (s t : World) : Prop :=
  ∃ sel a b out json c,
    target.selectors = .ok (remote.destinationSelector, sel) ∧
    target.publicKey nix s = .ok remote.publicKey a ∧
    runNix nix (freshCacheArgs ++ #["copy"] ++ copyModeArgs target.derivationMode ++
      #["--from", client.store, "--to", sel, "--"] ++ origin.roots.map Artifact.path) none none a = .ok out b ∧
    readRemoteClosure nix remote.destinationSelector origin.scope.storeDir (origin.roots.map Artifact.path) b =
      .ok (json, remote.destinationTable) c ∧
    verifyRemoteSignatures nix remote.destinationSelector json remote.destinationTable (some remote.publicKey) c = .ok () t

public theorem published {nix client origin target s t remote}
    (ok : publish nix client origin target s = .ok remote t) :
    WriterReadback nix client origin target remote s t := by
  apply Triple.of_ok ok
  unfold publish
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- The configured key is required by the actual command. Verification of
that command and the signing evidence is a Nix/issuer premise, not a theorem
about every signature. Content-addressed acceptance is not signer identity. -/
public def CheckedAt (nix : System.FilePath) (store pub raw : String) (table : Table) (s t : World) : Prop :=
  checkSignerPresent raw pub = .ok () ∧
  ∃ opts out, verifyTrustOptions (some pub) s = .ok opts s ∧
    runNix nix (#["--store", store] ++ freshCacheArgs ++ #["store", "verify", "--no-contents"] ++
      (opts ++ #["--sigs-needed", "1"]) ++ #["--stdin"])
      (some (String.intercalate "\n" (table.toList.map Prod.fst) ++ "\n")) none s = .ok out t

/-- Operational trust check, with the exact public key and table. -/
public def Verified (nix : System.FilePath) (store pub raw : String) (table : Table) (s t : World) : Prop :=
  verifyRemoteSignatures nix store raw table (some pub) s = .ok () t

public theorem Verified.checked {nix store raw pub table s t}
    (ok : Verified nix store pub raw table s t) :
    CheckedAt nix store pub raw table s t := by
  unfold Verified at ok
  apply Triple.of_ok ok
  unfold verifyRemoteSignatures verifyTrustArgs
  set_option experimental.vcgen true in vcgen
  subst_vars
  refine ⟨‹_›, #["--option", "require-sigs", "true", "--option", "trusted-public-keys", pub,
    "--option", "extra-trusted-public-keys", ""], _, ?_, ‹_›⟩
  unfold verifyTrustOptions verifyTrustArgs
  simp only [‹validPublicKey pub = true›, ↓reduceIte, EIO.pure_eq]

public theorem WriterReadback.pinned {nix client origin target remote s t}
    (read : WriterReadback nix client origin target remote s t) :
    ∃ raw c, CheckedAt nix remote.destinationSelector remote.publicKey raw remote.destinationTable c t := by
  obtain ⟨_, _, _, _, raw, _, _, _, _, _, checked⟩ := read
  exact ⟨raw, _, Verified.checked checked⟩

end Hydra.Store.DurablePublication
