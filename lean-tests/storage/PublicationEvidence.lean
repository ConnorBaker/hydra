import HydraStore.PublicationEvidence

open Hydra.Store.PublicationEvidence

private def require (check : Bool) (failure : String) : IO Unit := do
  unless check do throw (IO.userError failure)

private def root : Artifact := ⟨"/store/root", "sha256-root", 64⟩
private def mid : Artifact := ⟨"/store/mid", "sha256-mid", 35⟩
private def leaf : Artifact := ⟨"/store/leaf", "sha256-leaf", 12⟩

private def closure : Table := Std.TreeMap.ofList [
  (root.path, Metadata.mk root.narHash root.narSize #[mid.path]),
  (mid.path, Metadata.mk mid.narHash mid.narSize #[leaf.path]),
  (leaf.path, Metadata.mk leaf.narHash leaf.narSize #[])
]

private def pureCheck : IO Unit := do
  require (checkClosure closure #[root, mid]) "expected both roots in one complete closure"
  require (!(checkClosure (closure.erase leaf.path) #[root]))
    "every immediate edge of a reachable dependency must resolve"
  require (!(checkClosure closure #[{ root with narHash := "sha256-other" }]))
    "an equal root path with a different NAR must be rejected"
  require (!(checkClosure closure #[root, { mid with narSize := mid.narSize + 1 }]))
    "an exact joint selection must check every requested root"
  let changedDependency := closure.insert leaf.path ⟨"sha256-alternate-leaf", leaf.narSize, #[]⟩
  require (checkClosure changedDependency #[root] && !sameMetadata closure changedDependency)
    "an exact closure distinguishes different artifacts at the same dependency path"

  let refs := fun edges => closure.insert root.path ⟨root.narHash, root.narSize, edges⟩
  let both := refs #[mid.path, leaf.path]
  let reordered := refs #[leaf.path, mid.path, leaf.path]
  require (sameObservation both reordered && !sameMetadata both reordered)
    "reference order and repetition affect the representation only"
  require (!sameObservation both closure && !sameObservation closure both)
    "adding or removing a direct edge matters even if the transitive closure stays the same"
  require (!sameObservation closure changedDependency &&
      !sameObservation closure (closure.insert leaf.path ⟨leaf.narHash, leaf.narSize + 1, #[]⟩))
    "every dependency's NAR hash and size must match"
  let extra := closure.insert "/store/unused" ⟨leaf.narHash, leaf.narSize, #[]⟩
  require (!sameObservation extra closure && !sameObservation closure extra)
    "every registration must be present at the same address"

private def liveCheck (nix nixStore path metadata : String) : IO Unit := do
  let scope : Scope := ⟨"daemon-test", "publication-fixture", "/nix/store"⟩
  let observed ← IO.ofExcept (readMetadata scope.storeDir (← IO.FS.readFile metadata))
  let some expected := resolve observed path | throw (IO.userError "fixture metadata lost the root")
  let client : Hydra.Store.Nix.Client := ⟨nixStore, "daemon"⟩
  let receipt ← capture nix client scope #[expected] (some observed)
  require (receipt.table.size == 3 && receipt.selector == client.store)
    "expected a scoped certificate for the three-path closure"
  let wrongHash := { expected with narHash := expected.narHash ++ "different" }
  let rejected ← try
    let _ ← capture nix client scope #[wrongHash]
    pure false
  catch _ => pure true
  require rejected "the live capture must reject a registered root with the wrong NAR hash"

def main (args : List String) : IO Unit := do
  pureCheck
  match args with
  | [] => pure ()
  | [nix, nixStore, path, metadata] => liveCheck nix nixStore path metadata
  | _ => throw (IO.userError "expected [NIX NIX-STORE ROOT-PATH PATH-INFO-JSON]")
