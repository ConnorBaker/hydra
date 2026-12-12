import Hydra.Store.VerifiedTransfer

open Hydra.Store

def main (args : List String) : IO Unit := do
  let [nix, nixStore, cache, path, hash, size, payload] := args
    | throw (IO.userError "expected NIX NIX_STORE CACHE ROOT NAR_HASH NAR_SIZE PAYLOAD")
  let some bytes := size.toNat? | throw (IO.userError "invalid source NAR size")
  let scope := fun name => PublicationEvidence.Scope.mk name path "/nix/store"
  let receipt ← VerifiedTransfer.copyArtifact nix ⟨nixStore, cache⟩ (scope "source")
    ⟨nixStore, "daemon"⟩ (scope "evaluator") ⟨path, hash, bytes⟩
  let table := receipt.destination.table
  unless table.size == 2 && (table[path]?.map (·.references)) == some #[payload] do
    throw (IO.userError "expected the staged expression to import the revision payload")
