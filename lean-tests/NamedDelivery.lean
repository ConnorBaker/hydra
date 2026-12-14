import HydraStore.ArtifactTransfer
import HydraStore.NamedReceipt

/- Exercise the production worker receipt and receiver against isolated local
stores. The driver controls the cache and daemon sockets and authenticates the fixture input. -/

open Hydra.Store

def main (args : List String) : IO Unit := do
  let nix :: store :: localStore :: directory :: mode :: source :: token :: extra := args
    | throw (IO.userError "expected NIX NIX-STORE STORE REGISTRY ACTION SOURCE TOKEN")
  let client : Nix.Client := ⟨store, localStore⟩
  if mode == "joint" then
    let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
    let #[a, b] ← IO.ofExcept json.getArr? | throw (IO.userError "expected two claims")
    let first ← IO.ofExcept (NamedReceipt.decode a source)
    let second ← IO.ofExcept (NamedReceipt.decode b token)
    let roots := #[first.root, second.root]
    let receipt ← PublicationEvidence.capture nix client ⟨"receiver", "joint", "/nix/store"⟩ roots
    unless receipt.roots == roots && receipt.table.size == 3 do
      throw (IO.userError "expected two roots and one shared reference")
    for claim in [first, second] do
      for (path, metadata) in claim.table.toList do
        unless receipt.table[path]? == some metadata do
          throw (IO.userError "joint receipt differs from expected metadata")
    return
  let retained ← match mode with
    | "worker" => do
      let (registry, _) ← Retention.openLocal nix client directory "local" "/nix/store"
      let (_, observed) ← PublicationEvidence.captureAt nix client ⟨"local", "worker", "/nix/store"⟩ source
      let key := "named-" ++ String.ofList (List.replicate 64 '0') ++ "-" ++ token ++ "-0"
      registry.ensure key observed
    | _ => do
      let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
      let claim ← IO.ofExcept (NamedReceipt.decode json token)
      if mode == "stage" then
        let receipt ← VerifiedTransfer.copyArtifact nix ⟨store, source⟩ ⟨"local", "origin", "/nix/store"⟩
          client ⟨claim.destination, "stage", "/nix/store"⟩ claim.root
        unless PublicationEvidence.sameObservation claim.table receipt.destination.table do
          throw (IO.userError "staged closure differs from the worker claim")
        return
      let (registry, release) ← Retention.openLocal nix client directory claim.destination "/nix/store"
      if mode == "receiver" then
        pure (← NamedReceipt.receive claim registry ⟨store, source⟩).retained
      else
        let live := (← NamedReceipt.observe claim registry source).retained
        match mode, extra with
        | "observe", [] => pure live
        | "handoff", [workerStore, workerDirectory] =>
          let (_, authority) ← Retention.openLocal nix ⟨store, workerStore⟩ workerDirectory "local" "/nix/store"
          registry.withRetained claim.key live do
            unless ← authority.release claim.source do throw (IO.userError "missing worker binding")
          pure live
        | "release", [] =>
          unless ← release.release live.handle do throw (IO.userError "missing receiver binding")
          return
        | _, _ => throw (IO.userError "unexpected fixture action")
  IO.println (← IO.ofExcept (NamedReceipt.encode retained)).compress
