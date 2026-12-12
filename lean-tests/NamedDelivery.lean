import Hydra.Store.NamedReceipt

/- Exercise the production worker receipt and receiver against isolated local
stores. The driver controls the HTTP cache and authenticates the fixture input. -/

open Hydra.Store

def main (args : List String) : IO Unit := do
  let [nix, store, localStore, directory, mode, source, token] := args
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
    | "receiver" => do
      let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
      let claim ← IO.ofExcept (NamedReceipt.decode json token)
      let (registry, _) ← Retention.openLocal nix client directory claim.destination "/nix/store"
      pure (← NamedReceipt.receive claim registry ⟨store, source⟩).retained
    | _ => throw (IO.userError "unexpected fixture action")
  IO.println (← IO.ofExcept (NamedReceipt.encode retained)).compress
