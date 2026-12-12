import Hydra.Store.NamedReceipt

/- Exercise the production worker receipt and receiver against isolated local
stores. The driver controls the HTTP cache and authenticates the fixture input. -/

open Hydra.Store

def main (args : List String) : IO Unit := do
  let [nix, store, localStore, directory, mode, source, token] := args
    | throw (IO.userError "expected NIX NIX-STORE STORE REGISTRY ACTION SOURCE TOKEN")
  let client : Nix.Client := ⟨store, localStore⟩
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
