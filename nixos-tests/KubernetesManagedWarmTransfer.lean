import HydraNixApi.Iets.Report
import HydraStore.DerivationReplica

/-! A supervised staging step on the builder, before admission. The fixture
compares the report with the retained trigger and registration and gives
this process a provisioned cache route separately. -/

open Hydra.Evaluator Hydra.Store

def main (args : List String) : IO Unit := do
  let [nix, nixStore, cache, occurrence, file] := args
    | throw (IO.userError "expected nix, nix-store, cache, occurrence and report")
  let report ← IO.ofExcept (Iets.parseLine (← IO.FS.readFile file))
  let ⟨["ci", "job"], .ok job⟩ := report
    | throw (IO.userError "expected a positive ci.job report")
  let selected ← IO.ofExcept (DerivationEvidence.request "/nix/store" job "out")
  let source : DerivationReplica.Endpoint :=
    ⟨⟨nixStore, cache⟩, ⟨"scheduled/cache", occurrence, "/nix/store"⟩⟩
  let target : DerivationReplica.Endpoint :=
    ⟨⟨nixStore, "local"⟩, ⟨"scheduled/worker", occurrence, "/nix/store"⟩⟩
  let staged ← DerivationReplica.stageAdvertised nix source target selected
  IO.println <| (Lean.Json.mkObj <| staged.destination.table.toList.map fun (path, metadata) =>
    (path, Lean.toJson metadata)).compress
