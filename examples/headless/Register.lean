import HydraQueueSQLite.DurableQueue
import HydraRegistrySQLite.RealizationRegistration
import HydraWorker.LaunchDescriptor.Core

open Hydra.Controller
open Lean (Json toJson)

/-- Register one pre-evaluated output. The caller owns the attempt identity.
This example uses a fresh registry. -/
def main (args : List String) : IO Unit := do
  let [sqlite, registry, drv, output, storeDir, store] := args
    | throw (IO.userError "expected sqlite registry drv output storeDir store")
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite registry
    DurableQueue.firstRealization DurableQueue.lastRealization
  let descriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode {
    profile := "build", derivationPath := drv, outputName := "out", outputPath := some output,
    storeDir := some storeDir, originStore := some store, targetStore := some store })
  let placement := Json.mkObj [("id", toJson "one"), ("worker", toJson "builder"),
    ("claimant", toJson "19"), ("operation", toJson "42"),
    ("descriptor", toJson descriptor),
    ("demand", toJson #[Json.mkObj [("name", toJson "jobs"), ("units", toJson (1 : Nat))]])]
  let evidence := (Json.mkObj [("placements", toJson #[placement])]).compress.toUTF8
  let .registered key ← jobs.ensure ⟨⟨⟨1, 0⟩, ["greeting"], "out"⟩, 0, evidence⟩
    | throw (IO.userError "registration failed")
  IO.println key.request
