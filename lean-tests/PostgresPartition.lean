import HydraCompletionSql.PromotionJson
import HydraExecutionLaws.Promotion.PartitionFence
import HydraCompletionSQLite.PromotionRoute
import Lean.Data.Json

open Lean (FromJson fromJson? toJson Json)
open Hydra.Completion.Promotion
open Hydra.Completion.Promotion.PartitionFence
open Hydra.Completion.PromotionRoute.SQLite (openStore)

private structure Spec where
  root : String
  sqlite : String
  lineage : String
  baseline : Nat
  deriving FromJson

private def readJson [FromJson α] (path : System.FilePath) : IO α := do
  match Json.parse (← IO.FS.readFile path) >>= fromJson? with
  | .ok value => pure value
  | .error err => throw (IO.userError err)

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def parseNat (value : String) : IO Nat :=
  value.toNat?.elim (throw (IO.userError s!"expected a WAL offset, received {value}")) pure

def main (args : List String) : IO Unit := do
  let [python, script, common, fixturePath, phase] := args
    | throw (IO.userError "expected PYTHON SCRIPT COMMON SPEC PHASE")
  let spec : Spec ← readJson fixturePath
  let base : Position := ⟨spec.lineage, spec.baseline⟩
  let request : Request := ⟨"partition-promotion", "completion", ⟨"primary", 0⟩, ⟨"replica", 1⟩, base⟩
  let root := System.FilePath.mk spec.root
  let store ← openStore spec.sqlite (root / "partition-routes.sqlite")
  let callback := fun (action : String) (exact : Request) (extra : Array String) => do
    if phase = "recover" then throw (IO.userError s!"historical replay repeated {action}")
    let output ← IO.Process.output { cmd := python, args :=
      #[script, common, "callback", fixturePath, action, (toJson exact).compress] ++ extra }
    require (output.exitCode = 0) s!"{action}: {output.stderr}"
    return output.stdout.trimAscii.toString
  let sources : Sources :=
    { closeAcknowledgements := fun exact => do
        let offset ← parseNat (← callback "ack-cut" exact #[])
        return some ⟨exact, ⟨spec.lineage, offset⟩⟩
      excludeWriter := fun exact => do
        let reply ← callback "exclude" exact.request #[toString exact.watermark.offset]
        require (reply = "excluded" ∨ reply = "unknown") s!"invalid supervisor response: {reply}"
        return if reply = "excluded" then some ⟨exact.request⟩ else none }
  let backend : Backend :=
    { fence := sources.fence
      replay := fun exact => do
        let output ← callback "applied" exact #[]
        if output = "unknown" then return none
        let offset ← parseNat output
        return some ⟨exact, .standby, ⟨spec.lineage, offset⟩⟩
      activate := fun ready => do
        let offset ← parseNat (← callback "activate" ready.request #[toString ready.replayed.applied.offset])
        return some ⟨ready.request, .writer, ⟨spec.lineage, offset⟩⟩ }
  let expectPending := do
    require ((← store.observe request.scope) = .pending request)
      "an unavailable or underapplied writer exposed a route"
  let oracle := root / "first-receipt.json"
  match phase with
  | "provision" =>
    require ((← store.provision request.scope request.expected base) = .created)
      "could not provision the private route ledger"
    require ((← store.routes.begin request) = .pending) "could not withdraw the old route"
    expectPending
  | "partitioned" =>
    require ((← run store.routes backend request) = .refused .fence)
      "loss of SQL access was accepted as execution exclusion"
    expectPending
  | "behind" | "wrong-lineage" =>
    require ((← run store.routes backend request) = .refused .replay)
      "WAL was accepted without applied coverage on the expected lineage"
    expectPending
  | "publish-lost" =>
    let lost := "fixture lost the committed route publication reply"
    let routes := { store.routes with install := fun checked => do
      let .published receipt ← store.routes.install checked
        | throw (IO.userError "the route ledger did not commit")
      require (spec.baseline < receipt.fence.watermark.offset) "publication only covered the reservation"
      IO.FS.writeFile oracle (toJson receipt).compress
      throw (IO.userError lost) }
    let .error (.userError message) ← (run routes backend request).toBaseIO
      | throw (IO.userError "the fixture did not reach exact installation")
    require (message = lost) message
  | "recover" =>
    let first : Receipt ← readJson oracle
    require ((← run store.routes backend request) = .published first)
      "a fresh coordinator did not recover the exact first receipt"
    require ((← store.observe request.scope) = .active request.candidate first.fence.watermark)
      "the active successor did not retain the final independent cut"
  | _ => throw (IO.userError s!"unknown phase {phase}")
