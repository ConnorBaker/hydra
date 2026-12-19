module

public import HydraDelivery.NamedDelivery.Issue
public import HydraDeliveryNix.NamedRetention
public import HydraCompletionSQLite.ResourceReserved
import HydraStore.NamedReceipt

/-! Worker-local evidence for issuing a scheduled delivery. The CLI supplies
one protected SQLite ledger, launch history, execution boundary and local
registry. Keep these together across retries. This lookup neither executes
work nor installs missing protection. -/

namespace Hydra.Controller.NamedDelivery.SQLite.Worker

open Hydra.Completion Hydra.Agent Hydra.Store NamedRealizationConsumer

/-- Check the successful dispatch against the original grant and managed
transcript. Scheduled offers have no predecessor. A successful replacement
can still be retained, but its grant is outside this issuance adapter.
The resulting live report is for comparison with the original receipt. -/
public def read {id : Identity} (sqlite database : System.FilePath)
    (claimant : UInt64) (ledger : Ledger id)
    (boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (key : Key) (source : String) : IO Issue.Winner := do
  ledger.verify
  let some lineage := ledger.store.authority.lineage
    | throw (IO.userError "missing named worker history")
  let some dispatch ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope key
    | throw (IO.userError "missing successful named dispatch")
  unless dispatch.claimant == claimant do
    throw (IO.userError "winning dispatch belongs to another worker")
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨key, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩
  let (_, assignment, output) ← NamedRetention.selection ledger boundary registry call
  unless assignment == dispatch.assignment do
    throw (IO.userError "terminal assignment changed")
  let tag := Lean.Json.compress (Lean.toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat))
  let .retained current ← registry.observeReference source.toUTF8 tag
    | throw (IO.userError "named delivery requires active worker retention")
  unless current.handle.reference == source.toUTF8 &&
      current.handle.key == NamedRetention.retentionKey id key &&
      current.observation.roots.map (·.path) == #[output.outputPath] do
    throw (IO.userError "worker retention does not match the winning selection")
  let .ok receipt := NamedReceipt.encode current
    | throw (IO.userError "worker retention report could not be encoded")
  ledger.verify
  return ⟨id.history, id.scope, key.request, key.generation, assignment,
    ⟨dispatch.operation, claimant, dispatch.descriptor⟩, output.derivationPath,
    output.outputName, output.outputPath, receipt⟩

end Hydra.Controller.NamedDelivery.SQLite.Worker
