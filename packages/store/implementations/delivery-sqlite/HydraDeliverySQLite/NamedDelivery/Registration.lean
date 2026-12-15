module

public import HydraDelivery.NamedDelivery.Issue
public import HydraCompletionApi.ResourceReservation.Json
import HydraQueueSQLite.DurableQueue.Selection

namespace Hydra.Controller.NamedDelivery.SQLite.Registration

open Completion.ResourceReservation (Limit)
open Lean (Json)

/-- Recover the exact registered job and output, with its persisted positive
report citation. A registered intent can precede the report checkpoint.
Wait for that first answer, without requiring an evaluator seal. -/
public def read (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) (project jobset trigger : String) (invocation : UInt64)
    (job : List String) (output : String) : IO (Issue.Citation × Json × Json) := do
  let selected ← DurableQueue.SQLiteSelection.read sqlite registrations ledger history scope limits
    project jobset trigger invocation job output
  let offers := selected.offers.map fun p => Issue.Offer.mk p.operation p.claimant p.descriptor
  return (⟨history, scope, selected.key.request, selected.key.generation, job, output,
    selected.derivation, selected.path, offers⟩, selected.report, selected.registration)

end Hydra.Controller.NamedDelivery.SQLite.Registration
