module

public import HydraQueue.Planning.WorkerLocality.Roster
public import HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality

/-! Bind the reader to the same resolved proposals used by live worker
locality. The caller supplies a fresh invocation and a common observation
pin from a trusted provider and retains responsibility for ledger lineage. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)

/-- Preserve the complete original submission and the provisioned store. -/
public def item {offers : Capture} {policy : Policy} (t : Target offers policy) : Item :=
  ⟨t.choice.alternative.id, t.grant.val, t.scope, t.selection.expected.profile,
    t.selection.expected.derivationPath⟩

/-- Resolve every candidate against the captured offers before reading.
Use one profile at each receiver. A missing or unsupported comparison
leaves the checked incumbent in force. -/
public def request? (config : Config) (policy : Policy) (offers : Capture)
    (incumbent : Snapshot.Plan) (invocation cut : String) : Option Request := do
  guard (config.validate policy).isOk
  guard (Grouped.validate policy).isOk
  guard (offers.snapshot.validate incumbent).isOk
  let batch ← targets config policy offers incumbent
  let q : Request := ⟨⟨offers.snapshot, invocation, cut⟩, batch.map item⟩
  guard q.valid
  return q

end Hydra.Controller.Planning.WorkerLocality.Roster
