module

public import HydraEvaluation.IetsInventoryJournal.Reader
public import HydraEvaluationNixCache.IetsJournal

/-! Capture a mixed stream of ordinary reports and branch inventories. -/

namespace Hydra.Evaluator.IetsInventoryJournal

open Journal (Store)
open ShardPlanner (Geometry)

/-- Retain each valid raw event from a serial mixed producer. One durable
begin admits the stream. Any malformed event stops delivery before appending
that row, so it cannot justify a terminal coverage check. -/
public def capture {geometry : Geometry} (store : Store ByteArray ByteArray ByteArray)
    (invocation : Invocation geometry) (run : (ByteArray → IO Unit) → IO (Except Iets.RunError Unit)) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  let checked := { store with
    appendBatch? := none
    append := fun attempt ordinal bytes => do
    discard (IO.ofExcept (decode invocation bytes))
    store.append attempt ordinal bytes }
  Capture.runStream checked invocation.producer.attempt invocation.producer.binding run id IetsJournal.observeTerminal

end Hydra.Evaluator.IetsInventoryJournal
