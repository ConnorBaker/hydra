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
    appendBatch? := some fun attempt start reports => do
      let mut bad? : Option (Nat × String) := none
      let mut idx := 0
      for bytes in reports do
        if let .error err := decode invocation bytes then
          bad? := some (idx, err)
          break
        idx := idx + 1
      match bad? with
      | some (badIdx, err) =>
        if badIdx > 0 then
          let res ← store.appendBatch attempt start (reports.extract 0 badIdx)
          match res with
          | .appended | .replayed => pure ()
          | other => return other
        throw (IO.userError err)
      | none =>
        store.appendBatch attempt start reports
    append := fun attempt ordinal bytes => do
      discard (IO.ofExcept (decode invocation bytes))
      store.append attempt ordinal bytes }
  Capture.runStreamBatched checked invocation.producer.attempt invocation.producer.binding run id IetsJournal.observeTerminal

end Hydra.Evaluator.IetsInventoryJournal
