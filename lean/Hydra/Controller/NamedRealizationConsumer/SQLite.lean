module

public import Hydra.Controller.NamedRealizationConsumer
public import Hydra.Completion.ResourceReservation
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Agent.ReservationScope
import Hydra.Completion.SQLiteHistory
import Hydra.Controller.DurableQueue.SQLiteCursor
import Std.Data.HashMap

/-! Recover a bounded page of named realization holds from a SQLite queue. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Completion
open Hydra.Agent
open Lean (FromJson Json fromJson?)

/-- Endpoint for one claimant of a protected worker ledger. -/
public structure Route where
  claimant : UInt64
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Admission and consumer configurations may share a file. -/
public structure Config where
  sqlite : Option System.FilePath := none
  ledger : System.FilePath
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  realizationWorkers : Array Route
  realizationBatch : Option Nat := none
  interval : Option Nat := none
  deriving FromJson

/-- Scan a bounded page, resuming from the claimant roster's durable cursor
across process replacements. Each uncertain attempt keeps its own charge. -/
public def runFile (file : System.FilePath) (first last : UInt64) (once : Bool)
    (connect : Route → WorkerDispatch.ScopedTransport) : IO Unit := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let some sqlite ← (match config.sqlite with
    | some file => pure (some file)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure SQLite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute do
    throw (IO.userError "configure absolute SQLite and ledger paths")
  let batch := config.realizationBatch.getD 8
  let interval := config.interval.getD 1000
  unless 0 < batch && batch ≤ 32 && 0 < interval && interval < UInt32.size do
    throw (IO.userError "configure a realization batch of 1 through 32 and a positive uint32 poll interval")
  -- Pin the history and route before any independent open. A path
  -- replacement cannot redirect even the pool configuration transaction.
  let inspect := ReservationScope.observeSQLite sqlite config.ledger .named
  let (history, some scope) ← inspect
    | throw (IO.userError "the named worker ledger has no active scope")
  let id : Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let verify := do
    unless (← inspect) == (history, some scope) do
      throw (IO.userError "named worker ledger changed since startup")
  let lineage := SQLiteHistory.atIdentity id.domain history sqlite config.ledger
  let named ← SQLiteHistory.queryPinned lineage sqlite config.ledger "
    SELECT EXISTS (SELECT 1 FROM hydra_queue_capacity_mode WHERE mode = 'named')
       AND EXISTS (SELECT 1 FROM hydra_queue_registration_binding WHERE singleton = 1);"
  unless named == "1" do throw (IO.userError "expected an initialized named-capacity queue ledger")
  let mut clients : Std.HashMap UInt64 WorkerDispatch.ScopedTransport := {}
  for route in config.realizationWorkers do
    unless !route.host.trimAscii.isEmpty && 0 < route.port && route.port < UInt16.size &&
        0 < route.timeoutMs.getD 5000 && !clients.contains route.claimant do
      throw (IO.userError "configure distinct claimants with a host, port and positive deadline")
    clients := clients.insert route.claimant (connect route)
  if clients.isEmpty then throw (IO.userError "configure at least one realization worker")
  verify
  let store ← ResourceReservedSQLite.openPinnedStore sqlite config.ledger config.pool config.resourceLimits lineage
  let journal ← Recovery.openNamedSQLite sqlite config.ledger (some lineage) (some scope)
  let ledger ← attach id store journal inspect
  let observe ← DurableQueue.SQLiteCursor.openRealizationSweep sqlite config.ledger
    (config.realizationWorkers.map (·.claimant)) lineage
  let page := fun after => ResourceReservedSQLite.heldPage sqlite config.ledger last after batch first (some lineage)
  repeat
    if ← IO.checkCanceled then return
    try
      verify
      let cursor ← observe
      let rows ← page cursor.after
      let rows ← if rows.isEmpty && cursor.after.isSome then page none else pure rows
      let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) do
        let some client := clients[row.call.request.claimant]?
          | throw (IO.userError "no route for this realization claimant")
        advance ledger client row.call row.assignment
      let mut failed := false
      for (row, task) in rows.zip tasks do
        if let .error cause ← IO.wait task then
          failed := true
          IO.eprintln s!"hydra-scheduler: held realization {row.anchor}: {cause}"
      verify
      if let some last := rows.back? then discard <| cursor.advance last.anchor
      if failed && once then throw (IO.userError "the realization pass had unavailable observations")
    catch cause =>
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: realization sweep: {cause}"
    if once then return
    IO.sleep interval.toUInt32

end Hydra.Controller.NamedRealizationConsumer
