module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionSQLite.ResourceReserved
public import HydraCompletionSQLite.History
import HydraQueueSQLite.DurableQueue.HeldRound
public import Std.Data.HashMap

/-! Recover a bounded page of named realization holds from a SQLite queue. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Completion

open Hydra.Agent

open Lean (FromJson Json fromJson?)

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

/-- The SQLite consumer opens both handles at this path and pin. Every
command checks the pin and activation together in a fresh transaction. -/
public def verifySQLite (id : Identity) (sqlite database : System.FilePath) : IO Unit :=
  verifyObserved id (ReservationScope.observePinnedSQLite sqlite database .named
    (SQLiteHistory.atIdentity id.domain id.history sqlite database))

private def addClient (connect : Route → α) (clients : Std.HashMap UInt64 α) (route : Route) :
    Except String (Std.HashMap UInt64 α) := do
  unless route.valid && !clients.contains route.claimant do
    throw "configure distinct claimants with a host, port and positive deadline"
  return clients.insert route.claimant (connect route)

/-- Validate the same configured routes for dispatch and for an optional
startup observation. Each claimant names one realization route. -/
public def Config.clients (config : Config) (connect : Route → α) :
    Except String (Std.HashMap UInt64 α) := do
  if config.realizationWorkers.isEmpty then throw "configure at least one realization worker"
  config.realizationWorkers.foldlM (addClient connect) {}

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
  let clients ← IO.ofExcept (config.clients connect)
  verify
  let store ← ResourceReservedSQLite.openPinnedStore sqlite config.ledger config.pool config.resourceLimits lineage
  let journal ← Recovery.openNamedSQLite sqlite config.ledger (some lineage) (some scope)
  let ledger ← attach id store journal inspect
  let settleUnused := fun (h : Control.DispatchHandle) =>
    discard <| Recovery.settleUnusedNamedSQLite sqlite config.ledger lineage scope h.key h.dispatch
  let source ← DurableQueue.HeldRound.SQLite.openSource sqlite config.ledger
    (.realization first last (config.realizationWorkers.map (·.claimant))) lineage batch
  repeat
    if ← IO.checkCanceled then return
    try
      verify
      DurableQueue.HeldRound.run source (fun row =>
        advanceWith ledger (verifySQLite id sqlite config.ledger) clients[row.call.request.claimant]?
          (some settleUnused) row.call row.assignment) verify once
    catch cause =>
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: realization sweep: {cause}"
    if once then return
    IO.sleep interval.toUInt32

end Hydra.Controller.NamedRealizationConsumer
