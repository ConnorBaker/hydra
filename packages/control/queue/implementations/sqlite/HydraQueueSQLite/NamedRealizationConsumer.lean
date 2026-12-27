module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionSQLite.ResourceReserved
public import HydraCompletionSQLite.History
import HydraQueueSQLite.DurableQueue.HeldRound
import all HydraQueueSQLite.DurableQueue.Pins.Core
public import Std.Data.ExtTreeMap

/-! Recover a bounded page of named realization holds from a SQLite queue. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Completion Hydra.Agent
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

private def addClient (connect : Route → α) (clients : Std.ExtTreeMap UInt64 α compare) (route : Route) :
    Except String (Std.ExtTreeMap UInt64 α compare) := do
  unless route.valid && !clients.contains route.claimant do
    throw "configure distinct claimants with a host, port and positive deadline"
  return clients.insert route.claimant (connect route)

/-- Validate the same configured routes for dispatch and for an optional
startup observation. Each claimant names one realization route. -/
public def Config.clients (config : Config) (connect : Route → α) :
    Except String (Std.ExtTreeMap UInt64 α compare) := do
  if config.realizationWorkers.isEmpty then throw "configure at least one realization worker"
  config.realizationWorkers.foldlM (addClient connect) {}

/-- Scan a bounded page, resuming from the claimant roster's durable cursor
across process replacements. Each uncertain attempt keeps its own charge. -/
public def runFile (file : System.FilePath) (first last : UInt64) (once : Bool)
    (connect : Route → WorkerDispatch.ScopedTransport)
    (log : String → IO Unit := IO.eprintln) : IO Unit := do
  let config : Config ← DurableQueue.readJsonFile file
  let sqlite ← DurableQueue.resolveSQLite config.sqlite "configure SQLite or set HYDRA_SCHEDULER_SQLITE"
  DurableQueue.checkAbsPaths #[sqlite, config.ledger] "configure absolute SQLite and ledger paths"
  let (batch, interval) := (config.realizationBatch.getD 8, config.interval.getD 1000)
  DurableQueue.ensure (0 < batch && batch ≤ 32 && 0 < interval && interval < UInt32.size)
    "configure a realization batch of 1 through 32 and a positive uint32 poll interval"
  -- Pin the history and route before any independent open. A path
  -- replacement cannot redirect even the pool configuration transaction.
  let inspect := ReservationScope.observeSQLite sqlite config.ledger .named
  let (history, some scope) ← inspect | throw (IO.userError "the named worker ledger has no active scope")
  let id : Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let verify := do DurableQueue.ensure ((← inspect) == (history, some scope)) "named worker ledger changed since startup"
  let lineage := SQLiteHistory.atIdentity id.domain history sqlite config.ledger
  let named ← SQLiteHistory.queryPinned lineage sqlite config.ledger
    "SELECT EXISTS (SELECT 1 FROM hydra_queue_capacity_mode WHERE mode = 'named') AND EXISTS (SELECT 1 FROM hydra_queue_registration_binding WHERE singleton = 1);"
  DurableQueue.ensure (named == "1") "expected an initialized named-capacity queue ledger"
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
    catch cause => if once then throw cause else log s!"hydra-scheduler: realization sweep: {cause}"
    if once then return
    IO.sleep interval.toUInt32

end Hydra.Controller.NamedRealizationConsumer
