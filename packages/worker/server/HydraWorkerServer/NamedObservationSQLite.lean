import HydraWorkerRpc.NamedObservation
import HydraWorkerRecoverySQLite.Recovery.DirectObservation

/-! Optional history for a direct worker sharing the named SQLite ledger.
Only the worker that checked the successful bundle may submit the observation.
A stored result is neither a decision nor evidence of current availability. -/

namespace Hydra.Agent.NamedObservationSQLite

open Control Hydra.Completion
open Hydra.Store.Realization (Activity)

private def invalid := IO.userError "inconsistent named worker observation"

/-- Install the optional table at direct worker startup. A missed setup
can be retried by the first writer. Readers never create the table. -/
def prepare (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String) : IO Unit :=
  Recovery.DirectObservation.prepare sqlite database lineage scope

/-- A first write requires a charged pending grant and a direct claim.
Only an exact retry can match an existing record. Busy or conflicting
writes raise an error which the optional observer must handle separately. -/
def write (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) (evidence : Evidence) (rows : Option (Array Activity)) : IO Unit := do
  let some (request, reply) := NamedObservation.encode scope h evidence rows | throw invalid
  Recovery.DirectObservation.write sqlite database lineage scope h request reply

/-- Require a successful decision and the same direct claim, including a
retired claim. Only a clean miss returns none. A missing table, lock failure,
wrong identity or malformed payload leaves the observation unavailable. -/
def read (sqlite database : System.FilePath) (lineage : LedgerLineage) (scope : String)
    (h : DispatchHandle) : IO (Option (Evidence × Option (Array Activity))) := do
  let some (request, reply) ← Recovery.DirectObservation.read sqlite database lineage scope h
    | return none
  let some found := NamedObservation.decode scope h request reply | throw invalid
  return some found

end Hydra.Agent.NamedObservationSQLite
