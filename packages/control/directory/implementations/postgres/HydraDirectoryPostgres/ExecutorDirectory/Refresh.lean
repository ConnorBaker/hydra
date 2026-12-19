module

public import HydraDirectoryPostgres.ExecutorDirectory
import all HydraDirectoryPostgres.ExecutorDirectory

namespace Hydra.Controller.ExecutorDirectory.Postgres

open Hydra.Sql.Postgres (Transaction)

open Hydra.Agent (WorkerInstance)

/-- Prepare one realization comparison for a trusted fixed endpoint. Only a
never-enrolled role may enter at revision zero. Lock existing registrations
even when the instance matches and the revision need not change. -/
public def refreshStatement (id : Identity) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : Address) : IO String := do
  let verify ← checkPin id
  unless !address.host.trimAscii.isEmpty && address.port > 0 && address.port < UInt16.size do
    throw (IO.userError "expected a host and a nonzero service port")
  let (_, journal) ← key (.realization claimant)
  let actor := blob worker.text
  let host := blob address.host
  let role := blob journal
  if expected == 0 then
    return verify ++ s!"
      WITH added AS (
        INSERT INTO hydra_executor_directory.roles
          (claimant, journal, revision, worker, host, port, draining)
        VALUES ({claimant}, {role}, 1, {actor}, {host}, {address.port}, false)
        ON CONFLICT DO NOTHING RETURNING 1)
      SELECT EXISTS (SELECT FROM added)"
  return verify ++ s!"
    WITH locked_route AS MATERIALIZED (
      SELECT claimant, journal, revision, worker FROM hydra_executor_directory.roles
      WHERE claimant = {claimant} AND journal = {role} AND revision = {expected}
        AND worker IS NOT NULL AND NOT draining AND host = {host} AND port = {address.port}
      FOR UPDATE), changed AS (
      UPDATE hydra_executor_directory.roles r SET revision = r.revision + 1, worker = {actor}
      FROM locked_route c WHERE r.claimant = c.claimant AND r.journal = c.journal
        AND r.revision = c.revision AND c.worker <> {actor} RETURNING 1)
    SELECT EXISTS (SELECT FROM locked_route WHERE worker = {actor}) OR EXISTS (SELECT FROM changed)"

/-- Compare once on the supplied writer. An exact match leaves the revision
unchanged. Refuse a stale revision, withdrawal, drain or endpoint change.
The caller supplies the worker authorization on this same transaction. -/
public def refresh (execute : Transaction) (id : Identity) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : Address) : IO Bool := do
  let sql ← refreshStatement id claimant expected worker address
  match ← execute sql false with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "unexpected executor directory refresh result")

end Hydra.Controller.ExecutorDirectory.Postgres
