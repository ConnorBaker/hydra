module

public import HydraCompletion.Postgres.Evidence
public import HydraWorkerRecoveryPostgres.Service

/-! Fixed-service access to a managed evidence authority. -/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion

/-- Open one managed evidence authority for the worker's store and journal. -/
public def openEvidenceService (service : Service) (pool : String) (slots : UInt64) :
    IO Postgres.Evidence.ManagedPool :=
  Postgres.Evidence.openManagedPool (LaunchAuthority.fixed service.client) pool slots

/-- Restrict a detached process to observations on the worker's original pool. -/
public def detachedEvidence (service : Service) (pool : String) (slots : UInt64)
    (origin : Option (String × String)) : IO Postgres.Evidence.Detached := do
  let some (domain, identity) := origin | throw (IO.userError "missing PostgreSQL evidenced ledger binding")
  Postgres.Evidence.detached (LaunchAuthority.fixed service.client) pool slots domain identity

end Hydra.Agent.RecoveryPostgres
