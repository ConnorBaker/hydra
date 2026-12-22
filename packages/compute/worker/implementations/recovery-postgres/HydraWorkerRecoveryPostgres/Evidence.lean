module

public import HydraCompletionPostgres.Evidence
public import HydraWorkerRecoveryPostgres.Service

/-! Fixed-service and detached access to a managed evidence authority. -/

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion

/-- Open one managed evidence authority and its attenuated publication capability for the worker's store and journal. -/
public def openEvidenceService (service : Service) (pool : String) (slots : UInt64) :
    IO (Postgres.Evidence.ManagedPool × Postgres.Evidence.PublicationAuthority) :=
  Postgres.Evidence.openManagedPool (LaunchAuthority.fixedService service) pool slots

/-- Restrict a detached process to observations on the worker's original pool. -/
public def detachedEvidenceWith (authority : LaunchAuthority) (pool : String) (slots : UInt64)
    (origin : Option (String × String)) : IO Postgres.Evidence.Detached := do
  let some (domain, identity) := origin | throw (IO.userError "missing PostgreSQL evidenced ledger binding")
  Postgres.Evidence.detached authority pool slots domain identity

/-- Observe the worker's evidence history through a fixed service. -/
public def detachedEvidence (service : Service) (pool : String) (slots : UInt64)
    (origin : Option (String × String)) : IO Postgres.Evidence.Detached :=
  detachedEvidenceWith (LaunchAuthority.fixedService service) pool slots origin

end Hydra.Agent.RecoveryPostgres
