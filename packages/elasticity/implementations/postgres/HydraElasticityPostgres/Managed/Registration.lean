module

public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Sql.Postgres (Transaction)
open Hydra.Agent (WorkerInstance)

/-- Lock the original pool, check its fleet and lock the admitted actor
before comparing the corresponding realization role. -/
public def registrationGuard (c : Config) (claimant : UInt64) (worker : WorkerInstance) : IO String := do
  unless c.claimants.contains claimant do throw (IO.userError "worker outside managed fleet")
  let b ← bind c .managedWarm
  return guardFleet b none ++ requireSupervisor claimant worker

/-- Enroll or refresh one admitted worker on a fixed Service route. Supply
the protected READ COMMITTED writer, using the current owner's ordered
transaction where an epoch is required. Authenticate the endpoint and worker
independently. This neither opens intake nor grants launch permission. -/
public def refresh (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool := do
  let guard ← registrationGuard c claimant worker
  let guarded : Transaction := fun sql _ => tx (guard ++ sql) false
  ExecutorDirectory.Postgres.refresh guarded ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
    claimant expected worker address

/-- Success uses one writer invocation with the fleet and actor guard before
the directory comparison for the same claimant and instance. The writer
provides transaction isolation and faithful SQL execution. -/
public theorem refreshed {tx c claimant expected worker address s t}
    (ok : refresh tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ sql) false v = .ok "t" t := by
  unfold refresh at ok
  obtain ⟨guard, u, guarded, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨sql, v, formed, sent⟩ := ExecutorDirectory.Postgres.refreshed ok
  exact ⟨guard, sql, u, v, guarded, formed, sent⟩

end Hydra.Controller.WarmPool.Postgres.Managed
