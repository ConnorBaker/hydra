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

private def refreshWith (mode : String) (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool := do
  let guard ← registrationGuard c claimant worker
  let guarded : Transaction := fun sql _ => tx (guard ++ mode ++ sql) false
  ExecutorDirectory.Postgres.refresh guarded ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
    claimant expected worker address

/-- Enroll or refresh one admitted worker on a fixed Service route. Supply
the protected READ COMMITTED writer, using the current owner's ordered
transaction where an epoch is required. Authenticate the endpoint and worker
independently. This neither opens intake nor grants launch permission. -/
public def refresh (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool :=
    refreshWith "" tx c claimant expected worker address

/-- Refuse independent directory publication on a controlled installation. -/
public def plainGuard : String := "
    DO $plain$ BEGIN
      IF to_regclass('hydra_resource_reserved.warm_intake') IS NOT NULL THEN
        RAISE EXCEPTION 'managed refresh requires the intake owner';
      END IF;
    END $plain$;"

/-- Publish from an independent observer only on a fleet installed without
controlled intake. Check the installation under the same fleet lock as the actor
and role comparison. An intake owner must use its own ordered writer instead. -/
public def refreshPlain (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool :=
    refreshWith plainGuard tx c claimant expected worker address

private theorem refreshedWith {mode tx c claimant expected worker address s t}
    (ok : refreshWith mode tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ mode ++ sql) false v = .ok "t" t := by
  unfold refreshWith at ok
  obtain ⟨guard, u, guarded, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨sql, v, formed, sent⟩ := ExecutorDirectory.Postgres.refreshed ok
  exact ⟨guard, sql, u, v, guarded, formed, sent⟩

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
  simpa using refreshedWith ok

/-- Plain observer success also submitted the installation check before
touching the directory, on the writer that locked the fleet and instance. -/
public theorem refreshedPlain {tx c claimant expected worker address s t}
    (ok : refreshPlain tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ plainGuard ++ sql) false v = .ok "t" t := by
  exact refreshedWith ok

end Hydra.Controller.WarmPool.Postgres.Managed
