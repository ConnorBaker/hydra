module

public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool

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
      IF to_regclass('hydra_resource_reserved.warm_intake') IS NOT NULL OR
          to_regclass('hydra_resource_reserved.warm_lease') IS NOT NULL THEN
        RAISE EXCEPTION 'managed refresh requires the intake owner';
      END IF;
    END $plain$;"

/-- Publish from an independent observer only on a fleet installed without
controlled intake. Check the installation under the same fleet lock as the actor
and role comparison. An intake owner must use its own ordered writer instead. -/
public def refreshPlain (tx : Transaction) (c : Config) (claimant : UInt64) (expected : Nat)
    (worker : WorkerInstance) (address : ExecutorDirectory.Address) : IO Bool :=
    refreshWith plainGuard tx c claimant expected worker address

private def needsAdvertisement (snapshot : ExecutorDirectory.Snapshot ExecutorDirectory.Address)
    (role : ExecutorDirectory.Role) (actor : WorkerInstance) (address : ExecutorDirectory.Address) : Bool :=
  match snapshot.lookup role with
  | none => snapshot.revision role == 0
  | some entry => !entry.draining && entry.route == address && entry.worker != actor

/-- One independent observation of a fixed plain-fleet endpoint. Sample
the role before the challenge and recheck both revision and admitted
instance on the protected writer afterwards. Do not retain a failed
comparison or attempt to reactivate a disabled role. -/
public def advertise (tx : Transaction) (c : Config) (claimant : UInt64)
    (address : ExecutorDirectory.Address) (check : WorkerInstance → IO Bool) :
    IO (Option WorkerInstance) := do
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let role := ExecutorDirectory.Role.realization claimant
  let revision := snapshot.revision role
  let some actor ← admitted tx c claimant | return none
  unless needsAdvertisement snapshot role actor address do return none
  unless ← check actor do throw (IO.userError "unconfirmed managed worker instance")
  unless ← refreshPlain tx c claimant revision actor address do
    throw (IO.userError "managed directory comparison failed")
  return some actor

end Hydra.Controller.WarmPool.Postgres.Managed
