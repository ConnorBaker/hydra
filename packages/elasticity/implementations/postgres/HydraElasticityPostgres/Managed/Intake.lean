module

public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.ResourceReservation
public import HydraElasticityPostgres.Managed
public import HydraElasticityPostgres.WarmPool
public import HydraWorkerRecovery.WorkerInstance
public import HydraSqlPostgres.Transaction
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import HydraSql.Batch
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Optional intake control on a fresh managed fleet. Grant and policy
writers lock the same pool before the decision statement under READ
COMMITTED. The transaction-local comparison belongs to a trusted caller
using the original named proposal. It does not authenticate SQL clients.
The schema owner protects the triggers, rows and transaction settings.
Keep visiting held work through the original directory and gate. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed.Intake

open Hydra.Completion
open Hydra.Agent (WorkerInstance)
open Hydra.Sql.Postgres (Transaction)

-- All variable-width fields are hex, UUIDs or decimal integers.
private def stamp := "encode(convert_to(concat_ws(':', f.lineage, f.epoch,
  w.claimant, i.revision, encode(w.instance, 'hex')), 'UTF8'), 'hex')"

private def active := "FROM hydra_resource_reserved.warm_fleet f
  CROSS JOIN hydra_resource_reserved.warm_workers w
  JOIN hydra_resource_reserved.warm_intake i USING (claimant)
  WHERE i.instance = w.instance"

-- The managed grant transaction checks for an existing receipt first.
-- Only a new winning comparison can insert a non-null assignment.
private def install := s!"
  CREATE TABLE hydra_resource_reserved.warm_intake (
    claimant numeric(20,0) PRIMARY KEY REFERENCES hydra_resource_reserved.warm_workers,
    revision bigint NOT NULL CHECK (revision >= 0), instance bytea);
  INSERT INTO hydra_resource_reserved.warm_intake (claimant, revision)
    SELECT claimant, 0 FROM hydra_resource_reserved.warm_workers;
  CREATE FUNCTION hydra_resource_reserved.guard_intake() RETURNS trigger
  LANGUAGE plpgsql AS $guard$
  BEGIN
    IF NEW.assignment IS NOT NULL AND NOT EXISTS (
      SELECT 1 {active} AND w.claimant = NEW.claimant
        AND {stamp} = current_setting('hydra.warm_intake', true)) THEN
      RAISE EXCEPTION 'missing or stale warm intake comparison';
    END IF;
    RETURN NEW;
  END $guard$;
  CREATE TRIGGER guard_intake BEFORE INSERT ON hydra_resource_reserved.recoverable_grants
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.guard_intake();
  CREATE FUNCTION hydra_resource_reserved.reset_intake() RETURNS trigger
  LANGUAGE plpgsql AS $reset$
  BEGIN
    UPDATE hydra_resource_reserved.warm_intake SET revision = revision + 1, instance = NULL
      WHERE claimant = NEW.claimant;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing warm intake'; END IF;
    RETURN NEW;
  END $reset$;
  CREATE TRIGGER reset_intake AFTER UPDATE OF instance ON hydra_resource_reserved.warm_workers
    FOR EACH ROW WHEN (OLD.instance IS DISTINCT FROM NEW.instance)
    EXECUTE FUNCTION hydra_resource_reserved.reset_intake();"

/-- Install intake suspended in the original provisioning transaction.
Never add this mode by adopting an existing managed namespace. -/
public def provision (tx : Transaction) (c : Config) : IO Config :=
  provisionWith tx c install

/-- The publication revision advances on every edit, including a repeated
suspension, and on every change of the launch gate's worker lifetime. -/
public structure Policy where
  /-- Non-reusable revision for this claimant. -/
  revision : Nat
  /-- The worker allowed new assignments, absent while suspended. -/
  actor : Option WorkerInstance
  deriving BEq, Repr

/-- The same epoch fences launch gates and intake publications. -/
public structure Owner where
  /-- The original launch and charge controls for this epoch. -/
  ledger : Ledger
  /-- Order a trusted companion adapter on the same protected writer.
  Acquire the pool lock and check this epoch before the adapter's statements. -/
  ordered : Transaction
  /-- Read one claimant's intake policy independently of the launch gate. -/
  read : UInt64 → IO Policy
  /-- Compare the revision and suspend or authorize the exact admitted worker. -/
  publish : UInt64 → Nat → Option WorkerInstance → IO Bool

/-- Acquire one epoch without changing the gate or the policy. Losing a
reply requires a fresh read before deciding what to publish next. -/
public def acquire (tx : Transaction) (c : Config) : IO Owner := do
  let b ← bind c .managedWarm
  let checked : Transaction := fun sql _ => tx s!"{guardFleet b none}
    DO $$ BEGIN
      IF ARRAY(SELECT claimant FROM hydra_resource_reserved.warm_intake ORDER BY claimant)
          <> {b.roster} THEN RAISE EXCEPTION 'missing or changed warm intake'; END IF;
    END $$;{sql}" false
  let (epoch, ledger) ← enrollWithEpoch checked c b activationGuard
  let run := fun (who : UInt64) (sql : String) => do
    unless c.claimants.contains who do throw (IO.userError "unknown intake claimant")
    tx (guardFleet b (some epoch) ++ sql) false
  return {
    ledger
    ordered := fun sql _ => tx (guardFleet b (some epoch) ++ sql) false
    read := fun who => do
      let answer ← run who s!"
        SELECT revision::text || ':' || {instanceBytes}
        FROM hydra_resource_reserved.warm_intake w WHERE w.claimant = {who}"
      let [rev, actor] := answer.splitOn ":" | throw (IO.userError "missing intake policy")
      let some revision := rev.toNat? | throw (IO.userError "invalid intake revision")
      return ⟨revision, ← decodeInstance actor⟩
    publish := fun who expected actor => do
      let value := actor.elim "NULL" (fun a => s!"decode('{Sql.encodeBlob a.text.toUTF8}', 'hex')")
      let allowed := if actor.isSome then s!"w.instance = {value}" else "true"
      let result ← run who s!"
        WITH updated AS (
          UPDATE hydra_resource_reserved.warm_intake i
          SET revision = i.revision + 1, instance = {value}
          FROM hydra_resource_reserved.warm_workers w
          WHERE w.claimant = {who} AND i.claimant = w.claimant
            AND i.revision = {expected} AND {allowed} RETURNING 1)
        SELECT count(*) FROM updated"
      match result with
      | "1" => return true
      | "0" => return false
      | _ => throw (IO.userError "unconfirmed intake publication")
  }

private def capture (tx : Transaction) (c : Config) (who : UInt64) : IO Transaction := do
  let b ← bind c .managedWarm
  let token ← tx s!"{guardFleet b none}
    SELECT COALESCE((SELECT {stamp} {active} AND w.claimant = {who}), '-')" false
  unless token == "-" || (Sql.decodeBlob token).isSome do
    throw (IO.userError "invalid warm intake comparison")
  let stamped : Transaction := fun sql readOnly =>
    tx (s!"SET LOCAL hydra.warm_intake = '{token}';" ++ sql) readOnly
  return stamped

/-- Capture the comparison when attaching the scheduler's guarded writer,
before planning. Keep the original named store and replace only its grant.
Even a suspended attachment can replay an existing comparison. -/
public def attach (tx : Transaction) (c : Config) (who : UInt64) :
    IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray × IO (Array ResourceReservation.Load)) := do
  let pool ← Managed.reopen tx c who
  let stamped ← capture tx c who
  let bound ← Managed.reopen stamped c who
  return ({pool.store with grant := bound.store.grant}, pool.capacity)

/-- Every successful scheduler attachment keeps the exact original receipt
reader, held inventory, settlement and capacity observation. Its grant is
from a second opening for the same configured fleet and claimant. -/
public theorem preserves {tx c who a b result}
    (ok : attach tx c who a = .ok result b) :
    ∃ original u stamped v bound,
      Managed.reopen tx c who a = .ok original u ∧
      Managed.reopen stamped c who v = .ok bound b ∧
      result.1 = {original.store with grant := bound.store.grant} ∧
      result.2 = original.capacity := by
  unfold attach at ok
  obtain ⟨original, u, first, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨stamped, v, _, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨bound, w, second, done⟩ := EST.bind_ok.mp rest
  cases done
  exact ⟨original, u, stamped, v, bound, first, second, rfl, rfl⟩

end Hydra.Controller.WarmPool.Postgres.Managed.Intake
