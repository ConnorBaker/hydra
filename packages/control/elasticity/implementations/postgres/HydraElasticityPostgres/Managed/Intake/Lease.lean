module

public import Lean.Data.Json
public import HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
public import HydraFoundation.Config
import HydraWorker.ReservationScope.Core

/-! Explicit holder transfer for one fresh controlled fleet. No clock,
automatic expiration or manager effects. Independently fence the old
controller and its external effects before transfer. Keep the original
execution supervisor, gate and serving route through settlement.
The protected issuer authenticates the mounting of each term. Transaction
settings carry comparisons between trusted adapters, never credentials. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease

open Hydra.Sql.Postgres (Transaction)

/-- Independently retained assignment to one controller. A replacement
must receive a newly issued term, even for the same candidate. -/
public structure Term where
  /-- Original reservation history. -/
  history : String
  /-- Unique immutable installation identity, independent of the worker lifetime. -/
  installation : String
  /-- The sole worker key in this installation. -/
  claimant : UInt64
  /-- Issuer-assigned controller identity, distinct from the worker actor. -/
  holder : String
  /-- Monotone handoffs, independent of per-turn scaler epochs. -/
  number : Nat
  deriving BEq, Repr

/-- The operator supplies fresh identities before provisioning the fleet. -/
public structure Issue where
  /-- Stable protected installation, independent of controller handoffs. -/
  installation : String
  /-- Original controller identity. -/
  holder : String
  deriving Lean.FromJson

/-- Preflight both identities before creating protected histories. -/
public def Issue.valid (i : Issue) : Bool :=
  Agent.ReservationScope.valid i.installation && Agent.ReservationScope.valid i.holder

-- Decimal strings survive JSON processors without floating point rounding.

public instance : Lean.ToJson Term where
  toJson t := Lean.Json.mkObj [("history", t.history), ("installation", t.installation),
    ("claimant", Lean.toJson t.claimant), ("holder", t.holder), ("number", toString t.number)]

public instance : Lean.FromJson Term where
  fromJson? j := Hydra.Config.decodeObj j fun obj =>
    let number := Hydra.Config.fieldWith obj "number" fun rawJson =>
      (Hydra.Config.Validate.ofExcept (Lean.fromJson? (α := String) rawJson)).andThen fun raw =>
        match raw.toNat? with
        | none => .fail "expected decimal holder term"
        | some n =>
          Hydra.Config.Validate.ensure (toString n == raw && n < 2^63)
            "expected canonical nonnegative bigint holder term" n
    ((Term.mk <$>
        Hydra.Config.field obj "history" <*>
        Hydra.Config.field obj "installation" <*>
        Hydra.Config.field obj "claimant" <*>
        Hydra.Config.field obj "holder" <*>
        number).andThen fun t =>
      Hydra.Config.Validate.ensure (Issue.mk t.installation t.holder).valid
        "invalid managed controller identity" t)

/-- Expected successor for comparison and readback, without granting it. -/
public def Term.next (prior : Term) (holder : String) : Term :=
  {prior with holder, number := prior.number + 1}

private def validate (c : Config) (t : Term) : IO Unit := do
  unless t.history == c.history && c.claimants == #[t.claimant] &&
      Agent.ReservationScope.valid t.installation && Agent.ReservationScope.valid t.holder do
    throw (IO.userError "invalid managed holder assignment")

private def condition (t : Term) :=
  s!"installation = '{t.installation}' AND claimant = {t.claimant}
     AND holder = '{t.holder}' AND term = {t.number}"

private def stamped (tx : Transaction) (t : Term) : Transaction := fun sql ro =>
  tx s!"SET LOCAL hydra.warm_term = '{t.installation}:{t.claimant}:{t.holder}:{t.number}';{sql}" ro

private def schema (t : Term) := s!"
  CREATE TABLE hydra_resource_reserved.warm_lease (
    singleton boolean PRIMARY KEY CHECK (singleton),
    installation text NOT NULL, claimant numeric(20,0) NOT NULL REFERENCES hydra_resource_reserved.warm_workers,
    holder text NOT NULL, term bigint NOT NULL CHECK (term >= 0), previous_holder text);
  INSERT INTO hydra_resource_reserved.warm_lease
    VALUES (true, '{t.installation}', {t.claimant}, '{t.holder}', 0, NULL);
  CREATE FUNCTION hydra_resource_reserved.guard_term() RETURNS trigger
  LANGUAGE plpgsql AS $term$
  BEGIN
    IF NOT EXISTS (SELECT FROM hydra_resource_reserved.warm_lease
        WHERE concat_ws(':', installation, claimant, holder, term)
          = current_setting('hydra.warm_term', true)) THEN
      RAISE EXCEPTION 'missing or stale managed holder term';
    END IF;
    RETURN NEW;
  END $term$;
  CREATE TRIGGER leased_epoch BEFORE UPDATE OF epoch ON hydra_resource_reserved.warm_fleet
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.guard_term();
  CREATE TRIGGER leased_policy BEFORE UPDATE ON hydra_resource_reserved.warm_intake
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.guard_term();
  CREATE TRIGGER leased_gate BEFORE UPDATE ON hydra_resource_reserved.warm_workers
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.guard_term();
  CREATE TRIGGER leased_grant BEFORE INSERT ON hydra_resource_reserved.recoverable_grants
    FOR EACH ROW WHEN (NEW.assignment IS NOT NULL) EXECUTE FUNCTION hydra_resource_reserved.guard_term();
  CREATE FUNCTION hydra_resource_reserved.keep_held_actor() RETURNS trigger
  LANGUAGE plpgsql AS $held$
  BEGIN
    IF {held "OLD.claimant"} THEN RAISE EXCEPTION 'cannot replace a charged actor'; END IF;
    RETURN NEW;
  END $held$;
  CREATE TRIGGER keep_held_actor BEFORE UPDATE OF instance ON hydra_resource_reserved.warm_workers
    FOR EACH ROW WHEN (OLD.instance IS DISTINCT FROM NEW.instance)
    EXECUTE FUNCTION hydra_resource_reserved.keep_held_actor();"

/-- Install the lease, suspended intake and closed gate together. -/
public def provision (tx : Transaction) (c : Config) (installation holder : String) :
    IO (Config × Term) := do
  let #[claimant] := c.claimants | throw (IO.userError "expected one managed claimant")
  let t : Term := ⟨c.history, installation, claimant, holder, 0⟩
  validate c t
  let installed ← Managed.provisionWith tx c (Intake.install ++ schema t)
  return (installed, {t with history := installed.history})

private def transferSQL (b : Binding) (t : Term) (holder : String) :=
  s!"{guardFleet b none}
    DO $transfer$ BEGIN
      UPDATE hydra_resource_reserved.warm_fleet SET epoch = epoch + 1;
      UPDATE hydra_resource_reserved.warm_intake SET instance = NULL, revision = revision + 1
        WHERE claimant = {t.claimant};
      IF NOT FOUND THEN RAISE EXCEPTION 'missing leased intake'; END IF;
      UPDATE hydra_resource_reserved.warm_lease SET previous_holder = holder, holder = '{holder}',
        term = term + 1 WHERE {condition t};
      IF NOT FOUND THEN RAISE EXCEPTION 'superseded managed holder'; END IF;
    END $transfer$;
    SELECT 'transferred'"

private def confirmationSQL (b : Binding) (t : Term) (holder : String) :=
  s!"{guardFleet b none}
    SELECT EXISTS (SELECT FROM hydra_resource_reserved.warm_lease
      WHERE {condition (t.next holder)} AND previous_holder = '{t.holder}')"

private def authorizationSQL (b : Binding) (t : Term) :=
  s!"{guardFleet b none}
    SELECT 'authorized' FROM hydra_resource_reserved.warm_lease WHERE {condition t}"

/-- Clear intake and invalidate every old owner in the same transaction.
The issuer must already have fenced external effects and serialize handoffs.
After reply loss use confirmed on this exact request before issuing a term. -/
public def transfer (tx : Transaction) (c : Config) (t : Term) (holder : String) : IO Term := do
  let next := t.next holder
  validate c t
  validate c next
  let b ← bind c .managedWarm
  let answer ← stamped tx t (transferSQL b t holder) false
  unless answer == "transferred" do throw (IO.userError "unconfirmed holder transfer")
  return next

/-- Compare only the last retained transfer. Never adopt an unknown current holder. -/
public def confirmed (tx : Transaction) (c : Config) (t : Term) (holder : String) : IO Bool := do
  let next := t.next holder
  validate c t
  validate c next
  let b ← bind c .managedWarm
  let answer ← tx (confirmationSQL b t holder) false
  match answer with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "unconfirmed holder transfer")

private def authorized (tx : Transaction) (c : Config) (t : Term) : IO Transaction := do
  validate c t
  let b ← bind c .managedWarm
  let result ← tx (authorizationSQL b t) false
  unless result == "authorized" do throw (IO.userError "missing or stale managed holder term")
  return stamped tx t

/-- Acquire a scaler epoch under this independently supplied assignment.
Use only its ordered transaction for directory writes. -/
public def acquire (tx : Transaction) (c : Config) (t : Term) : IO Owner := do
  Intake.acquire (← authorized tx c t) c

/-- A captured scheduler still needs its current term at every new grant.
Stored proposal receipts and worker recovery do not require a new grant. -/
public def attach (tx : Transaction) (c : Config) (t : Term) := do
  Intake.attach (← authorized tx c t) c t.claimant

end Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease
