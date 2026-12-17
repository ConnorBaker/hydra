module

public import Lean.Data.Json
public import HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import HydraWorker.ReservationScope.Core
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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
  fromJson? j := do
    let raw : String ← j.getObjValAs? String "number"
    let some n := raw.toNat? | throw "expected decimal holder term"
    unless toString n == raw && n < 2^63 do throw "expected canonical nonnegative bigint holder term"
    let t : Term := ⟨← j.getObjValAs? String "history", ← j.getObjValAs? String "installation",
      ← j.getObjValAs? UInt64 "claimant", ← j.getObjValAs? String "holder", n⟩
    unless (Issue.mk t.installation t.holder).valid do throw "invalid managed controller identity"
    return t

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

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The checked predecessor and successor determine the exact transaction.
The confirmation branch is a guarded comparison of the last handoff. -/
public def Handoff (tx : Transaction) (c : Config) (t : Term) (holder : String)
    (confirmation : Bool) (s u : Token) : Prop :=
  ∃ a d b v,
    validate c t s = .ok () a ∧ validate c (t.next holder) a = .ok () d ∧
    bind c .managedWarm d = .ok b v ∧
    if confirmation then tx (confirmationSQL b t holder) false v = .ok "t" u
    else stamped tx t (transferSQL b t holder) false v = .ok "transferred" u

variable {tx : Transaction} {c : Config} {t : Term} {holder : String} {s u : Token}

/-- Success requires the exact issued transaction and reply. The returned
ordinal advances even if the holder did not change. -/
public theorem transferred {result} :
    transfer tx c t holder s = .ok result u ↔
      Handoff tx c t holder false s u ∧ result = t.next holder ∧ t.number < result.number := by
  constructor
  case mpr =>
    rintro ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, _⟩
    unfold transfer
    exact EST.bind_ok.mpr ⟨(), a, first, EST.bind_ok.mpr ⟨(), d, second,
      EST.bind_ok.mpr ⟨b, v, bound, EST.bind_ok.mpr ⟨"transferred", u, reply, rfl⟩⟩⟩⟩
  intro ok
  unfold transfer at ok
  obtain ⟨_, a, first, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨_, d, second, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨b, v, bound, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨answer, w, reply, done⟩ := EST.bind_ok.mp rest
  split at done
  · rename_i hit
    have same := LawfulBEq.eq_of_beq hit
    subst answer
    cases done
    exact ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, Nat.lt_succ_self _⟩
  · cases done

/-- Only the positive comparison for this precise transfer counts. -/
public theorem positive :
    confirmed tx c t holder s = .ok true u ↔ Handoff tx c t holder true s u := by
  constructor
  case mpr =>
    rintro ⟨a, d, b, v, first, second, bound, reply⟩
    unfold confirmed
    exact EST.bind_ok.mpr ⟨(), a, first, EST.bind_ok.mpr ⟨(), d, second,
      EST.bind_ok.mpr ⟨b, v, bound, EST.bind_ok.mpr ⟨"t", u, reply, rfl⟩⟩⟩⟩
  intro ok
  unfold confirmed at ok
  obtain ⟨_, a, first, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨_, d, second, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨b, v, bound, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨answer, w, reply, done⟩ := EST.bind_ok.mp rest
  split at done <;> cases done
  exact ⟨a, d, b, v, first, second, bound, reply⟩

/-- Authorization for the exact original term at the input state. -/
public def Authorized (tx : Transaction) (c : Config) (t : Term) (s u : Token) : Prop :=
  ∃ a b v, validate c t s = .ok () a ∧ bind c .managedWarm a = .ok b v ∧
    tx (authorizationSQL b t) false v = .ok "authorized" u

private theorem originalTerm {writer} (ok : authorized tx c t s = .ok writer u) :
    Authorized tx c t s u ∧ writer = stamped tx t := by
  unfold authorized at ok
  obtain ⟨_, a, first, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨b, v, bound, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨answer, w, reply, done⟩ := EST.bind_ok.mp rest
  split at done
  · rename_i hit
    have same := LawfulBEq.eq_of_beq hit
    subst answer
    cases done
    exact ⟨⟨a, b, v, first, bound, reply⟩, rfl⟩
  · cases done

/-- Acquisition passes the independently supplied term to the epoch writer. -/
public def Enrollment (tx : Transaction) (c : Config) (t : Term)
    (owner : Owner) (s u : Token) : Prop :=
  ∃ a, Authorized tx c t s a ∧ Intake.acquire (stamped tx t) c a = .ok owner u

/-- A scaler cannot switch the term between checking and enrolling. -/
public theorem acquired {owner} (ok : acquire tx c t s = .ok owner u) :
    Enrollment tx c t owner s u := by
  unfold acquire at ok
  obtain ⟨_, a, auth, enrolled⟩ := EST.bind_ok.mp ok
  obtain ⟨issued, rfl⟩ := originalTerm auth
  exact ⟨a, issued, enrolled⟩

/-- Both comparisons travel on the same transaction. Capturing a newer
intake token cannot substitute the current holder for the supplied term. -/
public def Captured (tx : Transaction) (c : Config) (t : Term)
    (writer : Transaction) (s u : Token) : Prop :=
  ∃ token : String, Intake.capture (stamped tx t) c t.claimant s = .ok writer u ∧
    ∀ sql ro, writer sql ro = stamped tx t (s!"SET LOCAL hydra.warm_intake = '{token}';" ++ sql) ro

private theorem captured {writer}
    (ok : Intake.capture (stamped tx t) c t.claimant s = .ok writer u) :
    Captured tx c t writer s u := by
  have proof := ok
  unfold Intake.capture at proof
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp proof
  obtain ⟨token, _, _, done⟩ := EST.bind_ok.mp rest
  split at done
  · cases done
    exact ⟨token, ok, fun _ _ => rfl⟩
  · cases done

/-- Open the original controller pool with only the supplied term. -/
public def Original (tx : Transaction) (c : Config) (t : Term)
    (pool : Managed.Pool) (s u : Token) : Prop :=
  Managed.reopen (stamped tx t) c t.claimant s = .ok pool u

/-- The scheduler's grant comes from the doubly stamped opening. The
original term-stamped opening supplies all other fields and capacity. -/
public theorem attached {result} (ok : attach tx c t s = .ok result u) :
    ∃ a original b writer v bound,
      Authorized tx c t s a ∧
      Original tx c t original a b ∧
      Captured tx c t writer b v ∧
      Managed.reopen writer c t.claimant v = .ok bound u ∧
      result.1 = {original.store with grant := bound.store.grant} ∧ result.2 = original.capacity := by
  unfold attach at ok
  obtain ⟨_, a, auth, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨issued, rfl⟩ := originalTerm auth
  unfold Intake.attach at rest
  obtain ⟨original, b, once, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨writer, v, read, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨bound, _, twice, done⟩ := EST.bind_ok.mp rest
  cases done
  exact ⟨a, original, b, writer, v, bound, issued, once, captured read, twice, rfl, rfl⟩

end Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease
