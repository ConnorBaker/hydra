module

public import HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraRegistry.JobsetRunRegistry.Allocation
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.Enrollment
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueuePostgres.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresAdmission.Identity

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

local notation "Scope" => PostgresRegistration.Cursor.Scope
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Operators persist the original addresses outside the endpoints.
The ledger identity is independent of any worker activation. -/
public structure Config where
  /-- Original named ledger and its live check. -/
  pin : LedgerLineage
  /-- Ordered pair of registration histories. -/
  origin : RegistrationOrigin
  /-- Named resource pool. -/
  pool : String
  /-- Resource bounds in the pool binding. -/
  limits : Array ResourceReservation.Limit
  /-- Complete evaluation roster for this scheduler. -/
  scopes : Array String
  /-- Optional admission policy bound to the sole managed registration cursor. -/
  policy : Option RegistrationAdmission.ManagedPolicy
  /-- Optional pinned invocation range assignment on the trigger source registry. -/
  allocation : Option JobsetRunRegistry.Assignment := none

/-- Allocate independent role identifiers once, before installation. -/
public def freshOrigin : IO RegistrationOrigin := do
  return ⟨Sql.encodeBlob (← IO.getRandomBytes 32), Sql.encodeBlob (← IO.getRandomBytes 32)⟩

private def blob (text : String) (size : Nat) : Except String String := do
  let some bytes := Sql.decodeBlob text | throw "missing registration identity"
  unless bytes.size == size && Sql.encodeBlob bytes == text do throw "invalid registration identity"
  return s!"decode('{text}', 'hex')"

private def triple (c : Config) : Except String String := do
  unless c.pin.domain == table && c.origin.evaluation != c.origin.realization do
    throw "wrong ledger or duplicate registration role"
  return s!"({← blob c.origin.evaluation 32}, {← blob c.origin.realization 32}, {← blob c.pin.identity 16})"

private def intervalFor (c : Config) : String :=
  let expected := match c.allocation with
    | none => "NULL"
    | some a => s!"decode('{Sql.encodeBlob a.binding}', 'hex')"
  s!"PERFORM hydra_jobset_run_registry.check_allocation({expected});
  PERFORM FROM hydra_realization_registration.allocator
    WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization};
  IF NOT FOUND THEN RAISE EXCEPTION 'wrong registration interval'; END IF;"

/-- Pin two initialized unused registries on a dedicated source writer
to one named ledger. No read or recovery path installs a pin. -/
public def provisionSource (tx : Tx) (c : Config) : IO Unit := do
  let values ← IO.ofExcept (triple c)
  c.pin.verify
  let result ← tx s!"DO $install$ BEGIN
    PERFORM pg_advisory_xact_lock(hashtext('hydra_jobset_run_registry.schema'));
    PERFORM pg_advisory_xact_lock(hashtext('hydra_realization_registration.schema'));
    LOCK TABLE hydra_jobset_run_registry.runs, hydra_realization_registration.allocator,
      hydra_realization_registration.bindings IN SHARE MODE;
    {intervalFor c}
    IF EXISTS (SELECT FROM hydra_jobset_run_registry.runs)
        OR EXISTS (SELECT FROM hydra_jobset_run_registry.invocations WHERE is_called OR last_value <> 1)
        OR EXISTS (SELECT FROM hydra_realization_registration.bindings)
        OR EXISTS (SELECT FROM hydra_realization_registration.allocator
          WHERE next_request IS DISTINCT FROM first_request) THEN
      RAISE EXCEPTION 'used registration source requires migration';
    END IF;
    CREATE TABLE hydra_jobset_run_registry.queue_origin (
      singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
      evaluation bytea NOT NULL CHECK (octet_length(evaluation) = 32),
      realization bytea NOT NULL CHECK (octet_length(realization) = 32),
      ledger bytea NOT NULL CHECK (octet_length(ledger) = 16),
      CHECK (evaluation <> realization));
    INSERT INTO hydra_jobset_run_registry.queue_origin(evaluation, realization, ledger)
      VALUES {values};
  END $install$;
  SELECT 'installed'" false
  unless result == "installed" do throw (IO.userError "unconfirmed source installation")

/-- Include the ordered pair, direct ledger pin and allocation policy
even when the requested row or bounded suffix is absent. -/
public def command (c : Config) (sql : String) : Except String String := do
  return s!"DO $source$ BEGIN
    {intervalFor c}
    PERFORM FROM hydra_jobset_run_registry.queue_origin
      WHERE singleton AND (evaluation, realization, ledger) = {← triple c};
    IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed registration source'; END IF;
  END $source$;
  {sql}"

/-- One read transaction on the source, independent of the ledger. -/
public def read (tx : Tx) (c : Config) (sql : String) : IO String := do
  tx (← IO.ofExcept (command c sql)) true

private def expected (c : Config) : RegistrationAuthorization := ⟨c.origin, none⟩

private def observe (tx : Tx) (c : Config) : IO RegistrationSourceView := do
  unless (← read tx c "SELECT 'verified'") == "verified" do
    throw (IO.userError "unconfirmed registration history")
  return ⟨c.origin, none⟩

private def roster (source : Tx) (c : Config) (mode : Mode) (authorize : IO RegistrationAuthorization) : Scope :=
  ⟨c.pin, c.pool, c.limits, c.scopes, ⟨expected c, false, observe source c, authorize⟩, mode, c.policy, c.allocation⟩

/-- The local transaction setting distinguishes this assembly from callers
which supply their own registration reader. It carries no privilege. -/
public def ledgerCommand (s : Scope) (sql : String) : Except String String := do
  let guard ← PostgresCursor.guardScope s.cursor
  return s!"DO $bound$ BEGIN
    PERFORM FROM {table}.registration_cursor c, {table}.pool p WHERE {guard} AND c.source_bound;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing bound scheduler roster'; END IF;
    PERFORM set_config('hydra.registration_origin', '{Sql.encodeBlob s.key}', true);
  END $bound$;
  {sql}"

/-- Require the source-bound scheduler roster on every ledger transaction. -/
public def ledger (tx : Tx) (s : Scope) : Tx := fun sql ro => do
  tx (← IO.ofExcept (ledgerCommand s sql)) ro

/-- The reverse authorization is the exact protected cursor row.
The supplied connections can belong to independent hosts. -/
public def scope (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : Scope :=
  let base := roster source c mode (throw (IO.userError "unattached ledger"))
  roster source c mode do
    unless (← ledger writer base "SELECT 'authorized'" true) == "authorized" do
      throw (IO.userError "unconfirmed registration authorization")
    return expected c

-- The cursor key already includes both roles, the exact pool and its
-- lineage. Mark its sole row as requiring a checked registration source.
private def freshLedger (writer : Tx) (mode : Mode) : Tx :=
  let wrong := match mode with
    | .ordinary => s!"to_regclass('{table}.launches') IS NOT NULL"
    | .managedWarm => s!"to_regclass('{table}.launches') IS NULL OR to_regclass('{table}.warm_fleet') IS NULL"
    | .managed => "TRUE"
  fun sql _ => writer s!"
  DO $fresh$ BEGIN
    PERFORM pg_advisory_xact_lock(hashtext('hydra_grant_proposals.schema'));
    LOCK TABLE {table}.recoverable_requests, {table}.slot_grants IN SHARE MODE;
    IF EXISTS (SELECT FROM {table}.recoverable_requests)
        OR EXISTS (SELECT FROM {table}.slot_grants)
        OR {wrong} THEN
      RAISE EXCEPTION 'expected an unused named ledger of the configured mode';
    END IF;
    IF to_regclass('hydra_grant_proposals.calls') IS NOT NULL THEN
      LOCK TABLE hydra_grant_proposals.calls IN SHARE MODE;
      IF EXISTS (SELECT FROM hydra_grant_proposals.calls) THEN
        RAISE EXCEPTION 'existing caller proposals require migration';
      END IF;
    END IF;
  END $fresh$;
  {sql};
  ALTER TABLE {table}.registration_cursor ADD COLUMN source_bound boolean
    NOT NULL DEFAULT true UNIQUE CHECK (source_bound)" false

/-- Install the reverse binding after the independent source pin.
The journal and enrollment each have a separate explicit setup step. -/
public def provisionLedger (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : IO Unit := do
  c.pin.verify
  discard <| observe source c
  let s := scope source writer c mode
  discard <| Sql.encodeDispatchDescriptor (journalName s)
  PostgresCursor.provision (freshLedger writer mode) .registration #[s.cursor]

/-- Install the caller only under the checked reverse binding. -/
public def provisionCaller (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : IO Unit :=
  let s := scope source writer c mode
  PostgresAdmission.provision (ledger writer s) s

/-- Enable retained expectations for this empty caller. -/
public def provisionEnrollment (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : IO Unit :=
  let s := scope source writer c mode
  Enrollment.provision (ledger writer s) s

/-- Check the original entry through the pinned reader before enrollment. -/
public def retainUsing (mode : Mode) (source writer : Tx) (c : Config) (call : Call)
    (item : Expected) : IO Unit :=
  let s := scope source writer c mode
  Enrollment.retain (ledger writer s) s (read source c) call item

/-- The ordinary source-bound enrollment interface. -/
public def retain (source writer : Tx) (c : Config) (call : Call) (item : Expected) : IO Unit :=
  retainUsing .ordinary source writer c call item

/-- Recover an expectation on this exact source-bound ledger. -/
public def recover (source writer : Tx) (c : Config) (call : Call) : IO (Option Expected) :=
  let s := scope source writer c
  Enrollment.recover (ledger writer s) s call

/-- Recover the exact retained expectation and compare that same value at
the protected registration source and ledger. Return the accepted binding
for read-side interpretation instead of making a second lookup. -/
public def checkedEnrollment (source writer : Tx) (c : Config) (call : Call) : IO (Option Expected) := do
  let s := scope source writer c
  let item ← Enrollment.recover (ledger writer s) s call
  unless ← (PostgresAdmission.port (ledger writer s) s (read source c) 1 (fun _ => item)).check call do
    return none
  return item

/-- A successful reply uses the exact retained value in the point comparison. -/
public theorem enrollment_checked {source writer : Tx} {c : Config} {call s item t}
    (ok : checkedEnrollment source writer c call s = .ok (some item) t) :
    let roster := scope source writer c
    ∃ u, Enrollment.recover (ledger writer roster) roster call s = .ok (some item) u ∧
      (PostgresAdmission.port (ledger writer roster) roster (read source c) 1 (fun _ => some item)).check call u =
        .ok true t := by
  unfold checkedEnrollment at ok
  obtain ⟨saved, u, retained, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨matched, v, checked, done⟩ := EST.bind_ok.mp ok
  cases matched
  · cases done
  · cases done
    exact ⟨u, retained, checked⟩

/-- Observe an immutable expectation without taking the admission lock.
Check both source and ledger and pin the exact cursor and mode in the read.
Never install, migrate or consume an enrollment during this observation. -/
public def observeEnrollment (source writer : Tx) (c : Config) (mode : Mode) (call : Call) :
    IO (Option Expected) := do
  let s := scope source writer c mode
  s.binding.verify
  let reply ← ledger writer s (Enrollment.statement s call) true
  IO.ofExcept (Enrollment.parse s call reply)

/-- The ordinary retained port obtains both bounded pages and resumed
point reads from the same source adapter. -/
public def port (source writer : Tx) (c : Config) (limit : Nat) : RegistrationAdmission.Port :=
  let s := scope source writer c
  Enrollment.port (ledger writer s) s (read source c) limit

/-- Recover and run one named admission pass without provisioning. -/
public def runOnce (source writer : Tx) (c : Config) (limit : Nat) (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observePass : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit :=
  let s := scope source writer c
  Enrollment.runOnce (ledger writer s) s (read source c) limit id planner observePass

/-- Successful reads execute the guarded source statement on a read-only
transaction. Physical attachment of that connection remains external. -/
public theorem executed {tx : Tx} {c : Config} {sql a reply b}
    (ok : read tx c sql a = .ok reply b) :
    ∃ guarded, command c sql = .ok guarded ∧ tx guarded true a = .ok reply b := by
  unfold read at ok
  obtain ⟨guarded, _, valid, ran⟩ := EST.bind_ok.mp ok
  obtain ⟨formed, rfl⟩ := PostgresCursor.ofExcept_ok.mp valid
  exact ⟨guarded, formed, ran⟩

/-- A successful reverse check issued the exact roster comparison on
the ledger connection. The response names no worker activation. -/
public theorem authorized {source writer : Tx} {c : Config} {a b reply}
    (ok : (scope source writer c).binding.authorize a = .ok reply b) :
    reply = ⟨c.origin, none⟩ ∧ ∃ guarded,
      ledgerCommand (scope source writer c) "SELECT 'authorized'" = .ok guarded ∧
      writer guarded true a = .ok "authorized" b := by
  obtain ⟨answer, u, seen, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨guarded, _, valid, ran⟩ := EST.bind_ok.mp seen
  obtain ⟨formed, rfl⟩ := PostgresCursor.ofExcept_ok.mp valid
  split at rest
  · rename_i h
    have := eq_of_beq h
    cases rest
    exact ⟨rfl, guarded, formed, by rw [this] at ran; exact ran⟩
  · contradiction

/-- A returned enrollment requires a guarded query for its role. -/
public theorem point {source : Tx} {c : Config} {call : Call} {a row b}
    (ok : PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation a = .ok (some row) b) :
    ∃ sql guarded answer u, command c sql = .ok guarded ∧ source guarded true a = .ok answer u := by
  unfold PostgresEnrollment.lookup at ok
  split at ok
  · rename_i eval
    obtain ⟨_, _, lookup, rest⟩ := EST.bind_ok.mp ok
    unfold PostgresJobsetRunRegistry.byInvocationUsing at lookup
    obtain ⟨answer, u, ran, _⟩ := EST.bind_ok.mp lookup
    simp only [atKey, eval, ↓reduceIte] at ran
    obtain ⟨guarded, formed, done⟩ := executed ran
    exact ⟨_, guarded, answer, u, formed, done⟩
  · rename_i sel
    obtain ⟨_, _, lookup, rest⟩ := EST.bind_ok.mp ok
    unfold PostgresRealizationRegistration.byKeyUsing at lookup
    split at lookup
    · cases lookup; cases rest
    obtain ⟨answer, u, ran, _⟩ := EST.bind_ok.mp lookup
    simp only [atKey, sel] at ran
    obtain ⟨guarded, formed, done⟩ := executed ran
    exact ⟨_, guarded, answer, u, formed, done⟩

/-- A returned grant used a retained entry, a guarded point read and
then the independent source and ledger checks. The two writers must
preserve their bindings through the underlying grant. -/
public theorem granted {source writer : Tx} {c : Config} {limit store} {call : Call} {a b result}
    (ok : ((port source writer c limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u v sql guarded answer t w x y,
      recover source writer c call a = .ok (some item) u ∧
      PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation u = .ok (some item.entry) v ∧
      command c sql = .ok guarded ∧ source guarded true u = .ok answer t ∧
      read source c "SELECT 'verified'" w = .ok "verified" x ∧
      (scope source writer c).binding.authorize x = .ok ⟨c.origin, none⟩ y ∧
      store.grant call.key call.operation call.request y = .ok result b := by
  unfold port at ok
  obtain ⟨entry, u, saved, effect⟩ := Enrollment.granted (call := call) ok
  obtain ⟨item, v, _, w, view, x, z, same, _, lookup, _, _, _, seen, _, auth, sent⟩ :=
    PostgresAdmission.granted (call := call) effect
  obtain ⟨sql, guarded, answer, t, formed, ran⟩ := point lookup
  obtain ⟨_, _, check, rest⟩ := EST.bind_ok.mp seen
  split at rest
  · rename_i h
    have := eq_of_beq h
    cases rest
    cases same
    exact ⟨_, _, _, _, _, _, _, _, _, _, saved, lookup, formed, ran, by rw [this] at check; exact check,
      auth, sent⟩
  · contradiction

end Hydra.Controller.DurableQueue.PostgresAdmission.Identity
