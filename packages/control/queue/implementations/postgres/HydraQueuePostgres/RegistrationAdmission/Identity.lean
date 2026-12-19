module

public import HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraRegistry.JobsetRunRegistry.Allocation
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.Enrollment
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueuePostgres.Cursor
import HydraCompletionPostgres.ResourceReserved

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

private structure Context where
  source : Tx
  writer : Tx
  config : Config

private abbrev IdentityM := ReaderT Context IO

private def withScope (mode : Mode := .ordinary) (k : Scope → Tx → IO α) : IdentityM α := do
  let ctx ← ReaderT.read
  let s := scope ctx.source ctx.writer ctx.config mode
  k s (ledger ctx.writer s)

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
  (withScope mode fun s tx => PostgresAdmission.provision tx s).run ⟨source, writer, c⟩

/-- Enable retained expectations for this empty caller. -/
public def provisionEnrollment (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : IO Unit :=
  (withScope mode fun s tx => Enrollment.provision tx s).run ⟨source, writer, c⟩

/-- Check the original entry through the pinned reader before enrollment. -/
public def retainUsing (mode : Mode) (source writer : Tx) (c : Config) (call : Call)
    (item : Expected) : IO Unit :=
  (withScope mode fun s tx => Enrollment.retain tx s (read source c) call item).run ⟨source, writer, c⟩

/-- The ordinary source-bound enrollment interface. -/
public def retain (source writer : Tx) (c : Config) (call : Call) (item : Expected) : IO Unit :=
  retainUsing .ordinary source writer c call item

/-- Recover an expectation on this exact source-bound ledger. -/
public def recover (source writer : Tx) (c : Config) (call : Call) : IO (Option Expected) :=
  (withScope .ordinary fun s tx => Enrollment.recover tx s call).run ⟨source, writer, c⟩

/-- Recover the exact retained expectation and compare that same value at
the protected registration source and ledger. Return the accepted binding
for read-side interpretation instead of making a second lookup. -/
public def checkedEnrollment (source writer : Tx) (c : Config) (call : Call) : IO (Option Expected) := do
  let s := scope source writer c
  let item ← Enrollment.recover (ledger writer s) s call
  unless ← (PostgresAdmission.port (ledger writer s) s (read source c) 1 (fun _ => item)).check call do
    return none
  return item

/-- Observe an immutable expectation without taking the admission lock.
Check both source and ledger and pin the exact cursor and mode in the read.
Never install, migrate or consume an enrollment during this observation. -/
public def observeEnrollment (source writer : Tx) (c : Config) (mode : Mode) (call : Call) :
    IO (Option Expected) :=
  (withScope mode fun s tx => do
    s.binding.verify
    let reply ← tx (Enrollment.statement s call) true
    IO.ofExcept (Enrollment.parse s call reply)).run ⟨source, writer, c⟩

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
  (withScope .ordinary fun s tx =>
    Enrollment.runOnce tx s (read source c) limit id planner observePass).run ⟨source, writer, c⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.Identity
