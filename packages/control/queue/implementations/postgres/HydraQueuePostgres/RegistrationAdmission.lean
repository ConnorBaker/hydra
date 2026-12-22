module

public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.RegistrationPage
public import HydraQueuePostgres.Enrollment
public import HydraAdmissionPostgres.GrantProposalJournal
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.Cursor

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Lean (Json fromJson? toJson FromJson ToJson)

local notation "Scope" => PostgresRegistration.Cursor.Scope
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Retain this information independently of the grant proposal. An
identical call can be offered for a different registration. -/
public structure Expected where
  /-- Original run or selected intent. -/
  entry : PostgresEnrollment.Entry
  /-- Original placement identifier. -/
  id : String
  /-- Worker named by that placement. -/
  worker : String
  deriving DecidableEq

/-- The authorized roster must include the resumed jobset, even when
this pass reads a different source. -/
public def Expected.served (s : Scope) (expected : Expected) : Bool :=
  match expected.entry with
  | .evaluation scope .. => s.scopes.any (·.toUTF8 == scope)
  | .realization _ => true

/-- The source reader must check both original histories at the point
of the observation. Selection checks also require the exact key interval. -/
public def atKey (read : String → IO String) (call : Call) : String → IO String :=
  if isEvaluationRequest call.key.request then read
  else PostgresRealizationRegistration.inRange read firstRealization lastRealization

/-- One immutable expectation function applies to fresh offers and pending
calls, before preparation and immediately before the underlying grant. -/
public def port (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (expected : Call → Option Expected) : RegistrationAdmission.Port where
  page := PostgresRegistration.Cursor.page tx s read limit
  check := fun call => do
    let some item := expected call | return false
    unless item.served s do return false
    PostgresEnrollment.check (atKey read call) s.binding s.limits item.entry item.id item.worker call s.allocation

private def scopedCommand (s : Scope) (retained install readOnly : Bool) (sql : String) : Except String String := do
  let guard ← PostgresCursor.guardScope s.cursor
  let lockClause := if install then " FOR UPDATE OF c" else if readOnly then "" else " FOR SHARE OF c"
  return s!"DO $roster$ BEGIN
    PERFORM FROM {table}.registration_cursor c, {table}.pool p WHERE {guard}{lockClause};
    IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed scheduler authorization'; END IF;
  END $roster$;
  DO $mode$ BEGIN
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = '{table}.registration_cursor'::regclass AND attname = 'source_bound' AND NOT attisdropped)
        AND current_setting('hydra.registration_origin', true) IS DISTINCT FROM '{Sql.encodeBlob s.key}' THEN
      RAISE EXCEPTION 'protected registration source required';
    END IF;
    IF (to_regclass('{table}.proposal_enrollment') IS NOT NULL) <> {if retained then "TRUE" else "FALSE"} THEN
      RAISE EXCEPTION 'wrong scheduler enrollment mode';
    END IF;
  END $mode$; {sql}"

/-- A scheduler with externally supplied expectations can use only a
ledger that has not switched to retained enrollment. -/
public def command (s : Scope) (sql : String) (readOnly : Bool := false) : Except String String :=
  scopedCommand s false false readOnly sql

/-- Guard a ledger transaction. Read-only observations omit `FOR SHARE` so
they remain compatible with PostgreSQL `BEGIN ... READ ONLY`. -/
public def ledger (tx : Tx) (s : Scope) : Tx := fun sql ro => do
  tx (← IO.ofExcept (command s sql ro)) ro

/-- One journal per exact roster and source authorization. This name
must fit the caller journal's 16384-byte descriptor bound. -/
public def journalName (s : Scope) : String :=
  "registration-admission-v1/" ++ (Lean.toJson s.identity).compress

/-- Install the caller scope explicitly, after provisioning the registration
cursor. Recovery never creates a new journal for a missing roster. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  discard <| PostgresGrantProposalJournal.openWith (ledger tx s) (journalName s)

private def runPort (tx guarded : Tx) (s : Scope) (limit : Nat) (service : RegistrationAdmission.Port)
    (id : String) (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit := do
  unless 0 < limit && limit ≤ 256 && !id.trimAscii.isEmpty do
    throw (IO.userError "invalid registration page size or observation identifier")
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (journalName s)
  let store ← ResourceReservedPostgres.reopen guarded s.pool s.limits s.pin.identity
  RegistrationAdmission.runOnce service journal store id planner observe

/-- Run one pass against the previously provisioned ordinary pool, caller
and cursor. Supply independent original expectations covering pending
proposals as well as new work. Authentication of the registry reader and
stability of its separate history through application remain external. -/
public def runOnce (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (expected : Call → Option Expected) (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit :=
  runPort tx (ledger tx s) s limit (port tx s read limit expected) id planner observe

namespace Enrollment

private inductive Original where
  | evaluation (scope request binding : String) (invocation number : UInt64)
  | realization (invocation number : UInt64) (name : List String)
      (selection : String) (ordinal : Nat) (evidence : String)
  deriving FromJson, ToJson

private structure Record where
  scope : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  descriptor : String
  placement : String
  worker : String
  original : Original
  deriving FromJson, ToJson

/-- Store the original registration, placement and exact first grant in
the immutable scope. Arbitrary registration bytes use hexadecimal. -/
public def encode (s : Scope) (call : Call) (item : Expected) : String :=
  let original : Original := match item.entry with
    | .evaluation scope request binding attempt =>
      .evaluation (Sql.encodeBlob scope) (Sql.encodeBlob request) (Sql.encodeBlob binding)
        attempt.invocation attempt.number
    | .realization i => .realization i.origin.attempt.invocation i.origin.attempt.number
        i.origin.name i.origin.selection i.ordinal (Sql.encodeBlob i.evidence)
  let row : Record := ⟨Sql.encodeBlob s.key, call.key.request, call.key.generation,
    call.operation, call.request.claimant, call.request.descriptor, item.id, item.worker, original⟩
  (toJson row).compress

/-- Decode only a canonical row for this exact caller, proposal and scope. -/
public def decode (s : Scope) (call : Call) (text : String) : Except String Expected := do
  let row : Record ← PostgresSql.parseJsonAs text
  let hex := PostgresSql.decodeHex "invalid registration evidence"
  let entry ← match row.original with
    | .evaluation scope request binding invocation number =>
      pure (PostgresEnrollment.Entry.evaluation (← hex scope) (← hex request) (← hex binding) ⟨invocation, number⟩)
    | .realization invocation number name selection ordinal evidence =>
      pure (PostgresEnrollment.Entry.realization ⟨⟨⟨invocation, number⟩, name, selection⟩, ordinal, ← hex evidence⟩)
  let item : Expected := ⟨entry, row.placement, row.worker⟩
  unless call.request.expected.isNone && encode s call item == text do throw "mismatched proposal enrollment"
  return item

/-- Re-encode an immutable enrollment evidence record from `oldScope` to
`newScope` during a fenced group expansion, preserving exact canonical field
order and verifying the source scope key. -/
public def reencodeScope (oldScope newScope : Scope) (text : String) : Except String String := do
  let row : Record ← PostgresSql.parseJsonAs text
  unless row.scope == Sql.encodeBlob oldScope.key do
    if row.scope == Sql.encodeBlob newScope.key then return text
    throw "mismatched source scope in proposal enrollment"
  return (toJson {row with scope := Sql.encodeBlob newScope.key}).compress

private def name (s : Scope) := PostgresSql.sqlUtf8Bytes (journalName s)
private def locked (s : Scope) :=
  s!"DO $scope$ BEGIN PERFORM FROM hydra_grant_proposals.scopes WHERE name = {name s} FOR UPDATE;
     IF NOT FOUND THEN RAISE EXCEPTION 'missing caller scope'; END IF; END $scope$;"
private def caller (s : Scope) := s!"(SELECT id FROM hydra_grant_proposals.scopes WHERE name = {name s})"
private def address (s : Scope) (call : Call) :=
  s!"(scope, request_id, generation, operation) = ({caller s}, {call.key.request}, {call.key.generation}, {call.operation})"

/-- Install on an empty caller after provisioning the roster and journal.
An existing preparation cannot be assigned a new interpretation. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  let sql := s!"{locked s}
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE scope = {caller s}) THEN
        RAISE EXCEPTION 'migrate existing caller proposals before enrollment'; END IF;
    END $fresh$;
    CREATE TABLE {table}.proposal_enrollment (
      scope bigint NOT NULL REFERENCES hydra_grant_proposals.scopes(id),
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      evidence bytea NOT NULL, PRIMARY KEY(scope, request_id, generation, operation));
    CREATE FUNCTION {table}.retain_enrollment() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable proposal enrollment'; END $keep$;
    CREATE TRIGGER retain_enrollment BEFORE UPDATE OR DELETE OR TRUNCATE
      ON {table}.proposal_enrollment FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_enrollment();
    SELECT 'installed'"
  PostgresSql.checkReply (fun q ro => do tx (← IO.ofExcept (scopedCommand s false true false q)) ro)
    sql "installed" "unconfirmed enrollment installation"

/-- Require retained enrollment on each transaction under the same scope guard.
Read-only observations omit `FOR SHARE` for `BEGIN ... READ ONLY` compatibility. -/
public def ledger (tx : Tx) (s : Scope) : Tx := fun sql ro => do
  tx (← IO.ofExcept (scopedCommand s true false ro sql)) ro

/-- Compare against the original evidence at one address. Use a separate
statement after taking the caller lock to see concurrent commits. -/
public def insert (s : Scope) (call : Call) (item : Expected) : Except String String := do
  let text := encode s call item
  unless (decode s call text).toOption = some item do throw "unrepresentable proposal enrollment"
  let evidence := PostgresSql.sqlUtf8Bytes text
  return s!"{locked s}
    INSERT INTO {table}.proposal_enrollment (scope, request_id, generation, operation, evidence)
      SELECT {caller s}, {call.key.request}, {call.key.generation}, {call.operation}, {evidence}
      WHERE NOT EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE {address s call})
      ON CONFLICT DO NOTHING;
    SELECT CASE WHEN evidence = {evidence} THEN 'retained' ELSE 'conflict' END
      FROM {table}.proposal_enrollment WHERE {address s call}"

/-- The enrollment principal supplies the original expectation independently
of the current reader. A lost reply permits exact replay, never replacement. -/
public def retain (tx : Tx) (s : Scope) (read : String → IO String)
    (call : Call) (item : Expected) : IO Unit := do
  let sql ← IO.ofExcept (insert s call item)
  unless ← (PostgresAdmission.port tx s read 1 (fun _ => some item)).check call do
    throw (IO.userError "unauthorized proposal enrollment")
  let reply ← ledger tx s sql false
  unless reply == "retained" do throw (IO.userError "conflicting or missing proposal enrollment")

/-- Read the retained entry before consulting any current source.
A missing caller is an error. A missing expectation gives no permission. -/
public def statement (s : Scope) (call : Call) : String :=
  s!"SELECT coalesce((SELECT encode(evidence,'hex') FROM {table}.proposal_enrollment
      WHERE {address s call}), 'absent')
    FROM hydra_grant_proposals.scopes WHERE name = {name s}"

private def parse (s : Scope) (call : Call) (reply : String) : Except String (Option Expected) := do
  if reply == "absent" then return none
  return some (← decode s call (← PostgresSql.decodeHexUtf8 "missing enrollment response" reply))

/-- Recovery never inserts an expectation. -/
public def recover (tx : Tx) (s : Scope) (call : Call) : IO (Option Expected) := do
  IO.ofExcept (parse s call (← ledger tx s (statement s call) true))

/-- Both pre-preparation and post-reservation checks use immutable ledger
evidence, including when the proposal predates the current page. -/
public def port (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat) :
    RegistrationAdmission.Port where
  page := PostgresRegistration.Cursor.page tx s read limit
  check := fun call => do
    let item ← recover tx s call
    (PostgresAdmission.port tx s read limit (fun _ => item)).check call

/-- Reopen the ordinary scheduler with durable original expectations. -/
public def runOnce (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (id : String) (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit :=
  runPort tx (ledger tx s) s limit (port tx s read limit) id planner observe

end Enrollment

namespace Identity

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

private def blob (text : String) (size : Nat) : Except String String :=
  PostgresSql.sqlBytes <$> PostgresSql.decodeHexExact "invalid registration identity" text (some size)

private def triple (c : Config) : Except String String := do
  unless c.pin.domain == table && c.origin.evaluation != c.origin.realization do
    throw "wrong ledger or duplicate registration role"
  return s!"({← blob c.origin.evaluation 32}, {← blob c.origin.realization 32}, {← blob c.pin.identity 16})"

private def intervalFor (c : Config) : String :=
  let expected := c.allocation.elim "NULL" (fun a => PostgresSql.sqlBytes a.binding)
  s!"PERFORM hydra_jobset_run_registry.check_allocation({expected});
  PERFORM FROM hydra_realization_registration.allocator
    WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization};
  IF NOT FOUND THEN RAISE EXCEPTION 'wrong registration interval'; END IF;"

/-- Pin two initialized unused registries on a dedicated source writer
to one named ledger. No read or recovery path installs a pin. -/
public def provisionSource (tx : Tx) (c : Config) : IO Unit := do
  let values ← IO.ofExcept (triple c)
  c.pin.verify
  PostgresSql.checkReply tx s!"DO $install$ BEGIN
    PERFORM pg_advisory_xact_lock(hashtext('hydra_jobset_run_registry.schema'));
    PERFORM pg_advisory_xact_lock(hashtext('hydra_realization_registration.schema'));
    LOCK TABLE hydra_jobset_run_registry.runs, hydra_realization_registration.allocator, hydra_realization_registration.bindings IN SHARE MODE;
    {intervalFor c}
    IF EXISTS (SELECT FROM hydra_jobset_run_registry.runs) OR EXISTS (SELECT FROM hydra_jobset_run_registry.invocations WHERE is_called OR last_value <> 1)
        OR EXISTS (SELECT FROM hydra_realization_registration.bindings) OR EXISTS (SELECT FROM hydra_realization_registration.allocator WHERE next_request IS DISTINCT FROM first_request) THEN
      RAISE EXCEPTION 'used registration source requires migration';
    END IF;
    CREATE TABLE hydra_jobset_run_registry.queue_origin (
      singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
      evaluation bytea NOT NULL CHECK (octet_length(evaluation) = 32), realization bytea NOT NULL CHECK (octet_length(realization) = 32),
      ledger bytea NOT NULL CHECK (octet_length(ledger) = 16), CHECK (evaluation <> realization));
    INSERT INTO hydra_jobset_run_registry.queue_origin(evaluation, realization, ledger) VALUES {values};
  END $install$; SELECT 'installed'" "installed" "unconfirmed source installation"

/-- Include the ordered pair, direct ledger pin and allocation policy
even when the requested row or bounded suffix is absent. -/
public def command (c : Config) (sql : String) : Except String String := do
  return s!"DO $source$ BEGIN
    {intervalFor c}
    PERFORM FROM hydra_jobset_run_registry.queue_origin WHERE singleton AND (evaluation, realization, ledger) = {← triple c};
    IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed registration source'; END IF;
  END $source$; {sql}"

/-- One read transaction on the source, independent of the ledger. -/
public def read (tx : Tx) (c : Config) (sql : String) : IO String := do
  tx (← IO.ofExcept (command c sql)) true

/-- Guard a source transaction using `command c`. -/
public abbrev sourceTx (source : Tx) (c : Config) : Tx := fun sql ro => do
  source (← IO.ofExcept (command c sql)) ro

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

/-- Source-bound ledger transaction for `c` without an enrollment lock. -/
public abbrev scopedLedger (source writer : Tx) (c : Config) (mode : Mode := .ordinary) : Tx :=
  ledger writer (scope source writer c mode)

/-- Source-bound and enrollment-guarded ledger transaction for `c`. -/
public abbrev enrolledLedger (source writer : Tx) (c : Config) : Tx :=
  let s := scope source writer c
  Enrollment.ledger (ledger writer s) s

private def freshLedger (writer : Tx) (mode : Mode) : Tx :=
  let wrong := match mode with
    | .ordinary => s!"to_regclass('{table}.launches') IS NOT NULL"
    | .managedWarm => s!"to_regclass('{table}.launches') IS NULL OR to_regclass('{table}.warm_fleet') IS NULL"
    | .managed => "TRUE"
  fun sql _ => writer s!"
  DO $fresh$ BEGIN
    PERFORM pg_advisory_xact_lock(hashtext('hydra_grant_proposals.schema'));
    LOCK TABLE {table}.recoverable_requests, {table}.slot_grants IN SHARE MODE;
    IF EXISTS (SELECT FROM {table}.recoverable_requests) OR EXISTS (SELECT FROM {table}.slot_grants) OR {wrong} THEN
      RAISE EXCEPTION 'expected an unused named ledger of the configured mode';
    END IF;
    IF to_regclass('hydra_grant_proposals.calls') IS NOT NULL THEN
      LOCK TABLE hydra_grant_proposals.calls IN SHARE MODE;
      IF EXISTS (SELECT FROM hydra_grant_proposals.calls) THEN RAISE EXCEPTION 'existing caller proposals require migration'; END IF;
    END IF;
  END $fresh$; {sql};
  ALTER TABLE {table}.registration_cursor ADD COLUMN source_bound boolean NOT NULL DEFAULT true UNIQUE CHECK (source_bound)" false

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
public def retainUsing (mode : Mode) (source writer : Tx) (c : Config) (call : Call) (item : Expected) : IO Unit :=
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
public def observeEnrollment (source writer : Tx) (c : Config) (mode : Mode) (call : Call) : IO (Option Expected) :=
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

end Identity

namespace Enrollment

open NamedEvaluationMaterialization
open RealizationHandoff (SelectedIntent)

local notation "Input" => PlacementSet.Discovery.Input

private def value (s : Scope) (row : Input) : Except String String := do
  let item : Expected := ⟨.realization row.intent, row.id, row.worker⟩
  let text := encode s row.call item
  unless (← decode s row.call text) = item do throw "unrepresentable placement enrollment"
  return s!"({row.call.operation}::numeric, {PostgresSql.sqlUtf8Bytes text})"

private def locks (s : Scope) := s!"{locked s}
  DO $locks$ BEGIN
    PERFORM FROM {table}.pool WHERE singleton FOR UPDATE; IF NOT FOUND THEN RAISE EXCEPTION 'missing managed pool'; END IF;
    PERFORM FROM hydra_realization_registration.allocator WHERE singleton FOR UPDATE; IF NOT FOUND THEN RAISE EXCEPTION 'missing realization allocator'; END IF;
  END $locks$;"

private def parent (item : SelectedIntent) : String :=
  let a := item.origin.attempt; s!"invocation = {a.invocation} AND attempt = {a.number}"

private def child (item : SelectedIntent) (key : Key) : String :=
  let name := PostgresSql.sqlUtf8Bytes (Lean.toJson item.origin.name).compress
  s!"request_id = {key.request} AND {parent item} AND name = {name}
      AND selection = {PostgresSql.sqlUtf8Bytes item.origin.selection} AND ordinal = '{item.ordinal}' AND evidence = {PostgresSql.sqlBytes item.evidence}"

private def registered (item : SelectedIntent) (key : Key) : String :=
  s!"DO $child$ BEGIN
    PERFORM FROM hydra_realization_registration.bindings WHERE {child item key} FOR SHARE;
    IF NOT FOUND OR (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {parent item}) <> 1 THEN
      RAISE EXCEPTION 'missing or ambiguous selected child'; END IF;
  END $child$;"

private def groupStatement (s : Scope) (r : Rule) (item : SelectedIntent) (key : Key)
    (rows : Fin r.placements.size → Input) : Except String String := do
  let values := String.intercalate "," (← (Array.ofFn rows).mapM (value s)).toList
  let claimants := String.intercalate "," (((r.placements.map (·.claimant)).qsort (· < ·)).map toString).toList
  let address := PostgresSql.parentKey key
  let here := s!"scope = {caller s} AND {address}"
  let enrolled := s!"{table}.proposal_enrollment"
  return s!"{locks s} {registered item key}
    DO $enroll$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.warm_fleet f JOIN {table}.pool p USING (singleton, lineage, binding)
          WHERE {PostgresSql.warmClaimantsMatch table claimants}) THEN RAISE EXCEPTION 'changed managed claimant set'; END IF;
      IF NOT EXISTS (SELECT FROM {enrolled} WHERE {here}) THEN
        IF EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE {here}) OR EXISTS (SELECT FROM {table}.recoverable_requests WHERE {address}) THEN
          RAISE EXCEPTION 'late placement enrollment'; END IF;
        INSERT INTO {enrolled} (scope, request_id, generation, operation, evidence)
          SELECT {caller s}, {key.request}, {key.generation}, operation, evidence FROM (VALUES {values}) AS original(operation, evidence);
      END IF;
    END $enroll$;
    DO $verify$ BEGIN
      IF EXISTS (SELECT FROM (VALUES {values}) AS original(operation, evidence)
          FULL JOIN (SELECT operation, evidence FROM {enrolled} WHERE {here}) saved USING (operation)
          WHERE original.evidence IS DISTINCT FROM saved.evidence) THEN
        RAISE EXCEPTION 'incomplete or conflicting placement enrollment'; END IF;
    END $verify$; SELECT 'retained'"

/-- Observe one existing child through the pinned registry, then compare
the same bytes again in the enrollment transaction. Exact replay can
confirm the group after settlement. It never adds missing alternatives
to a partial set. The single-claimant admission policy is not applicable. -/
public def retainRegistered (tx : Tx) (c : Identity.Config) (r : Rule)
    (expected : SelectedIntent) (key : Key) : IO (Fin r.placements.size → Input) := do
  unless c.scopes.isEmpty && c.policy.isNone do throw (IO.userError "expected a dedicated managed destination")
  let some (.realization saved) ← PostgresEnrollment.lookup (Identity.read tx c) key
    | throw (IO.userError "missing selected registration")
  let d ← IO.ofExcept (PlacementSet.discover r c.limits expected saved)
  let rows ← IO.ofExcept (d.inputs key)
  let s := Identity.scope tx tx c .managedWarm
  let sql ← IO.ofExcept (groupStatement s r saved key rows >>= Identity.command c)
  unless (← ledger (Identity.ledger tx s) s sql false) = "retained" do
    throw (IO.userError "unconfirmed placement enrollment")
  return rows

end Enrollment
end Hydra.Controller.DurableQueue.PostgresAdmission
