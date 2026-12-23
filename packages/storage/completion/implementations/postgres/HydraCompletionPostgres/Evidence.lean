module

public import HydraAuthority.GrantProposal
public import HydraCompletionPostgres.Launch
public import HydraCompletionPostgres.Publication
public import HydraCompletionApi.ReservedEvidence
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Reserved
import HydraCompletionSql.Codec
import Lean.Data.Json

/-! A separate PostgreSQL reservation pool for evidence-bearing decisions.
Standalone pools rely on caller-supplied settlement. Managed pools
couple the launch permission and its settlement guard to this history.
Neither mode can adopt a status-only grant. -/

namespace Hydra.Completion.Postgres.Evidence

open Hydra.Agent.RecoveryPostgres
open Hydra.Sql.Postgres (Transaction)

private def scope : RecoverableNamespace := .reservedEvidence
private def table := scope.sqlName

private structure Adapter where
  lineage : LedgerLineage
  execute : Transaction

private opaque representation : Σ carrier : Type, Adapter ≃ carrier := ⟨Adapter, Equiv.refl _⟩

/-- One pinned evidence authority. Its secondary journals use the same
transaction checks as its reservation and completion operations. -/
public def Pool := representation.1

private def Pool.adapter (pool : Pool) : Adapter := representation.2.symm pool

private def resolve (table : String) (execute : Transaction) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (decision : Evidenced.Decision ByteArray) :
    IO Authorized.ResolveResult := do
  let reference ← match decision with
    | .succeeded bytes => do
      if bytes.size > 16384 then throw (IO.userError "PostgreSQL success reference exceeds 16384 bytes")
      pure s!"decode('{Sql.encodeBlob bytes}', 'hex')"
    | .failed | .cancelled => pure "NULL"
  Sql.parseAuthorizedResolveResult (← execute s!"
    SELECT {table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName decision.status}', {reference})" false)

public def read (table : String) (execute : Transaction) (key : Key) : IO (Evidenced.Observation ByteArray) := do
  let answer ← execute s!"
    SELECT COALESCE((
      SELECT CASE WHEN state = 'succeeded' THEN state || ':' || encode(success_reference, 'hex')
        ELSE state END FROM {table}.recoverable_requests WHERE {keyPredicate key}
    ), 'unknown')" true
  Sql.parseEvidencedObservation "invalid evidenced PostgreSQL observation"
    "invalid PostgreSQL success reference" answer

/-- Current assignment, slot and exact terminal reference on this authority.
The caller authenticates the claimant, validates success evidence and
supplies independent physical settlement evidence before releasing a slot. -/
public def Pool.store (pool : Pool) : ReservedEvidenceStore UInt64 UInt64 String ByteArray :=
  let execute := pool.adapter.execute
  {
    lineage := some pool.adapter.lineage
    reserve := reserveRecoverable scope execute
    grant := ReservedPostgres.grant table execute
    lookupGrantReceipt := ReservedPostgres.lookupGrantReceipt table execute
    dispatch := ReservedPostgres.dispatch scope execute
    discover := ReservedPostgres.discover scope execute
    authority := ReservedPostgres.authority table execute
    resolve := resolve table execute
    read := read table execute
    release := ReservedPostgres.release table execute
    held := ReservedPostgres.held table execute
  }

private inductive Settlement where
  | standalone
  | managed

-- Existing names are exact UTF-8 bytes. A leading FF cannot occur in
-- that encoding, even for names containing NUL. Pin the mode in the
-- original immutable key so an old standalone opener also rejects it.
private def Settlement.encode (mode : Settlement) (name : String) : IO String := do
  let encoded ← Sql.encodeDispatchDescriptor name
  return match mode with
    | .standalone => encoded
    | .managed => "ff" ++ encoded

-- Require the original journal and an enabled guard even for a cached
-- client. Reopening a partially restored pool cannot mint new permissions.
private def Settlement.check : Settlement → String
  | .standalone => ""
  | .managed => s!" AND to_regclass('{table}.launches') IS NOT NULL
    AND to_regprocedure('{table}.claim_launch(numeric,numeric,numeric,numeric,text,bytea,bytea,bytea)') IS NOT NULL
    AND current_setting('session_replication_role') <> 'replica'
    AND EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
      WHERE tgrelid = '{table}.slot_grants'::regclass AND tgname = 'require_launch_settlement'
        AND tgfoid = to_regprocedure('{table}.require_launch_settlement()') AND tgenabled IN ('O', 'A'))"

private def Settlement.binding (mode : Settlement) (encoded : String) (slots : UInt64)
    (route provider : String) : String :=
  s!"singleton AND name = decode('{encoded}', 'hex') AND slots = {slots}
    AND route_scope IS NOT DISTINCT FROM {route} AND route_authority IS NOT DISTINCT FROM {provider}{mode.check}"

private def modeBinding (mode : Settlement) (authority : LaunchAuthority) (name : String)
    (slots : UInt64) : IO (String × String) := do
  let encoded ← mode.encode name
  let (route, provider) ← modeLiterals authority.mode
  return (encoded, mode.binding encoded slots route provider)

private def pinned (authority : LaunchAuthority) (binding identity : String) : Transaction :=
  fun sql _ => authority.transaction s!"
    DO $pin$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.slot_pool WHERE {binding} AND uuid_send(lineage) = decode('{identity}', 'hex')) THEN
        RAISE EXCEPTION 'PostgreSQL evidenced ledger changed';
      END IF;
    END $pin$;
    {sql}" false

private def provisionPool (mode : Settlement) (authority : LaunchAuthority)
    (name : String) (slots : UInt64) : IO Pool := do
  let (encoded, binding) ← modeBinding mode authority name slots
  let launches := match mode with
    | .standalone => ""
    | .managed => s!"EXECUTE $managed${Hydra.Agent.RecoveryPostgres.schema .evidenced}$managed$;"
  let (route, provider) ← modeLiterals authority.mode
  -- Capture freshness under the schema lock before issuing any DDL. A
  -- partial restore must not rebind existing grants to a new authority.
  let provision := s!"DO $provision$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.schema'));
      IF to_regnamespace('{table}') IS NOT NULL AND (
        to_regclass('{table}.recoverable_requests') IS NULL OR to_regclass('{table}.recoverable_grants') IS NULL OR
        to_regclass('{table}.slot_pool') IS NULL OR to_regclass('{table}.slot_grants') IS NULL
      ) THEN RAISE EXCEPTION 'incomplete PostgreSQL evidenced pool'; END IF;
      PERFORM set_config('hydra.new_evidence_pool', (to_regnamespace('{table}') IS NULL)::text, true);
    END $provision$;"
  let configure := s!"DO $configure$ BEGIN
      IF current_setting('hydra.new_evidence_pool')::boolean THEN
        ALTER TABLE {table}.slot_pool ADD COLUMN lineage uuid NOT NULL DEFAULT gen_random_uuid(),
          ADD COLUMN route_scope text, ADD COLUMN route_authority text;
        INSERT INTO {table}.slot_pool (singleton, name, slots, route_scope, route_authority)
        VALUES (true, decode('{encoded}', 'hex'), {slots}, {route}, {provider});
        {launches}
        CREATE TABLE {table}.publication_policy (singleton boolean PRIMARY KEY CHECK (singleton), binding bytea);
        INSERT INTO {table}.publication_policy VALUES (true, NULL);
        CREATE TABLE {table}.publications (
          request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
          native_result bytea NOT NULL CHECK (octet_length(native_result) BETWEEN 1 AND 16384),
          retention_reference bytea NOT NULL CHECK (octet_length(retention_reference) BETWEEN 1 AND 16384),
          PRIMARY KEY (request_id, generation),
          FOREIGN KEY (request_id, generation) REFERENCES {table}.recoverable_requests (request_id, generation));
      END IF;
    END $configure$;
    SELECT encode(uuid_send(lineage), 'hex') FROM {table}.slot_pool WHERE {binding}"
  let identity ← authority.transaction
    (provision ++ recoverableSchema scope ++ ReservedPostgres.schema table ++ configure) false
  requireHexIdentity "PostgreSQL evidenced pool has a different pool or routing authority" identity
  let execute := pinned authority binding identity
  return representation.2 ⟨⟨table, identity, discard (execute "SELECT 1" true)⟩, execute⟩

private opaque publicationRepresentation : Σ carrier : Type, Pool ≃ carrier := ⟨Pool, Equiv.refl _⟩

/-- Separate capability for binding a destination policy and reading or
committing native publication checkpoints on this pinned history.
Provision this only to the verified publication adapter. A caller
holding only `Pool` or `ManagedPool` cannot obtain this capability. -/
public def PublicationAuthority := publicationRepresentation.1

private def PublicationAuthority.pool (authority : PublicationAuthority) : Pool :=
  publicationRepresentation.2.symm authority

/-- Provision the immutable pool binding and return its identity in the
same transaction. Every subsequent operation requires a writable primary
and checks that binding and identity inside the selected transaction.
A fixed client must still exclude divergent writable copies of the history.
An explicitly routed client also checks its selected writer epoch. -/
public def openPool (authority : LaunchAuthority) (name : String) (slots : UInt64) :
    IO (Pool × PublicationAuthority) := do
  let pool ← provisionPool .standalone authority name slots
  return (pool, publicationRepresentation.2 pool)

private opaque managedRepresentation : Σ carrier : Type, Pool ≃ carrier := ⟨Pool, Equiv.refl _⟩

/-- One evidenced reservation authority with managed physical settlement.
A standalone pool cannot supply this capability. -/
public def ManagedPool := managedRepresentation.1

/-- Provision the journal and settlement guard only on a new history.
A reopen requires the same mode, route, pool and quota. -/
public def openManagedPool (authority : LaunchAuthority) (name : String) (slots : UInt64) :
    IO (ManagedPool × PublicationAuthority) := do
  let pool ← provisionPool .managed authority name slots
  return (managedRepresentation.2 pool, publicationRepresentation.2 pool)

/-- The same pinned pool for grants and exact terminal decisions. -/
public def ManagedPool.pool (managed : ManagedPool) : Pool := managedRepresentation.2.symm managed

/-- The worker is trusted to attest actual whole-occurrence quiescence.
The database checks the identity and rejects release without that retained
attestation or an unused permission closed against future claims. -/
public def ManagedPool.journal (managed : ManagedPool) : Hydra.Agent.Recovery.Journal UInt64 UInt64 String :=
  let adapter := managed.pool.adapter
  launchJournal .evidenced adapter.execute (some adapter.lineage)

/-- Observe a pending, held, unretired claim on this history before
entering the independent local execution gate. -/
public def ManagedPool.readLaunchable (managed : ManagedPool) (key : Key)
    (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) :
    IO (Option Hydra.Agent.Recovery.ManagedPermission) :=
  readLaunchableIn .evidenced managed.pool.adapter.execute key dispatch "true"

/-- The gateway creates this route token once, in its policy transaction.
Workers may start earlier, but cannot accept a scoped command until that
transaction commits on the same managed reservation history. -/
public def ManagedPool.readActivation (managed : ManagedPool) : IO String := do
  let adapter := managed.pool.adapter
  let token ← adapter.execute s!"
    SELECT encode(identity, 'hex') FROM {table}.worker_scope
    WHERE singleton AND uuid_send(lineage) = decode('{adapter.lineage.identity}', 'hex')" true
  unless token.length == 64 && (Sql.decodeBlob token).isSome do
    throw (IO.userError "missing or invalid PostgreSQL evidenced worker scope")
  return token

/-- Observations available to a detached executor. Each operation checks the
original managed authority inside its own transaction without provisioning. -/
public structure Detached where
  /-- Check the configured service before binding a local execution directory. -/
  verify : IO Unit
  /-- A retained occurrence, even after retirement or resolution. -/
  readClaim : Key → GrantRecovery.Dispatch UInt64 UInt64 String →
    IO (Option Hydra.Agent.Recovery.ManagedPermission)
  /-- Only a current, pending and held claim, before local admission. -/
  readLaunchable : Key → GrantRecovery.Dispatch UInt64 UInt64 String →
    IO (Option Hydra.Agent.Recovery.ManagedPermission)

private def managedTransaction (authority : LaunchAuthority) (name : String) (slots : UInt64)
    (identity : String) : IO Transaction := do
  requireHexIdentity "invalid PostgreSQL evidenced ledger binding" identity
  let (_, binding) ← modeBinding .managed authority name slots
  return pinned authority binding identity

/-- Recover only the specified managed history. No installation, repair or
discovery of a different lineage is allowed on this path. -/
public def reopenManagedPool (authority : LaunchAuthority) (name : String) (slots : UInt64)
    (identity : String) : IO ManagedPool := do
  let execute ← managedTransaction authority name slots identity
  let lineage : LedgerLineage := ⟨table, identity, discard (execute "SELECT 1" true)⟩
  lineage.verify
  return managedRepresentation.2 (representation.2 ⟨lineage, execute⟩)

/-- Use the worker's original lineage. Never discover or adopt a new identity
from the selected writer. A fixed writer still requires exclusive history. -/
public def detached (authority : LaunchAuthority) (name : String) (slots : UInt64)
    (domain identity : String) : IO Detached := do
  unless domain == table do throw (IO.userError "invalid PostgreSQL evidenced ledger binding")
  let execute ← managedTransaction authority name slots identity
  return {
    verify := discard (execute "SELECT 1" true)
    readClaim := fun key dispatch => readManaged .evidenced execute key dispatch
    readLaunchable := fun key dispatch => readLaunchableIn .evidenced execute key dispatch "true" }

open Hydra.Completion.Postgres.Publication (Target Link)

private def policyBytes (destination : String) : String :=
  s!"decode('{Sql.encodeBlob destination.toUTF8}', 'hex')"

private def checkPolicy (destination : String) : String := s!"DO $policy$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.publication_policy
          WHERE singleton AND binding = {policyBytes destination}) THEN
        RAISE EXCEPTION 'PostgreSQL native publication destination policy changed';
      END IF;
    END $policy$;"

/-- Bind the destination once. Only a fresh pool provisions the unbound
singleton and empty journal. Existing initialized journals reopen unchanged.
An older pool without these tables is indistinguishable from a partial
restore and can still serve completion, but cannot open publication. -/
public def PublicationAuthority.openPublication (authority : PublicationAuthority) (destination : String) :
    IO LedgerLineage := do
  let pool := authority.pool
  discard <| pool.adapter.execute s!"
    SELECT pg_advisory_xact_lock(hashtext('{table}.publications'));
    UPDATE {table}.publication_policy SET binding = {policyBytes destination}
      WHERE singleton AND binding IS NULL AND NOT EXISTS (SELECT 1 FROM {table}.publications);
    {checkPolicy destination}" false
  return pool.adapter.lineage

private def Pool.terminal (pool : Pool) (target : Target) : IO String := do
  let lineage := pool.adapter.lineage
  unless target.lineage.domain == lineage.domain && target.lineage.identity == lineage.identity do
    throw (IO.userError "native publication belongs to another completion ledger")
  let d := target.dispatch
  let descriptor ← Sql.encodeDispatchDescriptor d.descriptor
  return s!"SELECT r.request_id, r.generation, r.success_reference
    FROM {table}.recoverable_requests AS r {winningGrantJoin scope}
    WHERE (r.request_id, r.generation) = ({target.key.request}, {target.key.generation})
      AND r.state = 'succeeded' AND r.success_reference = decode('{Sql.encodeBlob target.result}', 'hex')
      AND g.operation = {d.operation} AND g.claimant = {d.claimant}
      AND g.assignment::text = '{d.assignment}' AND g.descriptor = decode('{descriptor}', 'hex')"

/-- Check the original winner, terminal bytes and pinned destination before
observing a retained link. A missing matching terminal is an error. -/
public def PublicationAuthority.readPublication (authority : PublicationAuthority) (target : Target) :
    IO (Option ByteArray) := do
  let success ← authority.pool.terminal target
  let answer ← authority.pool.adapter.execute s!"{checkPolicy target.destination}
    SELECT CASE WHEN p.request_id IS NULL THEN 'unpublished'
      WHEN p.native_result = r.success_reference THEN encode(p.retention_reference, 'hex') ELSE 'conflict' END
    FROM ({success}) AS r LEFT JOIN {table}.publications AS p USING (request_id, generation)" true
  if answer.isEmpty then throw (IO.userError "missing matching terminal native grant")
  if answer == "unpublished" then return none
  let some reference := Sql.decodeBlob answer
    | throw (IO.userError "the retained publication belongs to a different native result")
  return some reference

/-- Recheck the same target under the live writer gate in the insert
transaction. Only the exact retained link may replay a committed entry. -/
public def PublicationAuthority.commitPublication (authority : PublicationAuthority) (link : Link) :
    IO Bool := do
  let success ← authority.pool.terminal link.target
  let linkBytes := s!"decode('{Sql.encodeBlob link.reference}', 'hex')"
  let answer ← authority.pool.adapter.execute s!"{checkPolicy link.target.destination}
    INSERT INTO {table}.publications
    SELECT request_id, generation, success_reference, {linkBytes} FROM ({success}) AS r
    ON CONFLICT (request_id, generation) DO NOTHING;
    SELECT EXISTS (SELECT 1 FROM ({success}) AS r JOIN {table}.publications AS p USING (request_id, generation)
      WHERE p.native_result = r.success_reference AND p.retention_reference = {linkBytes})" false
  return answer == "t"

/-- Independent pins for the destination and the permitted issuer.
Persist all three fields before allowing a grant. -/
public structure Activation where
  /-- UUID of the original managed slot pool. -/
  history : String
  /-- Fresh 32-byte worker routing identity in lower-case hexadecimal. -/
  token : String
  /-- The issuer's immutable source and worker policy. -/
  binding : ByteArray

private def Activation.values (a : Activation) (pool : ManagedPool) : IO String := do
  unless pool.pool.adapter.lineage.identity == a.history && a.token.length == 64 &&
      (Sql.decodeBlob a.token).map Sql.encodeBlob == some a.token && !a.binding.isEmpty do
    throw (IO.userError "invalid managed destination activation")
  return s!"decode('{a.history}', 'hex'), decode('{a.token}', 'hex'), decode('{Sql.encodeBlob a.binding}', 'hex')"

/-- Install once on a dedicated, unused managed destination. Reading or
reopening a destination never creates this activation. -/
public def Activation.install (a : Activation) (pool : ManagedPool) : IO Unit := do
  let values ← a.values pool
  let answer ← pool.pool.adapter.execute s!"LOCK TABLE {table}.recoverable_requests IN SHARE MODE;
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM {table}.recoverable_requests) OR EXISTS (SELECT FROM {table}.publication_policy WHERE binding IS NOT NULL) THEN
        RAISE EXCEPTION 'expected unused managed worker';
      END IF; END $fresh$;
    CREATE TABLE {table}.worker_scope (singleton boolean PRIMARY KEY CHECK (singleton), lineage uuid NOT NULL,
      identity bytea NOT NULL CHECK (octet_length(identity) = 32), binding bytea NOT NULL);
    INSERT INTO {table}.worker_scope SELECT true, lineage, auth.token, auth.policy
      FROM {table}.slot_pool, (VALUES ({values})) AS auth(history, token, policy) WHERE singleton AND uuid_send(lineage) = auth.history;
    CREATE TABLE {table}.worker_inputs (request_id numeric(20,0), generation numeric(20,0),
      input bytea NOT NULL, PRIMARY KEY (request_id,generation));
    CREATE FUNCTION {table}.immutable_input() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable worker activation or input'; END $keep$;
    CREATE TRIGGER keep_inputs BEFORE UPDATE OR DELETE OR TRUNCATE ON {table}.worker_inputs FOR EACH STATEMENT EXECUTE FUNCTION {table}.immutable_input();
    CREATE TRIGGER keep_scope BEFORE UPDATE OR DELETE OR TRUNCATE ON {table}.worker_scope FOR EACH STATEMENT EXECUTE FUNCTION {table}.immutable_input();
    SELECT 'installed' FROM {table}.worker_scope WHERE singleton" false
  unless answer == "installed" do throw (IO.userError "unconfirmed worker activation")

section

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

private opaque inputRepresentation (_ : Call) : Σ carrier : Type, Pool ≃ carrier := ⟨Pool, Equiv.refl _⟩

/-- A protected input admits operations only for its own comparison. -/
public def Input (call : Call) := (inputRepresentation call).1

public def Input.store {call : Call} (i : Input call) :=
  ((inputRepresentation call).2.symm i).store

/-- Reserve this generation. -/
public def Input.reserve {call : Call} (i : Input call) := i.store.reserve call.key

/-- Submit the bound comparison exactly. -/
public def Input.grant {call : Call} (i : Input call) :=
  i.store.grant call.key call.operation call.request

/-- Observe the original comparison receipt. -/
public def Input.receipt {call : Call} (i : Input call) :=
  i.store.lookupGrantReceipt call.key call.operation call.request

/-- Observe the dispatch for this generation. -/
public def Input.dispatch {call : Call} (i : Input call) := i.store.dispatch call.key

/-- The winner or terminal assignment of this input's generation. -/
public def Input.authority {call : Call} (i : Input call) := i.store.authority call.key

/-- The historical decision bytes at this input's generation. -/
public def Input.read {call : Call} (i : Input call) := i.store.read call.key

/-- Membership of this generation and assignment in the charged slots. -/
public def Input.held {call : Call} (i : Input call) (assignment : Authorized.Assignment) : IO Bool := do
  return (← i.store.held).contains (call.key, assignment)

private def Activation.guards (a : Activation) (pool : ManagedPool) (call : Call)
    (input : ByteArray) : IO (String × String × String) := do
  let values ← a.values pool
  let check := s!"DO $activation$ BEGIN
    IF NOT EXISTS (SELECT FROM {table}.worker_scope WHERE singleton AND (uuid_send(lineage), identity, binding) = ({values})) THEN
      RAISE EXCEPTION 'changed managed worker activation';
    END IF; END $activation$;"
  let row := s!"request_id = {call.key.request} AND generation = {call.key.generation}"
  let input := (Lean.toJson (call.key.request, call.key.generation, call.operation, call.request.claimant,
    call.request.expected, call.request.descriptor, Sql.encodeBlob input)).compress.toUTF8
  return (check, row, s!"decode('{Sql.encodeBlob input}', 'hex')")

/-- Guard every operation by the exact original input and worker activation.
Use only for this key under the exclusive issuer's comparison protocol. -/
public def Activation.reopen (a : Activation) (pool : ManagedPool) (call : Call)
    (input : ByteArray) : IO (Input call) := do
  let (check, row, evidence) ← a.guards pool call input
  let adapter := pool.pool.adapter
  let execute := fun sql ro => adapter.execute s!"{check}
    DO $input$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.worker_inputs WHERE {row} AND input = {evidence}) THEN
        RAISE EXCEPTION 'missing or changed worker input';
      END IF;
    END $input$; {sql}" ro
  return (inputRepresentation call).2 <| representation.2 ⟨adapter.lineage, execute⟩

/-- Retain a single canonical input per destination generation before
reservation. A missing record for an existing request fails closed.
The issuer supplies the source evidence. The adapter adds the exact call. -/
public def Activation.retain (a : Activation) (pool : ManagedPool) (call : Call)
    (input : ByteArray) : IO (Input call) := do
  let (check, row, evidence) ← a.guards pool call input
  let adapter := pool.pool.adapter
  let answer ← adapter.execute s!"{check}
    INSERT INTO {table}.worker_inputs SELECT {call.key.request}, {call.key.generation}, {evidence}
      WHERE NOT EXISTS (SELECT FROM {table}.recoverable_requests WHERE {row}) ON CONFLICT DO NOTHING;
    SELECT 'retained' FROM {table}.worker_inputs WHERE {row} AND input = {evidence}" false
  unless answer == "retained" do throw (IO.userError "missing or conflicting worker input")
  a.reopen pool call input

end

end Hydra.Completion.Postgres.Evidence
