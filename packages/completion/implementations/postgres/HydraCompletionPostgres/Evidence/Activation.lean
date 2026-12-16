module

public import HydraAuthority.GrantProposal
public import HydraCompletionPostgres.Evidence
import all HydraCompletionPostgres.Evidence
import HydraCompletionSql.Codec
import Lean.Data.Json

/-! A dedicated managed worker for one independent issuer. The listener
reads the ordinary worker_scope token. This startup and recovery path
cannot provision or adopt a gateway authority. -/

namespace Hydra.Completion.Postgres.Evidence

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
  let answer ← pool.pool.adapter.execute s!"
    LOCK TABLE {table}.recoverable_requests IN SHARE MODE;
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM {table}.recoverable_requests)
          OR EXISTS (SELECT FROM {table}.publication_policy WHERE binding IS NOT NULL) THEN
        RAISE EXCEPTION 'expected unused managed worker';
      END IF;
    END $fresh$;
    CREATE TABLE {table}.worker_scope (
      singleton boolean PRIMARY KEY CHECK (singleton), lineage uuid NOT NULL,
      identity bytea NOT NULL CHECK (octet_length(identity) = 32), binding bytea NOT NULL);
    INSERT INTO {table}.worker_scope SELECT true, lineage, auth.token, auth.policy
      FROM {table}.slot_pool, (VALUES ({values})) AS auth(history, token, policy)
      WHERE singleton AND uuid_send(lineage) = auth.history;
    CREATE TABLE {table}.worker_inputs (
      request_id numeric(20,0), generation numeric(20,0), input bytea NOT NULL,
      PRIMARY KEY (request_id,generation));
    CREATE FUNCTION {table}.immutable_input() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable worker activation or input'; END $keep$;
    CREATE TRIGGER keep_inputs BEFORE UPDATE OR DELETE OR TRUNCATE ON {table}.worker_inputs
      FOR EACH STATEMENT EXECUTE FUNCTION {table}.immutable_input();
    CREATE TRIGGER keep_scope BEFORE UPDATE OR DELETE OR TRUNCATE ON {table}.worker_scope
      FOR EACH STATEMENT EXECUTE FUNCTION {table}.immutable_input();
    SELECT 'installed' FROM {table}.worker_scope WHERE singleton" false
  unless answer == "installed" do throw (IO.userError "unconfirmed worker activation")

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

private opaque inputRepresentation (_ : Call) : Σ carrier : Type, Pool ≃ carrier := ⟨Pool, Equiv.refl _⟩

/-- A protected input admits operations only for its own comparison. -/
public def Input (call : Call) := (inputRepresentation call).1

private def Input.store {call : Call} (i : Input call) :=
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
    IF NOT EXISTS (SELECT FROM {table}.worker_scope WHERE singleton AND
        (uuid_send(lineage), identity, binding) = ({values})) THEN
      RAISE EXCEPTION 'changed managed worker activation';
    END IF;
  END $activation$;"
  let row := s!"request_id = {call.key.request} AND generation = {call.key.generation}"
  let input := (Lean.toJson (call.key.request, call.key.generation, call.operation, call.request.claimant,
    call.request.expected, call.request.descriptor, Sql.encodeBlob input)).compress.toUTF8
  let evidence := s!"decode('{Sql.encodeBlob input}', 'hex')"
  return (check, row, evidence)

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
    END $input$;
    {sql}" ro
  return (inputRepresentation call).2 <| representation.2 ⟨adapter.lineage, execute⟩

/-- Retain a single canonical input per destination generation before
reservation. A missing record for an existing request fails closed.
The issuer supplies the source evidence. The adapter adds the exact call. -/
public def Activation.retain (a : Activation) (pool : ManagedPool) (call : Call)
    (input : ByteArray) : IO (Input call) := do
  let (check, row, evidence) ← a.guards pool call input
  let adapter := pool.pool.adapter
  let answer ← adapter.execute s!"{check}
    INSERT INTO {table}.worker_inputs
      SELECT {call.key.request}, {call.key.generation}, {evidence}
      WHERE NOT EXISTS (SELECT FROM {table}.recoverable_requests WHERE {row})
      ON CONFLICT DO NOTHING;
    SELECT 'retained' FROM {table}.worker_inputs WHERE {row} AND input = {evidence}" false
  unless answer == "retained" do throw (IO.userError "missing or conflicting worker input")
  a.reopen pool call input

end Hydra.Completion.Postgres.Evidence
