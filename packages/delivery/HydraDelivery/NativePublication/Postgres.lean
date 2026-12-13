module

public import HydraDelivery.NativePublication
public import HydraCompletion.Postgres.Evidence
import all HydraDelivery.NativePublication
import all HydraCompletion.Postgres
import all HydraCompletion.Postgres.Evidence
import HydraSql.Sql

/-! Retain the exact publication link beside an evidenced PostgreSQL
completion. Every operation uses the authority pinned by the pool. -/

namespace Hydra.Controller.NativePublication.Postgres

open Hydra.Completion
open Hydra.Completion.Postgres (Transaction winningGrantJoin)

private def table := Hydra.Completion.Postgres.Evidence.table

private def terminal (result : Completed) : IO String := do
  let dispatch := result.handle.dispatch
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  let key := result.handle.key
  return s!"
    SELECT r.request_id, r.generation, r.success_reference
    FROM {table}.recoverable_requests AS r {winningGrantJoin .reservedEvidence}
    WHERE (r.request_id, r.generation) = ({key.request}, {key.generation})
      AND r.state = 'succeeded' AND r.success_reference = decode('{Sql.encodeBlob result.receipt.encode}', 'hex')
      AND g.operation = {dispatch.operation} AND g.claimant = {dispatch.claimant}
      AND g.assignment::text = '{dispatch.assignment}' AND g.descriptor = decode('{descriptor}', 'hex')"

private def read (execute : Transaction) (result : Completed) : IO (Option ByteArray) := do
  let success ← terminal result
  let answer ← execute s!"
    SELECT CASE WHEN p.request_id IS NULL THEN 'unpublished'
      WHEN p.native_result = r.success_reference THEN encode(p.retention_reference, 'hex')
      ELSE 'conflict' END
    FROM ({success}) AS r LEFT JOIN {table}.publications AS p USING (request_id, generation)" true
  if answer.isEmpty then throw (IO.userError "missing matching terminal native grant")
  if answer == "unpublished" then return none
  let some reference := Sql.decodeBlob answer
    | throw (IO.userError "the retained publication belongs to a different native result")
  return some reference

private def commit (execute : Transaction) (result : Completed) (reference : ByteArray) : IO Bool := do
  let success ← terminal result
  let link := s!"decode('{Sql.encodeBlob reference}', 'hex')"
  let answer ← execute s!"
    INSERT INTO {table}.publications
    SELECT request_id, generation, success_reference, {link} FROM ({success}) AS r
    ON CONFLICT (request_id, generation) DO NOTHING;
    SELECT EXISTS (
      SELECT 1 FROM ({success}) AS r JOIN {table}.publications AS p USING (request_id, generation)
      WHERE p.native_result = r.success_reference AND p.retention_reference = {link}
    )" false
  return answer == "t"

/-- Bind this pool to a single destination policy. The operator must give
each ledger its own authority namespace in any shared root directory.
Historical success and a committed link do not imply a live GC root. -/
public def openJournal (pool : Hydra.Completion.Postgres.Evidence.Pool) (destination : Destination) :
    IO Journal := do
  let adapter := pool.adapter
  let policy := s!"decode('{Sql.encodeBlob destination.binding.toUTF8}', 'hex')"
  let check := s!"
    DO $policy$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.publication_policy WHERE singleton AND binding = {policy}) THEN
        RAISE EXCEPTION 'PostgreSQL native publication destination policy changed';
      END IF;
    END $policy$;"
  discard <| adapter.execute s!"
    DO $publication$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.publications'));
      IF to_regclass('{table}.publications') IS NULL THEN
        CREATE TABLE {table}.publication_policy (
          singleton boolean PRIMARY KEY CHECK (singleton), binding bytea NOT NULL);
        INSERT INTO {table}.publication_policy VALUES (true, {policy});
        CREATE TABLE {table}.publications (
          request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
          native_result bytea NOT NULL CHECK (octet_length(native_result) BETWEEN 1 AND 16384),
          retention_reference bytea NOT NULL CHECK (octet_length(retention_reference) BETWEEN 1 AND 16384),
          PRIMARY KEY (request_id, generation),
          FOREIGN KEY (request_id, generation) REFERENCES {table}.recoverable_requests (request_id, generation)
        );
      END IF;
    END $publication$;
    {check}" false
  let execute : Transaction := fun sql readOnly => adapter.execute (check ++ sql) readOnly
  return Journal.openAdapter adapter.lineage (read execute) (commit execute) (some destination.binding)

end Hydra.Controller.NativePublication.Postgres
