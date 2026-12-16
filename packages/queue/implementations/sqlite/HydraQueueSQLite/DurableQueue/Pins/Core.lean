module

public import HydraCompletionApi.ResourceReservation
public import HydraWorkerRecovery.ReservationIdentity
public import HydraWorker.ReservationScope.Core
import all HydraCompletionSQLite.ResourceReserved
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client
import HydraWorkerRecoverySQLite.ReservationScope

/-! Observe an existing queue without opening its provisioning or admission
paths. The two database reads assume protected, stable file bindings.
Copying a history copies its pins and never fences the previous writer. -/

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Completion Hydra.Agent.ReservationScope Lean

-- An unpinned registration source is legal. A malformed pin is not.
private def sourceQuery : String := "
  SELECT lower(hex(s.evaluation)) || ':' || lower(hex(s.realization)) || ':' ||
         CASE WHEN p.singleton IS NULL THEN '-' ELSE lower(hex(p.identity)) END
    FROM hydra_queue_registration_identity AS s
    LEFT JOIN hydra_queue_ledger_pin AS p USING (singleton)
    WHERE s.singleton = 1 AND s.evaluation <> s.realization
      AND typeof(s.evaluation) = 'blob' AND length(s.evaluation) = 32
      AND typeof(s.realization) = 'blob' AND length(s.realization) = 32
      AND (p.singleton IS NULL OR (typeof(p.identity) = 'blob' AND length(p.identity) = 32))"

private def source : String := sourceQuery ++ ";"

private def sourceMatches (expected : String) : String :=
  s!"({DurableQueue.Pins.sourceQuery}) = CAST(X'{Sql.encodeBlob expected.toUTF8}' AS TEXT)"

-- The scheduler provisions the range. A concurrent opener may activate
-- the matching worker pin while this source is being checked.
private def provisioned (observed expected : String) (first last : Int) : String := s!"
    ({sourceMatches observed} OR {sourceMatches expected})
    AND (SELECT journal_mode FROM pragma_journal_mode) = 'delete'
    AND EXISTS (SELECT 1 FROM hydra_realization_range
      WHERE singleton = 1 AND first_request = {first} AND last_request = {last})"

-- Check the full registration source inside each transaction. A missing
-- singleton yields NULL and fails the guard. A copy retaining all three
-- identities still requires deployment fencing.
private def sourceGuard (condition : String) : String := s!"
    CREATE TEMP TABLE hydra_source_guard (matches INTEGER NOT NULL CONSTRAINT hydra_source_guard CHECK (matches = 1));
    INSERT INTO hydra_source_guard SELECT ({condition});"

private def ledger (pool : String) (limits : Array ResourceReservation.Limit) : IO String := do
  let name ← Sql.encodeDispatchDescriptor pool
  let rows := ResourceReservedSQLite.pairs (limits.map fun limit => (limit.name, limit.maximum))
  return s!"
    BEGIN;
    WITH configured(name, capacity) AS ({rows})
    SELECT lower(hex(b.evaluation)) || ':' || lower(hex(b.realization))
      FROM hydra_queue_registration_binding b
      JOIN hydra_queue_capacity_mode m USING (singleton)
      JOIN hydra_resource_reserved_scope p USING (singleton)
      JOIN hydra_resource_reserved_lineage l USING (singleton)
      JOIN hydra_resource_worker_scope r USING (singleton)
      WHERE b.singleton = 1 AND m.mode = 'named' AND p.name = X'{name}'
        AND typeof(b.evaluation) = 'blob' AND typeof(b.realization) = 'blob'
        AND typeof(l.identity) = 'blob' AND typeof(r.identity) = 'blob'
        AND NOT EXISTS (SELECT * FROM configured EXCEPT SELECT * FROM hydra_resource_reserved_limits)
        AND NOT EXISTS (SELECT * FROM hydra_resource_reserved_limits EXCEPT SELECT * FROM configured);
    {Family.named.observationSQL}
    COMMIT;"

/-- Correlate the observed source and ledger. A source pin names the
worker scope, which differs in purpose from the permanent grant history. -/
public def decode (registrations observation : String) : Option Hydra.Agent.ReservationIdentity := do
  let [evaluation, realization, pin] := registrations.splitOn ":" | none
  let [binding, row] := observation.splitOn "\n" | none
  let [history, scope] := row.splitOn ":" | none
  guard (binding == evaluation ++ ":" ++ realization && valid evaluation && valid realization &&
    evaluation != realization)
  guard (valid history && valid scope && (pin == "-" || pin == scope))
  return ⟨"hydra_resource_reserved", history, scope⟩

/-- A successful observation preserves both wire identities from the
same ledger row. The registration binding must match and any supplied
source pin must name that scope. -/
public theorem decode_ok {registrations observation : String}
    {identity : Hydra.Agent.ReservationIdentity} (ok : decode registrations observation = some identity) :
    ∃ evaluation realization pin row,
      registrations.splitOn ":" = [evaluation, realization, pin] ∧
      observation.splitOn "\n" = [evaluation ++ ":" ++ realization, row] ∧
      row.splitOn ":" = [identity.history, identity.scope] ∧
      identity.domain = "hydra_resource_reserved" ∧ evaluation ≠ realization ∧
      valid evaluation = true ∧ valid realization = true ∧
      valid identity.history = true ∧ valid identity.scope = true ∧
      (pin = "-" ∨ pin = identity.scope) := by
  unfold decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [guard, and_assoc] at ok
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i second
  obtain ⟨rfl, h₁, h₂, different⟩ := first
  cases ok
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, rfl, different, h₁, h₂, second⟩

-- Retain the exact source required after the worker scope is pinned.
-- The ledger binding is the first line checked by decode.
private def readBound (sqlite registrations database : System.FilePath) (pool : String)
    (limits : Array ResourceReservation.Limit) : IO (Hydra.Agent.ReservationIdentity × String × String) := do
  IO.ofExcept (ResourceReservedSQLite.validateLimits pool limits)
  unless [sqlite, registrations, database].all
      (fun path => path.isAbsolute && !path.toString.contains '\x00') do
    throw (IO.userError "expected absolute SQLite, registrations and ledger paths")
  let registrations ← Sql.readOnlySQLite sqlite registrations source
  let observation ← Sql.readOnlySQLite sqlite database (← ledger pool limits)
  let some identity := decode registrations observation
    | throw (IO.userError "uninitialized or inconsistent named queue, limits or registration history")
  let [binding, _] := observation.splitOn "\n" | throw (IO.userError "invalid named queue binding")
  return (identity, binding ++ ":" ++ identity.scope, registrations)

/-- Check one named registration and ledger pair without opening the
scheduler or reading its planning options. The caller supplies the executable. -/
public def readAt (sqlite registrations database : System.FilePath) (pool : String)
    (limits : Array ResourceReservation.Limit) : IO Hydra.Agent.ReservationIdentity :=
  Prod.fst <$> readBound sqlite registrations database pool limits

end Hydra.Controller.DurableQueue.Pins
