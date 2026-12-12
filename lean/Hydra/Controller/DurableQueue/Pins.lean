module

public import Hydra.Controller.DurableQueue
public import Hydra.Controller.NamedRealizationConsumer
import all Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.Sql
import Hydra.Agent.ReservationScope
import Lean.Data.Json

/-! Observe an existing queue without opening its provisioning or admission
paths. The two database reads assume protected, stable file bindings.
Copying a history copies its pins and never fences the previous writer. -/

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Completion Hydra.Agent.ReservationScope Lean

private def query (sqlite file : System.FilePath) (sql : String) : IO String :=
  Sql.runInput sqlite #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000", "-ifexists", "-readonly", "--", file.toString] sql (rejectStderr := true)

-- An unpinned registration source is legal. A malformed pin is not.
private def source : String := "
  SELECT lower(hex(s.evaluation)) || ':' || lower(hex(s.realization)) || ':' ||
         CASE WHEN p.singleton IS NULL THEN '-' ELSE lower(hex(p.identity)) END
    FROM hydra_queue_registration_identity AS s
    LEFT JOIN hydra_queue_ledger_pin AS p USING (singleton)
    WHERE s.singleton = 1 AND s.evaluation <> s.realization
      AND typeof(s.evaluation) = 'blob' AND length(s.evaluation) = 32
      AND typeof(s.realization) = 'blob' AND length(s.realization) = 32
      AND (p.singleton IS NULL OR (typeof(p.identity) = 'blob' AND length(p.identity) = 32));"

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
public def decode (registrations observation : String) : Option NamedRealizationConsumer.Identity := do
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
    {identity : NamedRealizationConsumer.Identity} (ok : decode registrations observation = some identity) :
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

/-- Read the initialized named queue's retained identity using two
read-only SQLite connections. This does not run a reconciliation pass. -/
public def read (config : Config) : IO NamedRealizationConsumer.Identity := do
  let some limits := config.resourceLimits
    | throw (IO.userError "named-pins requires a named capacity queue")
  IO.ofExcept (ResourceReservedSQLite.validateLimits config.pool limits)
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless [sqlite, config.registrations, config.ledger].all
      (fun path => path.isAbsolute && !path.toString.contains '\x00') do
    throw (IO.userError "expected absolute SQLite, registrations and ledger paths")
  let registrations ← query sqlite config.registrations source
  let observation ← query sqlite config.ledger (← ledger config.pool limits)
  let some identity := decode registrations observation
    | throw (IO.userError "uninitialized or inconsistent named queue, limits or registration history")
  return identity

/-- Print a single JSON object for operator review. -/
public def runFile (file : System.FilePath) : IO UInt32 := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let identity ← read config
  IO.println (Json.mkObj [("history", toJson identity.history), ("scope", toJson identity.scope)]).compress
  return 0

end Hydra.Controller.DurableQueue.Pins
