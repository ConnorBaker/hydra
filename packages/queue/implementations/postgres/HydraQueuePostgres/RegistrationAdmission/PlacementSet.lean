module

public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Enroll all alternatives of one already registered realization on a
co-located managed destination. The caller supplies the independently
authenticated intent and rule. No evaluator or registration writes here. -/

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open NamedEvaluationMaterialization
open RealizationHandoff (SelectedIntent)

namespace Enrollment

local notation "Scope" => PostgresRegistration.Cursor.Scope
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Input" => PlacementSet.Discovery.Input

private def value (s : Scope) (row : Input) : Except String String := do
  let item : Expected := ⟨.realization row.intent, row.id, row.worker⟩
  let text := encode s row.call item
  unless (← decode s row.call text) = item do throw "unrepresentable placement enrollment"
  return s!"({row.call.operation}::numeric, decode('{Sql.encodeBlob text.toUTF8}', 'hex'))"

-- Lock the caller (also referenced by preparations), the decision pool
-- and the registration allocator before inspecting the child. A separate
-- statement after locking sees a concurrent commit at READ COMMITTED.
private def locks (s : Scope) := s!"{locked s}
  DO $locks$ BEGIN
    PERFORM FROM {table}.pool WHERE singleton FOR UPDATE;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing managed pool'; END IF;
    PERFORM FROM hydra_realization_registration.allocator WHERE singleton FOR UPDATE;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing realization allocator'; END IF;
  END $locks$;"

private def parent (item : SelectedIntent) : String :=
  let a := item.origin.attempt
  s!"invocation = {a.invocation} AND attempt = {a.number}"

private def child (item : SelectedIntent) (key : Key) : String :=
  let name := Sql.encodeBlob (Lean.toJson item.origin.name).compress.toUTF8
  let selection := Sql.encodeBlob item.origin.selection.toUTF8
  s!"request_id = {key.request} AND {parent item} AND name = decode('{name}', 'hex')
      AND selection = decode('{selection}', 'hex') AND ordinal = '{item.ordinal}'
      AND evidence = decode('{Sql.encodeBlob item.evidence}', 'hex')"

private def registered (item : SelectedIntent) (key : Key) : String :=
  s!"DO $child$ BEGIN
    PERFORM FROM hydra_realization_registration.bindings
      WHERE {child item key} FOR SHARE;
    IF NOT FOUND OR (SELECT count(*) FROM hydra_realization_registration.bindings
        WHERE {parent item}) <> 1 THEN RAISE EXCEPTION 'missing or ambiguous selected child'; END IF;
  END $child$;"

private def groupStatement (s : Scope) (r : Rule) (item : SelectedIntent) (key : Key)
    (rows : Fin r.placements.size → Input) : Except String String := do
  let values := String.intercalate "," (← (Array.ofFn rows).mapM (value s)).toList
  let claimants := String.intercalate "," (((r.placements.map (·.claimant)).qsort (· < ·)).map toString).toList
  let address := s!"request_id = {key.request} AND generation = {key.generation}"
  let here := s!"scope = {caller s} AND {address}"
  let enrolled := s!"{table}.proposal_enrollment"
  return s!"{locks s}
    {registered item key}
    DO $enroll$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.warm_fleet f JOIN {table}.pool p
          USING (singleton, lineage, binding)
          WHERE f.claimants = ARRAY[{claimants}]::numeric[]
            AND f.claimants = ARRAY(SELECT claimant FROM {table}.warm_workers ORDER BY claimant))
        THEN RAISE EXCEPTION 'changed managed claimant set'; END IF;
      IF NOT EXISTS (SELECT FROM {enrolled} WHERE {here}) THEN
        IF EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE {here})
            OR EXISTS (SELECT FROM {table}.recoverable_requests WHERE {address})
          THEN RAISE EXCEPTION 'late placement enrollment'; END IF;
        INSERT INTO {enrolled} (scope, request_id, generation, operation, evidence)
          SELECT {caller s}, {key.request}, {key.generation}, operation, evidence
          FROM (VALUES {values}) AS original(operation, evidence);
      END IF;
    END $enroll$;
    DO $verify$ BEGIN
      IF EXISTS (SELECT FROM (VALUES {values}) AS original(operation, evidence)
          FULL JOIN (SELECT operation, evidence FROM {enrolled} WHERE {here}) saved USING (operation)
          WHERE original.evidence IS DISTINCT FROM saved.evidence)
        THEN RAISE EXCEPTION 'incomplete or conflicting placement enrollment'; END IF;
    END $verify$;
    SELECT 'retained'"

/-- Observe one existing child through the pinned registry, then compare
the same bytes again in the enrollment transaction. Exact replay can
confirm the group after settlement. It never adds missing alternatives
to a partial set. The single-claimant admission policy is not applicable. -/
public def retainRegistered (tx : Tx) (c : Identity.Config) (r : Rule)
    (expected : SelectedIntent) (key : Key) : IO (Fin r.placements.size → Input) := do
  if !(c.scopes.isEmpty && c.policy.isNone) then throw (IO.userError "expected a dedicated managed destination")
  let some (.realization saved) ← PostgresEnrollment.lookup (Identity.read tx c) key
    | throw (IO.userError "missing selected registration")
  let d ← IO.ofExcept (PlacementSet.discover r c.limits expected saved)
  let rows ← IO.ofExcept (d.inputs key)
  let s := Identity.scope tx tx c .managedWarm
  let sql ← IO.ofExcept (groupStatement s r saved key rows >>= Identity.command c)
  let result ← ledger (Identity.ledger tx s) s sql false
  if result = "retained" then return rows
  throw (IO.userError "unconfirmed placement enrollment")

/-- The operation group and the exact transaction accepted by its writer. -/
public def RetainedGroup (tx : Tx) (c : Identity.Config) (r : Rule) (item : SelectedIntent)
    (key : Key) (rows : Fin r.placements.size → Input) (u v : ST.Internal.Void IO.RealWorld) : Prop :=
    let s := Identity.scope tx tx c .managedWarm
    ∃ d : PlacementSet.Discovery r c.limits item item, ∃ a sql,
      PostgresEnrollment.lookup (Identity.read tx c) key none u = .ok (some (.realization item)) a ∧
      PlacementSet.discover r c.limits item item = .ok d ∧ d.inputs key = .ok rows ∧
      (groupStatement s r item key rows >>= Identity.command c) = .ok sql ∧
      ledger (Identity.ledger tx s) s sql false a = .ok "retained" v

/-- A reported success ties the complete input function to the registered
intent observed at the supplied key and to the reply of the guarded writer.
SQL execution and durability are assumptions on that writer. -/
public theorem retainedGroup {tx : Tx} {c : Identity.Config} {r : Rule} {item key rows u v}
    (ok : retainRegistered tx c r item key u = .ok rows v) :
    RetainedGroup tx c r item key rows u v := by
  unfold RetainedGroup
  unfold retainRegistered at ok
  split at ok
  · contradiction
  obtain ⟨entry, a, found, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · rename_i saved
    obtain ⟨d, _, checked, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨discovered, rfl⟩ := PostgresCursor.ofExcept_ok.mp checked
    have eq := d.exact
    subst saved
    obtain ⟨group, _, offered, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨provided, rfl⟩ := PostgresCursor.ofExcept_ok.mp offered
    obtain ⟨sql, _, formed, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨made, rfl⟩ := PostgresCursor.ofExcept_ok.mp formed
    obtain ⟨reply, _, sent, ok⟩ := EST.bind_ok.mp ok
    split at ok
    · subst reply
      cases ok
      exact ⟨d, a, sql, found, discovered, provided, made, sent⟩
    · contradiction
  · contradiction

end Enrollment
end Hydra.Controller.DurableQueue.PostgresAdmission
