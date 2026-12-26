module

public import HydraQueue.GroupEvaluationBudget
public import HydraCompletionPostgres.ResourceReserved
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraSqlPostgres.Codec
public import HydraSqlPostgres.Transaction
import HydraFoundation.Distinct
import Lean.Data.Json

/-! PostgreSQL adapter for opt-in durable group evaluation admission budgets
shared across independent jobset lanes on the `managed` database.

Every mutation locks the singleton `{table}.group_evaluation_pool` row
`FOR UPDATE` so concurrent reconcilers serialize cleanly. The monotone
invariant `[group_held >= local_held]` is preserved by consulting the source
evaluator ledger read-only before releasing any group hold. -/

namespace Hydra.Controller.GroupEvaluationBudget.Postgres

open Lean (Json ToJson FromJson toJson fromJson?)
open Hydra.Completion
open Hydra.Completion.ResourceReservation (Charge Limit)
open Hydra.Sql.Postgres (Transaction sqlBytes sqlUtf8Text sqlHex? immutableTableTriggerSql)
open Hydra.Controller.GroupEvaluationBudget

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "table" => ResourceReservedPostgres.table

/-- Validate and canonicalize a charge vector (nonblank distinct names, sorted). -/
public def canonicalDemand (demand : Array Charge) : Except String (Array Charge) := do
  unless demand.all (fun c => !c.name.trimAscii.isEmpty) && demand.allDistinctBy (·.name) do
    throw "group evaluation demand requires distinct nonblank resource names"
  return demand.qsort (fun a b => a.name < b.name)

/-- Validate a `Policy` and return it with sorted resource limits. -/
public def validatePolicy (policy : Policy) : IO Policy := do
  unless !policy.pool.trimAscii.isEmpty do
    throw (IO.userError "group evaluation budget pool name must be non-empty")
  ResourceReservedPostgres.validateLimits policy.pool policy.resourceLimits
  if policy.maxPerLane == some 0 then
    throw (IO.userError "group evaluation budget maxPerLane must be positive")
  if let some cap := policy.maxPerLane then
    unless cap ≤ Hydra.Config.maxSignedInt64 do
      throw (IO.userError "group evaluation budget maxPerLane exceeds signed 64-bit bound")
  return { policy with resourceLimits := policy.canonicalLimits }

/-- Ensure every demand dimension is declared in `policy.resourceLimits`. -/
private def checkDemandFitsPolicy (policy : Policy) (demand : Array Charge) :
    Except String (Array Charge) := do
  let sorted ← canonicalDemand demand
  let known := policy.resourceLimits.map (·.name)
  unless sorted.all (fun c => known.contains c.name && c.units ≤ Hydra.Config.maxSignedInt64) do
    throw "group evaluation demand references unconfigured resource or exceeds signed 64-bit bound"
  return sorted

/-- Validate a `LaneSpec` prior to SQL enrollment or read-only verification. -/
private def validateLaneSpec (lane : LaneSpec) : IO Unit := do
  unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
      !lane.ledgerHistory.isEmpty && !lane.evaluationOrigin.isEmpty &&
      0 < lane.firstInvocation && lane.firstInvocation ≤ lane.lastInvocation do
    throw (IO.userError "invalid group evaluation lane specification")
  discard <| IO.ofExcept (sqlHex? lane.ledgerHistory)
  discard <| IO.ofExcept (sqlHex? lane.evaluationOrigin)

/-- Extract the exact `Charge` vector encoded in a grant proposal descriptor. -/
public def grantDemand (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    Except String (Array Charge) := do
  return (← ResourceReservation.Binding.decode call.request.descriptor).demand

/-- Build the source-attributed `GrantId` for a proposal call on `ledgerHistory`. -/
public def grantId (ledgerHistory : String) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    GrantId :=
  ⟨ledgerHistory, call.key.request, call.key.generation, call.operation⟩

private def sqlOptBigint (v : Option Nat) : String :=
  match v with
  | none => "NULL"
  | some n => toString n

private def sqlOptUInt64 (v : Option UInt64) : String :=
  match v with
  | none => "NULL"
  | some n => toString n

private def sqlJsonb (j : Json) : String :=
  s!"({sqlUtf8Text j.compress})::jsonb"

private def sqlCanonicalPolicyLimits (p : Policy) : String :=
  sqlJsonb (toJson p.canonicalLimits)

private def sqlCanonicalDemand (d : Array Charge) : String :=
  sqlJsonb (toJson d)

private def grantWhere (tbl : String) (id : GrantId) : String :=
  s!"{tbl}ledger_history = {sqlUtf8Text id.ledgerHistory} AND {tbl}request_id = {id.request} AND {tbl}generation = {id.generation} AND {tbl}operation = {id.operation}"

private def checkStageToken (stageToken : String) : IO String := do
  unless !stageToken.trimAscii.isEmpty do
    throw (IO.userError "takeover swap stageToken must be non-empty")
  return sqlUtf8Text stageToken

private def emptyTextArr : String := "'{}'::text[]"

private def ensureStageTokensColumnSql : String := s!"
      IF NOT EXISTS (SELECT 1 FROM information_schema.columns
          WHERE table_schema = '{table}' AND table_name = 'group_evaluation_grants'
            AND column_name = 'stage_tokens') THEN
        ALTER TABLE {table}.group_evaluation_grants
          ADD COLUMN IF NOT EXISTS stage_tokens text[] NOT NULL DEFAULT {emptyTextArr};
      END IF;"

private def checkSwapPair (predId succId : GrantId) : IO Unit := do
  unless predId.ledgerHistory == succId.ledgerHistory &&
      predId.request == succId.request &&
      predId.generation == succId.generation &&
      predId.operation != succId.operation do
    throw (IO.userError "takeover swap requires distinct operations on the same evaluation request")

private def sqlValues (rows : List String) : String :=
  String.intercalate "," rows

private def policyMatchCond (tblAlias : String) (wireHistory scope : String) (policy : Policy) : String :=
  s!"{tblAlias}.singleton
     AND {tblAlias}.wire_history = {sqlUtf8Text wireHistory}
     AND {tblAlias}.scope = {sqlUtf8Text scope}
     AND {tblAlias}.pool = {sqlUtf8Text policy.pool}
     AND {tblAlias}.resource_limits = {sqlCanonicalPolicyLimits policy}
     AND {tblAlias}.max_per_lane IS NOT DISTINCT FROM {sqlOptBigint policy.maxPerLane}"

private def policyOnlyMatchCond (tblAlias : String) (policy : Policy) : String :=
  s!"{tblAlias}.singleton
     AND {tblAlias}.pool = {sqlUtf8Text policy.pool}
     AND {tblAlias}.resource_limits = {sqlCanonicalPolicyLimits policy}
     AND {tblAlias}.max_per_lane IS NOT DISTINCT FROM {sqlOptBigint policy.maxPerLane}"

private def lockPoolAndCheck (policy : Policy) : String := s!"
  PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
  IF NOT FOUND THEN
    RAISE EXCEPTION 'missing group evaluation budget pool';
  END IF;
  IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_pool gp WHERE {policyOnlyMatchCond "gp" policy}) THEN
    RAISE EXCEPTION 'group evaluation budget policy mismatch';
  END IF;"

private def effectiveDemandViolationSql : String := s!"
  EXISTS (
    SELECT 1
    FROM jsonb_array_elements(v_limits) AS lim
    WHERE (
      SELECT COALESCE(sum(
        CASE
          WHEN e.swapping_from IS NOT NULL AND p.operation IS NOT NULL THEN
            GREATEST(
              COALESCE((SELECT sum((c->>'units')::numeric) FROM jsonb_array_elements(p.demand) c WHERE c->>'name' = lim->>'name'), 0),
              COALESCE((SELECT sum((c->>'units')::numeric) FROM jsonb_array_elements(e.demand) c WHERE c->>'name' = lim->>'name'), 0)
            )
          ELSE
            COALESCE((SELECT sum((c->>'units')::numeric) FROM jsonb_array_elements(e.demand) c WHERE c->>'name' = lim->>'name'), 0)
        END
      ), 0)
      FROM {table}.group_evaluation_grants e
      LEFT JOIN {table}.group_evaluation_grants p
        ON p.held
        AND p.ledger_history = e.ledger_history
        AND p.request_id = e.request_id
        AND p.generation = e.generation
        AND p.operation = e.swapping_from
      WHERE e.held
        AND NOT EXISTS (
          SELECT 1 FROM {table}.group_evaluation_grants s
          WHERE s.held
            AND s.ledger_history = e.ledger_history
            AND s.request_id = e.request_id
            AND s.generation = e.generation
            AND s.swapping_from = e.operation
        )
    ) > (lim->>'maximum')::numeric
  ) OR (
    v_max_per_lane IS NOT NULL AND EXISTS (
      SELECT 1
      FROM {table}.group_evaluation_grants g
      WHERE g.held
        AND NOT EXISTS (
          SELECT 1 FROM {table}.group_evaluation_grants s
          WHERE s.held
            AND s.ledger_history = g.ledger_history
            AND s.request_id = g.request_id
            AND s.generation = g.generation
            AND s.swapping_from = g.operation
        )
      GROUP BY g.ledger_history
      HAVING count(*) > v_max_per_lane
    )
  )"

/-- Check whether the shared group evaluation budget pool schema exists on `managed`. -/
public def hasGroupPool (managedTx : Tx) : IO Bool := do
  let reply ← managedTx s!"SELECT to_regclass('{table}.group_evaluation_pool') IS NOT NULL" true
  match reply with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "unconfirmed group evaluation pool check")

/-- Provision the singleton group evaluation budget pool and its lane/grant
tables on `managed`. Idempotent when `(wireHistory, scope, policy)` match
exactly; throws on any mismatch. -/
public def provisionPool (managedTx : Tx) (wireHistory scope : String) (policy : Policy) : IO Unit := do
  let policy ← validatePolicy policy
  let limitsSql := sqlCanonicalPolicyLimits policy
  let sql := s!"
    DO $gep_init$
    BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('{table}.group_evaluation_pool'));
      CREATE TABLE IF NOT EXISTS {table}.group_evaluation_pool (
        singleton boolean PRIMARY KEY CHECK (singleton),
        wire_history text NOT NULL,
        scope text NOT NULL,
        pool text NOT NULL,
        resource_limits jsonb NOT NULL,
        max_per_lane bigint CHECK (max_per_lane IS NULL OR max_per_lane > 0)
      );
      CREATE TABLE IF NOT EXISTS {table}.group_evaluation_lanes (
        project text NOT NULL,
        jobset text NOT NULL,
        ledger_history text NOT NULL UNIQUE,
        evaluation_origin text NOT NULL UNIQUE,
        first_invocation numeric(20,0) NOT NULL CHECK (first_invocation > 0),
        last_invocation numeric(20,0) NOT NULL CHECK (last_invocation >= first_invocation),
        PRIMARY KEY (project, jobset)
      );
      CREATE TABLE IF NOT EXISTS {table}.group_evaluation_grants (
        ledger_history text NOT NULL REFERENCES {table}.group_evaluation_lanes(ledger_history),
        request_id numeric(20,0) NOT NULL,
        generation numeric(20,0) NOT NULL,
        operation numeric(20,0) NOT NULL,
        assignment bigint NOT NULL CHECK (assignment >= 0),
        claimant numeric(20,0) NOT NULL,
        demand jsonb NOT NULL,
        held boolean NOT NULL,
        swapping_from numeric(20,0),
        stage_tokens text[] NOT NULL DEFAULT {emptyTextArr},
        PRIMARY KEY (ledger_history, request_id, generation, operation)
      );
      {ensureStageTokensColumnSql}
      CREATE INDEX IF NOT EXISTS group_evaluation_grants_held_idx
        ON {table}.group_evaluation_grants (held) WHERE held;
      CREATE UNIQUE INDEX IF NOT EXISTS group_evaluation_grants_active_swap_idx
        ON {table}.group_evaluation_grants (ledger_history, request_id, generation, swapping_from)
        WHERE held AND swapping_from IS NOT NULL;
      INSERT INTO {table}.group_evaluation_pool (singleton, wire_history, scope, pool, resource_limits, max_per_lane)
        VALUES (true, {sqlUtf8Text wireHistory}, {sqlUtf8Text scope}, {sqlUtf8Text policy.pool}, {limitsSql}, {sqlOptBigint policy.maxPerLane})
        ON CONFLICT (singleton) DO NOTHING;
      IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_pool gp WHERE {policyMatchCond "gp" wireHistory scope policy}) THEN
        RAISE EXCEPTION 'group evaluation budget pool binding or policy mismatch';
      END IF;
    END $gep_init$;
    {immutableTableTriggerSql table "retain_group_eval_pool" "retain_group_eval_pool" "group_evaluation_pool" "immutable group evaluation pool" (ifMissing := true)}
    {immutableTableTriggerSql table "retain_group_eval_pool" "retain_group_eval_lanes" "group_evaluation_lanes" "immutable group evaluation lane" (ifMissing := true) (createFunction := false)}
    SELECT 'provisioned'"
  unless (← managedTx sql false) == "provisioned" do
    throw (IO.userError "unconfirmed group evaluation budget pool provisioning")

/-- Enroll one jobset lane into the existing group evaluation budget pool.
Checks exact pool binding, distinct `(project, jobset)`, distinct
`ledgerHistory`, distinct `evaluationOrigin`, and disjoint inclusive
`[firstInvocation, lastInvocation]` against all enrolled lanes. Idempotent on
exact matching `LaneSpec`. Never adds capacity units or creates another journal. -/
public def enrollLane (managedTx : Tx) (wireHistory scope : String) (policy : Policy)
    (lane : LaneSpec) : IO Unit := do
  let policy ← validatePolicy policy
  validateLaneSpec lane
  let sql := s!"
    DO $gep_enroll$
    BEGIN
      PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing group evaluation budget pool';
      END IF;
      {ensureStageTokensColumnSql}
      IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_pool gp WHERE {policyMatchCond "gp" wireHistory scope policy}) THEN
        RAISE EXCEPTION 'group evaluation budget pool binding or policy mismatch';
      END IF;
      IF EXISTS (
        SELECT 1 FROM {table}.group_evaluation_lanes
        WHERE project = {sqlUtf8Text lane.project}
          AND jobset = {sqlUtf8Text lane.jobset}
          AND ledger_history = {sqlUtf8Text lane.ledgerHistory}
          AND evaluation_origin = {sqlUtf8Text lane.evaluationOrigin}
          AND first_invocation = {lane.firstInvocation}
          AND last_invocation = {lane.lastInvocation}
      ) THEN
        RETURN;
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_lanes WHERE project = {sqlUtf8Text lane.project} AND jobset = {sqlUtf8Text lane.jobset}) THEN
        RAISE EXCEPTION 'duplicate jobset lane in group evaluation budget';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_lanes WHERE ledger_history = {sqlUtf8Text lane.ledgerHistory}) THEN
        RAISE EXCEPTION 'duplicate evaluator ledger history in group evaluation budget';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_lanes WHERE evaluation_origin = {sqlUtf8Text lane.evaluationOrigin}) THEN
        RAISE EXCEPTION 'duplicate evaluator origin in group evaluation budget';
      END IF;
      IF EXISTS (
        SELECT 1 FROM {table}.group_evaluation_lanes
        WHERE NOT (last_invocation < {lane.firstInvocation} OR {lane.lastInvocation} < first_invocation)
      ) THEN
        RAISE EXCEPTION 'overlapping invocation range in group evaluation budget';
      END IF;
      INSERT INTO {table}.group_evaluation_lanes
        (project, jobset, ledger_history, evaluation_origin, first_invocation, last_invocation)
      VALUES (
        {sqlUtf8Text lane.project}, {sqlUtf8Text lane.jobset},
        {sqlUtf8Text lane.ledgerHistory}, {sqlUtf8Text lane.evaluationOrigin},
        {lane.firstInvocation}, {lane.lastInvocation}
      );
    END $gep_enroll$;
    SELECT 'enrolled'"
  unless (← managedTx sql false) == "enrolled" do
    throw (IO.userError "unconfirmed group evaluation lane enrollment")

/-- Read-only check verifying the group evaluation budget pool matches
`(wireHistory, scope, policy)` and `lane` is enrolled identically. -/
public def verifyEnrolledLane (managedReadTx : Tx) (wireHistory scope : String) (policy : Policy)
    (lane : LaneSpec) : IO Unit := do
  let policy ← validatePolicy policy
  validateLaneSpec lane
  let reply ← managedReadTx s!"
    SELECT CASE
      WHEN to_regclass('{table}.group_evaluation_pool') IS NULL
        OR to_regclass('{table}.group_evaluation_lanes') IS NULL THEN 'missing'
      WHEN NOT EXISTS (
        SELECT 1 FROM {table}.group_evaluation_pool gp
        WHERE {policyMatchCond "gp" wireHistory scope policy}
      ) THEN 'pool_mismatch'
      WHEN NOT EXISTS (
        SELECT 1 FROM {table}.group_evaluation_lanes
        WHERE project = {sqlUtf8Text lane.project}
          AND jobset = {sqlUtf8Text lane.jobset}
          AND ledger_history = {sqlUtf8Text lane.ledgerHistory}
          AND evaluation_origin = {sqlUtf8Text lane.evaluationOrigin}
          AND first_invocation = {lane.firstInvocation}
          AND last_invocation = {lane.lastInvocation}
      ) THEN 'lane_mismatch'
      ELSE 'ok' END" true
  match reply with
  | "ok" => pure ()
  | "missing" => throw (IO.userError "missing group evaluation budget pool")
  | "pool_mismatch" => throw (IO.userError "group evaluation budget pool binding or policy mismatch")
  | "lane_mismatch" => throw (IO.userError "group evaluation lane enrollment mismatch")
  | _ => throw (IO.userError "unconfirmed group evaluation lane verification")

private def buildLaneSpec (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO LaneSpec := do
  let some a := alloc
    | throw (IO.userError "shared evaluation group budget requires a disjoint invocationRange")
  unless 0 < a.allocation.first && a.allocation.first ≤ a.allocation.last &&
      a.allocation.last < UInt64.size do
    throw (IO.userError "group evaluation lane invocation range exceeds uint64 bounds")
  return ⟨project, jobset, ledgerHistory, evaluationOrigin,
    a.allocation.first.toUInt64, a.allocation.last.toUInt64⟩

/-- Setup helper: provision pool (idempotent) and enroll the initial lane. -/
public def setupProvision (managedTx : Tx) (wireHistory scope : String) (policy : Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit := do
  let lane ← buildLaneSpec project jobset ledgerHistory evaluationOrigin alloc
  provisionPool managedTx wireHistory scope policy
  enrollLane managedTx wireHistory scope policy lane

/-- Attach helper: enforce that both pool and config specify the group budget
together (or neither does), then idempotently enroll the lane. -/
public def attachEnroll (managedTx : Tx) (wireHistory scope : String) (policy? : Option Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit := do
  let hasPool ← hasGroupPool managedTx
  match hasPool, policy? with
  | false, none => pure ()
  | true, none =>
    throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
  | false, some _ =>
    throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
  | true, some policy =>
    let lane ← buildLaneSpec project jobset ledgerHistory evaluationOrigin alloc
    enrollLane managedTx wireHistory scope policy lane

/-- Read-only receipt/gateway verification helper matching `attachEnroll`. -/
public def verifySetupLane (managedReadTx : Tx) (wireHistory scope : String) (policy? : Option Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit := do
  let hasPool ← hasGroupPool managedReadTx
  match hasPool, policy? with
  | false, none => pure ()
  | true, none =>
    throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
  | false, some _ =>
    throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
  | true, some policy =>
    let lane ← buildLaneSpec project jobset ledgerHistory evaluationOrigin alloc
    verifyEnrolledLane managedReadTx wireHistory scope policy lane

/-- Acquire a hold in the shared group budget. Returns `true` if granted or
idempotently replayed; returns `false` if saturated (leaving DB untouched).
Throws on unknown lane, mismatched pool policy, or conflicting existing row. -/
public def acquireHold (managedTx : Tx) (policy : Policy) (id : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) : IO Bool := do
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? id.ledgerHistory)
  let demandSql := sqlCanonicalDemand demand
  let limitsSql := sqlCanonicalPolicyLimits policy
  let sql := s!"
    DO $gep_acq$
    DECLARE
      v_limits jsonb := {limitsSql};
      v_max_per_lane bigint := {sqlOptBigint policy.maxPerLane};
      v_existing record;
      v_result text := 'saturated';
    BEGIN
      {lockPoolAndCheck policy}
      IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_lanes WHERE ledger_history = {sqlUtf8Text id.ledgerHistory}) THEN
        RAISE EXCEPTION 'unknown lane in group evaluation budget';
      END IF;
      SELECT assignment, claimant, demand, held, swapping_from
        INTO v_existing FROM {table}.group_evaluation_grants WHERE {grantWhere "" id};
      IF FOUND AND v_existing.held THEN
        IF v_existing.assignment = {assignment} AND v_existing.claimant = {claimant}
          AND v_existing.demand = {demandSql} AND v_existing.swapping_from IS NULL THEN
          PERFORM set_config('hydra.gep_acq_result', 'granted_replay', true);
          RETURN;
        ELSE
          RAISE EXCEPTION 'conflicting group evaluation hold';
        END IF;
      END IF;
      BEGIN
        IF FOUND THEN
          UPDATE {table}.group_evaluation_grants
            SET assignment = {assignment}, claimant = {claimant}, demand = {demandSql},
                held = true, swapping_from = NULL, stage_tokens = {emptyTextArr}
            WHERE {grantWhere "" id};
        ELSE
          INSERT INTO {table}.group_evaluation_grants
            (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
          VALUES ({sqlUtf8Text id.ledgerHistory}, {id.request}, {id.generation}, {id.operation},
            {assignment}, {claimant}, {demandSql}, true, NULL, {emptyTextArr});
        END IF;
        IF {effectiveDemandViolationSql} THEN
          RAISE EXCEPTION 'hydra_group_budget_saturated';
        END IF;
        v_result := 'granted';
      EXCEPTION
        WHEN OTHERS THEN
          IF SQLERRM = 'hydra_group_budget_saturated' THEN
            v_result := 'saturated';
          ELSE
            RAISE;
          END IF;
      END;
      PERFORM set_config('hydra.gep_acq_result', v_result, true);
    END $gep_acq$;
    SELECT current_setting('hydra.gep_acq_result')"
  match ← managedTx sql false with
  | "granted" | "granted_replay" => return true
  | "saturated" => return false
  | other => throw (IO.userError s!"unexpected group evaluation acquire result: {other}")

/-- Stage an atomic takeover swap replacing held `predId` with `succId` on the
same `(ledgerHistory, request, generation)`, recording caller `stageToken`
(deduplicated) so concurrent callers cannot prematurely cancel each other's
staged swap. Charges `max(pred, succ)` once across the swapping pair. -/
public def beginTakeoverSwap (managedTx : Tx) (policy : Policy) (predId succId : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) (stageToken : String) : IO Bool := do
  checkSwapPair predId succId
  let tokSql ← checkStageToken stageToken
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? succId.ledgerHistory)
  let demandSql := sqlCanonicalDemand demand
  let limitsSql := sqlCanonicalPolicyLimits policy
  let sql := s!"
    DO $gep_swap$
    DECLARE v_limits jsonb := {limitsSql}; v_max_per_lane bigint := {sqlOptBigint policy.maxPerLane}; v_existing record; v_result text := 'saturated';
    BEGIN
      {lockPoolAndCheck policy}
      SELECT assignment, claimant, demand, held, swapping_from INTO v_existing FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId};
      IF FOUND THEN
        IF v_existing.held AND v_existing.swapping_from = {predId.operation}
          AND v_existing.assignment = {assignment} AND v_existing.claimant = {claimant} AND v_existing.demand = {demandSql} THEN
          UPDATE {table}.group_evaluation_grants
            SET stage_tokens = CASE WHEN NOT ({tokSql} = ANY(stage_tokens)) THEN array_append(stage_tokens, {tokSql}) ELSE stage_tokens END
            WHERE {grantWhere "" succId};
          PERFORM set_config('hydra.gep_swap_result', 'staged_replay', true);
          RETURN;
        ELSE RAISE EXCEPTION 'conflicting group evaluation takeover swap'; END IF;
      END IF;
      IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" predId} AND held) THEN
        RAISE EXCEPTION 'missing held predecessor for group evaluation takeover swap';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" predId} AND held AND swapping_from IS NOT NULL)
        OR EXISTS (SELECT 1 FROM {table}.group_evaluation_grants
          WHERE ledger_history = {sqlUtf8Text predId.ledgerHistory} AND request_id = {predId.request}
            AND generation = {predId.generation} AND held AND swapping_from = {predId.operation}) THEN
        RAISE EXCEPTION 'conflicting group evaluation takeover swap';
      END IF;
      BEGIN
        INSERT INTO {table}.group_evaluation_grants
          (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
        VALUES ({sqlUtf8Text succId.ledgerHistory}, {succId.request}, {succId.generation}, {succId.operation},
          {assignment}, {claimant}, {demandSql}, true, {predId.operation}, ARRAY[{tokSql}]::text[]);
        IF {effectiveDemandViolationSql} THEN RAISE EXCEPTION 'hydra_group_budget_saturated'; END IF;
        v_result := 'staged';
      EXCEPTION WHEN OTHERS THEN
        IF SQLERRM = 'hydra_group_budget_saturated' THEN v_result := 'saturated'; ELSE RAISE; END IF;
      END;
      PERFORM set_config('hydra.gep_swap_result', v_result, true);
    END $gep_swap$;
    SELECT current_setting('hydra.gep_swap_result')"
  match ← managedTx sql false with
  | "staged" | "staged_replay" => return true
  | "saturated" => return false
  | other => throw (IO.userError s!"unexpected group evaluation swap result: {other}")

/-- Finalize a staged takeover swap after the source ledger confirms `predId`
is released and `succId` is held: marks `predId` unheld and clears
`swapping_from` and `stage_tokens`. Idempotent on replay. -/
public def completeTakeoverSwap (managedTx : Tx) (predId succId : GrantId) : IO Unit := do
  checkSwapPair predId succId
  let sql := s!"
    DO $gep_swap_done$
    BEGIN
      PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'missing group evaluation budget pool'; END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId} AND held AND swapping_from IS NULL)
        AND NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" predId} AND held) THEN
        UPDATE {table}.group_evaluation_grants SET stage_tokens = {emptyTextArr} WHERE {grantWhere "" succId} AND cardinality(stage_tokens) > 0;
        RETURN;
      END IF;
      IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId} AND held AND swapping_from = {predId.operation}) THEN
        RAISE EXCEPTION 'missing staged group evaluation takeover swap';
      END IF;
      UPDATE {table}.group_evaluation_grants SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" predId};
      UPDATE {table}.group_evaluation_grants SET swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" succId} AND swapping_from = {predId.operation};
    END $gep_swap_done$;
    SELECT 'completed'"
  unless (← managedTx sql false) == "completed" do
    throw (IO.userError "unconfirmed group evaluation takeover swap completion")

/-- Finalize a takeover swap after the source ledger confirms `predId` is
released and `succId` is held. Checks `(assignment, claimant, demand)` on any
existing held `succId` row, clears `stage_tokens`, and restores `succId` if
cancelled earlier while `predId` is still held. -/
public def completeTakeoverSwapWith (managedTx : Tx) (policy : Policy) (predId succId : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) : IO Unit := do
  checkSwapPair predId succId
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? succId.ledgerHistory)
  let demandSql := sqlCanonicalDemand demand
  let limitsSql := sqlCanonicalPolicyLimits policy
  let tupleMatch := s!"assignment = {assignment} AND claimant = {claimant} AND demand = {demandSql}"
  let sql := s!"
    DO $gep_swap_done$
    DECLARE v_limits jsonb := {limitsSql}; v_max_per_lane bigint := {sqlOptBigint policy.maxPerLane}; v_existing record;
    BEGIN
      {lockPoolAndCheck policy}
      SELECT assignment, claimant, demand, held, swapping_from INTO v_existing
        FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId};
      IF FOUND AND v_existing.held THEN
        IF v_existing.assignment = {assignment} AND v_existing.claimant = {claimant} AND v_existing.demand = {demandSql} THEN
          IF v_existing.swapping_from IS NULL AND NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" predId} AND held) THEN
            UPDATE {table}.group_evaluation_grants SET stage_tokens = {emptyTextArr} WHERE {grantWhere "" succId} AND cardinality(stage_tokens) > 0;
            RETURN;
          ELSIF v_existing.swapping_from = {predId.operation} THEN
            UPDATE {table}.group_evaluation_grants SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" predId};
            UPDATE {table}.group_evaluation_grants SET swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" succId} AND swapping_from = {predId.operation};
            RETURN;
          END IF;
        END IF;
        RAISE EXCEPTION 'conflicting group evaluation takeover swap';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" predId} AND held) THEN
        UPDATE {table}.group_evaluation_grants SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" predId};
        INSERT INTO {table}.group_evaluation_grants
          (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
        VALUES ({sqlUtf8Text succId.ledgerHistory}, {succId.request}, {succId.generation}, {succId.operation},
          {assignment}, {claimant}, {demandSql}, true, NULL, {emptyTextArr})
        ON CONFLICT (ledger_history, request_id, generation, operation) DO UPDATE
          SET assignment = EXCLUDED.assignment, claimant = EXCLUDED.claimant,
              demand = EXCLUDED.demand, held = true, swapping_from = NULL, stage_tokens = {emptyTextArr}
          WHERE NOT {table}.group_evaluation_grants.held;
        IF NOT EXISTS (SELECT 1 FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId} AND held AND {tupleMatch}) THEN
          RAISE EXCEPTION 'conflicting group evaluation takeover swap';
        END IF;
        IF {effectiveDemandViolationSql} THEN RAISE EXCEPTION 'hydra_group_budget_saturated'; END IF;
        RETURN;
      END IF;
      RAISE EXCEPTION 'missing staged group evaluation takeover swap';
    END $gep_swap_done$;
    SELECT 'completed'"
  unless (← managedTx sql false) == "completed" do
    throw (IO.userError "unconfirmed group evaluation takeover swap completion")

private def readLocalGrantStatus (ledgerReadTx : Tx) (id : GrantId) : IO String := do
  ledgerReadTx s!"
    SELECT COALESCE((
      SELECT CASE WHEN held THEN 'held' ELSE 'released' END FROM {table}.slot_grants
      WHERE request_id = {id.request} AND generation = {id.generation} AND operation = {id.operation}
    ), 'absent')" true

/-- Cancel this caller's `stageToken` lease on a staged takeover swap after
checking `ledgerReadTx` first:
- If `succId` committed (`held`) and `predId` is no longer held, finalizes the swap.
- If `succId` is not locally held, removes only `stageToken` from `stage_tokens`,
  and deletes (when absent) or unholds (when released) `succId` only when no
  other caller's token remains (`cardinality(stage_tokens) = 0`). -/
public def cancelTakeoverSwap (managedTx ledgerReadTx : Tx) (predId succId : GrantId)
    (stageToken : String) : IO Unit := do
  let tokSql ← checkStageToken stageToken
  let succStatus ← readLocalGrantStatus ledgerReadTx succId
  if succStatus == "held" then
    if (← readLocalGrantStatus ledgerReadTx predId) != "held" then
      completeTakeoverSwap managedTx predId succId
    return
  let dropStmt :=
    if succStatus == "absent" then
      s!"DELETE FROM {table}.group_evaluation_grants WHERE {grantWhere "" succId} AND swapping_from = {predId.operation} AND cardinality(stage_tokens) = 0;"
    else
      s!"UPDATE {table}.group_evaluation_grants SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantWhere "" succId} AND swapping_from = {predId.operation} AND cardinality(stage_tokens) = 0;"
  let sql := s!"
    DO $gep_swap_cancel$
    BEGIN
      PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'missing group evaluation budget pool'; END IF;
      UPDATE {table}.group_evaluation_grants
        SET stage_tokens = array_remove(stage_tokens, {tokSql})
        WHERE {grantWhere "" succId} AND swapping_from = {predId.operation};
      {dropStmt}
    END $gep_swap_cancel$;
    SELECT 'cancelled'"
  unless (← managedTx sql false) == "cancelled" do
    throw (IO.userError "unconfirmed group evaluation takeover swap cancellation")

private structure HeldRow where
  request : UInt64
  generation : UInt64
  operation : UInt64
  swappingFrom : Option UInt64
  deriving FromJson, ToJson

private structure LocalHeldRow where
  request : UInt64
  generation : UInt64
  operation : UInt64
  assignment : Nat
  claimant : UInt64
  descriptor : String
  deriving FromJson

private structure LocalCheck where
  request : UInt64
  generation : UInt64
  operation : UInt64
  swappingFrom : Option UInt64
  slotStatus : String
  reqState : String
  predHeld : Bool
  deriving FromJson

private structure LedgerSnapshot where
  localHeld : Array LocalHeldRow
  checks : Array LocalCheck
  deriving FromJson

/-- Reconcile every `held = true` row for `ledgerHistory` against a single
consistent PostgreSQL snapshot read from `ledgerReadTx`. Upserts missing or
unheld locally-held rows (`WHERE NOT held`), finalizes swaps whose predecessor
is released locally, and releases rows confirmed unheld locally. -/
public def reconcileLane (managedTx ledgerReadTx : Tx) (ledgerHistory : String)
    (releaseIfAbsent : Bool := false) : IO Nat := do
  let rawHeld ← managedTx s!"
    SELECT COALESCE(json_agg(json_build_object(
      'request', request_id::text, 'generation', generation::text,
      'operation', operation::text, 'swappingFrom', swapping_from::text
    )), '[]'::json)::text
    FROM {table}.group_evaluation_grants
    WHERE ledger_history = {sqlUtf8Text ledgerHistory} AND held" true
  let heldRows : Array HeldRow ← IO.ofExcept ((Json.parse rawHeld).bind fromJson?)
  let checksExpr :=
    if heldRows.isEmpty then "'[]'::json"
    else
      let valuesSql := sqlValues (heldRows.toList.map fun h =>
        s!"({h.request}::numeric, {h.generation}::numeric, {h.operation}::numeric, {sqlOptUInt64 h.swappingFrom}::numeric)")
      s!"COALESCE((SELECT json_agg(json_build_object(
        'request', h.request_id::text, 'generation', h.generation::text,
        'operation', h.operation::text, 'swappingFrom', h.swapping_from::text,
        'slotStatus', CASE WHEN sg.request_id IS NULL THEN 'absent' WHEN sg.held THEN 'held' ELSE 'released' END,
        'reqState', COALESCE(rr.state, 'absent'),
        'predHeld', COALESCE((SELECT psg.held FROM {table}.slot_grants psg
          WHERE psg.request_id = h.request_id AND psg.generation = h.generation AND psg.operation = h.swapping_from), false)))
        FROM (VALUES {valuesSql}) AS h(request_id, generation, operation, swapping_from)
        LEFT JOIN {table}.slot_grants sg ON sg.request_id = h.request_id AND sg.generation = h.generation AND sg.operation = h.operation
        LEFT JOIN {table}.recoverable_requests rr ON rr.request_id = h.request_id AND rr.generation = h.generation), '[]'::json)"
  let rawSnap ← ledgerReadTx s!"
    SELECT json_build_object(
      'localHeld', COALESCE((SELECT json_agg(json_build_object(
        'request', sg.request_id::text, 'generation', sg.generation::text,
        'operation', sg.operation::text, 'assignment', rg.assignment,
        'claimant', rg.claimant::text, 'descriptor', convert_from(rg.descriptor, 'UTF8')))
        FROM {table}.slot_grants sg JOIN {table}.recoverable_grants rg USING (request_id, generation, operation)
        WHERE sg.held), '[]'::json),
      'checks', {checksExpr})::text" true
  let snap : LedgerSnapshot ← IO.ofExcept ((Json.parse rawSnap).bind fromJson?)
  let localHeld := snap.localHeld
  if heldRows.isEmpty && localHeld.isEmpty then return 0
  let missingLocal := localHeld.any fun lr =>
    !heldRows.any fun h => h.request == lr.request && h.generation == lr.generation && h.operation == lr.operation
  let mut toRelease : Array (UInt64 × UInt64 × UInt64) := #[]
  let mut toFinalize : Array (UInt64 × UInt64 × UInt64 × UInt64) := #[]
  for c in snap.checks do
    let isTerminal := c.reqState == "succeeded" || c.reqState == "failed" || c.reqState == "cancelled"
    if c.slotStatus == "released" || (isTerminal && c.slotStatus != "held") ||
        (releaseIfAbsent && c.slotStatus == "absent" && c.swappingFrom.isNone) then
      toRelease := toRelease.push (c.request, c.generation, c.operation)
    else if let some predOp := c.swappingFrom then
      if c.slotStatus == "held" && !c.predHeld then
        toFinalize := toFinalize.push (c.request, c.generation, c.operation, predOp)
  if !missingLocal && toRelease.isEmpty && toFinalize.isEmpty then return 0
  let upsertSql ← if localHeld.isEmpty then pure "" else do
    let rows ← localHeld.toList.mapM fun lr => do
      let d ← IO.ofExcept do
        let decoded ← ResourceReservation.Binding.decode lr.descriptor
        canonicalDemand decoded.demand
      pure s!"({lr.request}::numeric, {lr.generation}::numeric, {lr.operation}::numeric, {lr.assignment}::bigint, {lr.claimant}::numeric, {sqlCanonicalDemand d})"
    pure s!"
      INSERT INTO {table}.group_evaluation_grants
        (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
      SELECT {sqlUtf8Text ledgerHistory}, v.request_id, v.generation, v.operation,
        v.assignment, v.claimant, v.demand, true, NULL, {emptyTextArr}
      FROM (VALUES {sqlValues rows}) AS v(request_id, generation, operation, assignment, claimant, demand)
      ON CONFLICT (ledger_history, request_id, generation, operation) DO UPDATE
        SET assignment = EXCLUDED.assignment, claimant = EXCLUDED.claimant,
            demand = EXCLUDED.demand, held = true, swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE NOT {table}.group_evaluation_grants.held;"
  let finalizeSql := if toFinalize.isEmpty then "" else
    let vals := sqlValues (toFinalize.toList.map fun (r, g, o, p) =>
      s!"({r}::numeric, {g}::numeric, {o}::numeric, {p}::numeric)")
    s!"UPDATE {table}.group_evaluation_grants ge SET swapping_from = NULL, stage_tokens = {emptyTextArr}
       FROM (VALUES {vals}) AS v(request_id, generation, operation, pred_op)
       WHERE ge.ledger_history = {sqlUtf8Text ledgerHistory} AND ge.request_id = v.request_id
         AND ge.generation = v.generation AND ge.operation = v.operation
         AND ge.swapping_from = v.pred_op AND ge.held;"
  let releaseSql := if toRelease.isEmpty then "" else
    let vals := sqlValues (toRelease.toList.map fun (r, g, o) =>
      s!"({r}::numeric, {g}::numeric, {o}::numeric)")
    s!"UPDATE {table}.group_evaluation_grants ge SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
       FROM (VALUES {vals}) AS v(request_id, generation, operation)
       WHERE ge.ledger_history = {sqlUtf8Text ledgerHistory} AND ge.request_id = v.request_id
         AND ge.generation = v.generation AND ge.operation = v.operation AND ge.held;
       GET DIAGNOSTICS v_rel = ROW_COUNT;"
  let reply ← managedTx s!"
    DO $gep_reconcile$
    DECLARE v_rel bigint := 0;
    BEGIN
      PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'missing group evaluation budget pool'; END IF;
      {upsertSql}
      {finalizeSql}
      {releaseSql}
      PERFORM set_config('hydra.gep_reconcile_count', v_rel::text, true);
    END $gep_reconcile$;
    SELECT current_setting('hydra.gep_reconcile_count')" false
  Hydra.Sql.parseNatIO "invalid group evaluation reconcile count" reply

/-- Release a single group hold only after querying `ledgerReadTx` first to
confirm it is NOT held locally (preserving `[group_held >= local_held]`).
If another operation on `(id.request, id.generation)` is locally held,
delegates to `reconcileLane` so a cancelled staged swap cannot drop coverage. -/
public def releaseHold (managedTx ledgerReadTx : Tx) (id : GrantId)
    (releaseIfAbsent : Bool := false) : IO Unit := do
  let status ← readLocalGrantStatus ledgerReadTx id
  match status with
  | "held" => return
  | "absent" => if !releaseIfAbsent then return
  | "released" => pure ()
  | other => throw (IO.userError s!"unexpected local grant status: {other}")
  match ← ledgerReadTx s!"
    SELECT EXISTS (
      SELECT 1 FROM {table}.slot_grants
      WHERE request_id = {id.request} AND generation = {id.generation}
        AND operation <> {id.operation} AND held
    )" true with
  | "t" =>
    discard <| reconcileLane managedTx ledgerReadTx id.ledgerHistory
    return
  | "f" => pure ()
  | other => throw (IO.userError s!"unexpected peer local grant status: {other}")
  let sql := s!"
    DO $gep_rel$
    BEGIN
      PERFORM 1 FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing group evaluation budget pool';
      END IF;
      UPDATE {table}.group_evaluation_grants
        SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE {grantWhere "" id} AND held;
    END $gep_rel$;
    SELECT 'released'"
  unless (← managedTx sql false) == "released" do
    throw (IO.userError "unconfirmed group evaluation hold release")

private structure RawPoolRow where
  pool : String
  resourceLimits : Array Limit
  maxPerLane : Option Nat
  deriving FromJson

private structure RawGrantRow where
  ledgerHistory : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  assignment : Nat
  claimant : UInt64
  demand : Array Charge
  held : Bool
  swappingFrom : Option UInt64
  stageTokens : Array String := #[]
  deriving FromJson

private def countQueuedForLane (lane : LaneSpec) (ledgerReadTx : Tx)
    (registryReadTx? : Option Tx) : IO (Option Nat) := do
  let some regTx := registryReadTx? | return none
  let scopeStr := (toJson (lane.project, lane.jobset)).compress
  let rawInvs ← regTx s!"
    SELECT COALESCE(json_agg(invocation::text), '[]'::json)::text
    FROM hydra_jobset_run_registry.runs
    WHERE scope = {sqlBytes scopeStr.toUTF8}
      AND invocation BETWEEN {lane.firstInvocation} AND {lane.lastInvocation}" true
  let invs : Array UInt64 ← IO.ofExcept ((Json.parse rawInvs).bind fromJson?)
  if invs.isEmpty then return some 0
  let vals := sqlValues (invs.toList.map fun i => s!"({i}::numeric)")
  let reply ← ledgerReadTx s!"
    SELECT count(*)::text
    FROM (VALUES {vals}) AS r(invocation)
    WHERE NOT EXISTS (
      SELECT 1 FROM {table}.recoverable_requests rr
      WHERE rr.request_id = r.invocation AND rr.generation = 0
        AND rr.state IN ('pending', 'succeeded', 'failed', 'cancelled')
    )" true
  return some (← Hydra.Sql.parseNatIO "invalid queued registrations count" reply)

/-- Read-only operator inspection snapshot matching `GroupEvaluationBudget.Snapshot`. -/
public def inspect (managedReadTx : Tx) (laneReaders : Array (LaneSpec × Tx × Option Tx)) :
    IO Json := do
  let raw ← managedReadTx s!"
    SELECT json_build_object(
      'poolRow', (SELECT json_build_object(
          'pool', pool,
          'resourceLimits', resource_limits,
          'maxPerLane', max_per_lane
        ) FROM {table}.group_evaluation_pool WHERE singleton),
      'lanes', COALESCE((SELECT json_agg(json_build_object(
          'project', project,
          'jobset', jobset,
          'ledgerHistory', ledger_history,
          'evaluationOrigin', evaluation_origin,
          'firstInvocation', first_invocation::text,
          'lastInvocation', last_invocation::text
        ) ORDER BY first_invocation) FROM {table}.group_evaluation_lanes), '[]'::json),
      'grants', COALESCE((SELECT json_agg(json_build_object(
          'ledgerHistory', ledger_history,
          'request', request_id::text,
          'generation', generation::text,
          'operation', operation::text,
          'assignment', assignment,
          'claimant', claimant::text,
          'demand', demand,
          'held', held,
          'swappingFrom', swapping_from::text,
          'stageTokens', COALESCE(to_json(stage_tokens), '[]'::json)
        ) ORDER BY ledger_history, request_id, generation, operation)
        FROM {table}.group_evaluation_grants WHERE held), '[]'::json)
    )::text" true
  let obj ← IO.ofExcept (Json.parse raw)
  let poolJson ← IO.ofExcept (obj.getObjVal? "poolRow")
  if poolJson == .null then
    throw (IO.userError "missing group evaluation budget pool")
  let poolRow : RawPoolRow ← IO.ofExcept (fromJson? poolJson)
  let policy : Policy := ⟨poolRow.pool, poolRow.resourceLimits, poolRow.maxPerLane⟩
  let lanes : Array LaneSpec ← IO.ofExcept (obj.getObjValAs? (Array LaneSpec) "lanes")
  let rawGrants : Array RawGrantRow ← IO.ofExcept (obj.getObjValAs? (Array RawGrantRow) "grants")
  let grants : Array HoldEntry := rawGrants.map fun g =>
    ⟨⟨g.ledgerHistory, g.request, g.generation, g.operation⟩,
      g.assignment, g.claimant, g.demand, g.held, g.swappingFrom, g.stageTokens⟩
  let state : State := ⟨policy, lanes, grants⟩
  let mut laneObs : Array LaneObservation := #[]
  for lane in lanes do
    let laneGrants := grants.filter (·.id.ledgerHistory == lane.ledgerHistory)
    let laneUsed := policy.canonicalLimits.map fun lim =>
      ⟨lim.name, effectiveDemand laneGrants lim.name⟩
    let queued ← match laneReaders.find? (fun (spec, _, _) => spec == lane) with
      | some (_, ledTx, regTx?) => countQueuedForLane lane ledTx regTx?
      | none => pure none
    laneObs := laneObs.push ⟨lane.project, lane.jobset, lane.ledgerHistory,
      laneHeldCount grants lane.ledgerHistory, laneUsed, queued⟩
  let snap : Snapshot := {
    pool := policy.pool
    resourceLimits := policy.canonicalLimits
    maxPerLane := policy.maxPerLane
    usedUnits := state.usedUnits
    availableUnits := state.availableUnits
    enrolledLanes := laneObs
    heldGrants := grants
  }
  return toJson snap

end Hydra.Controller.GroupEvaluationBudget.Postgres
