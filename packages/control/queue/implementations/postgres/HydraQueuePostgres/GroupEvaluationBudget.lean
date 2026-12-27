module

public import HydraQueue.GroupEvaluationBudget
public import HydraCompletionPostgres.ResourceReserved
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraSqlApi.Session
public import HydraSqlPostgres.Codec
public import HydraSqlPostgres.Service
public import HydraSqlPostgres.Transaction
import HydraFoundation.Distinct
import Lean.Data.Json

/-! PostgreSQL adapter for opt-in durable group evaluation admission budgets
shared across independent jobset lanes on the `managed` database.

Every mutation runs inside an interactive `Hydra.Sql.Session` transaction
locking the singleton `{table}.group_evaluation_pool` row `FOR UPDATE`, loading
state into Lean, applying the verified pure transitions from
`Hydra.Controller.GroupEvaluationBudget.State`, and writing parameterized
`INSERT`/`UPDATE`/`DELETE` statements. The monotone invariant
`[group_held >= local_held]` is preserved by consulting the source evaluator
ledger read-only before releasing any group hold. -/

namespace Hydra.Controller.GroupEvaluationBudget.Postgres

open Lean (Json ToJson FromJson toJson fromJson?)
open Hydra.Completion
open Hydra.Completion.ResourceReservation (Charge Limit)
open Hydra.Sql (ConnTx Session SqlParam)
open Hydra.Sql.Postgres (Transaction sqlBytes sqlUtf8Text sqlHex? immutableTableTriggerSql withSchemaLockSql)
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

private def optBigintParam : Option Nat → SqlParam
  | none => .null
  | some n => .text (toString n)

private def optUInt64Param : Option UInt64 → SqlParam
  | none => .null
  | some n => .text (toString n)

private def sqlOptBigint : Option Nat → String
  | none => "NULL"
  | some n => toString n

private def sqlOptUInt64 : Option UInt64 → String
  | none => "NULL"
  | some n => toString n

private def sqlJsonb (j : Json) : String :=
  s!"({sqlUtf8Text j.compress})::jsonb"

private def sqlCanonicalPolicyLimits (p : Policy) : String :=
  sqlJsonb (toJson p.canonicalLimits)

private def policyMatchCond (tblAlias : String) (wireHistory scope : String) (policy : Policy) : String :=
  s!"{tblAlias}.singleton
     AND {tblAlias}.wire_history = {sqlUtf8Text wireHistory}
     AND {tblAlias}.scope = {sqlUtf8Text scope}
     AND {tblAlias}.pool = {sqlUtf8Text policy.pool}
     AND {tblAlias}.resource_limits = {sqlCanonicalPolicyLimits policy}
     AND {tblAlias}.max_per_lane IS NOT DISTINCT FROM {sqlOptBigint policy.maxPerLane}"

private def checkStageToken (stageToken : String) : IO Unit := do
  unless !stageToken.trimAscii.isEmpty do
    throw (IO.userError "takeover swap stageToken must be non-empty")

private def checkSwapPair (predId succId : GrantId) : IO Unit := do
  unless predId.ledgerHistory == succId.ledgerHistory &&
      predId.request == succId.request &&
      predId.generation == succId.generation &&
      predId.operation != succId.operation do
    throw (IO.userError "takeover swap requires distinct operations on the same evaluation request")

private def sqlValues (rows : List String) : String :=
  String.intercalate "," rows

private def emptyTextArr : String := "'{}'::text[]"

private def ensureStageTokensColumn (tx : ConnTx) : IO Unit := do
  let existing ← tx.queryOneRow? s!"
    SELECT 1 FROM information_schema.columns
    WHERE table_schema = '{table}' AND table_name = 'group_evaluation_grants'
      AND column_name = 'stage_tokens'"
  if existing.isNone then
    tx.execSql s!"ALTER TABLE {table}.group_evaluation_grants
      ADD COLUMN IF NOT EXISTS stage_tokens text[] NOT NULL DEFAULT {emptyTextArr};"

private def parseRequiredCell (row : Array (Option String)) (idx : Nat) (label : String) : IO String :=
  match row[idx]? with
  | some (some v) => pure v
  | _ => throw (IO.userError s!"missing group evaluation budget column: {label}")

private def parseOptCell (row : Array (Option String)) (idx : Nat) : Option String :=
  match row[idx]? with
  | some v => v
  | none => none

private def parseUInt64Cell (row : Array (Option String)) (idx : Nat) (label : String) : IO UInt64 := do
  let raw ← parseRequiredCell row idx label
  let some n := Hydra.Sql.parseUInt64 raw
    | throw (IO.userError s!"invalid uint64 in group evaluation budget column {label}: {raw}")
  return n

private def parseNatCell (row : Array (Option String)) (idx : Nat) (label : String) : IO Nat := do
  Hydra.Sql.parseNatIO s!"invalid nat in group evaluation budget column {label}"
    (← parseRequiredCell row idx label)

private def parseBoolCell (row : Array (Option String)) (idx : Nat) (label : String) : IO Bool := do
  match ← parseRequiredCell row idx label with
  | "t" | "true" => return true
  | "f" | "false" => return false
  | other => throw (IO.userError s!"invalid bool in group evaluation budget column {label}: {other}")

private def parseJsonCell {α : Type} [FromJson α] (row : Array (Option String)) (idx : Nat)
    (label : String) : IO α := do
  let raw ← parseRequiredCell row idx label
  IO.ofExcept ((Json.parse raw).bind fromJson?)

private def lockPoolRow (tx : ConnTx) : IO (Array (Option String)) := do
  let some row ← tx.queryOneRow? s!"
    SELECT wire_history, scope, pool, resource_limits::text, max_per_lane::text
    FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE"
    | throw (IO.userError "missing group evaluation budget pool")
  return row

private def lockPoolAndCheck (tx : ConnTx) (policy : Policy)
    (binding? : Option (String × String) := none) : IO Unit := do
  let row ← lockPoolRow tx
  let dbPool ← parseRequiredCell row 2 "pool"
  let dbLimits : Array Limit ← parseJsonCell row 3 "resource_limits"
  let dbMaxLane : Option Nat ← match parseOptCell row 4 with
    | none => pure none
    | some s => some <$> Hydra.Sql.parseNatIO "invalid max_per_lane" s
  let dbPolicy : Policy := ⟨dbPool, dbLimits, dbMaxLane⟩
  match binding? with
  | some (wireHistory, scope) =>
    let dbWire ← parseRequiredCell row 0 "wire_history"
    let dbScope ← parseRequiredCell row 1 "scope"
    unless dbWire == wireHistory && dbScope == scope && dbPolicy.equiv policy do
      throw (IO.userError "group evaluation budget pool binding or policy mismatch")
  | none =>
    unless dbPolicy.equiv policy do
      throw (IO.userError "group evaluation budget policy mismatch")

private def loadLanes (tx : ConnTx) : IO (Array LaneSpec) := do
  let rows ← tx.queryCells s!"
    SELECT project, jobset, ledger_history, evaluation_origin,
      first_invocation::text, last_invocation::text
    FROM {table}.group_evaluation_lanes
    ORDER BY first_invocation" #[]
  rows.mapM fun r => do
    return ⟨← parseRequiredCell r 0 "project",
      ← parseRequiredCell r 1 "jobset",
      ← parseRequiredCell r 2 "ledger_history",
      ← parseRequiredCell r 3 "evaluation_origin",
      ← parseUInt64Cell r 4 "first_invocation",
      ← parseUInt64Cell r 5 "last_invocation"⟩

private def decodeHoldRow (r : Array (Option String)) : IO HoldEntry := do
  let id : GrantId := ⟨← parseRequiredCell r 0 "ledger_history",
    ← parseUInt64Cell r 1 "request_id",
    ← parseUInt64Cell r 2 "generation",
    ← parseUInt64Cell r 3 "operation"⟩
  let assignment ← parseNatCell r 4 "assignment"
  let claimant ← parseUInt64Cell r 5 "claimant"
  let demand : Array Charge ← parseJsonCell r 6 "demand"
  let held ← parseBoolCell r 7 "held"
  let swappingFrom : Option UInt64 ← match parseOptCell r 8 with
    | none => pure none
    | some s =>
      let some n := Hydra.Sql.parseUInt64 s
        | throw (IO.userError s!"invalid swapping_from: {s}")
      pure (some n)
  let stageTokens : Array String ← parseJsonCell r 9 "stage_tokens"
  return ⟨id, assignment, claimant, demand, held, swappingFrom, stageTokens⟩

private def grantSelectCols : String :=
  "ledger_history, request_id::text, generation::text, operation::text,
   assignment::text, claimant::text, demand::text, held, swapping_from::text,
   COALESCE(to_json(stage_tokens), '[]'::json)::text"

private def grantKeyWhere : String :=
  "ledger_history = $1 AND request_id = $2::numeric AND generation = $3::numeric AND operation = $4::numeric"

private def grantKeyParams (id : GrantId) : Array SqlParam :=
  #[.text id.ledgerHistory, .text (toString id.request),
    .text (toString id.generation), .text (toString id.operation)]

private def loadHeldAndTarget (tx : ConnTx) (targets : Array GrantId) : IO (Array HoldEntry) := do
  let mut rows ← tx.queryCells s!"
    SELECT {grantSelectCols} FROM {table}.group_evaluation_grants WHERE held" #[]
  for target in targets do
    let extra ← tx.queryCells s!"
      SELECT {grantSelectCols} FROM {table}.group_evaluation_grants WHERE NOT held AND {grantKeyWhere}"
      (grantKeyParams target)
    rows := rows ++ extra
  rows.mapM decodeHoldRow

private def loadGrant? (tx : ConnTx) (id : GrantId) : IO (Option HoldEntry) := do
  let some row ← tx.queryOneRow? s!"
    SELECT {grantSelectCols} FROM {table}.group_evaluation_grants WHERE {grantKeyWhere}"
    (grantKeyParams id) | return none
  return some (← decodeHoldRow row)

private def upsertGrant (tx : ConnTx) (id : GrantId) (assignment : Nat) (claimant : UInt64)
    (demand : Array Charge) (swappingFrom : Option UInt64) (stageTokens : Array String)
    (onlyIfUnheld : Bool := false) : IO Unit := do
  let cond := if onlyIfUnheld then s!"WHERE NOT {table}.group_evaluation_grants.held" else ""
  tx.execParams s!"
    INSERT INTO {table}.group_evaluation_grants
      (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
    VALUES ($1, $2::numeric, $3::numeric, $4::numeric, $5::bigint, $6::numeric, $7::jsonb, true, $8::numeric, $9)
    ON CONFLICT (ledger_history, request_id, generation, operation) DO UPDATE
      SET assignment = EXCLUDED.assignment, claimant = EXCLUDED.claimant,
          demand = EXCLUDED.demand, held = true, swapping_from = EXCLUDED.swapping_from,
          stage_tokens = EXCLUDED.stage_tokens
      {cond}"
    #[.text id.ledgerHistory, .text (toString id.request), .text (toString id.generation),
      .text (toString id.operation), .text (toString assignment), .text (toString claimant),
      .text (toJson demand).compress, optUInt64Param swappingFrom, .textArray stageTokens]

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
public def provisionPool (managedSession : Session) (wireHistory scope : String) (policy : Policy) :
    IO Unit := do
  let policy ← validatePolicy policy
  let ddl := withSchemaLockSql s!"{table}.group_evaluation_pool" s!"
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
    CREATE INDEX IF NOT EXISTS group_evaluation_grants_held_idx
      ON {table}.group_evaluation_grants (held) WHERE held;
    CREATE UNIQUE INDEX IF NOT EXISTS group_evaluation_grants_active_swap_idx
      ON {table}.group_evaluation_grants (ledger_history, request_id, generation, swapping_from)
      WHERE held AND swapping_from IS NOT NULL;"
  managedSession.withWrite fun tx => do
    tx.execSql ddl
    ensureStageTokensColumn tx
    tx.execParams s!"
      INSERT INTO {table}.group_evaluation_pool (singleton, wire_history, scope, pool, resource_limits, max_per_lane)
      VALUES (true, $1, $2, $3, $4::jsonb, $5::bigint)
      ON CONFLICT (singleton) DO NOTHING"
      #[.text wireHistory, .text scope, .text policy.pool,
        .text (toJson policy.canonicalLimits).compress, optBigintParam policy.maxPerLane]
    lockPoolAndCheck tx policy (some (wireHistory, scope))
    tx.execSql <|
      immutableTableTriggerSql table "retain_group_eval_pool" "retain_group_eval_pool"
        "group_evaluation_pool" "immutable group evaluation pool" (ifMissing := true)
      ++ "\n" ++
      immutableTableTriggerSql table "retain_group_eval_pool" "retain_group_eval_lanes"
        "group_evaluation_lanes" "immutable group evaluation lane" (ifMissing := true)
        (createFunction := false)

/-- Enroll one jobset lane into the existing group evaluation budget pool.
Checks exact pool binding, distinct `(project, jobset)`, distinct
`ledgerHistory`, distinct `evaluationOrigin`, and disjoint inclusive
`[firstInvocation, lastInvocation]` against all enrolled lanes via pure
`State.enrollLane`. Idempotent on exact matching `LaneSpec`. -/
public def enrollLane (managedSession : Session) (wireHistory scope : String) (policy : Policy)
    (lane : LaneSpec) : IO Unit := do
  let policy ← validatePolicy policy
  validateLaneSpec lane
  managedSession.withWrite fun tx => do
    lockPoolAndCheck tx policy (some (wireHistory, scope))
    ensureStageTokensColumn tx
    let lanes ← loadLanes tx
    let next ← IO.ofExcept (State.enrollLane ⟨policy, lanes, #[]⟩ lane)
    if next.lanes.size > lanes.size then
      tx.execParams s!"
        INSERT INTO {table}.group_evaluation_lanes
          (project, jobset, ledger_history, evaluation_origin, first_invocation, last_invocation)
        VALUES ($1, $2, $3, $4, $5::numeric, $6::numeric)"
        #[.text lane.project, .text lane.jobset, .text lane.ledgerHistory,
          .text lane.evaluationOrigin, .text (toString lane.firstInvocation),
          .text (toString lane.lastInvocation)]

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
public def setupProvision (managedSession : Session) (wireHistory scope : String) (policy : Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit := do
  let lane ← buildLaneSpec project jobset ledgerHistory evaluationOrigin alloc
  provisionPool managedSession wireHistory scope policy
  enrollLane managedSession wireHistory scope policy lane

/-- Attach helper: enforce that both pool and config specify the group budget
together (or neither does), then idempotently enroll the lane. -/
public def attachEnroll (managedTx : Tx) (managedSession : Session) (wireHistory scope : String)
    (policy? : Option Policy) (project jobset ledgerHistory evaluationOrigin : String)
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
    enrollLane managedSession wireHistory scope policy lane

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

/-- Require a PostgreSQL service (yielding an interactive `Hydra.Sql.Session`)
when a group evaluation budget policy is active. -/
public def requireService (service? : Option Hydra.Sql.Postgres.Service) : IO Hydra.Sql.Postgres.Service :=
  match service? with
  | some s => pure s
  | none => throw (IO.userError "group evaluation budget requires an interactive SQL session")

/-- Acquire a hold in the shared group budget via pure `State.acquire`.
Returns `true` if granted or idempotently replayed; returns `false` if
saturated (leaving DB untouched). Throws on unknown lane, mismatched pool
policy, or conflicting existing row. -/
public def acquireHold (managedSession : Session) (policy : Policy) (id : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) : IO Bool := do
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? id.ledgerHistory)
  managedSession.withWrite fun tx => do
    lockPoolAndCheck tx policy
    let lanes ← loadLanes tx
    let grants ← loadHeldAndTarget tx #[id]
    let entry : HoldEntry := ⟨id, assignment, claimant, demand, true, none, #[]⟩
    match (⟨policy, lanes, grants⟩ : State).acquire entry with
    | .unknownLane => throw (IO.userError "unknown lane in group evaluation budget")
    | .conflicting => throw (IO.userError "conflicting group evaluation hold")
    | .saturated => return false
    | .granted _ true => return true
    | .granted _ false =>
      upsertGrant tx id assignment claimant demand none #[]
      return true

/-- Stage an atomic takeover swap replacing held `predId` with `succId` on the
same `(ledgerHistory, request, generation)` via pure `State.beginSwap`,
recording caller `stageToken` (deduplicated). Charges `max(pred, succ)` once
across the swapping pair. -/
public def beginTakeoverSwap (managedSession : Session) (policy : Policy)
    (predId succId : GrantId) (assignment : Nat) (claimant : UInt64)
    (demand : Array Charge) (stageToken : String) : IO Bool := do
  checkSwapPair predId succId
  checkStageToken stageToken
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? succId.ledgerHistory)
  managedSession.withWrite fun tx => do
    lockPoolAndCheck tx policy
    let lanes ← loadLanes tx
    let grants ← loadHeldAndTarget tx #[succId]
    let entry : HoldEntry := ⟨succId, assignment, claimant, demand, true, some predId.operation, #[stageToken]⟩
    match (⟨policy, lanes, grants⟩ : State).beginSwap entry predId.operation stageToken with
    | .missingPredecessor =>
      throw (IO.userError "missing held predecessor for group evaluation takeover swap")
    | .conflicting =>
      throw (IO.userError "conflicting group evaluation takeover swap")
    | .saturated => return false
    | .staged next true =>
      let prevTokens := (grants.find? (·.id == succId)).map (·.stageTokens) |>.getD #[]
      let nextTokens := (next.findGrant? succId).map (·.stageTokens) |>.getD #[]
      if nextTokens != prevTokens then
        tx.execParams s!"
          UPDATE {table}.group_evaluation_grants
          SET stage_tokens = $5
          WHERE ledger_history = $1 AND request_id = $2::numeric
            AND generation = $3::numeric AND operation = $4::numeric"
          (grantKeyParams succId ++ #[.textArray nextTokens])
      return true
    | .staged _ false =>
      upsertGrant tx succId assignment claimant demand (some predId.operation) #[stageToken]
      return true

private def clearStageTokens (tx : ConnTx) (succId : GrantId) : IO Unit :=
  tx.execParams s!"
    UPDATE {table}.group_evaluation_grants SET stage_tokens = {emptyTextArr}
    WHERE {grantKeyWhere} AND cardinality(stage_tokens) > 0"
    (grantKeyParams succId)

private def finalizeSwapRows (tx : ConnTx) (predId succId : GrantId) : IO Unit := do
  tx.execParams s!"
    UPDATE {table}.group_evaluation_grants
    SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
    WHERE {grantKeyWhere}" (grantKeyParams predId)
  tx.execParams s!"
    UPDATE {table}.group_evaluation_grants
    SET swapping_from = NULL, stage_tokens = {emptyTextArr}
    WHERE {grantKeyWhere} AND swapping_from = $5::numeric"
    (grantKeyParams succId ++ #[.text (toString predId.operation)])

/-- Finalize a staged takeover swap after the source ledger confirms `predId`
is released and `succId` is held: marks `predId` unheld and clears
`swapping_from` and `stage_tokens`. Idempotent on replay. -/
public def completeTakeoverSwap (managedSession : Session) (predId succId : GrantId) : IO Unit := do
  checkSwapPair predId succId
  managedSession.withWrite fun tx => do
    discard <| lockPoolRow tx
    let pred? ← loadGrant? tx predId
    let succ? ← loadGrant? tx succId
    let predHeld := pred?.any (·.held)
    match succ? with
    | some succ =>
      if succ.held && succ.swappingFrom.isNone && !predHeld then
        if !succ.stageTokens.isEmpty then clearStageTokens tx succId
        return
      if succ.held && succ.swappingFrom == some predId.operation then
        finalizeSwapRows tx predId succId
        return
    | none => pure ()
    throw (IO.userError "missing staged group evaluation takeover swap")

/-- Finalize a takeover swap after the source ledger confirms `predId` is
released and `succId` is held. Checks `(assignment, claimant, demand)` on any
existing held `succId` row, clears `stage_tokens`, and restores `succId` if
cancelled earlier while `predId` is still held. -/
public def completeTakeoverSwapWith (managedSession : Session) (policy : Policy)
    (predId succId : GrantId) (assignment : Nat) (claimant : UInt64)
    (demand : Array Charge) : IO Unit := do
  checkSwapPair predId succId
  let policy ← validatePolicy policy
  let demand ← IO.ofExcept (checkDemandFitsPolicy policy demand)
  discard <| IO.ofExcept (sqlHex? succId.ledgerHistory)
  managedSession.withWrite fun tx => do
    lockPoolAndCheck tx policy
    let lanes ← loadLanes tx
    let grants ← loadHeldAndTarget tx #[predId, succId]
    let predHeld := grants.any (fun e => e.id == predId && e.held)
    match grants.find? (·.id == succId) with
    | some succ =>
      if succ.held then
        if succ.assignment == assignment && succ.claimant == claimant && succ.demand == demand then
          if succ.swappingFrom.isNone && !predHeld then
            if !succ.stageTokens.isEmpty then clearStageTokens tx succId
            return
          if succ.swappingFrom == some predId.operation then
            finalizeSwapRows tx predId succId
            return
        throw (IO.userError "conflicting group evaluation takeover swap")
    | none => pure ()
    if predHeld then
      let swapped := upsertEntry
        (grants.map fun e =>
          if e.id == predId then { e with held := false, swappingFrom := none, stageTokens := #[] } else e)
        ⟨succId, assignment, claimant, demand, true, none, #[]⟩
      let candidate : State := ⟨policy, lanes, swapped⟩
      unless candidate.fitsPolicy do
        throw (IO.userError "hydra_group_budget_saturated")
      tx.execParams s!"
        UPDATE {table}.group_evaluation_grants
        SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE {grantKeyWhere}" (grantKeyParams predId)
      upsertGrant tx succId assignment claimant demand none #[] (onlyIfUnheld := true)
      return
    throw (IO.userError "missing staged group evaluation takeover swap")

private def readLocalGrantStatus (ledgerReadTx : Tx) (id : GrantId) : IO String := do
  ledgerReadTx s!"
    SELECT COALESCE((
      SELECT CASE WHEN held THEN 'held' ELSE 'released' END FROM {table}.slot_grants
      WHERE request_id = {id.request} AND generation = {id.generation} AND operation = {id.operation}
    ), 'absent')" true

/-- Cancel this caller's `stageToken` lease on a staged takeover swap after
checking `ledgerReadTx` first via pure `State.cancelSwap`. -/
public def cancelTakeoverSwap (managedSession : Session) (ledgerReadTx : Tx)
    (predId succId : GrantId) (stageToken : String) : IO Unit := do
  checkStageToken stageToken
  let succStatus ← readLocalGrantStatus ledgerReadTx succId
  if succStatus == "held" then
    if (← readLocalGrantStatus ledgerReadTx predId) != "held" then
      completeTakeoverSwap managedSession predId succId
    return
  managedSession.withWrite fun tx => do
    discard <| lockPoolRow tx
    let some succ ← loadGrant? tx succId | return
    unless succ.swappingFrom == some predId.operation do return
    let next := (⟨⟨"", #[], none⟩, #[], #[succ]⟩ : State).cancelSwap succId stageToken
    let some updated := next.findGrant? succId | return
    if updated.held then
      tx.execParams s!"
        UPDATE {table}.group_evaluation_grants
        SET stage_tokens = $5
        WHERE ledger_history = $1 AND request_id = $2::numeric
          AND generation = $3::numeric AND operation = $4::numeric
          AND swapping_from = $6::numeric"
        (grantKeyParams succId ++ #[.textArray updated.stageTokens, .text (toString predId.operation)])
    else if succStatus == "absent" then
      tx.execParams s!"
        DELETE FROM {table}.group_evaluation_grants
        WHERE ledger_history = $1 AND request_id = $2::numeric
          AND generation = $3::numeric AND operation = $4::numeric
          AND swapping_from = $5::numeric"
        (grantKeyParams succId ++ #[.text (toString predId.operation)])
    else
      tx.execParams s!"
        UPDATE {table}.group_evaluation_grants
        SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE ledger_history = $1 AND request_id = $2::numeric
          AND generation = $3::numeric AND operation = $4::numeric
          AND swapping_from = $5::numeric"
        (grantKeyParams succId ++ #[.text (toString predId.operation)])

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
public def reconcileLane (managedSession : Session) (ledgerReadTx : Tx) (ledgerHistory : String)
    (releaseIfAbsent : Bool := false) : IO Nat := do
  let heldRows ← managedSession.withRead fun tx => do
    let rows ← tx.queryCells s!"
      SELECT request_id::text, generation::text, operation::text, swapping_from::text
      FROM {table}.group_evaluation_grants
      WHERE ledger_history = $1 AND held" #[.text ledgerHistory]
    rows.mapM fun r => do
      let swappingFrom : Option UInt64 ← match parseOptCell r 3 with
        | none => pure none
        | some s =>
          let some n := Hydra.Sql.parseUInt64 s
            | throw (IO.userError s!"invalid swapping_from: {s}")
          pure (some n)
      return ({
        request := ← parseUInt64Cell r 0 "request_id"
        generation := ← parseUInt64Cell r 1 "generation"
        operation := ← parseUInt64Cell r 2 "operation"
        swappingFrom } : HeldRow)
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
  let decodedLocal ← localHeld.mapM fun lr => do
    let d ← IO.ofExcept do
      let decoded ← ResourceReservation.Binding.decode lr.descriptor
      canonicalDemand decoded.demand
    pure (lr, d)
  managedSession.withWrite fun tx => do
    discard <| lockPoolRow tx
    for (lr, d) in decodedLocal do
      upsertGrant tx ⟨ledgerHistory, lr.request, lr.generation, lr.operation⟩
        lr.assignment lr.claimant d none #[] (onlyIfUnheld := true)
    for (r, g, o, p) in toFinalize do
      tx.execParams s!"
        UPDATE {table}.group_evaluation_grants
        SET swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE ledger_history = $1 AND request_id = $2::numeric
          AND generation = $3::numeric AND operation = $4::numeric
          AND swapping_from = $5::numeric AND held"
        #[.text ledgerHistory, .text (toString r), .text (toString g),
          .text (toString o), .text (toString p)]
    let mut released : Nat := 0
    for (r, g, o) in toRelease do
      let rows ← tx.queryCells s!"
        UPDATE {table}.group_evaluation_grants
        SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
        WHERE ledger_history = $1 AND request_id = $2::numeric
          AND generation = $3::numeric AND operation = $4::numeric AND held
        RETURNING 1"
        #[.text ledgerHistory, .text (toString r), .text (toString g), .text (toString o)]
      released := released + rows.size
    return released

/-- Release a single group hold only after querying `ledgerReadTx` first to
confirm it is NOT held locally (preserving `[group_held >= local_held]`).
If another operation on `(id.request, id.generation)` is locally held,
delegates to `reconcileLane` so a cancelled staged swap cannot drop coverage. -/
public def releaseHold (managedSession : Session) (ledgerReadTx : Tx) (id : GrantId)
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
    discard <| reconcileLane managedSession ledgerReadTx id.ledgerHistory
    return
  | "f" => pure ()
  | other => throw (IO.userError s!"unexpected peer local grant status: {other}")
  managedSession.withWrite fun tx => do
    discard <| lockPoolRow tx
    tx.execParams s!"
      UPDATE {table}.group_evaluation_grants
      SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr}
      WHERE ledger_history = $1 AND request_id = $2::numeric
        AND generation = $3::numeric AND operation = $4::numeric AND held"
      (grantKeyParams id)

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
