module

public import HydraQueue.GroupEvaluationBudget
public import HydraCompletionPostgres.ResourceReserved
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraSqlApi.Session
public import HydraSqlPostgres.Codec
public import HydraSqlPostgres.Service
public import HydraSqlPostgres.Transaction
import HydraFoundation.Distinct
import HydraWorker.Control
import Lean.Data.Json

/-! PostgreSQL adapter for opt-in durable group evaluation admission budgets
shared across independent jobset lanes on the `managed` database.

Every mutation runs inside an interactive `Hydra.Sql.Session` transaction
locking the singleton `{table}.group_evaluation_pool` row `FOR UPDATE`, loading
state into Lean, applying the verified pure transitions from
`Hydra.Controller.GroupEvaluationBudget.State`, and writing parameterized
`INSERT`/`UPDATE`/`DELETE` statements. The intended coverage
condition is not implied by a read of the source evaluator
ledger alone. Retire only on monotone evidence; fence a caller at the
lane before relinquishing its managed lease. See `HydraQueuePostgresLaws.GroupEvaluationBudget`. -/

namespace Hydra.Controller.GroupEvaluationBudget.Postgres

open Lean (Json FromJson toJson fromJson?)
open Hydra.Completion
open Hydra.Completion.ResourceReservation (Canonical Charge Limit)
open Hydra.Sql (ConnTx Session SqlParam)
open Hydra.Sql.Postgres (Transaction sqlBytes sqlUtf8Text sqlHex? immutableTableTriggerSql withSchemaLockSql)
open Hydra.Controller.GroupEvaluationBudget

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "table" => ResourceReservedPostgres.table

/-- Validate and canonicalize a charge vector (nonblank distinct names, sorted). -/
public def canonicalDemand (demand : Array Charge) : Except String (Array Charge) := do
  let charges ← (Canonical.ofArray demand).mapError fun _ =>
    "group evaluation demand requires distinct nonblank resource names"
  return charges.entries

-- Retain the name index produced by the PostgreSQL validator, not just its sorted rows.
private def validatedLimits (policy : Policy) : IO (Canonical Limit) := do
  if policy.pool.trimAscii.isEmpty then
    throw (IO.userError "group evaluation budget pool name must be non-empty")
  let limits ← IO.ofExcept
    (Completion.Sql.validateLimits policy.pool policy.resourceLimits ResourceReservedPostgres.maximum)
  if let some cap := policy.maxPerLane then
    if cap == 0 then throw (IO.userError "group evaluation budget maxPerLane must be positive")
    unless cap ≤ Hydra.Config.maxSignedInt64 do
      throw (IO.userError "group evaluation budget maxPerLane exceeds signed 64-bit bound")
  return limits

/-- Validate a `Policy` and return it with sorted resource limits. -/
public def validatePolicy (policy : Policy) : IO Policy := do
  return { policy with resourceLimits := (← validatedLimits policy).entries }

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

private def optTextParam {α : Type} [ToString α] (value : Option α) : SqlParam :=
  value.elim .null (SqlParam.text ∘ toString)

private def sqlOpt {α : Type} [ToString α] (value : Option α) : String :=
  value.elim "NULL" toString

private def sqlJsonb (j : Json) : String := s!"({sqlUtf8Text j.compress})::jsonb"

private def policyMatchCond (tblAlias : String) (wireHistory scope : String) (policy : Policy) : String :=
  s!"{tblAlias}.singleton
     AND {tblAlias}.wire_history = {sqlUtf8Text wireHistory}
     AND {tblAlias}.scope = {sqlUtf8Text scope}
     AND {tblAlias}.pool = {sqlUtf8Text policy.pool}
     AND {tblAlias}.resource_limits = {sqlJsonb (toJson policy.canonicalLimits)}
     AND {tblAlias}.max_per_lane IS NOT DISTINCT FROM {sqlOpt policy.maxPerLane}"

private def checkStageToken (stageToken : String) : IO Unit := do
  unless !stageToken.trimAscii.isEmpty do
    throw (IO.userError "takeover swap stageToken must be non-empty")

private def checkSwapPair (predId succId : GrantId) : IO Unit := do
  unless predId.ledgerHistory == succId.ledgerHistory &&
      predId.request == succId.request &&
      predId.generation == succId.generation &&
      predId.operation != succId.operation do
    throw (IO.userError "takeover swap requires distinct operations on the same evaluation request")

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
  row[idx]?.join.getDM (throw (IO.userError s!"missing group evaluation budget column: {label}"))

private def parseUInt64Cell (row : Array (Option String)) (idx : Nat) (label : String) : IO UInt64 := do
  let raw ← parseRequiredCell row idx label
  (Hydra.Sql.parseUInt64 raw).getDM
    (throw (IO.userError s!"invalid uint64 in group evaluation budget column {label}: {raw}"))

private def parseOptUInt64Cell (row : Array (Option String)) (idx : Nat) (label : String) :
    IO (Option UInt64) :=
  row[idx]?.join.mapM fun s =>
    (Hydra.Sql.parseUInt64 s).getDM (throw (IO.userError s!"invalid {label}: {s}"))

private def parseBoolCell (row : Array (Option String)) (idx : Nat) (label : String) : IO Bool := do
  match ← parseRequiredCell row idx label with
  | "t" | "true" => return true
  | "f" | "false" => return false
  | other => throw (IO.userError s!"invalid bool in group evaluation budget column {label}: {other}")

private def validateGrantInput (policy : Policy) (ledgerHistory : String) (demand : Array Charge) :
    IO (Policy × Array Charge) := do
  let limits ← validatedLimits policy
  let sorted ← IO.ofExcept (canonicalDemand demand)
  unless sorted.all (fun c => limits.map.contains c.name && c.units ≤ Hydra.Config.maxSignedInt64) do
    throw (IO.userError "group evaluation demand references unconfigured resource or exceeds signed 64-bit bound")
  discard <| IO.ofExcept (sqlHex? ledgerHistory)
  return ({ policy with resourceLimits := limits.entries }, sorted)

private def lockPoolRow (tx : ConnTx) : IO (Array (Option String)) := do
  tx.execSql "SET LOCAL row_security = off"
  let some row ← tx.queryOneRow? s!"
    SELECT wire_history, scope, pool, resource_limits::text, max_per_lane::text
    FROM {table}.group_evaluation_pool WHERE singleton FOR UPDATE"
    | throw (IO.userError "missing group evaluation budget pool")
  return row

private def poolPolicy (row : Array (Option String)) : IO Policy := do
  return ⟨← parseRequiredCell row 2 "pool",
    ← Hydra.Config.parseJsonIO (← parseRequiredCell row 3 "resource_limits"),
    ← row[4]?.join.mapM (Hydra.Sql.parseNatIO "invalid max_per_lane")⟩

private def lockPoolAndCheck (tx : ConnTx) (policy : Policy)
    (binding? : Option (String × String) := none) : IO Unit := do
  let row ← lockPoolRow tx
  let dbPolicy ← poolPolicy row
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
    SELECT l.project, l.jobset, l.ledger_history, l.evaluation_origin,
      l.first_invocation::text, l.last_invocation::text
    FROM {table}.group_evaluation_lanes l
    ORDER BY l.first_invocation" #[]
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
  let assignment ← Hydra.Sql.parseNatIO "invalid nat in group evaluation budget column assignment"
    (← parseRequiredCell r 4 "assignment")
  let claimant ← parseUInt64Cell r 5 "claimant"
  let demand ← Hydra.Config.parseJsonIO (← parseRequiredCell r 6 "demand")
  let held ← parseBoolCell r 7 "held"
  let swappingFrom ← parseOptUInt64Cell r 8 "swapping_from"
  let stageTokens ← Hydra.Config.parseJsonIO (← parseRequiredCell r 9 "stage_tokens")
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
  let row ← tx.queryOneRow? s!"
    SELECT {grantSelectCols} FROM {table}.group_evaluation_grants WHERE {grantKeyWhere}"
    (grantKeyParams id)
  row.mapM decodeHoldRow

-- A retained inactive key is a tombstone, not a vacancy. A never-issued
-- reservation, in contrast, can be deleted under a definitive fence.
private def insertGrant (tx : ConnTx) (e : HoldEntry) : IO Unit := do
  tx.execParams s!"
    INSERT INTO {table}.group_evaluation_grants
      (ledger_history, request_id, generation, operation, assignment, claimant, demand, held, swapping_from, stage_tokens)
    VALUES ($1, $2::numeric, $3::numeric, $4::numeric, $5::bigint, $6::numeric, $7::jsonb, true, $8::numeric, $9)"
    (grantKeyParams e.id ++ #[.text (toString e.assignment), .text (toString e.claimant),
      .text (toJson e.demand).compress, optTextParam e.swappingFrom, .textArray e.stageTokens])

private def loadLockedState (tx : ConnTx) (policy : Policy) (targets : Array GrantId) :
    IO State := do
  lockPoolAndCheck tx policy
  return ⟨policy, ← loadLanes tx, ← loadHeldAndTarget tx targets⟩

/-- Check whether the shared group evaluation budget pool schema exists on `managed`. -/
public def hasGroupPool (managedTx : Tx) : IO Bool := do
  Hydra.Sql.parseBoolIO "t" "f" "unconfirmed group evaluation pool check"
    (← managedTx s!"SELECT to_regclass('{table}.group_evaluation_pool') IS NOT NULL" true)

/-- Provision the singleton group evaluation budget pool and its lane/grant
tables on `managed`. Idempotent when `(wireHistory, scope, policy)` match
exactly; throws on any mismatch. -/
public def provisionPool (managedSession : Session) (wireHistory scope : String) (policy : Policy) :
    IO Unit := do
  let policy ← validatePolicy policy
  -- Keep the schema advisory lock through commit. Even CREATE INDEX IF NOT
  -- EXISTS can hold ShareLock on grants; admission holds the pool row before
  -- inserting there. Only create the pool itself ahead of that common lock.
  let pool := withSchemaLockSql s!"{table}.group_evaluation_pool" s!"
    CREATE TABLE IF NOT EXISTS {table}.group_evaluation_pool (
      singleton boolean PRIMARY KEY CHECK (singleton),
      wire_history text NOT NULL,
      scope text NOT NULL,
      pool text NOT NULL,
      resource_limits jsonb NOT NULL,
      max_per_lane bigint CHECK (max_per_lane IS NULL OR max_per_lane > 0)
    );"
  let dependents := s!"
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
    tx.execSql pool
    tx.execParams s!"
      INSERT INTO {table}.group_evaluation_pool (singleton, wire_history, scope, pool, resource_limits, max_per_lane)
      VALUES (true, $1, $2, $3, $4::jsonb, $5::bigint)
      ON CONFLICT (singleton) DO NOTHING"
      #[.text wireHistory, .text scope, .text policy.pool,
        .text (toJson policy.canonicalLimits).compress, optTextParam policy.maxPerLane]
    lockPoolAndCheck tx policy (some (wireHistory, scope))
    tx.execSql dependents
    ensureStageTokensColumn tx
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

private def withMatchingPoolPolicy (managedTx : Tx) (policy? : Option Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) (k : Policy → LaneSpec → IO Unit) : IO Unit := do
  match ← hasGroupPool managedTx, policy? with
  | false, none => pure ()
  | true, none => throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
  | false, some _ => throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
  | true, some policy => k policy (← buildLaneSpec project jobset ledgerHistory evaluationOrigin alloc)

/-- Attach helper: enforce that both pool and config specify the group budget
together (or neither does), then idempotently enroll the lane. -/
public def attachEnroll (managedTx : Tx) (managedSession : Session) (wireHistory scope : String)
    (policy? : Option Policy) (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit :=
  withMatchingPoolPolicy managedTx policy? project jobset ledgerHistory evaluationOrigin alloc
    (enrollLane managedSession wireHistory scope)

/-- Read-only receipt/gateway verification helper matching `attachEnroll`. -/
public def verifySetupLane (managedReadTx : Tx) (wireHistory scope : String) (policy? : Option Policy)
    (project jobset ledgerHistory evaluationOrigin : String)
    (alloc : Option JobsetRunRegistry.Assignment) : IO Unit :=
  withMatchingPoolPolicy managedReadTx policy? project jobset ledgerHistory evaluationOrigin alloc
    (verifyEnrolledLane managedReadTx wireHistory scope)

/-- Require a PostgreSQL service (yielding an interactive `Hydra.Sql.Session`)
when a group evaluation budget policy is active. -/
public def requireService (service? : Option Hydra.Sql.Postgres.Service) : IO Hydra.Sql.Postgres.Service :=
  match service? with
  | some s => pure s
  | none => throw (IO.userError "group evaluation budget requires an interactive SQL session")

private def saveTokens (tx : ConnTx) (id : GrantId) (tokens : Array String) : IO Unit :=
  tx.execParams s!"UPDATE {table}.group_evaluation_grants SET stage_tokens = $5 WHERE {grantKeyWhere}"
    (grantKeyParams id ++ #[.textArray tokens])

/-- Acquire a hold in the shared group budget via pure `State.acquire`.
Returns `true` if granted or idempotently replayed; returns `false` if
saturated or definitively retired (leaving DB untouched). Throws on unknown lane, mismatched pool
policy, or conflicting existing row. -/
private def acquire (managedSession : Session) (policy : Policy) (id : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) (lease : Option String) : IO Bool := do
  let (policy, demand) ← validateGrantInput policy id.ledgerHistory demand
  managedSession.withWrite fun tx => do
    let st ← loadLockedState tx policy #[id]
    let entry : HoldEntry := ⟨id, assignment, claimant, demand, true, none, lease.toList.toArray⟩
    match st.acquire entry with
    | .unknownLane => throw (IO.userError "unknown lane in group evaluation budget")
    | .conflicting => throw (IO.userError "conflicting group evaluation hold")
    | .saturated | .retired => return false
    | .granted _ true =>
      let some row := st.findGrant? id | throw (IO.userError "missing group evaluation hold")
      -- A tokenless ordinary writer cannot participate in leased cancellation.
      unless row.stageTokens.isEmpty == lease.isNone do
        throw (IO.userError "incompatible group evaluation lease")
      if let some token := lease then
        let tokens := addStageToken row.stageTokens token
        if tokens != row.stageTokens then saveTokens tx id tokens
      return true
    | .granted _ false => insertGrant tx entry; return true

/-- Ordinary admission, with replay but no permission to revive a tombstone. -/
public def acquireHold (session : Session) (policy : Policy) (id : GrantId)
    (assignment : Nat) (claimant : UInt64) (demand : Array Charge) : IO Bool :=
  acquire session policy id assignment claimant demand none

/-- A separately funded successor may coexist with the predecessor. Its
caller lease protects an unconfirmed submission but gives no discount. -/
public def acquireSuccessor (session : Session) (policy : Policy) (id : GrantId)
    (claimant : UInt64) (demand : Array Charge) (token : String) : IO Bool := do
  checkStageToken token
  acquire session policy id 1 claimant demand (some token)

/-- Stage an atomic takeover swap replacing held `predId` with `succId` on the
same `(ledgerHistory, request, generation)` via pure `State.beginSwap`,
recording caller `stageToken` (deduplicated). Charges `max(pred, succ)` once
across the swapping pair. -/
public def beginTakeoverSwap (managedSession : Session) (policy : Policy)
    (predId succId : GrantId) (assignment : Nat) (claimant : UInt64)
    (demand : Array Charge) (stageToken : String) : IO Bool := do
  checkSwapPair predId succId
  checkStageToken stageToken
  let (policy, demand) ← validateGrantInput policy succId.ledgerHistory demand
  managedSession.withWrite fun tx => do
    let st ← loadLockedState tx policy #[succId]
    let entry : HoldEntry := ⟨succId, assignment, claimant, demand, true, some predId.operation, #[stageToken]⟩
    match st.beginSwap entry predId.operation stageToken with
    | .missingPredecessor => throw (IO.userError "missing held predecessor for group evaluation takeover swap")
    | .conflicting => throw (IO.userError "conflicting group evaluation takeover swap")
    | .saturated => return false
    | .staged next true =>
      let prevTokens := (st.findGrant? succId).map (·.stageTokens) |>.getD #[]
      let nextTokens := (next.findGrant? succId).map (·.stageTokens) |>.getD #[]
      if nextTokens != prevTokens then saveTokens tx succId nextTokens
      return true
    | .staged _ false => insertGrant tx entry; return true

private def releaseGrantSql : String :=
  s!"UPDATE {table}.group_evaluation_grants SET held = false, swapping_from = NULL, stage_tokens = {emptyTextArr} WHERE {grantKeyWhere}"

private def finalizeSql : String :=
  s!"UPDATE {table}.group_evaluation_grants SET swapping_from = NULL, stage_tokens = {emptyTextArr}
    WHERE {grantKeyWhere} AND swapping_from = $5::numeric AND held"

private def finalize (tx : ConnTx) (id : GrantId) (pred : UInt64) : IO Unit :=
  tx.execParams finalizeSql (grantKeyParams id ++ #[.text (toString pred)])

private def checkBinding (row expected : HoldEntry) : IO Unit := do
  unless row.id == expected.id && row.assignment == expected.assignment &&
      row.claimant == expected.claimant && row.demand == expected.demand do
    throw (IO.userError "conflicting group evaluation takeover swap")

-- Upgrade recovery only. A successor missing altogether (not a tombstone)
-- needs a released local primary still billed on managed. A concurrent
-- stage for another operation must not lose its paired primary here.
private def restore (tx : ConnTx) (policy : Policy) (predId : GrantId) (e : HoldEntry) : IO Unit := do
  let some pred ← loadGrant? tx predId | throw (IO.userError "missing takeover predecessor")
  unless pred.held && pred.assignment == 0 && pred.swappingFrom.isNone && e.assignment == 1 &&
      pred.claimant == e.claimant && (← tx.queryOneRow? s!"SELECT 1 FROM {table}.group_evaluation_grants
        WHERE ledger_history = $1 AND request_id = $2::numeric AND generation = $3::numeric
          AND swapping_from = $4::numeric AND held" (grantKeyParams predId)).isNone do
    throw (IO.userError "incompatible group evaluation takeover predecessor")
  discard <| validateGrantInput policy e.id.ledgerHistory e.demand
  insertGrant tx e

-- Check the post-image *inside* the transaction, including all lanes and
-- the per-lane cap. A failed check rolls back the entire repair batch.
private def checkCapacity (tx : ConnTx) (policy : Policy) : IO Unit := do
  let grants ← loadHeldAndTarget tx #[]
  unless (State.mk policy #[] grants).fitsPolicy do throw (IO.userError "hydra_group_budget_saturated")

/-- Billing is not revived if settlement beat the caller's confirmation. -/
public inductive Finalization where
  | active
  | retired
  deriving BEq

/-- After the exact lane exchange, finish the staged pair or replay its
finalization. Only a checked tuple can restore a missing legacy successor. -/
private def finish (session : Session) (pred id : GrantId) (expected : Option (Policy × HoldEntry)) : IO Finalization := do
  checkSwapPair pred id
  session.withWrite fun tx => do
    let policy ← poolPolicy (← lockPoolRow tx)
    if let some (p, _) := expected then
      unless policy.equiv p do throw (IO.userError "group evaluation budget policy mismatch")
    if let some row ← loadGrant? tx id then
      if let some (_, e) := expected then checkBinding row e
      if row.held && row.swappingFrom == some pred.operation then
        tx.execParams releaseGrantSql (grantKeyParams pred)
        finalize tx id pred.operation
        return .active
      if row.swappingFrom.isNone && row.stageTokens.isEmpty then
        let previous ← loadGrant? tx pred
        if previous.any (fun p => !p.held && p.assignment == 0) && row.assignment == 1 then
          if row.held then return .active
          if expected.isSome then return .retired
    else if let some (_, e) := expected then
      restore tx policy pred e
      tx.execParams releaseGrantSql (grantKeyParams pred)
      checkCapacity tx policy
      return .active
    throw (IO.userError "missing staged group evaluation takeover swap")

/-- Caller has verified the exact committed pair on the source ledger. -/
public def completeTakeoverSwap (managedSession : Session) (predId succId : GrantId) : IO Unit :=
  discard <| finish managedSession predId succId none

/-- As above, also check the canonical billing tuple on every replay. -/
public def completeTakeoverSwapWith (managedSession : Session) (policy : Policy)
    (predId succId : GrantId) (assignment : Nat) (claimant : UInt64)
    (demand : Array Charge) : IO Finalization := do
  let (policy, demand) ← validateGrantInput policy succId.ledgerHistory demand
  finish managedSession predId succId (some (policy, ⟨succId, assignment, claimant, demand, true, none, #[]⟩))

/-- Lane-local, immutable vetoes. Install while upgrading the protected
successor schema, before enabling any pooled takeovers. Drain old writers first. -/
public def installVetoes : String :=
  withSchemaLockSql s!"{table}.takeover_vetoes" s!"
    CREATE TABLE IF NOT EXISTS {table}.takeover_vetoes (
      request_id numeric(20,0), generation numeric(20,0), predecessor numeric(20,0), successor numeric(20,0),
      token bytea, PRIMARY KEY (request_id, generation, predecessor, successor, token));
    {immutableTableTriggerSql table "retain_veto" "retain_veto" "takeover_vetoes" "immutable takeover veto" (ifMissing := true)}"

private def veto (request generation pred succ : UInt64) (token : String) : String :=
  s!"({request}, {generation}, {pred}, {succ}, {Hydra.Sql.Postgres.sqlUtf8Bytes token})"

/-- This statement must run *after* the resource pool lock was acquired,
under READ COMMITTED, in the transaction that performs the exchange. -/
public def permitSwap (key : Key) (pred succ : UInt64) (token : String) : String :=
  s!"SET LOCAL row_security = off;
    DO $permit$ BEGIN
      IF current_setting('transaction_isolation') <> 'read committed' OR EXISTS (
        SELECT FROM {table}.takeover_vetoes WHERE (request_id, generation, predecessor, successor, token) = {veto key.request key.generation pred succ token})
      THEN RAISE EXCEPTION 'revoked or unconfirmed takeover permission'; END IF;
    END $permit$;"

private def laneGuard (history : String) : String :=
  s!"SET LOCAL row_security = off;
    DO $lane$ BEGIN
      IF pg_is_in_recovery() OR NOT EXISTS (SELECT FROM {table}.pool WHERE singleton
          AND encode(uuid_send(lineage),'hex') = {sqlUtf8Text history})
      THEN RAISE EXCEPTION 'wrong evaluation budget ledger'; END IF;
    END $lane$;"

private def revokeSql (pred succ : GrantId) (token : String) : String :=
  let entry := veto succ.request succ.generation pred.operation succ.operation token
  s!"{laneGuard succ.ledgerHistory}
    DO $fence$ BEGIN
      PERFORM FROM {table}.pool WHERE singleton FOR UPDATE NOWAIT;
      IF NOT FOUND THEN RAISE EXCEPTION 'missing resource pool'; END IF;
    END $fence$;
    DO $pred$ BEGIN
      IF NOT EXISTS (SELECT FROM {table}.recoverable_grants WHERE request_id = {pred.request}
          AND generation = {pred.generation} AND operation = {pred.operation} AND assignment = 0)
      THEN RAISE EXCEPTION 'wrong successor lease predecessor'; END IF;
    END $pred$;
    INSERT INTO {table}.takeover_vetoes VALUES {entry} ON CONFLICT DO NOTHING;
    SELECT 'fenced'"

private def observeVetoSql (pred succ : GrantId) (token : String) : String :=
  let entry := veto succ.request succ.generation pred.operation succ.operation token
  s!"{laneGuard succ.ledgerHistory}
    SELECT CASE WHEN EXISTS (SELECT FROM {table}.slot_grants
      WHERE request_id = {succ.request} AND generation = {succ.generation} AND operation = {succ.operation})
      THEN 'recorded' ELSE 'absent' END FROM {table}.takeover_vetoes WHERE (request_id, generation, predecessor, successor, token) = {entry}"

-- Private capability: the removal continuation receives the *same* writer,
-- pair and token that it observed. It is not a proof of database fidelity.
private inductive Vetoed (writer : Hydra.Sql.WriteTx) (pred succ : GrantId) (token : String) where
  | absent

-- A failed submission may be waiting for the lock, holding it, or already
-- committed. Never nest the two databases' locks. NOWAIT leaves the lease
-- intact on contention. Check the committed veto in a *new* transaction;
-- seeing an INSERT result alone cannot distinguish rollback or lost COMMIT.
private def fenceAbsent (ledger : Hydra.Sql.WriteTx) (pred succ : GrantId) (token : String) :
    IO (Option (Vetoed ledger pred succ token)) := do
  checkSwapPair pred succ
  checkStageToken token
  let reply ← ledger.exec (revokeSql pred succ token)
  unless reply == "fenced" do throw (IO.userError "unconfirmed takeover veto")
  match ← ledger.query (observeVetoSql pred succ token) with
  | "absent" => return some .absent
  | "recorded" => return none
  | _ => throw (IO.userError "missing takeover veto")

private def relinquish (managedSession : Session) {ledger : Hydra.Sql.WriteTx} {predId succId : GrantId}
    {stageToken : String} (_ : Vetoed ledger predId succId stageToken) : IO Unit :=
  managedSession.withWrite fun tx => do
    discard <| lockPoolRow tx
    let some succ ← loadGrant? tx succId | return
    unless succ.held && succ.assignment == 1 && succ.predId?.all (· == predId) &&
        succ.stageTokens.contains stageToken do return
    let remaining := succ.stageTokens.filter (· != stageToken)
    if !remaining.isEmpty then saveTokens tx succId remaining
    else
      tx.execParams s!"DELETE FROM {table}.group_evaluation_grants WHERE {grantKeyWhere}" (grantKeyParams succId)

/-- Revoke this caller before cancelling its lease. A recorded grant is
never negative evidence: leave finalization to the checked lane reconciliation. -/
public def cancelTakeoverSwap (managedSession : Session) (ledger : Hydra.Sql.WriteTx)
    (predId succId : GrantId) (stageToken : String) : IO Unit := do
  if let some ok ← fenceAbsent ledger predId succId stageToken then
    relinquish managedSession ok

private structure LocalCheck extends key : Key where
  operation : UInt64
  swappingFrom : Option UInt64
  slotStatus : String
  reqState : String
  predReleased : Bool
  primaryReleased : Bool
  deriving FromJson

private structure LedgerSnapshot where
  localHeld : Array Agent.Control.DispatchHandle
  checks : Array LocalCheck
  deriving FromJson

private inductive RepairScope where
  | lane (history : String)
  | request (history : String) (key : Key)
  | grant (id : GrantId)

-- Both snapshots use the same request and generation. A point release
-- gets its ledger and key from the target itself, never a second argument.
private def repair (managedSession : Session) (ledgerReadTx : Tx) (scope : RepairScope)
    (releaseIfAbsent : Bool) : IO Nat := do
  let (ledgerHistory, request, only) : String × Option Key × Option GrantId := match scope with
    | .lane history => (history, none, none)
    | .request history key => (history, some key, none)
    | .grant id => (id.ledgerHistory, some ⟨id.request, id.generation⟩, some id)
  let scopeSql := request.elim "" fun k => s!" AND request_id = {k.request} AND generation = {k.generation}"
  let heldRows ← managedSession.withRead fun tx => do
    tx.execSql "SET LOCAL row_security = off"
    let rows ← tx.queryCells s!"SELECT {grantSelectCols} FROM {table}.group_evaluation_grants
      WHERE ledger_history = $1 AND held{scopeSql}" #[.text ledgerHistory]
    rows.mapM decodeHoldRow
  let checksExpr :=
    if heldRows.isEmpty then "'[]'::json"
    else
      let valuesSql := String.intercalate "," (heldRows.toList.map fun h =>
        s!"({h.id.request}::numeric, {h.id.generation}::numeric, {h.id.operation}::numeric, {sqlOpt h.swappingFrom}::numeric)")
      s!"COALESCE((SELECT json_agg(json_build_object(
        'request', h.request_id::text, 'generation', h.generation::text,
        'operation', h.operation::text, 'swappingFrom', h.swapping_from::text,
        'slotStatus', CASE WHEN sg.request_id IS NULL THEN 'absent' WHEN sg.held THEN 'held' ELSE 'released' END,
        'reqState', COALESCE(rr.state, 'absent'),
        'predReleased', EXISTS (SELECT FROM {table}.slot_grants psg
          WHERE psg.request_id = h.request_id AND psg.generation = h.generation AND psg.operation = h.swapping_from AND NOT psg.held),
        'primaryReleased', COALESCE(NOT sg.held AND rg.assignment = 0, false)))
        FROM (VALUES {valuesSql}) AS h(request_id, generation, operation, swapping_from)
        LEFT JOIN {table}.slot_grants sg ON sg.request_id = h.request_id AND sg.generation = h.generation AND sg.operation = h.operation
        LEFT JOIN {table}.recoverable_grants rg ON rg.request_id = sg.request_id AND rg.generation = sg.generation AND rg.operation = sg.operation
        LEFT JOIN {table}.recoverable_requests rr ON rr.request_id = h.request_id AND rr.generation = h.generation), '[]'::json)"
  let rawSnap ← ledgerReadTx s!"{laneGuard ledgerHistory}
    SELECT json_build_object(
      'localHeld', COALESCE((SELECT json_agg(json_build_object(
        'request', sg.request_id::text, 'generation', sg.generation::text,
        'operation', sg.operation::text, 'assignment', rg.assignment,
        'claimant', rg.claimant::text, 'descriptor', convert_from(rg.descriptor, 'UTF8')))
        FROM {table}.slot_grants sg JOIN {table}.recoverable_grants rg USING (request_id, generation, operation)
        WHERE sg.held{scopeSql}), '[]'::json),
      'checks', {checksExpr})::text" true
  let snap : LedgerSnapshot ← Hydra.Config.parseJsonIO rawSnap
  if heldRows.isEmpty && snap.localHeld.isEmpty then return 0
  if let some target := only then
    let some here := snap.checks.find? (·.operation == target.operation) | return 0
    if here.slotStatus == "held" || (here.slotStatus == "absent" && !releaseIfAbsent) then return 0
  let mut retire := #[]
  let mut abandon := #[]
  let mut complete := #[]
  let mut releasedPrimaries : Std.HashMap Key GrantId := ∅
  for c in snap.checks do
    let id : GrantId := ⟨ledgerHistory, c.request, c.generation, c.operation⟩
    let terminal := c.reqState == "succeeded" || c.reqState == "failed" || c.reqState == "cancelled"
    if only.any (fun target => target != id && c.swappingFrom != some target.operation) then continue
    if c.primaryReleased then releasedPrimaries := releasedPrimaries.insert c.key id
    if c.slotStatus == "released" || (terminal && c.slotStatus == "absent") then
      -- A completed and already released pair is finalized before retiring
      -- the successor. A never-committed, terminal stage is a separate drop.
      if let some pred := c.swappingFrom then
        if c.predReleased && c.slotStatus == "released" then
          complete := complete.push (id, pred)
          if only.any (· == id) then retire := retire.push {id with operation := pred}
      retire := retire.push id
    else if c.slotStatus == "absent" && releaseIfAbsent && c.swappingFrom.isNone && only.all (· == id) then
      abandon := abandon.push id
    else if let some pred := c.swappingFrom then
      if c.slotStatus == "held" then
        unless c.predReleased do throw (IO.userError "unconfirmed takeover predecessor release")
        complete := complete.push (id, pred)
  -- Match the complete billing tuple, not merely a key. The prepared index
  -- preserves first-match search by `Array.lookupByKey_eq`.
  let billed := heldRows.lookupByKey HoldEntry.id snap.localHeld.size
  let mut missing := #[]
  let mut recorded := #[]
  for lr in snap.localHeld do
    let demand := (← IO.ofExcept (ResourceReservation.Binding.decode lr.descriptor)).demand
    let id : GrantId := ⟨ledgerHistory, lr.request, lr.generation, lr.operation⟩
    let expected : HoldEntry := ⟨id, lr.assignment, lr.claimant, demand, true, none, #[]⟩
    match billed.get id with
    | some row =>
      checkBinding row expected
      if row.swappingFrom.isNone && !row.stageTokens.isEmpty then recorded := recorded.push id
    | none => missing := missing.push (expected, releasedPrimaries[lr.key]?)
  if retire.isEmpty && abandon.isEmpty && complete.isEmpty && missing.isEmpty && recorded.isEmpty then return 0
  managedSession.withWrite fun tx => do
    let policy ← poolPolicy (← lockPoolRow tx)
    let mut restored := false
    for (e, primary) in missing do
      if let some row ← loadGrant? tx e.id then
        checkBinding row e
        unless row.held do throw (IO.userError "retired group evaluation hold")
      else
        let some pred := primary | throw (IO.userError "uncovered group evaluation hold")
        restore tx policy pred e
        restored := true
    for (id, pred) in complete do finalize tx id pred
    for id in recorded do
      tx.execParams s!"UPDATE {table}.group_evaluation_grants SET stage_tokens = {emptyTextArr}
        WHERE {grantKeyWhere} AND held AND swapping_from IS NULL AND cardinality(stage_tokens) > 0" (grantKeyParams id)
    let mut released := 0
    for id in retire do
      let rows ← tx.queryCells s!"{releaseGrantSql} AND held RETURNING 1" (grantKeyParams id)
      released := released + rows.size
    for id in abandon do
      let rows ← tx.queryCells s!"DELETE FROM {table}.group_evaluation_grants WHERE {grantKeyWhere}
        AND held AND swapping_from IS NULL AND cardinality(stage_tokens) = 0 RETURNING 1" (grantKeyParams id)
      released := released + rows.size
    if restored then checkCapacity tx policy
    return released

/-- Check the lane in one local snapshot. Only immutable retirements, exact
finalizations and checked missing legacy successors may alter normal billing.
`releaseIfAbsent` additionally requires quiescence of all ordinary writers. -/
public def reconcileLane (managedSession : Session) (ledgerReadTx : Tx) (ledgerHistory : String)
    (releaseIfAbsent : Bool := false) : IO Nat :=
  repair managedSession ledgerReadTx (.lane ledgerHistory) releaseIfAbsent

/-- Check the original and successor assignments of one request after
operator revocation. Do not sweep other generations or infer failure from absence. -/
public def reconcileRequest (session : Session) (ledger : Tx) (history : String) (key : Key) : IO Unit :=
  discard <| repair session ledger (.request history key) false

/-- Also reconcile any peer whose billing depends on this release. An absent
ordinary reservation requires independent quiescence of this particular key. -/
public def releaseHold (managedSession : Session) (ledgerReadTx : Tx) (id : GrantId)
    (releaseIfAbsent : Bool := false) : IO Unit :=
  discard <| repair managedSession ledgerReadTx (.grant id) releaseIfAbsent

/-- Upgrade *offline*, only after draining every old coordinator and ledger
writer. Older quiescent cleanup left inactive rows for absent operations.
Classify in bounded keyset pages: never erase a comparison, a terminal
absence, or an unobserved lane. Resume is idempotent after any page. -/
public def upgradeDrained (session : Session) (ledger : Tx) (policy : Policy) (history : String) : IO Nat := do
  let guard := laneGuard history
  Hydra.Sql.checkReply ledger s!"{guard} {installVetoes} SELECT 'installed'" "installed" "unconfirmed veto installation"
  let ready ← ledger s!"{guard} SELECT EXISTS (SELECT FROM pg_catalog.pg_trigger
    WHERE tgrelid = '{table}.takeover_vetoes'::regclass AND tgname = 'retain_veto'
      AND tgenabled IN ('O','A') AND NOT tgisinternal)" true
  unless ready == "t" do throw (IO.userError "missing or disabled takeover veto guard")
  session.withWrite fun tx => do
    lockPoolAndCheck tx policy
    ensureStageTokensColumn tx
  let mut anchor := ""
  let mut deleted := 0
  repeat
    let rows ← session.withRead fun tx => do
      tx.execSql "SET LOCAL row_security = off"
      tx.queryCells s!"SELECT request_id, generation, operation FROM {table}.group_evaluation_grants
        WHERE ledger_history = $1 {anchor} ORDER BY request_id, generation, operation LIMIT 128" #[.text history]
    if rows.isEmpty then break
    let values ← rows.mapM fun r => do
      let k ← parseUInt64Cell r 0 "request"
      let g ← parseUInt64Cell r 1 "generation"
      let o ← parseUInt64Cell r 2 "operation"
      return s!"({k}::numeric,{g}::numeric,{o}::numeric)"
    let some last := values.back? | throw (IO.userError "missing budget upgrade key")
    anchor := s!"AND (request_id,generation,operation) > {last}"
    let raw ← ledger s!"{laneGuard history}
      SELECT COALESCE(json_agg(json_build_array(k::text,g::text,o::text)), '[]'::json)::text
      FROM (VALUES {String.intercalate "," values.toList}) AS v(k,g,o)
      WHERE NOT EXISTS (SELECT FROM {table}.slot_grants WHERE (request_id,generation,operation) = (k,g,o))
        AND NOT EXISTS (SELECT FROM {table}.recoverable_requests WHERE (request_id,generation) = (k,g)
          AND state IN ('succeeded','failed','cancelled'))" true
    let absent : Array (Array UInt64) ← Hydra.Config.parseJsonIO raw
    if !absent.isEmpty then
      deleted := deleted + (← session.withWrite fun tx => do
        lockPoolAndCheck tx policy
        let mut count := 0
        for row in absent do
          let #[k,g,o] := row | throw (IO.userError "invalid budget upgrade key")
          let removed ← tx.queryCells s!"DELETE FROM {table}.group_evaluation_grants WHERE {grantKeyWhere} RETURNING 1"
            (grantKeyParams ⟨history,k,g,o⟩)
          count := count + removed.size
        return count)
    if rows.size < 128 then break
  discard <| reconcileLane session ledger history
  -- A legacy cut can have exact rows yet already be too large. Never
  -- erase a live charge to manufacture fit, even on the no-op path.
  session.withWrite fun tx => do
    lockPoolAndCheck tx policy
    checkCapacity tx policy
  return deleted

-- Keep the flat SQL field order and the decoder's diagnostic names.
private structure RawPoolRow extends Policy where
  deriving FromJson

private structure RawGrantRow extends id : GrantId where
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
  let invs : Array UInt64 ← Hydra.Config.parseJsonIO rawInvs
  if invs.isEmpty then return some 0
  let vals := String.intercalate "," (invs.toList.map fun i => s!"({i}::numeric)")
  let reply ← ledgerReadTx s!"
    SELECT count(*)::text
    FROM (VALUES {vals}) AS r(invocation)
    WHERE NOT EXISTS (
      SELECT 1 FROM {table}.recoverable_requests rr
      WHERE rr.request_id = r.invocation AND rr.generation = 0
        AND rr.state IN ('pending', 'succeeded', 'failed', 'cancelled')
    )" true
  return some (← Hydra.Sql.parseNatIO "invalid queued registrations count" reply)

private local instance laneHash : Hashable LaneSpec where
  hash l := hash (l.project, l.jobset, l.ledgerHistory, l.evaluationOrigin, l.firstInvocation, l.lastInvocation)

private def observeLanes (lanes : Array LaneSpec) (limits : Array Limit) (usage : Accounting)
    (laneReaders : Array (LaneSpec × Tx × Option Tx)) : IO (Array LaneObservation) := do
  -- Preserve operator order and the first exact reader for each lane.
  let readers := laneReaders.firstByKey Prod.fst
  lanes.mapM fun lane => do
    let row := usage.lane lane.ledgerHistory
    let queued ← match readers[lane]? with
      | some (_, ledTx, regTx?) => countQueuedForLane lane ledTx regTx?
      | none => pure none
    return ⟨lane.project, lane.jobset, lane.ledgerHistory,
      row.heldCount, row.usedUnits limits, queued⟩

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
  let policy := poolRow.toPolicy
  let lanes : Array LaneSpec ← IO.ofExcept (obj.getObjValAs? (Array LaneSpec) "lanes")
  let rawGrants : Array RawGrantRow ← IO.ofExcept (obj.getObjValAs? (Array RawGrantRow) "grants")
  let grants : Array HoldEntry := rawGrants.map fun g =>
    ⟨g.id, g.assignment, g.claimant, g.demand, g.held, g.swappingFrom, g.stageTokens⟩
  let usage := accounting grants
  let limits := policy.canonicalLimits
  let laneObs ← observeLanes lanes limits usage laneReaders
  return toJson ({
    pool := policy.pool, resourceLimits := limits, maxPerLane := policy.maxPerLane
    usedUnits := usage.global.usedUnits limits, availableUnits := usage.global.availableUnits limits
    enrolledLanes := laneObs, heldGrants := grants
  } : Snapshot)

end Hydra.Controller.GroupEvaluationBudget.Postgres
