module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueue.NamedPlacement.Codec
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.HeldRound
public import HydraQueuePostgres.RegistrationPage
public import HydraQueuePostgres.RegistrationAdmission
public import HydraSqlPostgres.Service
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.RegistrationPage
import all HydraQueuePostgres.HeldRound
import all HydraQueuePostgres.RegistrationAdmission
import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.Cursor
import HydraSqlPostgres.Codec

/-!
End-to-end fenced, resumable expansion of a shared grouped managed warm pool.

`expandGroup` updates the destination in one transaction, then each lane in
its own transaction. Keep the writer fence through every retry. This covers
the destination pool binding, resource limits,
fleet roster, `held_cursor`, `registration_cursor`, caller scope, each lane's `report_policy` (preserving prior
policies in `report_policy_history`), and each lane's `trigger_cursor` (when
installed), recording the transition in `group_migrations` so interrupted
migrations can resume idempotently and pre-expansion realizations remain
observable and settleable against their exact original enrollment within
the 64-edge historical recovery horizon.
-/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion

open Lean (Json FromJson ToJson fromJson? toJson)
open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Controller.DurableQueue
open Hydra.Sql.Postgres (Service PgHex)

private def decodePgHexBytes (s : String) (bytes? : Option Nat := none) : IO ByteArray := do
  let h ← IO.ofExcept (PgHex.parse s bytes?)
  Hydra.Sql.decodeBlobIO "invalid hex bytes" h.raw

private def requirePgBool (label : String) (v : Option String) : IO Bool :=
  match v with
  | some "t" | some "true" => pure true
  | some "f" | some "false" => pure false
  | _ => throw (IO.userError s!"unexpected {label}")

private def requirePrimaryConn (conn : Hydra.Sql.ConnTx)
    (msg : String := "expected a writable primary") : IO Unit := do
  let some row ← conn.queryOneRow?
      "SELECT pg_is_in_recovery()::text, current_setting('default_transaction_read_only')"
    | throw (IO.userError msg)
  let inRecovery := match row[0]?.join with
    | some "f" | some "false" => false
    | _ => true
  if inRecovery || row[1]?.join != some "off" then throw (IO.userError msg)

/-- Input entry for one jobset lane participating in a shared group expansion. -/
public structure LaneInput where
  /-- Saved setup receipt JSON produced by `hydra-managed-warm-setup-postgres`. -/
  receipt : Json
  /-- Expanded placement rule for this lane. -/
  rule : NamedEvaluationMaterialization.Rule
  deriving FromJson

/-- Top-level JSON configuration for `hydra-managed-warm-setup-postgres --expand-group`. -/
public structure Config where
  /-- New canonical destination realization resource limits (non-decreasing maxima;
  exact resource names preserved unless `allowNewResourceNames = true`). -/
  realizationResourceLimits : Array ResourceReservation.Limit
  /-- All jobset lanes sharing this managed destination fleet. -/
  lanes : Array LaneInput
  /-- Opt in to fenced addition of new canonical resource dimensions.
  Defaults to `false`, refusing any change to the set of resource names. -/
  allowNewResourceNames : Bool := false

public instance : FromJson Config where
  fromJson? json := do
    let limits : Array ResourceReservation.Limit ← json.getObjValAs? _ "realizationResourceLimits"
    let lanes : Array LaneInput ← json.getObjValAs? _ "lanes"
    let allowNew : Bool := (json.getObjValAs? Bool "allowNewResourceNames").toOption.getD false
    return { realizationResourceLimits := limits, lanes, allowNewResourceNames := allowNew }

/-- Historical enrollment metadata preserved for realizations registered before a group expansion. -/
public structure HistoricalPolicy where
  /-- Hex-encoded pre-expansion `report_policy` bytes. -/
  oldPolicy : String
  /-- Hex-encoded post-expansion `report_policy` bytes. -/
  newPolicy : String
  /-- Pre-expansion placement rule. -/
  oldRule : NamedEvaluationMaterialization.Rule
  /-- Pre-expansion destination resource limits. -/
  oldLimits : Array ResourceReservation.Limit
  /-- Pre-expansion `hydra_grant_proposals.scopes` name. -/
  oldCallerScope : String
  /-- Post-expansion `hydra_grant_proposals.scopes` name. -/
  newCallerScope : String
  deriving FromJson, ToJson

private structure ParsedLane where
  receipt : Json
  project : String
  jobset : String
  queue : ScheduledConfig.Config
  oldRule : NamedEvaluationMaterialization.Rule
  newRule : NamedEvaluationMaterialization.Rule
  oldPolicyBytes : ByteArray
  newPolicyBytes : ByteArray

@[expose] public def sortLimits (limits : Array ResourceReservation.Limit) :
    Array ResourceReservation.Limit :=
  limits.qsort (fun a b => a.name < b.name)

/-- Read the first old position for each new dimension, in target order. Index
positions rather than copying name/value pairs; SQL and vectors interpret
missing positions differently. -/
@[inline, expose] public def mapChargeSources {α β : Type} (old new : Array α)
    (name : α → String) (read : Option Nat → β) : Array β :=
  let positions := old.positionsBy name new.size
  new.map fun n => read ((positions.get (name n)).map Fin.val)

/-- Pure charge-vector reindexing from `oldNames` order into `newNames` order,
inserting `none` (`NULL::bigint`) for newly added dimensions while preserving
every existing dimension's value verbatim. -/
@[expose] public def reindexChargeVector (oldNames newNames : Array String)
    (charges : Array (Option Nat)) : Array (Option Nat) :=
  mapChargeSources oldNames newNames id fun src => src.bind fun i => charges[i]?.join

/-- Validate destination resource-limit expansion.
When `allowNewResourceNames = false` (the default), preserves the exact refusal
message requiring identical canonical resource names. When `true`, allows
strictly adding new canonical resource names while keeping all existing names
with non-decreasing maxima. -/
@[expose] public def validateLimitsExpansionWith (oldRaw newRaw : Array ResourceReservation.Limit)
    (allowNewResourceNames : Bool := false) :
    Except String (Array ResourceReservation.Limit × Array ResourceReservation.Limit) := do
  let oldL := sortLimits oldRaw
  let newL := sortLimits newRaw
  let compatible := if allowNewResourceNames then
    oldL.size ≤ newL.size && oldL.allDistinctBy (·.name)
  else oldL.size == newL.size
  unless !oldL.isEmpty && compatible && newL.allDistinctBy (·.name) &&
      newL.all (fun l => !l.name.trimAscii.isEmpty && l.maximum ≤ ResourceReservedPostgres.maximum) do
    throw (if allowNewResourceNames then
      "expanded realizationResourceLimits must be distinct valid limits covering all existing resource names"
    else "expanded realizationResourceLimits must preserve the exact resource names in canonical order")
  -- Both arrays are sorted. Only the opt-in policy can skip a new name;
  -- never skip an old one, so the first violation still names the same limit.
  let mut i := 0
  for n in newL do
    let some o := oldL[i]? | break
    let same := o.name == n.name
    if allowNewResourceNames && !same then continue
    unless same && o.maximum ≤ n.maximum do
      throw (if allowNewResourceNames then s!"resource limit '{o.name}' cannot shrink during group expansion"
        else s!"resource limit '{o.name}' cannot shrink or change name during group expansion")
    i := i + 1
  if let some o := oldL[i]? then
    throw s!"resource limit '{o.name}' cannot be removed during group expansion"
  return (oldL, newL)

private def validateRuleExpansion (oldRule newRule : NamedEvaluationMaterialization.Rule)
    (newLimits : Array ResourceReservation.Limit) (limitsExpanded : Bool)
    (validatePlacement : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Rule → Except String Unit) :
    Except String Unit := do
  unless oldRule.authority == newRule.authority &&
      oldRule.profile == newRule.profile &&
      oldRule.name == newRule.name &&
      oldRule.output == newRule.output &&
      oldRule.originStore == newRule.originStore &&
      oldRule.storeDir == newRule.storeDir do
    throw "group expansion cannot change lane authority, profile, selection, originStore, or storeDir"
  unless ScheduledConfig.localWorkers newRule do
    throw "group expansion requires local managed worker placements"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate newRule
  validatePlacement newLimits newRule
  let old := oldRule.placements
  let new := newRule.placements
  unless old.size < new.size || (old.size == new.size && limitsExpanded) do
    throw "expanded rule must strictly add at least one new claimant or strictly increase a resource limit"
  -- Validation separates claimants. Still compare the entire encoded placement.
  let byClaimant := new.lookupByKey (·.claimant) old.size
  for p in old do
    unless (byClaimant.get p.claimant).any (fun q => toJson p == toJson q) do
      throw s!"group expansion must preserve existing placement for claimant {p.claimant} unchanged"

private def makeScope (pin : LedgerLineage) (pool : String) (limits : Array ResourceReservation.Limit)
    (alloc : Option JobsetRunRegistry.Assignment) (evalOrigin realOrigin : String) :
    PostgresRegistration.Cursor.Scope :=
  let auth : RegistrationAuthorization := ⟨⟨evalOrigin, realOrigin⟩, none⟩
  let binding : RegistrationBinding := ⟨auth, false, pure ⟨auth.origin, none⟩, pure auth⟩
  ⟨pin, pool, limits, #[], binding, .managedWarm, none, alloc⟩

private def makeHeldScope (pin : LedgerLineage) (pool : String) (limits : Array ResourceReservation.Limit)
    (claimants : Array UInt64) : HeldRound.Postgres.Cursor.Scope :=
  ⟨.realization firstRealization lastRealization claimants, pin, pool, limits, .managedWarm⟩

private def lanePolicyBytes (fromKey toKey : PostgresRegistration.Cursor.Identity)
    (wireHistory scope : String) (rule : NamedEvaluationMaterialization.Rule) : ByteArray :=
  (toJson ("managed-first-report-group-v2", fromKey, (toKey, wireHistory, scope), rule)).compress.toUTF8

private def evalIdentity (e : ScheduledConfig.History) (project jobset : String) :
    Except String PostgresRegistration.Cursor.Identity := do
  let limits := sortLimits e.resourceLimits
  let binding := (HeldPage.window ⟨"hydra_resource_reserved", e.ledgerHistory, pure ()⟩
    e.pool limits 0 0 .ordinary).binding
  let scopeStr := (toJson (project, jobset)).compress
  let stream := "registration-v2"
  return {
    stream
    ledger := e.ledgerHistory
    pool := Sql.encodeBlob binding
    evaluations := #[scopeStr]
    realizations := (firstRealization, lastRealization)
    evaluationOrigin := e.evaluationOrigin
    realizationOrigin := e.realizationOrigin
    activation := none
    pinned := false
    policy? := e.admissionPolicy
  }

private def prepareLanes (cfg : Config)
    (validatePlacement : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Rule → Except String Unit) :
    Except String (ScheduledConfig.History × String × String × Array UInt64 × Array UInt64 ×
      Array ResourceReservation.Limit × Array ResourceReservation.Limit × Array ParsedLane) := do
  if cfg.lanes.isEmpty then throw "group expansion requires at least one lane"
  let some firstLane := cfg.lanes[0]? | throw "missing first lane"
  let firstObj ← firstLane.receipt.getObj?
  let firstQueue : ScheduledConfig.Config ← fromJson? (← firstLane.receipt.getObjVal? "managedWarmQueue")
  let dest := firstQueue.destination
  let wireHistory := firstQueue.wireHistory
  let scope := firstQueue.scope
  let (oldLimits, newLimits) ←
    validateLimitsExpansionWith dest.resourceLimits cfg.realizationResourceLimits cfg.allowNewResourceNames
  -- The validated, sorted limits can differ only by added names or larger maxima.
  let limitsExpanded := oldLimits != newLimits
  let oldClaimants := firstQueue.rule.placements.map (·.claimant)
  let newClaimants := firstLane.rule.placements.map (·.claimant)
  unless (firstObj.get? "groupedManaged").any (· == .bool true) do
    throw "group expansion requires groupedManaged lane receipts"
  let dummyPin : LedgerLineage := ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
  let identity limits := (makeScope dummyPin dest.pool limits none dest.evaluationOrigin dest.realizationOrigin).identity
  let oldId := identity oldLimits
  let newId := identity newLimits
  let mut parsed : Array ParsedLane := #[]
  for entry in cfg.lanes do
    let obj ← entry.receipt.getObj?
    unless (obj.get? "groupedManaged").any (· == .bool true) do
      throw "every lane receipt must have groupedManaged = true"
    let project ← fromJson? (α := String) (← entry.receipt.getObjVal? "project")
    let jobset ← fromJson? (α := String) (← entry.receipt.getObjVal? "jobset")
    let q : ScheduledConfig.Config ← fromJson? (← entry.receipt.getObjVal? "managedWarmQueue")
    unless q.destination.ledgerHistory == dest.ledgerHistory &&
        q.destination.evaluationOrigin == dest.evaluationOrigin &&
        q.destination.realizationOrigin == dest.realizationOrigin &&
        q.destination.pool == dest.pool &&
        sortLimits q.destination.resourceLimits == oldLimits &&
        q.wireHistory == wireHistory &&
        q.scope == scope &&
        ScheduledConfig.sameWorkers q.rule firstQueue.rule do
      throw s!"lane {project}/{jobset} does not share the exact same pre-expansion destination fleet"
    unless ScheduledConfig.sameWorkers entry.rule firstLane.rule do
      throw s!"lane {project}/{jobset} expanded claimants and profiles must match the fleet roster order"
    validateRuleExpansion q.rule entry.rule newLimits limitsExpanded validatePlacement
    let evalId ← evalIdentity q.evaluator project jobset
    let oldPolicy := lanePolicyBytes evalId oldId wireHistory scope q.rule
    let newPolicy := lanePolicyBytes evalId newId wireHistory scope entry.rule
    parsed := parsed.push {
      receipt := entry.receipt, project, jobset, queue := q
      oldRule := q.rule, newRule := entry.rule
      oldPolicyBytes := oldPolicy, newPolicyBytes := newPolicy
    }
  unless parsed.allDistinctBy (fun l => (l.project, l.jobset)) &&
      parsed.allDistinctBy (·.queue.evaluator.ledgerHistory) do
    throw "group expansion requires distinct jobsets and evaluator ledgers"
  return (dest, wireHistory, scope, oldClaimants, newClaimants, oldLimits, newLimits, parsed)

private def rosterSql (ids : Array UInt64) : String :=
  let s := String.intercalate "," ((ids.qsort (· < ·)).toList.map toString)
  s!"ARRAY[{s}]::numeric[]"

private def rewrapHeldMarker (oldScope newScope : HeldRound.Postgres.Cursor.Scope)
    (marker : String) : Except String String := do
  let oldPrefix := Sql.encodeBlob (oldScope.cursor.key) ++ ":"
  let newPrefix := Sql.encodeBlob (newScope.cursor.key) ++ ":"
  if marker.startsWith oldPrefix then
    let suffix := (marker.drop oldPrefix.length).toString
    return newPrefix ++ suffix
  if marker.startsWith newPrefix then
    return marker
  throw "existing held_cursor marker does not match pre-expansion or target scope"

private def rewrapRegMarker (oldScope newScope : PostgresRegistration.Cursor.Scope)
    (marker : String) : Except String String := do
  if let .ok text := PostgresRegistration.Cursor.unpack oldScope marker then
    return PostgresRegistration.Cursor.envelope newScope text
  if let .ok _ := PostgresRegistration.Cursor.unpack newScope marker then
    return marker
  throw "existing registration_cursor marker does not match pre-expansion or target scope"

private partial def replaceJsonStr (oldVal newVal : String) : Json → Json × Nat
  | .str s => if s == oldVal then (.str newVal, 1) else (.str s, 0)
  | .arr xs =>
    let mapped := xs.map (replaceJsonStr oldVal newVal)
    (.arr (mapped.map Prod.fst), mapped.foldl (fun acc p => acc + p.2) 0)
  | other => (other, 0)

private partial def containsJsonStr (val : String) : Json → Bool
  | .str s => s == val
  | .arr xs => xs.any (containsJsonStr val)
  | _ => false

private def rewrapTriggerScope (laneScope oldPolicyHex newPolicyHex : String) (scopeBytes : ByteArray) :
    Except String (String × Bool) := do
  let text ← Hydra.Sql.decodeUtf8 "invalid trigger_cursor scope" scopeBytes
  let json ← Json.parse text
  let _ ← json.getArr?
  let (updated, count) := replaceJsonStr oldPolicyHex newPolicyHex json
  if count == 1 then
    return (updated.compress, true)
  if count > 1 then
    throw "ambiguous policy occurrence in trigger_cursor scope"
  if containsJsonStr newPolicyHex json then
    return (text, false)
  if containsJsonStr laneScope json then
    throw "trigger_cursor scope matches neither pre-expansion nor target policy"
  return (text, false)

private def migrateManaged (svc : Service) (dest : ScheduledConfig.History)
    (wireHistory scope : String) (oldClaimants newClaimants : Array UInt64)
    (oldLimits newLimits : Array ResourceReservation.Limit) (lanes : Array ParsedLane) : IO Unit := do
  let pin : LedgerLineage := ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
  let oldW := HeldPage.window pin dest.pool oldLimits 0 0 .managedWarm
  let newW := HeldPage.window pin dest.pool newLimits 0 0 .managedWarm
  let oldBindHex := Sql.encodeBlob oldW.binding
  let newBindHex := Sql.encodeBlob newW.binding
  let oldRoster := rosterSql oldClaimants
  let newRoster := rosterSql newClaimants
  let addRoster := rosterSql (newClaimants.filterMembership oldClaimants false)
  let oldReg := makeScope pin dest.pool oldLimits none dest.evaluationOrigin dest.realizationOrigin
  let newReg := makeScope pin dest.pool newLimits none dest.evaluationOrigin dest.realizationOrigin
  let oldHeld := makeHeldScope pin dest.pool oldLimits oldClaimants
  let newHeld := makeHeldScope pin dest.pool newLimits newClaimants
  let oldCaller := PostgresAdmission.journalName oldReg
  let newCaller := PostgresAdmission.journalName newReg
  let policiesJson := (toJson (lanes.map fun l : ParsedLane => ({
    oldPolicy := Sql.encodeBlob l.oldPolicyBytes
    newPolicy := Sql.encodeBlob l.newPolicyBytes
    oldRule := l.oldRule
    oldLimits := oldLimits
    oldCallerScope := oldCaller
    newCallerScope := newCaller
  } : HistoricalPolicy))).compress
  let destLineageBytes ← decodePgHexBytes dest.ledgerHistory (some 16)
  let wireHistoryBytes ← decodePgHexBytes wireHistory
  let scopeBytes ← decodePgHexBytes scope
  let oldCallerBytes := oldCaller.toUTF8
  let newCallerBytes := newCaller.toUTF8
  svc.session.withWrite fun conn => do
    requirePrimaryConn conn
    let some _ ← conn.queryOneRow?
        s!"SELECT 1 FROM {table}.pool WHERE singleton AND uuid_send(lineage) = $1 FOR UPDATE"
        #[.bytes destLineageBytes]
      | throw (IO.userError "missing managed destination pool")
    let some plainRow ← conn.queryOneRow?
        s!"SELECT (to_regclass('{table}.warm_intake') IS NOT NULL OR to_regclass('{table}.warm_lease') IS NOT NULL)::text"
      | throw (IO.userError "unexpected warm fleet inspection reply")
    if ← requirePgBool "warm fleet inspection reply" plainRow[0]?.join then
      throw (IO.userError "group expansion requires a plain managed fleet (not intake/leased)")
    let some stateRow ← conn.queryOneRow?
        s!"SELECT encode(p.binding, 'hex'), (f.claimants = {oldRoster})::text, (f.claimants = {newRoster})::text
          FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
          WHERE p.singleton AND f.wire_history = $1 AND f.scope = $2 FOR UPDATE OF p, f"
        #[.bytes wireHistoryBytes, .bytes scopeBytes]
      | throw (IO.userError "unexpected managed pool state during group expansion")
    let some curBind := stateRow[0]?.join
      | throw (IO.userError "unexpected managed pool state during group expansion")
    let oldR ← requirePgBool "managed pool state during group expansion" stateRow[1]?.join
    let newR ← requirePgBool "managed pool state during group expansion" stateRow[2]?.join
    let alreadyExpanded := curBind == newBindHex && newR
    let needPoolUpdate := !alreadyExpanded && curBind == oldBindHex && oldR
    unless alreadyExpanded || needPoolUpdate do
      throw (IO.userError "managed pool binding or roster conflicts with requested group expansion")
    let migParams : Array Hydra.Sql.SqlParam :=
      #[.bytes oldW.binding, .bytes newW.binding, .text oldCaller, .text newCaller, .text policiesJson]
    -- Only the exact source fleet may create a migration. Seeing the target
    -- merely permits replay of the previously committed, identical plan.
    if needPoolUpdate then
      conn.execParams
        s!"INSERT INTO {table}.group_migrations
            (from_binding, to_binding, from_claimants, to_claimants, old_caller_scope, new_caller_scope, lane_policies)
          VALUES ($1, $2, {oldRoster}, {newRoster}, $3, $4, $5::jsonb)
          ON CONFLICT (to_binding, to_claimants) DO NOTHING"
        migParams
    let some _ ← conn.queryOneRow?
        s!"SELECT 1 FROM {table}.group_migrations
          WHERE from_binding = $1 AND to_binding = $2
            AND from_claimants = {oldRoster} AND to_claimants = {newRoster}
            AND old_caller_scope = $3 AND new_caller_scope = $4 AND lane_policies = $5::jsonb"
        migParams
      | throw (IO.userError "conflicting group migration record")
    if needPoolUpdate then
      let some existsRow ← conn.queryOneRow?
          s!"SELECT EXISTS (SELECT 1 FROM {table}.recoverable_grants g
              JOIN {table}.slot_grants s USING (request_id, generation, operation)
              WHERE s.held AND g.claimant = ANY({addRoster}))::text"
        | throw (IO.userError "unexpected held grant check reply")
      if ← requirePgBool "held grant check reply" existsRow[0]?.join then
        throw (IO.userError "added claimant already has a held grant")
      if oldLimits.size < newLimits.size then
        let indices := mapChargeSources oldLimits newLimits (·.name) fun src =>
          src.elim "0" (fun i => toString (i + 1))
        let mapSql := s!"ARRAY[{String.intercalate "," indices.toList}]::int[]"
        conn.execParams s!"UPDATE {table}.slot_grants s SET charges = ARRAY(
            SELECT CASE WHEN src_idx = 0 THEN NULL::bigint ELSE s.charges[src_idx] END
            FROM unnest({mapSql}) WITH ORDINALITY AS m(src_idx, ord) ORDER BY m.ord)"
      conn.execParams
        s!"INSERT INTO {table}.warm_workers (claimant) SELECT unnest({addRoster}) ON CONFLICT (claimant) DO NOTHING"
      let some actRow ← conn.queryOneRow?
          s!"SELECT (to_regclass('{table}.warm_worker_activations') IS NOT NULL)::text"
        | throw (IO.userError "unexpected activation table check reply")
      if ← requirePgBool "activation table check reply" actRow[0]?.join then
        conn.execParams
          s!"INSERT INTO {table}.warm_worker_activations (claimant) SELECT unnest({addRoster}) ON CONFLICT (claimant) DO NOTHING"
      conn.execParams s!"UPDATE {table}.pool SET binding = $1 WHERE singleton" #[.bytes newW.binding]
      conn.execParams
        s!"UPDATE {table}.warm_fleet SET binding = $1, claimants = {newRoster}, epoch = epoch + 1, pulse = pulse + 1"
        #[.bytes newW.binding]
    -- Enrollment takes the registration cursor before the pool. Do not wait
    -- on a cursor while holding the pool: abort this transaction on contention.
    let rewrapCursor (tbl : String) (oldKey newKey : ByteArray)
        (rewrap : String → Except String String) : IO Unit := do
      let some row ← conn.queryOneRow?
          s!"SELECT encode(id, 'hex'), revision::text, COALESCE(encode(marker, 'hex'), '')
            FROM {table}.{tbl} WHERE scope IN ($1, $2) LIMIT 1 FOR UPDATE NOWAIT"
          #[.bytes oldKey, .bytes newKey]
        | return
      let some idHex := row[0]?.join | throw (IO.userError s!"unexpected {tbl} row")
      let some rev := row[1]?.join | throw (IO.userError s!"unexpected {tbl} row")
      let mHex := (row[2]?.join).getD ""
      let idBytes ← decodePgHexBytes idHex
      let markerParam ← if mHex.isEmpty then pure Hydra.Sql.SqlParam.null else do
        let text ← IO.ofExcept (Hydra.Sql.decodeHexUtf8 s!"invalid {tbl} marker" mHex)
        let rewritten ← IO.ofExcept (rewrap text)
        pure (if rev == "0" then Hydra.Sql.SqlParam.null else .bytes rewritten.toUTF8)
      let some _ ← conn.queryOneRow?
          s!"UPDATE {table}.{tbl} SET binding = $1, scope = $2, marker = $3::bytea
            WHERE id = $4 AND revision = $5::text::bigint RETURNING 1"
          #[.bytes newW.binding, .bytes newKey, markerParam, .bytes idBytes, .text rev]
        | throw (IO.userError s!"{tbl} advanced concurrently; retry group expansion")
    rewrapCursor "held_cursor" oldHeld.cursor.key newHeld.cursor.key (rewrapHeldMarker oldHeld newHeld)
    rewrapCursor "registration_cursor" oldReg.cursor.key newReg.cursor.key (rewrapRegMarker oldReg newReg)
    conn.execParams
      "INSERT INTO hydra_grant_proposals.scopes (name) VALUES ($1) ON CONFLICT (name) DO NOTHING"
      #[.bytes newCallerBytes]
    conn.execParams
      "INSERT INTO hydra_grant_proposals.calls (scope, request_id, generation, operation, claimant, expected, descriptor, receipt)
        SELECT (SELECT id FROM hydra_grant_proposals.scopes WHERE name = $1),
          c.request_id, c.generation, c.operation, c.claimant, c.expected, c.descriptor, c.receipt
        FROM hydra_grant_proposals.calls c
        JOIN hydra_grant_proposals.scopes s ON s.id = c.scope
        WHERE s.name = $2
        ON CONFLICT DO NOTHING"
      #[.bytes newCallerBytes, .bytes oldCallerBytes]
    let enrollRows ← conn.queryCells
      s!"SELECT e.request_id::text, e.generation::text, e.operation::text, encode(e.evidence, 'hex')
        FROM {table}.proposal_enrollment e
        JOIN hydra_grant_proposals.scopes s ON s.id = e.scope
        WHERE s.name = $1"
      #[.bytes oldCallerBytes]
    for row in enrollRows do
      let some reqId := row[0]?.join | throw (IO.userError "invalid proposal enrollment row")
      let some gen := row[1]?.join | throw (IO.userError "invalid proposal enrollment row")
      let some op := row[2]?.join | throw (IO.userError "invalid proposal enrollment row")
      let some evHex := row[3]?.join | throw (IO.userError "invalid proposal enrollment row")
      let text ← IO.ofExcept (Hydra.Sql.decodeHexUtf8 "invalid proposal enrollment evidence" evHex)
      let reencoded ← IO.ofExcept (PostgresAdmission.Enrollment.reencodeScope oldReg newReg text)
      conn.execParams
        s!"INSERT INTO {table}.proposal_enrollment (scope, request_id, generation, operation, evidence)
          SELECT (SELECT id FROM hydra_grant_proposals.scopes WHERE name = $1),
            $2::text::numeric, $3::text::numeric, $4::text::numeric, $5
          ON CONFLICT DO NOTHING"
        #[.bytes newCallerBytes, .text reqId, .text gen, .text op, .bytes reencoded.toUTF8]

-- Under the external writer fence, reject incompatible lane receipts before
-- changing the destination. No transaction overlaps another database. On
-- retry a switched lane must already retain the exact pre-switch metadata.
private def checkLanes (psql : System.FilePath) (limits : Array ResourceReservation.Limit)
    (lanes : Array ParsedLane) : IO Unit := do
  for l in lanes do
    let e := l.queue.evaluator
    let pin ← decodePgHexBytes e.ledgerHistory (some 16)
    (e.ledger.connection psql).session.withRead fun conn => do
      requirePrimaryConn conn
      let some _ ← conn.queryOneRow?
          s!"SELECT 1 FROM {table}.pool p JOIN {table}.report_policy b USING (singleton, lineage, binding)
            LEFT JOIN {table}.report_policy_history h ON h.policy = $2
            WHERE p.singleton AND uuid_send(p.lineage) = $1
              AND ((b.policy = $2 AND h.policy IS NULL) OR
                (b.policy = $3 AND h.rule_json = $4 AND h.destination_limits = $5))"
          #[.bytes pin, .bytes l.oldPolicyBytes, .bytes l.newPolicyBytes,
            .bytes (toJson l.oldRule).compress.toUTF8, .bytes (toJson limits).compress.toUTF8]
        | throw (IO.userError s!"incompatible evaluator history for lane {l.project}/{l.jobset}")
      pure ()

private def migrateLane (psql : System.FilePath) (oldLimits : Array ResourceReservation.Limit)
    (lane : ParsedLane) : IO Unit := do
  let evalSvc := lane.queue.evaluator.ledger.connection psql
  let oldHex := Sql.encodeBlob lane.oldPolicyBytes
  let newHex := Sql.encodeBlob lane.newPolicyBytes
  let evalLineageBytes ← decodePgHexBytes lane.queue.evaluator.ledgerHistory (some 16)
  let oldRuleBytes := (toJson lane.oldRule).compress.toUTF8
  let oldLimitsBytes := (toJson oldLimits).compress.toUTF8
  evalSvc.session.withWrite fun conn => do
    requirePrimaryConn conn
    let some _ ← conn.queryOneRow?
        s!"SELECT 1 FROM {table}.pool WHERE singleton AND uuid_send(lineage) = $1 FOR UPDATE"
        #[.bytes evalLineageBytes]
      | throw (IO.userError s!"missing evaluator pool for lane {lane.project}/{lane.jobset}")
    conn.execParams
      s!"INSERT INTO {table}.report_policy_history (policy, rule_json, destination_limits)
        VALUES ($1, $2, $3) ON CONFLICT (policy) DO NOTHING"
      #[.bytes lane.oldPolicyBytes, .bytes oldRuleBytes, .bytes oldLimitsBytes]
    let some polRow ← conn.queryOneRow?
        s!"SELECT encode(policy, 'hex') FROM {table}.report_policy WHERE singleton FOR UPDATE"
      | throw (IO.userError s!"unexpected report policy for lane {lane.project}/{lane.jobset}")
    let some curPolHex := polRow[0]?.join
      | throw (IO.userError s!"unexpected report policy for lane {lane.project}/{lane.jobset}")
    if curPolHex == oldHex then
      conn.execParams
        s!"UPDATE {table}.report_policy SET policy = $1 WHERE singleton"
        #[.bytes lane.newPolicyBytes]
    else if curPolHex != newHex then
      throw (IO.userError s!"unexpected report policy for lane {lane.project}/{lane.jobset}")
    let some trigCheck ← conn.queryOneRow?
        s!"SELECT (to_regclass('{table}.trigger_cursor') IS NOT NULL)::text"
      | throw (IO.userError "unexpected trigger_cursor check reply")
    unless ← requirePgBool "trigger_cursor check reply" trigCheck[0]?.join do return
    let trigRows ← conn.queryCells
      s!"SELECT encode(id, 'hex'), encode(scope, 'hex'), revision::text, COALESCE(encode(marker, 'hex'), '')
        FROM {table}.trigger_cursor FOR UPDATE NOWAIT"
      #[]
    let laneScope := (toJson (lane.project, lane.jobset)).compress
    for row in trigRows do
      let some idHex := row[0]?.join | throw (IO.userError "invalid trigger_cursor row")
      let some scopeHex := row[1]?.join | throw (IO.userError "invalid trigger_cursor row")
      let some rev := row[2]?.join | throw (IO.userError "invalid trigger_cursor row")
      let mHex := (row[3]?.join).getD ""
      let scopeBytes ← IO.ofExcept (Hydra.Sql.decodeHex "invalid trigger_cursor scope" scopeHex)
      let (newScopeText, changed) ← IO.ofExcept (rewrapTriggerScope laneScope oldHex newHex scopeBytes)
      if !changed then continue
      let oldScopeText ← IO.ofExcept (Hydra.Sql.decodeUtf8 "invalid trigger_cursor scope" scopeBytes)
      let markerParam ← if mHex.isEmpty then do
        unless rev == "0" do
          throw (IO.userError s!"trigger_cursor missing marker at revision {rev}")
        pure Hydra.Sql.SqlParam.null
      else do
        let markerText ← IO.ofExcept (Hydra.Sql.decodeHexUtf8 "invalid trigger_cursor marker" mHex)
        let (markerScope, pos) : String × UInt64 × UInt64 ←
          IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse markerText)))
        unless markerScope == oldScopeText do
          throw (IO.userError "trigger_cursor marker scope disagrees with row scope")
        if rev == "0" then pure Hydra.Sql.SqlParam.null
        else pure (.bytes (toJson (newScopeText, pos)).compress.toUTF8)
      let rowIdBytes ← decodePgHexBytes idHex
      let some _ ← conn.queryOneRow?
          s!"UPDATE {table}.trigger_cursor SET scope = $1, marker = $2::bytea
            WHERE id = $3 AND revision = $4::text::bigint RETURNING 1"
          #[.bytes newScopeText.toUTF8, markerParam, .bytes rowIdBytes, .text rev]
        | throw (IO.userError "trigger_cursor advanced concurrently; retry group expansion")

/-- Execute the fenced, resumable end-to-end group expansion across `managed`
and every lane's evaluator ledger, returning the array of updated setup receipts. -/
public def expandGroup (psql : System.FilePath) (cfg : Config)
    (validatePlacement : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Rule → Except String Unit := fun _ _ => .ok ()) :
    IO Json := do
  let (dest, wireHistory, scope, oldClaimants, newClaimants, oldLimits, newLimits, lanes) ←
    IO.ofExcept (prepareLanes cfg validatePlacement)
  let managedSvc := dest.ledger.connection psql
  discard <| ResourceReservedPostgres.readActivationBarrierRo managedSvc.readTx
  checkLanes psql oldLimits lanes
  migrateManaged managedSvc dest wireHistory scope oldClaimants newClaimants oldLimits newLimits lanes
  for lane in lanes do
    migrateLane psql oldLimits lane
  let newW := HeldPage.window ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
    dest.pool newLimits 0 0 .managedWarm
  managedSvc.session.withWrite fun conn => do
    requirePrimaryConn conn
    conn.execParams
      s!"UPDATE {table}.group_migrations SET completed = true
        WHERE to_binding = $1 AND to_claimants = {rosterSql newClaimants}"
      #[.bytes newW.binding]
  let updatedReceipts := lanes.map fun lane =>
    let dest := { lane.queue.destination with resourceLimits := newLimits }
    let queue := { lane.queue with destination := dest, rule := lane.newRule }
    lane.receipt.setObjVal! "managedWarmQueue" queue.receipt
  return Json.mkObj [("lanes", toJson updatedReceipts)]

/-- Extract the proof-carrying hexadecimal report policy bytes embedded by
`ManagedWarm.classify` in a citation JSON payload's `managedEvaluation` tuple. -/
public def extractCitationPolicyHex (citation : ByteArray) : Except String PgHex := do
  let json : Json ← Hydra.Config.parseUtf8Json "invalid managed citation UTF-8" citation
  let some first := (← json.getObjValAs? (Array Json) "managedEvaluation")[0]?
    | throw "missing managedEvaluation policy"
  let raw ← first.getStr?
  (PgHex.parse raw).mapError fun _ => "invalid historical report policy hex"

/-- Extract the proof-carrying hexadecimal report policy bytes embedded by
`ManagedWarm.classify` in `item.evidence`'s `managedEvaluation` tuple. -/
public def extractPolicyHex (item : RealizationHandoff.SelectedIntent) : Except String PgHex :=
  extractCitationPolicyHex item.evidence

/-- Walk the destination's `group_migrations` chain backward from
`currentPolicyHex` through completed migrations only. Require one evaluator
snapshot to attest the whole prefix, including rule and limits. Recovery
is limited to the nearest 64 edges; an older policy is not a match. -/
public def historicalChain (eRead dRead : String → IO String)
    (currentPolicyHex : String) : IO (Array HistoricalPolicy) := do
  let curLit := Hydra.Sql.Postgres.sqlUtf8Text currentPolicyHex
  let chainSql := s!"
    WITH RECURSIVE edges AS (
      SELECT entry->>'oldPolicy' AS old_pol, entry->>'newPolicy' AS new_pol, entry,
        count(*) OVER (PARTITION BY entry->>'oldPolicy') AS outgoing,
        count(*) OVER (PARTITION BY entry->>'newPolicy') AS incoming
      FROM {table}.group_migrations m, jsonb_array_elements(m.lane_policies) AS entry WHERE m.completed
    ), walk(old_pol, entry, depth, unique_edge) AS (
      SELECT old_pol, entry, 1, incoming = 1 AND outgoing = 1 FROM edges WHERE new_pol = {curLit}
      UNION ALL
      SELECT e.old_pol, e.entry, w.depth + 1, e.incoming = 1 AND e.outgoing = 1
      FROM walk w JOIN edges e ON e.new_pol = w.old_pol
      WHERE w.unique_edge AND w.depth < 64
    )
    SELECT CASE WHEN EXISTS (SELECT FROM walk WHERE NOT unique_edge) OR
        EXISTS (SELECT FROM edges WHERE old_pol = {curLit}) THEN 'ambiguous'
      ELSE COALESCE((SELECT json_agg(entry ORDER BY depth)::text FROM walk), '[]') END"
  let chainReply ← dRead chainSql
  if chainReply == "ambiguous" then throw (IO.userError "ambiguous group migration")
  let entries : Array HistoricalPolicy ← IO.ofExcept (Hydra.Config.parseJsonAs chainReply)
  if entries.isEmpty then return #[]
  unless entries.size ≤ 64 && entries.allDistinctBy (·.oldPolicy) do
    throw (IO.userError "invalid group migration chain")
  let mut expected := currentPolicyHex
  let mut rows := #[]
  for hist in entries do
    unless hist.newPolicy == expected && hist.oldPolicy != currentPolicyHex do throw (IO.userError "disconnected group migration")
    let key ← IO.ofExcept (PgHex.parse hist.oldPolicy)
    let rule := Hydra.Sql.Postgres.sqlUtf8Bytes (toJson hist.oldRule).compress
    let limits := Hydra.Sql.Postgres.sqlUtf8Bytes (toJson hist.oldLimits).compress
    rows := rows.push s!"({key.sqlBytea}, {rule}, {limits})"
    expected := hist.oldPolicy
  let verified ← eRead s!"SELECT NOT EXISTS (VALUES {String.intercalate "," rows.toList}
    EXCEPT SELECT policy, rule_json, destination_limits FROM {table}.report_policy_history)"
  unless verified == "t" do throw (IO.userError "incomplete evaluator policy history")
  return entries

/-- Attempt to resolve the effective `(rule, destinationLimits, policyHex)` for an
enrolled realization item against one lane's current policy. Returns `none` if
the item's policy is neither `currentPolicyHex` nor a verified historical
predecessor reaching `currentPolicyHex`; propagates real DB/format errors. -/
public def resolveRuleForItem? (eRead dRead : String → IO String)
    (currentPolicyHex : String)
    (currentRule : NamedEvaluationMaterialization.Rule)
    (currentLimits : Array ResourceReservation.Limit)
    (item : RealizationHandoff.SelectedIntent) :
    IO (Option (NamedEvaluationMaterialization.Rule × Array ResourceReservation.Limit × String)) := do
  let itemPgHex ← IO.ofExcept (extractPolicyHex item)
  let itemHex := itemPgHex.raw
  if itemHex == currentPolicyHex then
    return some (currentRule, currentLimits, currentPolicyHex)
  let entries ← historicalChain eRead dRead currentPolicyHex
  return (entries.find? (·.oldPolicy == itemHex)).map fun hist => (hist.oldRule, hist.oldLimits, itemHex)

/-- Resolve the effective `(rule, destinationLimits, policyHex)` for an enrolled
realization item. When `item`'s embedded policy matches `currentPolicyHex`, it
returns the current rule immediately with zero extra SQL queries. Otherwise it
verifies `item`'s policy in the evaluator's immutable `report_policy_history`
and walks `group_migrations` in a single recursive SQL query. -/
public def resolveRuleForItem (eRead dRead : String → IO String)
    (currentPolicyHex : String)
    (currentRule : NamedEvaluationMaterialization.Rule)
    (currentLimits : Array ResourceReservation.Limit)
    (item : RealizationHandoff.SelectedIntent) :
    IO (NamedEvaluationMaterialization.Rule × Array ResourceReservation.Limit × String) := do
  match ← resolveRuleForItem? eRead dRead currentPolicyHex currentRule currentLimits item with
  | some result => return result
  | none =>
    throw (IO.userError "realization report policy is neither current nor a verified predecessor of the group policy")

/-- Try `attempt` across verified historical `(histLink, oldLimits)` snapshots
from `historicalChain` in newest-to-oldest order, falling back to throwing
`currentErr` when none succeeds. -/
public def tryHistoricalLinks {α : Type}
    (link : ManagedWarm.GroupLink) (currentPolicyBytes : ByteArray)
    (attempt : ManagedWarm.GroupLink → Array ResourceReservation.Limit → IO (Except IO.Error α))
    (currentErr : IO.Error) : IO α := do
  let curPolHex := Sql.encodeBlob currentPolicyBytes
  let entries ← historicalChain (link.evaluator.readTx · true) (link.destination.writer · true) curPolHex
  for hist in entries do
    let histLink : ManagedWarm.GroupLink := { link with
      destination := { link.destination with config := { link.destination.config with limits := hist.oldLimits } }
      rule := hist.oldRule }
    unless Sql.encodeBlob histLink.policyBytes == hist.oldPolicy do
      throw (IO.userError "changed historical group policy")
    if let .ok res ← attempt histLink hist.oldLimits then
      return res
  throw currentErr

/-- Verify that a committed report `page` classifies to `item` under either the
current group policy or a verified historical predecessor recorded in
`report_policy_history` and `group_migrations`. Returns the effective rule used
to validate `item`'s enrolled placements. -/
public def verifyItemClassification
    (eRead dRead : String → IO String)
    (currentPolicyBytes : ByteArray)
    (currentRule : NamedEvaluationMaterialization.Rule)
    (currentLimits : Array ResourceReservation.Limit)
    (mkRender : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render)
    (g : NamedEvaluationMaterialization.Checkpoint.Grant)
    (page : NamedEvaluationMaterialization.Checkpoint.Page)
    (item : RealizationHandoff.SelectedIntent)
    (changedMsg : String := "changed grouped report") :
    IO NamedEvaluationMaterialization.Rule := do
  let currentHex := Sql.encodeBlob currentPolicyBytes
  let (effRule, effLimits, effHex) ←
    resolveRuleForItem eRead dRead currentHex currentRule currentLimits item
  let expected ← IO.ofExcept (ManagedWarm.classifyWithPolicy effRule effHex (mkRender effLimits) g page)
  unless decide (expected = item) do
    throw (IO.userError changedMsg)
  return effRule

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion
