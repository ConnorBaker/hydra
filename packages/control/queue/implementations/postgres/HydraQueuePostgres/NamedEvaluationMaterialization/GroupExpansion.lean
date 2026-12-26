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

`expandGroup` atomically updates the destination pool binding, resource limits,
fleet roster, `held_cursor`, `registration_cursor`, caller scope, each lane's `report_policy` (preserving prior
policies in `report_policy_history`), and each lane's `trigger_cursor` (when
installed), recording the transition in `group_migrations` so interrupted
migrations can resume idempotently and pre-expansion realizations remain
observable and settleable against their exact original enrollment.
-/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion

open Lean (Json FromJson ToJson fromJson? toJson)
open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Controller.DurableQueue
open Hydra.Sql.Postgres (ServiceTarget Transaction PgHex)

private def pgHexSql (s : String) (bytes? : Option Nat := none) : IO String := do
  return (← IO.ofExcept (PgHex.parse s bytes?)).sqlBytea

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
  /-- Opt in to online addition of new canonical resource dimensions.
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
  oldCallerScope : String
  newCallerScope : String

@[expose] public def sortLimits (limits : Array ResourceReservation.Limit) :
    Array ResourceReservation.Limit :=
  limits.qsort (fun a b => a.name < b.name)

/-- Look up the charge associated with `name` in an association list of `(oldName, charge)`. -/
@[expose] public def lookupOldCharge : List (String × Option Nat) → String → Option Nat
  | [], _ => none
  | (k, v) :: rest, name => if k == name then v else lookupOldCharge rest name

/-- Pure charge-vector reindexing from `oldNames` order into `newNames` order,
inserting `none` (`NULL::bigint`) for newly added dimensions while preserving
every existing dimension's value verbatim. -/
@[expose] public def reindexChargeVector (oldNames newNames : Array String)
    (charges : Array (Option Nat)) : Array (Option Nat) :=
  newNames.map (lookupOldCharge (oldNames.toList.zip charges.toList))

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
  if !allowNewResourceNames then
    unless !oldL.isEmpty && oldL.size == newL.size &&
        newL.allDistinctBy (·.name) &&
        newL.all (fun l => !l.name.trimAscii.isEmpty && l.maximum ≤ ResourceReservedPostgres.maximum) do
      throw "expanded realizationResourceLimits must preserve the exact resource names in canonical order"
    for i in [:oldL.size] do
      let some o := oldL[i]? | throw "missing old resource limit"
      let some n := newL[i]? | throw "missing new resource limit"
      unless o.name == n.name && o.maximum ≤ n.maximum do
        throw s!"resource limit '{o.name}' cannot shrink or change name during group expansion"
    return (oldL, newL)
  else
    unless !oldL.isEmpty && oldL.size ≤ newL.size &&
        oldL.allDistinctBy (·.name) &&
        newL.allDistinctBy (·.name) &&
        newL.all (fun l => !l.name.trimAscii.isEmpty && l.maximum ≤ ResourceReservedPostgres.maximum) do
      throw "expanded realizationResourceLimits must be distinct valid limits covering all existing resource names"
    for o in oldL do
      let some n := newL.find? (·.name == o.name)
        | throw s!"resource limit '{o.name}' cannot be removed during group expansion"
      unless o.maximum ≤ n.maximum do
        throw s!"resource limit '{o.name}' cannot shrink during group expansion"
    return (oldL, newL)

private def limitsStrictlyIncreased (oldL newL : Array ResourceReservation.Limit) : Bool :=
  oldL.size < newL.size ||
    oldL.any fun o =>
      match newL.find? (·.name == o.name) with
      | some n => o.maximum < n.maximum
      | none => false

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
  discard <| NamedEvaluationMaterialization.PlacementSet.validate newRule
  validatePlacement newLimits newRule
  let oldClaimants := oldRule.placements.map (·.claimant)
  let newClaimants := newRule.placements.map (·.claimant)
  unless oldClaimants.size < newClaimants.size || (oldClaimants.size == newClaimants.size && limitsExpanded) do
    throw "expanded rule must strictly add at least one new claimant or strictly increase a resource limit"
  for p in oldRule.placements do
    unless newRule.placements.any (fun q => toJson p == toJson q) do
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

private structure EnrollRow where
  requestId : String
  generation : String
  operation : String
  evidenceHex : String
  deriving FromJson

private structure CursorRow where
  id : String
  scopeHex : String
  revision : Nat
  markerHex : String
  deriving FromJson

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
  let oldClaimants := firstQueue.rule.placements.map (·.claimant)
  let newClaimants := firstLane.rule.placements.map (·.claimant)
  unless (firstObj.get? "groupedManaged").any (· == .bool true) do
    throw "group expansion requires groupedManaged lane receipts"
  let dummyPin : LedgerLineage := ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
  let oldRegScope := makeScope dummyPin dest.pool oldLimits none dest.evaluationOrigin dest.realizationOrigin
  let newRegScope := makeScope dummyPin dest.pool newLimits none dest.evaluationOrigin dest.realizationOrigin
  let oldCaller := PostgresAdmission.journalName oldRegScope
  let newCaller := PostgresAdmission.journalName newRegScope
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
        q.rule.placements.map (·.claimant) == oldClaimants do
      throw s!"lane {project}/{jobset} does not share the exact same pre-expansion destination fleet"
    unless entry.rule.placements.map (·.claimant) == newClaimants do
      throw s!"lane {project}/{jobset} expanded claimants must match the fleet roster order"
    validateRuleExpansion q.rule entry.rule newLimits (limitsStrictlyIncreased oldLimits newLimits) validatePlacement
    let evalId ← evalIdentity q.evaluator project jobset
    let oldPolicy := lanePolicyBytes evalId oldRegScope.identity wireHistory scope q.rule
    let newPolicy := lanePolicyBytes evalId newRegScope.identity wireHistory scope entry.rule
    parsed := parsed.push {
      receipt := entry.receipt, project, jobset, queue := q
      oldRule := q.rule, newRule := entry.rule
      oldPolicyBytes := oldPolicy, newPolicyBytes := newPolicy
      oldCallerScope := oldCaller, newCallerScope := newCaller
    }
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
  let text ← PostgresSql.decodeUtf8 "invalid trigger_cursor scope" scopeBytes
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

private def migrateManaged (tx : Transaction) (dest : ScheduledConfig.History)
    (wireHistory scope : String) (oldClaimants newClaimants : Array UInt64)
    (oldLimits newLimits : Array ResourceReservation.Limit) (lanes : Array ParsedLane) : IO Unit := do
  let pin : LedgerLineage := ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
  let oldW := HeldPage.window pin dest.pool oldLimits 0 0 .managedWarm
  let newW := HeldPage.window pin dest.pool newLimits 0 0 .managedWarm
  let oldBindHex := Sql.encodeBlob oldW.binding
  let newBindHex := Sql.encodeBlob newW.binding
  let oldRoster := rosterSql oldClaimants
  let newRoster := rosterSql newClaimants
  let additions := newClaimants.filter (!oldClaimants.contains ·)
  let addRoster := rosterSql additions
  let oldReg := makeScope pin dest.pool oldLimits none dest.evaluationOrigin dest.realizationOrigin
  let newReg := makeScope pin dest.pool newLimits none dest.evaluationOrigin dest.realizationOrigin
  let oldHeld := makeHeldScope pin dest.pool oldLimits oldClaimants
  let newHeld := makeHeldScope pin dest.pool newLimits newClaimants
  let oldCaller := PostgresAdmission.journalName oldReg
  let newCaller := PostgresAdmission.journalName newReg
  let policies : Array HistoricalPolicy := lanes.map fun l => {
    oldPolicy := Sql.encodeBlob l.oldPolicyBytes
    newPolicy := Sql.encodeBlob l.newPolicyBytes
    oldRule := l.oldRule
    oldLimits := oldLimits
    oldCallerScope := oldCaller
    newCallerScope := newCaller
  }
  let policiesJson := (toJson policies).compress
  let destLineageSql ← pgHexSql dest.ledgerHistory (some 16)
  let oldBindSql ← pgHexSql oldBindHex
  let newBindSql ← pgHexSql newBindHex
  let wireHistorySql ← pgHexSql wireHistory
  let scopeSql ← pgHexSql scope
  -- Preflight read-only check: reject incomplete workerActivationBarrier schema before any writes.
  let barrierStatus ← tx s!"SELECT CASE
      WHEN to_regclass('{table}.warm_worker_activations') IS NOT NULL
        AND EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal
            AND t.tgenabled IN ('O', 'A')) THEN 'complete'
      WHEN to_regclass('{table}.warm_worker_activations') IS NULL
        AND NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'absent'
      WHEN to_regclass('{table}.warm_worker_activations') IS NULL THEN 'missing_table'
      WHEN NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger t
          WHERE t.tgrelid = to_regclass('{table}.recoverable_grants')
            AND t.tgname = 'guard_activation_barrier'
            AND NOT t.tgisinternal) THEN 'missing_trigger'
      ELSE 'disabled_trigger'
    END" true
  match barrierStatus with
  | "missing_table" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing warm_worker_activations table; provision a fresh fleet")
  | "missing_trigger" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: missing guard_activation_barrier trigger on recoverable_grants; provision a fresh fleet")
  | "disabled_trigger" =>
    throw (IO.userError "[known_refusal] incomplete workerActivationBarrier schema: guard_activation_barrier trigger on recoverable_grants is disabled; provision a fresh fleet")
  | _ => pure ()
  -- Step 1: lock pool and record migration in upfront-provisioned group_migrations.
  let ensureSql := s!"
    DO $lock_pool$ BEGIN
      PERFORM 1 FROM {table}.pool WHERE singleton AND uuid_send(lineage) = {destLineageSql} FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'missing managed destination pool'; END IF;
      IF to_regclass('{table}.warm_intake') IS NOT NULL OR to_regclass('{table}.warm_lease') IS NOT NULL THEN
        RAISE EXCEPTION 'group expansion requires a plain managed fleet (not intake/leased)';
      END IF;
    END $lock_pool$;
    INSERT INTO {table}.group_migrations
      (from_binding, to_binding, from_claimants, to_claimants, old_caller_scope, new_caller_scope, lane_policies)
    VALUES ({oldBindSql}, {newBindSql},
      {oldRoster}, {newRoster}, {PostgresSql.sqlUtf8Text oldCaller}, {PostgresSql.sqlUtf8Text newCaller},
      {PostgresSql.sqlUtf8Text policiesJson}::jsonb)
    ON CONFLICT (to_binding, to_claimants) DO NOTHING;
    DO $check_mig$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.group_migrations
        WHERE from_binding = {oldBindSql}
          AND to_binding = {newBindSql}
          AND from_claimants = {oldRoster}
          AND to_claimants = {newRoster}
          AND old_caller_scope = {PostgresSql.sqlUtf8Text oldCaller}
          AND new_caller_scope = {PostgresSql.sqlUtf8Text newCaller}
          AND lane_policies = {PostgresSql.sqlUtf8Text policiesJson}::jsonb) THEN
        RAISE EXCEPTION 'conflicting group migration record';
      END IF;
    END $check_mig$;
    SELECT json_build_array(
      encode(p.binding, 'hex'),
      f.claimants = {oldRoster},
      f.claimants = {newRoster},
      COALESCE((SELECT encode(id, 'hex') FROM {table}.held_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldHeld.cursor.key}, {PostgresSql.sqlBytes newHeld.cursor.key}) LIMIT 1), ''),
      COALESCE((SELECT revision::text FROM {table}.held_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldHeld.cursor.key}, {PostgresSql.sqlBytes newHeld.cursor.key}) LIMIT 1), '0'),
      COALESCE((SELECT encode(marker, 'hex') FROM {table}.held_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldHeld.cursor.key}, {PostgresSql.sqlBytes newHeld.cursor.key}) LIMIT 1), ''),
      COALESCE((SELECT encode(id, 'hex') FROM {table}.registration_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldReg.cursor.key}, {PostgresSql.sqlBytes newReg.cursor.key}) LIMIT 1), ''),
      COALESCE((SELECT revision::text FROM {table}.registration_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldReg.cursor.key}, {PostgresSql.sqlBytes newReg.cursor.key}) LIMIT 1), '0'),
      COALESCE((SELECT encode(marker, 'hex') FROM {table}.registration_cursor
        WHERE scope IN ({PostgresSql.sqlBytes oldReg.cursor.key}, {PostgresSql.sqlBytes newReg.cursor.key}) LIMIT 1), ''))
    FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton)
    WHERE p.singleton AND f.wire_history = {wireHistorySql} AND f.scope = {scopeSql}"
  let reply ← tx ensureSql false
  let #[curBindHex, isOldRoster, isNewRoster, heldIdHex, heldRevJson, heldMarkerHex, regIdHex, regRevJson, regMarkerHex] ←
    Hydra.Sql.decodeJsonArr "unexpected managed pool state during group expansion" reply
    | throw (IO.userError "unexpected managed pool state during group expansion")
  let curBind ← IO.ofExcept (fromJson? (α := String) curBindHex)
  let oldR ← IO.ofExcept (fromJson? (α := Bool) isOldRoster)
  let newR ← IO.ofExcept (fromJson? (α := Bool) isNewRoster)
  let heldId ← IO.ofExcept (fromJson? (α := String) heldIdHex)
  let heldRev ← IO.ofExcept (fromJson? (α := String) heldRevJson)
  let heldMHex ← IO.ofExcept (fromJson? (α := String) heldMarkerHex)
  let regId ← IO.ofExcept (fromJson? (α := String) regIdHex)
  let regRev ← IO.ofExcept (fromJson? (α := String) regRevJson)
  let regMHex ← IO.ofExcept (fromJson? (α := String) regMarkerHex)
  let alreadyExpanded := curBind == newBindHex && newR
  let needPoolUpdate := !alreadyExpanded && curBind == oldBindHex && (oldR || newR)
  unless alreadyExpanded || needPoolUpdate do
    throw (IO.userError "managed pool binding or roster conflicts with requested group expansion")
  let newHeldMarker ← if heldMHex.isEmpty then pure "NULL" else do
    let text ← IO.ofExcept (PostgresSql.decodeHexUtf8 "invalid held_cursor marker" heldMHex)
    pure (PostgresSql.sqlUtf8Bytes (← IO.ofExcept (rewrapHeldMarker oldHeld newHeld text)))
  let newRegMarker ← if regMHex.isEmpty then pure "NULL" else do
    let text ← IO.ofExcept (PostgresSql.decodeHexUtf8 "invalid registration_cursor marker" regMHex)
    pure (PostgresSql.sqlUtf8Bytes (← IO.ofExcept (rewrapRegMarker oldReg newReg text)))
  let heldUpdate ← if heldId.isEmpty then pure "" else do
    let heldIdSql ← pgHexSql heldId
    pure s!"
    DO $upd_held$ BEGIN
      UPDATE {table}.held_cursor SET binding = {newBindSql},
        scope = {PostgresSql.sqlBytes newHeld.cursor.key},
        marker = CASE WHEN revision = 0 THEN NULL::bytea ELSE {newHeldMarker} END
      WHERE id = {heldIdSql} AND revision = {heldRev};
      IF NOT FOUND THEN RAISE EXCEPTION 'held_cursor advanced concurrently; retry group expansion'; END IF;
    END $upd_held$;"
  let regUpdate ← if regId.isEmpty then pure "" else do
    let regIdSql ← pgHexSql regId
    pure s!"
    DO $upd_reg$ BEGIN
      UPDATE {table}.registration_cursor SET binding = {newBindSql},
        scope = {PostgresSql.sqlBytes newReg.cursor.key},
        marker = CASE WHEN revision = 0 THEN NULL::bytea ELSE {newRegMarker} END
      WHERE id = {regIdSql} AND revision = {regRev};
      IF NOT FOUND THEN RAISE EXCEPTION 'registration_cursor advanced concurrently; retry group expansion'; END IF;
    END $upd_reg$;"
  let reindexSql := if oldLimits.size < newLimits.size then
    let indices := newLimits.map fun l =>
      match oldLimits.findIdx? (·.name == l.name) with
      | some idx => toString (idx + 1)
      | none => "0"
    let mapSql := s!"ARRAY[{String.intercalate "," indices.toList}]::int[]"
    s!"UPDATE {table}.slot_grants s
      SET charges = ARRAY(
        SELECT CASE WHEN src_idx = 0 THEN NULL::bigint ELSE s.charges[src_idx] END
        FROM unnest({mapSql}) WITH ORDINALITY AS m(src_idx, ord)
        ORDER BY m.ord
      );\n"
  else ""
  let poolUpdate := if needPoolUpdate then s!"
    DO $check_new$ BEGIN
      PERFORM 1 FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton)
        WHERE p.singleton AND uuid_send(p.lineage) = {destLineageSql}
          AND p.binding = {oldBindSql}
          AND f.wire_history = {wireHistorySql} AND f.scope = {scopeSql}
          AND (f.claimants = {oldRoster} OR f.claimants = {newRoster}) FOR UPDATE OF p, f;
      IF NOT FOUND THEN RAISE EXCEPTION 'managed pool changed concurrently during group expansion'; END IF;
      IF EXISTS (SELECT 1 FROM {table}.recoverable_grants g
          JOIN {table}.slot_grants s USING (request_id, generation, operation)
          WHERE s.held AND g.claimant = ANY({addRoster})) THEN
        RAISE EXCEPTION 'added claimant already has a held grant';
      END IF;
    END $check_new$;
    {reindexSql}INSERT INTO {table}.warm_workers (claimant) SELECT unnest({addRoster}) ON CONFLICT (claimant) DO NOTHING;
    DO $seed_act$ BEGIN
      IF to_regclass('{table}.warm_worker_activations') IS NOT NULL THEN
        EXECUTE 'INSERT INTO {table}.warm_worker_activations (claimant) SELECT unnest($1) ON CONFLICT (claimant) DO NOTHING'
          USING {addRoster};
      END IF;
    END $seed_act$;
    UPDATE {table}.pool SET binding = {newBindSql} WHERE singleton;
    UPDATE {table}.warm_fleet
      SET binding = {newBindSql}, claimants = {newRoster}, epoch = epoch + 1, pulse = pulse + 1;" else ""
  let applySql := s!"{poolUpdate}{heldUpdate}{regUpdate}
    INSERT INTO hydra_grant_proposals.scopes (name) VALUES ({PostgresSql.sqlUtf8Bytes newCaller})
      ON CONFLICT (name) DO NOTHING;
    INSERT INTO hydra_grant_proposals.calls (scope, request_id, generation, operation, claimant, expected, descriptor, receipt)
      SELECT (SELECT id FROM hydra_grant_proposals.scopes WHERE name = {PostgresSql.sqlUtf8Bytes newCaller}),
        c.request_id, c.generation, c.operation, c.claimant, c.expected, c.descriptor, c.receipt
      FROM hydra_grant_proposals.calls c
      JOIN hydra_grant_proposals.scopes s ON s.id = c.scope
      WHERE s.name = {PostgresSql.sqlUtf8Bytes oldCaller}
      ON CONFLICT DO NOTHING;
    SELECT COALESCE(json_agg(json_build_object(
      'requestId', e.request_id::text,
      'generation', e.generation::text,
      'operation', e.operation::text,
      'evidenceHex', encode(e.evidence, 'hex'))), '[]'::json)
      FROM {table}.proposal_enrollment e
      JOIN hydra_grant_proposals.scopes s ON s.id = e.scope
      WHERE s.name = {PostgresSql.sqlUtf8Bytes oldCaller}"
  let enrollReply ← tx applySql false
  let enrollRows : Array EnrollRow ←
    IO.ofExcept (PostgresSql.parseJsonAs enrollReply)
  let mut batch : Array Json := #[]
  for row in enrollRows do
    let text ← IO.ofExcept (PostgresSql.decodeHexUtf8 "invalid proposal enrollment evidence" row.evidenceHex)
    let reencoded ← IO.ofExcept (PostgresAdmission.Enrollment.reencodeScope oldReg newReg text)
    batch := batch.push (Json.mkObj [
      ("requestId", toJson row.requestId),
      ("generation", toJson row.generation),
      ("operation", toJson row.operation),
      ("evidenceHex", toJson (Sql.encodeBlob reencoded.toUTF8))])
  if !batch.isEmpty then
    let batchJson := (Json.arr batch).compress
    PostgresSql.checkReply tx s!"
      INSERT INTO {table}.proposal_enrollment (scope, request_id, generation, operation, evidence)
      SELECT (SELECT id FROM hydra_grant_proposals.scopes WHERE name = {PostgresSql.sqlUtf8Bytes newCaller}),
        r.\"requestId\"::numeric, r.\"generation\"::numeric, r.\"operation\"::numeric,
        decode(r.\"evidenceHex\", 'hex')
      FROM jsonb_to_recordset({PostgresSql.sqlUtf8Text batchJson}::jsonb)
        AS r(\"requestId\" text, \"generation\" text, \"operation\" text, \"evidenceHex\" text)
      ON CONFLICT DO NOTHING;
      SELECT 'enrolled'" "enrolled" "failed to copy re-encoded proposal enrollments"

private def migrateLane (psql : System.FilePath) (oldLimits : Array ResourceReservation.Limit)
    (lane : ParsedLane) : IO Unit := do
  let tx := (lane.queue.evaluator.ledger.connection psql).primaryTransaction
  let oldHex := Sql.encodeBlob lane.oldPolicyBytes
  let newHex := Sql.encodeBlob lane.newPolicyBytes
  let evalLineageSql ← pgHexSql lane.queue.evaluator.ledgerHistory (some 16)
  let oldPolicySql ← pgHexSql oldHex
  let newPolicySql ← pgHexSql newHex
  let oldRuleBytes := (toJson lane.oldRule).compress.toUTF8
  let oldLimitsBytes := (toJson oldLimits).compress.toUTF8
  let sql := s!"
    DO $lock_eval$ BEGIN
      PERFORM 1 FROM {table}.pool WHERE singleton
        AND uuid_send(lineage) = {evalLineageSql} FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing evaluator pool for lane %/%', {PostgresSql.sqlUtf8Text lane.project}, {PostgresSql.sqlUtf8Text lane.jobset};
      END IF;
    END $lock_eval$;
    INSERT INTO {table}.report_policy_history (policy, rule_json, destination_limits)
      VALUES ({oldPolicySql}, {PostgresSql.sqlBytes oldRuleBytes}, {PostgresSql.sqlBytes oldLimitsBytes})
      ON CONFLICT (policy) DO NOTHING;
    DO $swap_policy$ BEGIN
      IF EXISTS (SELECT 1 FROM {table}.report_policy WHERE singleton AND policy = {oldPolicySql}) THEN
        UPDATE {table}.report_policy SET policy = {newPolicySql} WHERE singleton;
      ELSIF NOT EXISTS (SELECT 1 FROM {table}.report_policy WHERE singleton AND policy = {newPolicySql}) THEN
        RAISE EXCEPTION 'unexpected report policy for lane %/%', {PostgresSql.sqlUtf8Text lane.project}, {PostgresSql.sqlUtf8Text lane.jobset};
      END IF;
    END $swap_policy$;
    SELECT CASE WHEN to_regclass('{table}.trigger_cursor') IS NULL THEN 'f' ELSE 't' END"
  let hasTrig ← tx sql false
  if hasTrig != "t" then return
  let trigReply ← tx s!"SELECT COALESCE((SELECT json_agg(json_build_object(
      'id', encode(id, 'hex'),
      'scopeHex', encode(scope, 'hex'),
      'revision', revision,
      'markerHex', COALESCE(encode(marker, 'hex'), '')))
    FROM {table}.trigger_cursor)::text, '[]')" false
  let trigRows : Array CursorRow ← IO.ofExcept (PostgresSql.parseJsonAs trigReply)
  let laneScope := (toJson (lane.project, lane.jobset)).compress
  let mut updates : Array String := #[]
  for row in trigRows do
    let scopeBytes ← IO.ofExcept (PostgresSql.decodeHex "invalid trigger_cursor scope" row.scopeHex)
    let (newScopeText, changed) ← IO.ofExcept (rewrapTriggerScope laneScope oldHex newHex scopeBytes)
    if !changed then continue
    let oldScopeText ← IO.ofExcept (PostgresSql.decodeUtf8 "invalid trigger_cursor scope" scopeBytes)
    let newMarkerSql ← if row.markerHex.isEmpty then do
      unless row.revision == 0 do
        throw (IO.userError s!"trigger_cursor missing marker at revision {row.revision}")
      pure "NULL"
    else do
      let markerText ← IO.ofExcept (PostgresSql.decodeHexUtf8 "invalid trigger_cursor marker" row.markerHex)
      let (markerScope, pos) : String × UInt64 × UInt64 ←
        IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse markerText)))
      unless markerScope == oldScopeText do
        throw (IO.userError "trigger_cursor marker scope disagrees with row scope")
      let updated := (toJson (newScopeText, pos)).compress
      pure (PostgresSql.sqlUtf8Bytes updated)
    let rowIdSql ← pgHexSql row.id
    updates := updates.push s!"
      DO $upd_trig$ BEGIN
        UPDATE {table}.trigger_cursor SET
          scope = {PostgresSql.sqlUtf8Bytes newScopeText},
          marker = CASE WHEN revision = 0 THEN NULL::bytea ELSE {newMarkerSql} END
        WHERE id = {rowIdSql} AND revision = {row.revision};
        IF NOT FOUND THEN RAISE EXCEPTION 'trigger_cursor advanced concurrently; retry group expansion'; END IF;
      END $upd_trig$;"
  if !updates.isEmpty then
    PostgresSql.checkReply tx (String.intercalate "\n" updates.toList ++ "\nSELECT 'updated'")
      "updated" s!"failed to update trigger_cursor for lane {lane.project}/{lane.jobset}"

/-- Execute the fenced, resumable end-to-end group expansion across `managed`
and every lane's evaluator ledger, returning the array of updated setup receipts. -/
public def expandGroup (psql : System.FilePath) (cfg : Config)
    (validatePlacement : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Rule → Except String Unit := fun _ _ => .ok ()) :
    IO Json := do
  let (dest, wireHistory, scope, oldClaimants, newClaimants, oldLimits, newLimits, lanes) ←
    IO.ofExcept (prepareLanes cfg validatePlacement)
  let managedTx := (dest.ledger.connection psql).primaryTransaction
  migrateManaged managedTx dest wireHistory scope oldClaimants newClaimants oldLimits newLimits lanes
  for lane in lanes do
    migrateLane psql oldLimits lane
  let newW := HeldPage.window ⟨"hydra_resource_reserved", dest.ledgerHistory, pure ()⟩
    dest.pool newLimits 0 0 .managedWarm
  let newBindSql ← pgHexSql (Sql.encodeBlob newW.binding)
  PostgresSql.checkReply managedTx s!"
    UPDATE {table}.group_migrations SET completed = true
      WHERE to_binding = {newBindSql} AND to_claimants = {rosterSql newClaimants};
    SELECT 'done'" "done" "failed to finalize group migration"
  let updatedReceipts := lanes.map fun lane =>
    let updatedDest := (toJson dest).setObjVal! "resourceLimits" (toJson newLimits)
    let updatedQueue := (toJson lane.queue)
      |>.setObjVal! "destination" updatedDest
      |>.setObjVal! "rule" (toJson lane.newRule)
    lane.receipt.setObjVal! "managedWarmQueue" updatedQueue
  return Json.mkObj [("lanes", toJson updatedReceipts)]

/-- Look up pre-expansion enrollment metadata recorded in `group_migrations`
for a historical `oldPolicy` hex string. Returns `none` if the policy is not
a recorded predecessor. -/
public def lookupHistorical? (read : String → IO String) (policyHex : String) :
    IO (Option HistoricalPolicy) := do
  let sql := s!"SELECT COALESCE((SELECT entry::text FROM {table}.group_migrations m,
    jsonb_array_elements(m.lane_policies) AS entry
    WHERE entry->>'oldPolicy' = {PostgresSql.sqlUtf8Text policyHex}
    ORDER BY m.id DESC LIMIT 1), 'null')"
  let reply ← read sql
  if reply == "null" || reply.isEmpty then return none
  return some (← IO.ofExcept (PostgresSql.parseJsonAs reply))

/-- Extract the hexadecimal report policy bytes embedded by `ManagedWarm.classify`
in a citation JSON payload's `managedEvaluation` tuple. -/
public def extractCitationPolicyHex (citation : ByteArray) : Except String String := do
  let json : Json ← PostgresSql.parseUtf8Json "invalid managed citation UTF-8" citation
  let some first := (← json.getObjValAs? (Array Json) "managedEvaluation")[0]?
    | throw "missing managedEvaluation policy"
  first.getStr?

/-- Extract the hexadecimal report policy bytes embedded by `ManagedWarm.classify`
in `item.evidence`'s `managedEvaluation` tuple. -/
public def extractPolicyHex (item : RealizationHandoff.SelectedIntent) : Except String String :=
  extractCitationPolicyHex item.evidence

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
  let itemHex ← IO.ofExcept (extractPolicyHex item)
  if itemHex == currentPolicyHex then
    return some (currentRule, currentLimits, currentPolicyHex)
  let itemPgHex ← match PgHex.parse itemHex with
    | .ok h => pure h
    | .error _ => throw (IO.userError "invalid historical report policy hex")
  let histOk ← eRead s!"SELECT COALESCE((SELECT 'ok' FROM {table}.report_policy_history
    WHERE policy = {itemPgHex.sqlBytea}), 'no')"
  unless histOk == "ok" do
    return none
  let itemLit := PostgresSql.sqlUtf8Text itemHex
  let curLit := PostgresSql.sqlUtf8Text currentPolicyHex
  let chainSql := s!"
    WITH RECURSIVE edges AS (
      SELECT entry->>'oldPolicy' AS old_pol, entry->>'newPolicy' AS new_pol, entry, m.id
      FROM {table}.group_migrations m, jsonb_array_elements(m.lane_policies) AS entry
    ), walk(new_pol, first_entry, depth) AS (
      SELECT e.new_pol, e.entry, 1
      FROM (SELECT * FROM edges WHERE old_pol = {itemLit} ORDER BY id DESC LIMIT 1) e
      UNION ALL
      SELECT e.new_pol, w.first_entry, w.depth + 1
      FROM walk w
      JOIN LATERAL (SELECT * FROM edges WHERE old_pol = w.new_pol ORDER BY id DESC LIMIT 1) e ON true
      WHERE w.new_pol <> {curLit} AND w.depth < 64
    )
    SELECT COALESCE((SELECT first_entry::text FROM walk WHERE new_pol = {curLit} LIMIT 1), 'null')"
  let reply ← dRead chainSql
  if reply == "null" || reply.isEmpty then
    return none
  let first : HistoricalPolicy ← IO.ofExcept (PostgresSql.parseJsonAs reply)
  return some (first.oldRule, first.oldLimits, itemHex)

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

/-- Walk the destination's `group_migrations` chain backward from
`currentPolicyHex` and keep only entries whose `oldPolicy` decodes as valid
hex and exists in the evaluator's immutable `report_policy_history`. -/
public def historicalChain (eRead dRead : String → IO String)
    (currentPolicyHex : String) : IO (Array HistoricalPolicy) := do
  let curLit := PostgresSql.sqlUtf8Text currentPolicyHex
  let chainSql := s!"
    WITH RECURSIVE edges AS (
      SELECT entry->>'oldPolicy' AS old_pol, entry->>'newPolicy' AS new_pol, entry, m.id
      FROM {table}.group_migrations m, jsonb_array_elements(m.lane_policies) AS entry
    ), walk(old_pol, entry, depth, seen) AS (
      SELECT e.old_pol, e.entry, 1, ARRAY[{curLit}, e.old_pol]
      FROM (SELECT * FROM edges WHERE new_pol = {curLit} ORDER BY id DESC LIMIT 1) e
      UNION ALL
      SELECT e.old_pol, e.entry, w.depth + 1, w.seen || e.old_pol
      FROM walk w
      JOIN LATERAL (SELECT * FROM edges WHERE new_pol = w.old_pol ORDER BY id DESC LIMIT 1) e ON true
      WHERE w.depth < 64 AND NOT (e.old_pol = ANY(w.seen))
    )
    SELECT COALESCE((SELECT json_agg(entry ORDER BY depth)::text FROM walk), '[]')"
  let chainReply ← dRead chainSql
  let entries : Array HistoricalPolicy ← IO.ofExcept (PostgresSql.parseJsonAs chainReply)
  let mut verified : Array HistoricalPolicy := #[]
  for hist in entries do
    let .ok histPgHex := PgHex.parse hist.oldPolicy | continue
    let histOk ← eRead s!"SELECT COALESCE((SELECT 'ok' FROM {table}.report_policy_history
      WHERE policy = {histPgHex.sqlBytea}), 'no')"
    unless histOk == "ok" do continue
    verified := verified.push hist
  return verified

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
  let base ← IO.ofExcept (Early.classifyAt page.start g effRule (mkRender effLimits) page)
  let citation ← IO.ofExcept (Json.parse (← IO.ofExcept (PostgresSql.decodeUtf8 "invalid warm citation" base.evidence)))
  let parent := toJson (effHex, g.call.key.request, g.call.key.generation)
  let expected := {base with evidence := (citation.setObjVal! "managedEvaluation" parent).compress.toUTF8}
  unless decide (expected = item) do
    throw (IO.userError changedMsg)
  return effRule

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion
