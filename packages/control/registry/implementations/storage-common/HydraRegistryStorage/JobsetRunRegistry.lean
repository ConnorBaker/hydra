module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraFoundation.Config
import HydraFoundation.Distinct
import HydraSqlApi.Reply
import Std.Data.HashMap.Basic

/-! Decode committed jobset registry rows and share SQL query orchestration
across the SQLite and PostgreSQL clients. -/

namespace Hydra.Controller.JobsetRunRegistrySql

open JobsetRunRegistry

/-- Row ceiling shared by the SQLite and PostgreSQL registry queries. -/
@[expose] public def maxPageSize : Nat := 256

/-- Signed 64-bit positive invocation ceiling shared by SQL jobset run registries. -/
@[expose] public def maxSignedInvocation : UInt64 := Hydra.Config.maxSignedInt64.toUInt64

/-- Engine-specific SQL fragments for jobset run registry queries. -/
public structure RegistrySqlDialect where
  engine : String
  table : String
  triggerCol : String
  equalBytes : String → ByteArray → String
  runColumns : String
  entryColumns : String
  scopeHexExpr : String
  unionAlias : String := ""
  unionScopeOrder : String := "scope_hex"
  unionScopeSelect : ByteArray → String

/-- Build a single-scope trigger lookup query. -/
@[expose] public def RegistrySqlDialect.lookupSql (d : RegistrySqlDialect)
    (scope trigger : ByteArray) (extraGuard : String := "") : String :=
  s!"SELECT {d.runColumns} FROM {d.table} WHERE {d.equalBytes "scope" scope} AND {d.equalBytes d.triggerCol trigger}{extraGuard};"

/-- Build a single-scope latest-invocation query. -/
@[expose] public def RegistrySqlDialect.latestInvocationSql (d : RegistrySqlDialect) (scope : ByteArray) : String :=
  s!"SELECT invocation FROM {d.table} WHERE {d.equalBytes "scope" scope} ORDER BY invocation DESC LIMIT 1;"

/-- Build a lookup-by-invocation query recovering `(scope, run)`. -/
@[expose] public def RegistrySqlDialect.byInvocationSql (d : RegistrySqlDialect) (invocation : UInt64) : String :=
  s!"SELECT {d.scopeHexExpr} || ':' || {d.runColumns} FROM {d.table} WHERE invocation = {invocation};"

/-- Build a single-scope ordered inventory/latest/page query with a trailing SQL clause. -/
@[expose] public def RegistrySqlDialect.scopeQuerySql (d : RegistrySqlDialect) (scope : ByteArray) (tail : String) : String :=
  s!"SELECT {d.entryColumns} FROM {d.table} WHERE {d.equalBytes "scope" scope} {tail};"

/-- Build a multi-scope `UNION ALL` inventory query preserving scope grouping. -/
public def RegistrySqlDialect.inventoryScopesSql (d : RegistrySqlDialect) (scopes : Array ByteArray) : String :=
  let parts := scopes.distinct.toList.map fun scope =>
    s!"SELECT {d.unionScopeSelect scope}, invocation, {d.entryColumns} AS entry FROM {d.table} WHERE {d.equalBytes "scope" scope}"
  let alias := if d.unionAlias.isEmpty then "" else s!" {d.unionAlias}"
  let proj := if d.unionScopeOrder == "scope_hex" then "scope_hex" else d.scopeHexExpr
  s!"SELECT {proj} || ' ' || entry FROM ({String.intercalate " UNION ALL " parts}){alias} ORDER BY {d.unionScopeOrder}, invocation;"

private def invalidRun : IO.Error := IO.userError "invalid reply from SQL jobset run registry"

private def parseRun : List String → IO (Run ByteArray ByteArray)
  | [invocation, submission, binding] => do
    return ⟨← Hydra.Sql.decodeBlobIO "invalid blob from SQL jobset run registry" submission,
            ← Hydra.Sql.decodeBlobIO "invalid blob from SQL jobset run registry" binding,
            ⟨← Hydra.Sql.decodeUInt64 invocation, 0⟩⟩
  | _ => throw invalidRun

/-- Recover the accepted request, original input binding, and assigned attempt. -/
public def parseRegistration (answer : String) : IO (Registration ByteArray ByteArray) := do
  match answer.splitOn ":" with
  | "accepted" :: fields => return .accepted (← parseRun fields)
  | "replayed" :: fields => return .replayed (← parseRun fields)
  | ["conflict"] => return .conflict
  | ["exhausted"] => return .exhausted
  | _ => throw invalidRun

/-- Decode a registry search for a single trigger. -/
public def parseLookup (answer : String) : IO (Option (Run ByteArray ByteArray)) := do
  if answer.isEmpty then return none
  return some (← parseRun (answer.splitOn ":"))

private def parseEntry (row : String) : IO (ByteArray × Run ByteArray ByteArray) := do
  let trigger :: fields := row.splitOn ":" | throw invalidRun
  return (← Hydra.Sql.decodeBlobIO "invalid blob from SQL jobset run registry" trigger, ← parseRun fields)

/-- Decode the last fresh registration seen for one scope. -/
public def parseLatest (answer : String) : IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  Hydra.Sql.parseOptionalLine answer parseEntry "invalid reply from SQL jobset run registry"

/-- Decode all the registered trigger identities in a scoped snapshot. -/
public def parseInventory (answer : String) : IO (Array (ByteArray × Run ByteArray ByteArray)) :=
  (if answer.isEmpty then [] else answer.splitOn "\n").toArray.mapM parseEntry

-- Update in the bucket: retaining a separate lookup while pushing would copy every preceding row.
@[inline] private def appendEntry {α : Type} (grouped : Std.HashMap ByteArray (Array α))
    (scope : ByteArray) (entry : α) : Std.HashMap ByteArray (Array α) :=
  grouped.alter scope fun rows => some ((rows.getD #[]).push entry)

/-- Decode a multi-scope `UNION ALL` inventory reply and regroup by the caller's scope order.
Misses have empty inventories and repeated scopes share the same ordered rows. -/
public def parseMultiScopeInventory (engine : String) (scopes : Array ByteArray) (raw : String) :
    IO (Array (ByteArray × Array (ByteArray × Run ByteArray ByteArray))) := do
  let mut grouped : Std.HashMap ByteArray (Array (ByteArray × Run ByteArray ByteArray)) := {}
  if !raw.isEmpty then
    let invalidRow := IO.userError s!"invalid multi-scope inventory row from {engine}"
    for line in raw.split '\n' do
      let space := line.find ' '
      let some start := space.next? | throw invalidRow
      let payload := line.sliceFrom start
      if payload.contains ' ' then throw invalidRow
      let scope ← Hydra.Sql.decodeBlobIO s!"invalid scope hex from {engine}" (line.sliceTo space).toString
      -- A line contributes at most one entry. Even an empty payload must have a valid scope.
      if !payload.isEmpty then
        grouped := appendEntry grouped scope (← parseEntry payload.toString)
  return scopes.map fun scope => (scope, grouped.getD scope #[])

/-- Execute a trigger lookup using a shared `RegistrySqlDialect`. -/
public def RegistrySqlDialect.lookupUsing (d : RegistrySqlDialect)
    (read : String → IO String) (scope trigger : ByteArray) (extraGuard : String := "") :
    IO (Option (Run ByteArray ByteArray)) := do
  parseLookup (← read (d.lookupSql scope trigger extraGuard))

/-- Execute a scoped query clause and parse the reply. -/
public def RegistrySqlDialect.scopeReadUsing {α : Type} (d : RegistrySqlDialect)
    (read : String → IO String) (parse : String → IO α) (scope : ByteArray) (tail : String) : IO α := do
  parse (← read (d.scopeQuerySql scope tail))

/-- Execute a high-water-mark query using a shared `RegistrySqlDialect`. -/
public def RegistrySqlDialect.latestInvocationUsing (d : RegistrySqlDialect)
    (read : String → IO String) (scope : ByteArray) : IO (Option UInt64) := do
  Hydra.Sql.parseOptionalLine (← read (d.latestInvocationSql scope)) Hydra.Sql.decodeUInt64

/-- Execute a lookup-by-invocation query using a shared `RegistrySqlDialect`. -/
@[expose] public def RegistrySqlDialect.byInvocationUsing (d : RegistrySqlDialect)
    (read : String → IO String) (invocation : UInt64) : IO (Option (ByteArray × Run ByteArray ByteArray)) := do
  parseLatest (← read (d.byInvocationSql invocation))

/-- Execute a bounded inclusive suffix page query `(after, through]`. -/
public def RegistrySqlDialect.pageThroughUsing (d : RegistrySqlDialect)
    (read : String → IO String) (scope : ByteArray) (after through : UInt64) (limit : Nat) :
    IO (Array (ByteArray × Run ByteArray ByteArray)) :=
  d.scopeReadUsing read parseInventory scope
    s!"AND invocation > {after} AND invocation <= {through} ORDER BY invocation LIMIT {min limit maxPageSize}"

/-- Execute a multi-scope inventory read using a shared `RegistrySqlDialect`. -/
public def RegistrySqlDialect.inventoryScopesUsing (d : RegistrySqlDialect)
    (read : String → IO String) (scopes : Array ByteArray) :
    IO (Array (ByteArray × Array (ByteArray × Run ByteArray ByteArray))) := do
  if scopes.isEmpty then return #[]
  parseMultiScopeInventory d.engine scopes (← read (d.inventoryScopesSql scopes))

/-- Build a `Registry` handle from an engine's dialect, read runner, and `ensure` implementation. -/
public def RegistrySqlDialect.mkRegistry (d : RegistrySqlDialect)
    (read : String → IO String)
    (ensure : ByteArray → ByteArray → ByteArray → ByteArray → IO (Registration ByteArray ByteArray)) :
    Registry ByteArray ByteArray ByteArray ByteArray := {
  ensure := ensure
  lookup := fun scope trigger => d.lookupUsing read scope trigger
  latest := (d.scopeReadUsing read parseLatest · "ORDER BY invocation DESC LIMIT 1")
  inventory := (d.scopeReadUsing read parseInventory · "ORDER BY invocation")
  inventoryScopes? := some (d.inventoryScopesUsing read)
  pageCeiling := some ⟨maxPageSize, by decide⟩
  page := fun scope after limit =>
    if limit == 0 || after ≥ maxSignedInvocation then return #[]
    else d.scopeReadUsing read parseInventory scope
      s!"AND invocation > {after} ORDER BY invocation LIMIT {min limit maxPageSize}"
}

end Hydra.Controller.JobsetRunRegistrySql
