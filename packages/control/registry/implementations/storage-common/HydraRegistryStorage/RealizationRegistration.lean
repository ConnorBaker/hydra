module

public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraSqlApi.Batch
public import HydraSqlApi.Identifier
import HydraSqlApi.Reply
import Lean.Data.Json

/-! Lossless arguments and results for the SQL registration adapters. -/

namespace Hydra.Controller.RegistrationSql

open Hydra.Realization.Registration

public abbrev SelectedIntent := RealizationHandoff.SelectedIntent

/-- Encode an arbitrary payload as lowercase hexadecimal for a SQL byte literal. -/
public abbrev encodeHex := Hydra.Sql.encodeBlob

/-- Canonical JSON UTF-8 bytes preserving job-name segmentation. -/
public def nameJsonBytes (name : List String) : ByteArray :=
  (Lean.toJson name).compress.toUTF8

/-- Preserve job-name segments using their Lean JSON representation. -/
public def encodeName (name : List String) : String :=
  Hydra.Sql.encodeBlob (nameJsonBytes name)

/-- Hex-encoded `(name, selection, evidence)` triple for SQL templates. -/
public def encodeIntentParts (intent : SelectedIntent) : String × String × String :=
  (encodeName intent.origin.name, encodeHex intent.origin.selection.toUTF8, encodeHex intent.evidence)

export Hydra.Sql (decodeUInt64)

/-- The SQL engines return a stable request, conflict, or exhausted namespace. -/
public def decodeResult (decodeRequest : String → IO UInt64) (answer : String) : IO Result :=
  match answer.splitOn ":" with
  | ["registered", request] => return .registered ⟨← decodeRequest request, 0⟩
  | ["conflict"] => return .conflict
  | ["exhausted"] => return .exhausted
  | _ => throw (IO.userError "invalid receipt from SQL realization registry")

/-- Decode a newline-delimited batch registration reply and verify exact positional cardinality. -/
public def decodeBatchResults (decodeRequest : String → IO UInt64) (expected : Nat)
    (errMsg : String) (raw : String) : IO { out : Array Result // out.size = expected } := do
  let results ← (raw.splitOn "\n").toArray.mapM (decodeResult decodeRequest)
  if h : results.size = expected then return ⟨results, h⟩
  else throw (IO.userError errMsg)

/-- Recover each immutable intent and its assigned generation from one SQL snapshot. -/
public def decodeInventory (decodeRequest : String → IO UInt64) (answer : String) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let [invocation, number, encodedName, selection, ordinal, evidence, request] := row.splitOn ":"
      | throw (IO.userError "invalid inventory row from SQL realization registry")
    let attempt : Hydra.Evaluator.Journal.Attempt := ⟨← decodeUInt64 invocation, ← decodeUInt64 number⟩
    let name ← IO.ofExcept (Lean.Json.parse
      (← Hydra.Sql.decodeTextBlobIO "invalid UTF-8 from SQL realization registry" encodedName) >>= Lean.fromJson?)
    let origin := ⟨attempt, name, ← Hydra.Sql.decodeTextBlobIO "invalid UTF-8 from SQL realization registry" selection⟩
    let intent : SelectedIntent :=
      ⟨origin,
       ← Hydra.Sql.parseNatIO "invalid unsigned integer from SQL realization registry" ordinal,
       ← Hydra.Sql.decodeBlobIO "invalid blob from SQL realization registry" evidence⟩
    return (intent, ⟨← decodeRequest request, 0⟩)

/-- Validate a single-key realization lookup reply, rejecting ambiguous duplicates or mismatched keys. -/
public def decodeSingleByKey (key : Hydra.Completion.Key)
    (rows : Array (SelectedIntent × Hydra.Completion.Key)) : IO (Option SelectedIntent) := do
  if rows.isEmpty then return none
  let #[(intent, found)] := rows | throw (IO.userError "ambiguous realization key")
  unless found == key do throw (IO.userError "unexpected realization key")
  return some intent

/-- Engine-specific SQL fragments for realization registration reads. -/
public structure RealizationSqlDialect where
  table : String
  selectionRows : String
  attemptCol : String
  decodeRequest : String → IO UInt64
  requestExpr : UInt64 → String
  numExpr : UInt64 → String := toString

/-- Recover one immutable selection by its assigned completion key (generation zero only). -/
@[expose] public def RealizationSqlDialect.byKeyUsing (d : RealizationSqlDialect)
    (read : String → IO String) (key : Hydra.Completion.Key) : IO (Option SelectedIntent) := do
  if key.generation != 0 then return none
  decodeSingleByKey key <| ← decodeInventory d.decodeRequest
    (← read (d.selectionRows ++ s!" WHERE request_id = {d.requestExpr key.request};"))

/-- Read one attempt's registrations in request-ID order. -/
public def RealizationSqlDialect.byAttemptUsing (d : RealizationSqlDialect)
    (read : String → IO String) (attempt : Hydra.Evaluator.Journal.Attempt) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeInventory d.decodeRequest
    (← read (d.selectionRows ++ s!" WHERE invocation = {d.numExpr attempt.invocation} AND {d.attemptCol} = {d.numExpr attempt.number} ORDER BY request_id;"))

/-- Read the last committed request ID without decoding payloads. -/
public def RealizationSqlDialect.lastRequestUsing (d : RealizationSqlDialect)
    (read : String → IO String) : IO (Option UInt64) := do
  Hydra.Sql.parseOptionalLine
    (← read s!"SELECT request_id FROM {d.table} ORDER BY request_id DESC LIMIT 1;")
    d.decodeRequest

/-- Read an indexed keyset page capped at 256 rows. -/
public def RealizationSqlDialect.pageUsing (d : RealizationSqlDialect)
    (read : String → IO String) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  let suffix := after.elim "" fun request => s!" WHERE request_id > {d.requestExpr request}"
  decodeInventory d.decodeRequest
    (← read (d.selectionRows ++ suffix ++ s!" ORDER BY request_id LIMIT {min limit 256};"))

/-- Read a bounded inclusive keyset suffix `(after, through]` capped at 256 rows. -/
public def RealizationSqlDialect.pageThroughUsing (d : RealizationSqlDialect)
    (read : String → IO String) (after through : UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeInventory d.decodeRequest
    (← read (d.selectionRows ++ s!" WHERE request_id > {d.requestExpr after} AND request_id <= {d.requestExpr through} ORDER BY request_id LIMIT {min limit 256};"))

end Hydra.Controller.RegistrationSql
