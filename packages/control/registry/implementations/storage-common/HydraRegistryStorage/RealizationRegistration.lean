module

public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraSqlApi.Identifier
import HydraSqlApi.Batch
import Lean.Data.Json

/-! Lossless arguments and results for the SQL registration adapters. -/

namespace Hydra.Controller.RegistrationSql

open Hydra.Realization.Registration

public abbrev SelectedIntent := RealizationHandoff.SelectedIntent

/-- Encode an arbitrary payload as lowercase hexadecimal for a SQL byte literal. -/
public def encodeHex (bytes : ByteArray) : String :=
  Hydra.Sql.encodeBlob bytes

/-- Preserve job-name segments using their Lean JSON representation. -/
public def encodeName (name : List String) : String :=
  encodeHex (Lean.toJson name).compress.toUTF8

private def decodeHex (text : String) : IO ByteArray :=
  Hydra.Sql.decodeBlobIO "invalid blob from SQL realization registry" text

private def decodeText (encoded : String) : IO String := do
  let some value := String.fromUTF8? (← decodeHex encoded)
    | throw (IO.userError "invalid UTF-8 from SQL realization registry")
  return value

private def decodeNat (digits : String) : IO Nat := do
  let some value := digits.toNat?
    | throw (IO.userError "invalid unsigned integer from SQL realization registry")
  return value

export Hydra.Sql (decodeUInt64)

/-- The SQL engines return a stable request, conflict, or exhausted namespace. -/
public def decodeResult (decodeRequest : String → IO UInt64) (answer : String) :
    IO Result := do
  match answer.splitOn ":" with
  | ["registered", request] => return .registered ⟨← decodeRequest request, 0⟩
  | ["conflict"] => return .conflict
  | ["exhausted"] => return .exhausted
  | _ => throw (IO.userError "invalid receipt from SQL realization registry")

/-- Recover each immutable intent and its assigned generation from one SQL
snapshot. Hexadecimal payloads keep the row and field separators unambiguous. -/
public def decodeInventory (decodeRequest : String → IO UInt64) (answer : String) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let [invocation, number, encodedName, selection, ordinal, evidence, request] := row.splitOn ":"
      | throw (IO.userError "invalid inventory row from SQL realization registry")
    let attempt : Hydra.Evaluator.Journal.Attempt := ⟨← decodeUInt64 invocation, ← decodeUInt64 number⟩
    let name ← IO.ofExcept (Lean.Json.parse (← decodeText encodedName) >>= Lean.fromJson?)
    let origin := ⟨attempt, name, ← decodeText selection⟩
    let intent : SelectedIntent := ⟨origin, ← decodeNat ordinal, ← decodeHex evidence⟩
    return (intent, ⟨← decodeRequest request, 0⟩)

end Hydra.Controller.RegistrationSql
