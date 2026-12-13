module

public import HydraAuthority.RealizationRegistration
public import HydraEvaluationApi.Journal
import Lean.Data.Json

/-! Lossless arguments and results for the SQL registration adapters. -/

namespace Hydra.Controller.RegistrationSql

open Hydra.Realization.Registration

public abbrev SelectedIntent := Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

private def hexDigit (digit : Nat) : Char :=
  if digit < 10 then Char.ofNat ('0'.toNat + digit) else Char.ofNat ('a'.toNat + (digit - 10))

/-- Encode an arbitrary payload as lowercase hexadecimal for a SQL byte literal. -/
public def encodeHex (bytes : ByteArray) : String :=
  bytes.foldl (init := "") fun text byte =>
    (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))

/-- Preserve job-name segments using their Lean JSON representation. -/
public def encodeName (name : List String) : String :=
  encodeHex (Lean.toJson name).compress.toUTF8

private def unhex (digit : UInt8) : Option Nat :=
  let n := digit.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

private def decodeHex (text : String) : IO ByteArray := do
  let bytes := text.toUTF8
  let size := bytes.size / 2
  let error := IO.userError "invalid blob from SQL realization registry"
  unless bytes.size % 2 == 0 do throw error
  let mut result := ByteArray.emptyWithCapacity size
  for i in [:size] do
    let some high := unhex bytes[i * 2]! | throw error
    let some low := unhex bytes[i * 2 + 1]! | throw error
    result := result.push (Nat.toUInt8 (16 * high + low))
  return result

private def decodeText (encoded : String) : IO String := do
  let some value := String.fromUTF8? (← decodeHex encoded)
    | throw (IO.userError "invalid UTF-8 from SQL realization registry")
  return value

private def decodeNat (digits : String) : IO Nat := do
  let some value := digits.toNat?
    | throw (IO.userError "invalid unsigned integer from SQL realization registry")
  return value

/-- Decode a bounded identifier without wrapping. -/
public def decodeUInt64 (digits : String) : IO UInt64 := do
  let value ← decodeNat digits
  if fits : value < UInt64.size then return UInt64.ofNatLT value fits
  throw (IO.userError "identifier exceeds UInt64 in SQL realization registry")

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
