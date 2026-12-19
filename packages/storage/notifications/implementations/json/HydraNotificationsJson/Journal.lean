module

public import HydraNotifications.Notifications
public import Lean.Data.Json
public import HydraFoundation.Hex

/-! Journal fields and the answer to a single lookup. Each database
adapter supplies its own error for an invalid observation. -/

namespace Hydra.Controller.Notifications.JournalJson

open Lean (FromJson ToJson toJson fromJson? Json)

/-- Lowercase hexadecimal of the compressed JSON bytes. -/
public def encode {α : Type} [ToJson α] (value : α) : String :=
  Hex.encode (toJson value).compress.toUTF8

/-- Accept exactly the spelling produced by re-encoding the decoded value. -/
public def decode {α : Type} [FromJson α] [ToJson α] (invalid : IO.Error) (field : String) : IO α := do
  let some bytes := Hex.decode field | throw invalid
  let some text := String.fromUTF8? bytes | throw invalid
  let .ok json := Json.parse text | throw invalid
  let .ok value := fromJson? (α := α) json | throw invalid
  unless encode value == field do throw invalid
  return value

variable {Destination Payload Receipt : Type}
  [ToJson Destination] [FromJson Destination]
  [ToJson Payload] [FromJson Payload]
  [ToJson Receipt] [FromJson Receipt]

/-- Distinguish an absent key, a pending binding and a binding with its
first receipt. Check any supplied receipt before the two binding fields. -/
public def lookup (invalid : IO.Error) (answer : String) :
    IO (Option (Entry Destination Payload Receipt)) := do
  if answer == "absent" then return none
  let [dest, payload, receipt] := answer.splitOn ":" | throw invalid
  let receipt ← if receipt == "-" then pure none else some <$> decode invalid receipt
  return some ⟨⟨← decode invalid dest, ← decode invalid payload⟩, receipt⟩

/-- Check the count and decode the three columns of every pending row.
Each provider chooses its column separator. -/
public def pending {Id : Type} [ToJson Id] [FromJson Id]
    (invalid : IO.Error) (separator answer : String) :
    IO (List (Occurrence Id Destination Payload)) := do
  let count :: rows := answer.splitOn "\n" | throw invalid
  unless count == toString rows.length do throw invalid
  rows.mapM fun line => do
    let [id, dest, payload] := line.splitOn separator | throw invalid
    return ⟨← decode invalid id, ← decode invalid dest, ← decode invalid payload⟩

end Hydra.Controller.Notifications.JournalJson
