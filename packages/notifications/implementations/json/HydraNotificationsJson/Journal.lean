module

public import HydraNotifications.Notifications
public import Lean.Data.Json
public import HydraFoundation.Hex
import all Init.System.IO
import all Init.System.ST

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

private def Uniform {α : Type} (f : IO.Error → IO α) : Prop :=
  (∃ result, ∀ e, f e = pure result) ∨ (∀ e, f e = throw e)

private theorem Uniform.bind {α β : Type} {f : IO.Error → IO α} {g : IO.Error → α → IO β}
    (first : Uniform f) (next : ∀ a, Uniform fun e => g e a) :
    Uniform fun e => f e >>= g e := by
  rcases first with ⟨a, ok⟩ | error
  · rcases next a with ⟨b, good⟩ | bad
    · left
      refine ⟨b, fun e => ?_⟩
      simp only [ok]
      exact good e
    · right
      intro e
      simp only [ok]
      exact bad e
  · right
    intro e
    simp only [error]
    rfl

private theorem fields {α : Type} [FromJson α] [ToJson α] (field : String) :
    Uniform (α := α) fun e => decode e field := by
  unfold decode
  repeat' first | split | exact .inl ⟨_, fun _ => rfl⟩ | exact .inr fun _ => rfl

/-- The raw answer and the field codecs determine one typed observation
for every adapter, or every adapter raises its own designated error.
Neither case performs further IO. -/
public theorem lookup_result (answer : String) :
    (∃ result : Option (Entry Destination Payload Receipt), ∀ e, lookup e answer = pure result) ∨
    (∀ e, lookup e answer = (throw e : IO (Option (Entry Destination Payload Receipt)))) := by
  change Uniform fun e => lookup (Destination := Destination) (Payload := Payload)
    (Receipt := Receipt) e answer
  unfold lookup
  split
  · exact .inl ⟨none, fun _ => rfl⟩
  rcases answer.splitOn ":" with _ | ⟨d, _ | ⟨p, _ | ⟨r, _ | _⟩⟩⟩ <;> try exact .inr fun _ => rfl
  dsimp only
  split
  · apply Uniform.bind (.inl ⟨none, fun _ => rfl⟩)
    intro _
    apply Uniform.bind (fields d)
    intro _
    apply Uniform.bind (fields p)
    exact fun _ => .inl ⟨_, fun _ => rfl⟩
  · apply Uniform.bind
    · rcases fields (α := Receipt) r with ⟨receipt, ok⟩ | bad
      · exact .inl ⟨some receipt, fun e => by simp only [ok]; rfl⟩
      · exact .inr fun e => by simp only [bad]; rfl
    intro _
    apply Uniform.bind (fields d)
    intro _
    apply Uniform.bind (fields p)
    exact fun _ => .inl ⟨_, fun _ => rfl⟩

end Hydra.Controller.Notifications.JournalJson
