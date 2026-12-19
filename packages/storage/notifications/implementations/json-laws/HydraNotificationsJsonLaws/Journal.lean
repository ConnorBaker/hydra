module

public import HydraNotificationsJson.Journal
public import HydraNotifications.Notifications
import HydraFoundationProof.WP
import all HydraNotificationsJson.Journal

namespace Hydra.Controller.Notifications.JournalJson

open Lean (FromJson ToJson toJson fromJson? Json)
open Hydra.WP Std.WP

variable {Destination Payload Receipt : Type}
  [ToJson Destination] [FromJson Destination]
  [ToJson Payload] [FromJson Payload]
  [ToJson Receipt] [FromJson Receipt]

private def Uniform {α : Type} (f : IO.Error → IO α) : Prop :=
  (∃ result, ∀ e, f e = pure result) ∨ (∀ e, f e = throw e)

section
set_option experimental.vcgen true

private theorem throw_bind_io {α β : Type} (e : IO.Error) (f : α → IO β) :
    (throw e >>= f) = (throw e : IO β) := by
  funext s
  have herr : (throw e : IO α) s = .error e s := by apply Triple.error_of; vcgen
  rw [EIO.bind_of_error _ herr]
  exact (by apply Triple.error_of; vcgen : (throw e : IO β) s = .error e s).symm

private theorem Uniform.bind {α β : Type} {f : IO.Error → IO α} {g : IO.Error → α → IO β}
    (first : Uniform f) (next : ∀ a, Uniform fun e => g e a) :
    Uniform fun e => f e >>= g e := by
  rcases first with ⟨a, ok⟩ | error
  · rcases next a with ⟨b, good⟩ | bad
    · left
      refine ⟨b, fun e => ?_⟩
      simp only [ok, pure_bind]
      exact good e
    · right
      intro e
      simp only [ok, pure_bind]
      exact bad e
  · right
    intro e
    simp only [error, throw_bind_io]

private theorem fields {α : Type} [FromJson α] [ToJson α] (field : String) :
    Uniform (α := α) fun e => decode e field := by
  unfold decode
  repeat' first
    | split
    | exact .inl ⟨_, fun _ => rfl⟩
    | exact .inr fun _ => rfl
    | exact .inr fun _ => throw_bind_io _ _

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
      · exact .inl ⟨some receipt, fun e => by simp only [ok, map_pure]⟩
      · exact .inr fun e => by simp only [bad, map_eq_pure_bind, throw_bind_io]
    intro _
    apply Uniform.bind (fields d)
    intro _
    apply Uniform.bind (fields p)
    exact fun _ => .inl ⟨_, fun _ => rfl⟩

end

end Hydra.Controller.Notifications.JournalJson
