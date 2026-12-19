module

public import HydraQueueLaws.Registry.RealizationInventory
public import HydraRegistryStorage.RealizationRegistration
import all HydraRegistryStorage.RealizationRegistration
import HydraFoundationProof.WP
import Lean.Data.Json

/-! Reflect a decoded SQL projection into one protected registration history.
The caller supplies the field encodings and identifies the committed history. -/

namespace Hydra.Controller.RealizationInventory

open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RegistrationSql

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {s t : Token} {rows : Array Row}

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

end

/-- A field of the committed SQL projection decodes without changing the
world token. The caller relates stored values to serialized fields. -/
@[expose] public def Field {α : Type} (action : IO α) (value : α) : Prop :=
  ∀ s, action s = .ok value s

/-- The seven projected fields corresponding to a protected binding.
The name is segmented, and the evidence is the original byte sequence.
The two providers use different request decoders. -/
public def Projects (decodeKey : String → IO UInt64) (line : String) (row : Row) : Prop :=
  ∃ invocation number name selection ordinal evidence request text,
    line.splitOn ":" = [invocation, number, name, selection, ordinal, evidence, request] ∧
    Field (decodeUInt64 invocation) row.1.origin.attempt.invocation ∧
    Field (decodeUInt64 number) row.1.origin.attempt.number ∧
    Field (decodeText name) text ∧
    Field (IO.ofExcept (Lean.Json.parse text >>= Lean.fromJson?)) row.1.origin.name ∧
    Field (decodeText selection) row.1.origin.selection ∧
    Field (decodeNat ordinal) row.1.ordinal ∧
    Field (decodeHex evidence) row.1.evidence ∧
    Field (decodeKey request) row.2.request ∧ row.2.generation = 0

/-- Each emitted line projects a committed positive transition of one
protected registration history. Empty output has no lines. The same line
can appear more than once and registrations can be absent. -/
@[expose] public def Projected (decodeKey : String → IO UInt64) (answer : String)
    (start : Model) (calls : List (Nat × RealizationHandoff.SelectedIntent)) : Prop :=
  answer.isEmpty = false → ∀ line ∈ answer.splitOn "\n", ∃ row : Row,
    Projects decodeKey line row ∧ Registered start calls row

private theorem consume {α β : Type} {x : IO α} {a : α} {k : α → IO β} {b : β}
    (field : Field x a) (done : (x >>= k) s = .ok b t) : k a s = .ok b t := by
  exact (Hydra.WP.EIO.bind_of_ok k (field s)).symm.trans done

/-- A successful decode of such a projection reflects bindings in the
replayed registry. No equality between raw SQL encodings is inferred. -/
public theorem reflected {answer : String} {decodeKey : String → IO UInt64}
    {start : Model} {calls : List (Nat × RealizationHandoff.SelectedIntent)}
    (read : decodeInventory decodeKey answer s = .ok rows t)
    (source : Projected decodeKey answer start calls) : Reflects (Runtime.history start calls) rows := by
  unfold decodeInventory at read
  split at read
  · obtain ⟨hr, _⟩ := eio_pure_ok read
    cases hr
    simp [Reflects]
  rename_i nonempty
  have pairs := mapped read
  rw [List.toList_toArray] at pairs
  intro row member
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp member
  have index : i < rows.toList.length := by simpa using h
  have earlier := pairs.length_eq.symm ▸ index
  obtain ⟨u, v, done⟩ := pairs.get earlier index
  obtain ⟨expected, projected, stored⟩ :=
    source (by simpa using nonempty) _ (List.get_mem _ (⟨i, earlier⟩ : Fin (answer.splitOn "\n").length))
  obtain ⟨_, _, _, _, _, _, _, _, fields, invo, number, json, name, sel, ordinal, evidence, key, gen⟩ := projected
  rw [fields] at done
  dsimp only at done
  have done := consume invo done
  have done := consume number done
  have done := consume json done
  have done := consume name done
  have done := consume sel done
  have done := consume ordinal done
  have done := consume evidence done
  have done := consume key done
  have eq : rows[i] = expected := by
    rw [List.get_eq_getElem, Array.getElem_toList] at done
    obtain ⟨eq, _⟩ := eio_pure_ok done
    rw [← eq]
    simp [← gen]
  rw [eq]
  exact stored.retained

end Hydra.Controller.RealizationInventory
