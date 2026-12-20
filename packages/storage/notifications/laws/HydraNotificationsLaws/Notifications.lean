module

public import HydraNotifications.Notifications
public import HydraSemantics.TwoStageLedger
import all HydraNotifications.Notifications
import Mathlib.Data.Set.Lattice.Indexed

/-! Abstract model and inventory permutation laws for durable notifications. -/

public section

namespace Hydra.Controller.Notifications

open Hydra.Semantics.TwoStageLedger

/-- Hint loss, repetition, or references to unknown keys cannot add or remove
any work from the sweep's authoritative inventory. This preserves multiplicity,
so an inventory with one row per identity still has one row per identity. -/
theorem prioritize_perm {Id Destination Payload : Type} [BEq Id]
    (hints : List Id) (inventory : List (Occurrence Id Destination Payload)) :
    (prioritize hints inventory).Perm inventory := by
  exact List.filter_append_perm _ _

/-- Coverage by a union of historical hints does not imply coverage by
the candidates observed at those times. An early hint can precede its durable
occurrence and a subsequent wake-up can be lost. -/
theorem historical_hints_insufficient {Event : Type} (event : Event) :
    ∃ views : Bool → Journal Event, ∃ hints : Bool → Set Event,
      (views true).pending ⊆ ⋃ time, hints time ∧
      event ∈ (views true).pending ∧
      event ∉ ⋃ time, (views time).candidates (hints time) := by
  let empty : Journal Event := ⟨∅, ∅, fun _ member => member⟩
  let views := fun time : Bool => if time then empty.record {event} else empty
  let hints : Bool → Set Event := fun time => if time then ∅ else {event}
  refine ⟨views, hints, ?_, ?_, ?_⟩
  · intro candidate pending
    have same : candidate = event := by simpa [views, Journal.record, Journal.pending, empty] using pending
    subst candidate
    exact Set.mem_iUnion.mpr ⟨false, by simp [hints]⟩
  · simp [views, Journal.record, Journal.pending, empty]
  · rintro member
    obtain ⟨time, found⟩ := Set.mem_iUnion.mp member
    cases time <;> simp [Journal.candidates, Journal.pending, empty, views, hints] at found

end Hydra.Controller.Notifications
