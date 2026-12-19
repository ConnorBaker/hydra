module

public import HydraNotifications.Notifications
import all HydraNotifications.Notifications
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic

/-! Abstract model and inventory permutation laws for durable notifications. -/

public section

namespace Hydra.Controller.Notifications

open Hydra.Delivery

section Model

variable {Id Destination Payload Receipt : Type}
variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]

omit [DecidableEq Receipt] in
/-- A previously absent slot changes the denotation by adding that occurrence
to the journal, under its exact destination and payload. -/
theorem State.journal_record_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (fresh : state occurrence.id = none) :
    (state.record occurrence).2.journal = state.journal.record {occurrence} := by
  simp only [State.record, fresh]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · have old : state candidate.id = none := by rw [same, fresh]
      obtain ⟨id, binding⟩ := candidate
      obtain ⟨id', binding'⟩ := occurrence
      change id = id' at same
      subst id'
      simp [State.journal, Journal.record, old, eq_comm]
    · have different : candidate ≠ occurrence := fun equal => same (congrArg Occurrence.id equal)
      simp [State.journal, Journal.record, Function.update_of_ne same, different]
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · simp [State.journal, Journal.record, same, fresh]
    · simp [State.journal, Journal.record, Function.update_of_ne same]

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt] in
/-- The exact inventory criterion: a pending observation must have its
binding at the recorded identity and no accepted receipt. -/
theorem State.mem_pending_iff (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    occurrence ∈ state.journal.pending ↔
      state occurrence.id = some ⟨occurrence.binding, none⟩ := by
  cases lookup : state occurrence.id with
  | none => simp [State.journal, Journal.pending, lookup]
  | some entry =>
    cases entry with
    | mk binding receipt =>
      cases receipt <;> simp [State.journal, Journal.pending, lookup]

omit [DecidableEq Receipt] in
/-- Recording a known identity compares the whole binding and preserves the
entry, including any previously accepted acknowledgement. -/
theorem State.record_known (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (entry : Entry Destination Payload Receipt)
    (known : state occurrence.id = some entry) :
    state.record occurrence =
      (if entry.binding = occurrence.binding then .replayed else .conflict, state) := by
  simp [State.record, known]

/-- First acceptance changes the journal by acknowledging that exact
occurrence, with other identities retaining their observations. -/
theorem State.journal_acknowledge_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (pending : state occurrence.id = some ⟨occurrence.binding, none⟩) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  simp only [State.acknowledge, pending, ne_eq, not_true_eq_false, ite_false]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · simp [State.journal, Journal.acknowledge, same, pending]
    · simp [State.journal, Journal.acknowledge, Function.update_of_ne same]
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · obtain ⟨id, binding⟩ := candidate
      obtain ⟨id', binding'⟩ := occurrence
      change id = id' at same
      subst id'
      simp [State.journal, Journal.acknowledge, pending, eq_comm]
    · have different : candidate ≠ occurrence := fun equal => same (congrArg Occurrence.id equal)
      simp [State.journal, Journal.acknowledge, Function.update_of_ne same, different]

/-- Exact replay of an accepted receipt preserves the original durable entry. -/
theorem State.acknowledge_replay (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (recorded : state occurrence.id = some ⟨occurrence.binding, some receipt⟩) :
    state.acknowledge occurrence receipt = (.replayed, state) := by
  simp [State.acknowledge, recorded]

/-- A different receipt for the same recorded occurrence cannot replace the
receipt that first removed it from the pending journal. -/
theorem State.acknowledge_conflict (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) {prior receipt : Receipt}
    (recorded : state occurrence.id = some ⟨occurrence.binding, some prior⟩)
    (different : prior ≠ receipt) :
    state.acknowledge occurrence receipt = (.conflict, state) := by
  simp [State.acknowledge, recorded, different]

private theorem acknowledge_unchanged {Event : Type} (journal : Journal Event) (event : Event)
    (known : event ∈ journal.occurred → event ∈ journal.acknowledged) :
    journal.acknowledge {event} = journal := by
  apply Journal.ext
  · rfl
  · apply Set.union_eq_left.mpr
    rintro candidate ⟨member, occurred⟩
    obtain rfl := Set.mem_singleton_iff.mp member
    exact known occurred

/-- Project any receipt operation to the corresponding journal
acknowledgement. The exact receipt comparison remains observable at the
interface, even when neither replay nor conflict changes the abstract
acknowledgement set. -/
theorem State.journal_acknowledge (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  cases found : state occurrence.id with
  | none =>
    rw [acknowledge_unchanged]
    · simp [State.acknowledge, found]
    · simp [State.journal, found]
  | some entry =>
    by_cases sameBinding : entry.binding = occurrence.binding
    · cases existing : entry.receipt with
      | none =>
        apply State.journal_acknowledge_fresh
        have equal : entry = ⟨occurrence.binding, none⟩ := by cases entry; simp_all
        simpa only [equal] using found
      | some prior =>
        rw [acknowledge_unchanged]
        · simp [State.acknowledge, found, sameBinding, existing]
        · intro _
          refine ⟨prior, found.trans ?_⟩
          congr
          cases entry
          simp_all
    · rw [acknowledge_unchanged]
      · simp [State.acknowledge, found, sameBinding]
      · simp [State.journal, found, sameBinding]

end Model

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
