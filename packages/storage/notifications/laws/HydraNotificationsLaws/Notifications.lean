module

public import HydraNotifications.Notifications
import HydraSemantics.TwoStageLedger
import all HydraNotifications.Notifications
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic

/-! Abstract model and inventory permutation laws for durable notifications. -/

public section

namespace Hydra.Controller.Notifications

open Hydra.Delivery
open Hydra.Semantics

section Bridge

variable {Id Destination Payload Receipt : Type}

private def toKeyedEntry (e : Entry Destination Payload Receipt) :
    TwoStageLedger.Keyed.Entry (Binding Destination Payload) Receipt :=
  ⟨e.binding, e.receipt⟩

private def toKeyedState (state : State Id Destination Payload Receipt) :
    TwoStageLedger.Keyed.State Id (Binding Destination Payload) Receipt :=
  fun id => (state id).map toKeyedEntry

private theorem toKeyedState_inj {a b : State Id Destination Payload Receipt}
    (h : toKeyedState a = toKeyedState b) : a = b := by
  funext id
  have hid := congrFun h id
  cases ha : a id <;> cases hb : b id <;> simp [toKeyedState, ha, hb] at hid
  · rfl
  · rename_i ea eb
    cases ea; cases eb
    simp only [toKeyedEntry, TwoStageLedger.Keyed.Entry.mk.injEq] at hid
    simp [hid]

private def toPair (occ : Occurrence Id Destination Payload) : Id × Binding Destination Payload :=
  (occ.id, occ.binding)

private theorem toPair_inj :
    Function.Injective (toPair (Id := Id) (Destination := Destination) (Payload := Payload)) := by
  intro a b h
  cases a; cases b
  simp only [toPair, Prod.mk.injEq] at h
  simp [h]

private def toPairJournal (j : Journal (Occurrence Id Destination Payload)) :
    TwoStageLedger.Journal (Id × Binding Destination Payload) where
  occurred := toPair '' j.occurred
  acknowledged := toPair '' j.acknowledged
  known := Set.image_mono j.known

private theorem toPairJournal_inj {a b : Journal (Occurrence Id Destination Payload)}
    (h : toPairJournal a = toPairJournal b) : a = b :=
  Journal.ext
    ((Set.image_injective.mpr toPair_inj) (congrArg TwoStageLedger.Journal.occurred h))
    ((Set.image_injective.mpr toPair_inj) (congrArg TwoStageLedger.Journal.acknowledged h))

private theorem toPairJournal_state (state : State Id Destination Payload Receipt) :
    toPairJournal state.journal = (toKeyedState state).journal := by
  apply TwoStageLedger.Journal.ext <;> ext ⟨id, b⟩ <;> constructor
  · rintro ⟨occ, ⟨e, h, hb⟩, hpair⟩
    cases hpair
    exact ⟨toKeyedEntry e, by simp [toKeyedState, h], hb⟩
  · rintro ⟨e, h, hb⟩
    cases hs : state id with
    | none => simp [toKeyedState, hs] at h
    | some se =>
      simp only [toKeyedState, hs, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨id, b⟩, ⟨se, hs, hb⟩, rfl⟩
  · rintro ⟨occ, ⟨r, h⟩, hpair⟩
    cases hpair
    exact ⟨r, by simp [toKeyedState, toKeyedEntry, h]⟩
  · rintro ⟨r, h⟩
    cases hs : state id with
    | none => simp [toKeyedState, hs] at h
    | some se =>
      simp only [toKeyedState, toKeyedEntry, hs, Option.map_some, Option.some.injEq] at h
      have hse : se = ⟨b, some r⟩ := by cases se; simp_all
      exact ⟨⟨id, b⟩, ⟨r, by simpa [hse] using hs⟩, rfl⟩

private theorem toPairJournal_record (j : Journal (Occurrence Id Destination Payload))
    (occ : Occurrence Id Destination Payload) :
    toPairJournal (j.record {occ}) = (toPairJournal j).record {toPair occ} := by
  apply TwoStageLedger.Journal.ext
  · simp [toPairJournal, Journal.record, TwoStageLedger.Journal.record]
  · rfl

private theorem toPairJournal_acknowledge (j : Journal (Occurrence Id Destination Payload))
    (occ : Occurrence Id Destination Payload) :
    toPairJournal (j.acknowledge {occ}) = (toPairJournal j).acknowledge {toPair occ} := by
  apply TwoStageLedger.Journal.ext
  · rfl
  · simp only [toPairJournal, Journal.acknowledge, TwoStageLedger.Journal.acknowledge,
      Set.image_union]
    congr 1
    ext pair
    constructor
    · rintro ⟨x, ⟨hx, hocc⟩, rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨rfl, ⟨x, hocc, rfl⟩⟩
    · rintro ⟨rfl, x, hocc, hx⟩
      obtain rfl := toPair_inj hx
      exact ⟨x, ⟨Set.mem_singleton _, hocc⟩, rfl⟩

private theorem toKeyed_record [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    (state : State Id Destination Payload Receipt) (occ : Occurrence Id Destination Payload) :
    (state.record occ).1 =
      (match ((toKeyedState state).record occ.id occ.binding).1 with
       | .recorded => .recorded
       | .replayed => .replayed
       | .conflict => .conflict
       | .unknown => .unknown) ∧
    toKeyedState (state.record occ).2 = ((toKeyedState state).record occ.id occ.binding).2 := by
  cases h : state occ.id with
  | none =>
    refine ⟨by simp [State.record, TwoStageLedger.Keyed.State.record, toKeyedState, h], ?_⟩
    funext id
    by_cases same : id = occ.id
    · subst id; simp [State.record, TwoStageLedger.Keyed.State.record, toKeyedState, toKeyedEntry, h]
    · simp [State.record, TwoStageLedger.Keyed.State.record, toKeyedState, h, Function.update_of_ne same]
  | some e =>
    by_cases same : e.binding = occ.binding <;>
      simp [State.record, TwoStageLedger.Keyed.State.record, toKeyedState, toKeyedEntry, h, same]

private theorem toKeyed_acknowledge [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    [DecidableEq Receipt] (state : State Id Destination Payload Receipt)
    (occ : Occurrence Id Destination Payload) (receipt : Receipt) :
    (state.acknowledge occ receipt).1 =
      (match ((toKeyedState state).acknowledge occ.id occ.binding receipt).1 with
       | .recorded => .recorded
       | .replayed => .replayed
       | .conflict => .conflict
       | .unknown => .unknown) ∧
    toKeyedState (state.acknowledge occ receipt).2 =
      ((toKeyedState state).acknowledge occ.id occ.binding receipt).2 := by
  cases h : state occ.id with
  | none =>
    simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState, h]
  | some e =>
    by_cases sameB : e.binding = occ.binding
    · cases hr : e.receipt with
      | none =>
        refine ⟨by simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState,
          toKeyedEntry, h, sameB, hr], ?_⟩
        funext id
        by_cases same : id = occ.id
        · subst id
          simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState,
            toKeyedEntry, h, sameB, hr]
        · simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState,
            toKeyedEntry, h, sameB, hr, Function.update_of_ne same]
      | some prior =>
        by_cases sameR : prior = receipt <;>
          simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState,
            toKeyedEntry, h, sameB, hr, sameR]
    · simp [State.acknowledge, TwoStageLedger.Keyed.State.acknowledge, toKeyedState,
        toKeyedEntry, h, sameB]

end Bridge

section Model

variable {Id Destination Payload Receipt : Type}
variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]

omit [DecidableEq Receipt] in
/-- A previously absent slot changes the denotation by adding that occurrence
to the journal, under its exact destination and payload. -/
theorem State.journal_record_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (fresh : state occurrence.id = none) :
    (state.record occurrence).2.journal = state.journal.record {occurrence} := by
  apply toPairJournal_inj
  rw [toPairJournal_state, (toKeyed_record state occurrence).2, toPairJournal_record,
    toPairJournal_state]
  exact TwoStageLedger.Keyed.State.journal_record_fresh (toKeyedState state) occurrence.id
    occurrence.binding (by simp [toKeyedState, fresh])

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt] in
/-- The exact inventory criterion: a pending observation must have its
binding at the recorded identity and no accepted receipt. -/
theorem State.mem_pending_iff (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    occurrence ∈ state.journal.pending ↔
      state occurrence.id = some ⟨occurrence.binding, none⟩ := by
  have h := TwoStageLedger.Keyed.State.mem_pending_iff (toKeyedState state) occurrence.id
    occurrence.binding
  have memIff : occurrence ∈ state.journal.pending ↔
      (occurrence.id, occurrence.binding) ∈ (toKeyedState state).journal.pending := by
    rw [← toPairJournal_state]
    simp only [toPairJournal, TwoStageLedger.Journal.pending, Journal.pending,
      Set.mem_sdiff, Set.mem_image]
    change (occurrence ∈ state.journal.occurred ∧ occurrence ∉ state.journal.acknowledged) ↔
      (∃ x ∈ state.journal.occurred, toPair x = toPair occurrence) ∧
        ¬ (∃ x ∈ state.journal.acknowledged, toPair x = toPair occurrence)
    constructor
    · rintro ⟨ho, ha⟩
      exact ⟨⟨occurrence, ho, rfl⟩, fun ⟨x, hx, heq⟩ => ha (toPair_inj heq ▸ hx)⟩
    · rintro ⟨⟨x, hx, heq⟩, ha⟩
      exact ⟨toPair_inj heq ▸ hx, fun h => ha ⟨occurrence, h, rfl⟩⟩
  rw [memIff, h]
  cases hs : state occurrence.id with
  | none => simp [toKeyedState, hs]
  | some e =>
    cases e
    simp [toKeyedState, toKeyedEntry, hs]

omit [DecidableEq Receipt] in
/-- Recording a known identity compares the whole binding and preserves the
entry, including any previously accepted acknowledgement. -/
theorem State.record_known (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (entry : Entry Destination Payload Receipt)
    (known : state occurrence.id = some entry) :
    state.record occurrence =
      (if entry.binding = occurrence.binding then .replayed else .conflict, state) := by
  have h := TwoStageLedger.Keyed.State.record_known (toKeyedState state) occurrence.id
    occurrence.binding (toKeyedEntry entry) (by simp [toKeyedState, known])
  have hres := congrArg Prod.fst h
  have hst := congrArg Prod.snd h
  ext1
  · rw [(toKeyed_record state occurrence).1, hres]
    by_cases same : entry.binding = occurrence.binding <;> simp [toKeyedEntry, same]
  · apply toKeyedState_inj
    rw [(toKeyed_record state occurrence).2, hst]

/-- First acceptance changes the journal by acknowledging that exact
occurrence, with other identities retaining their observations. -/
theorem State.journal_acknowledge_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (pending : state occurrence.id = some ⟨occurrence.binding, none⟩) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  apply toPairJournal_inj
  rw [toPairJournal_state, (toKeyed_acknowledge state occurrence receipt).2,
    toPairJournal_acknowledge, toPairJournal_state]
  exact TwoStageLedger.Keyed.State.journal_acknowledge_fresh (toKeyedState state) occurrence.id
    occurrence.binding receipt (by simp [toKeyedState, toKeyedEntry, pending])

/-- Exact replay of an accepted receipt preserves the original durable entry. -/
theorem State.acknowledge_replay (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (recorded : state occurrence.id = some ⟨occurrence.binding, some receipt⟩) :
    state.acknowledge occurrence receipt = (.replayed, state) := by
  have h := TwoStageLedger.Keyed.State.acknowledge_replay (toKeyedState state) occurrence.id
    occurrence.binding receipt (by simp [toKeyedState, toKeyedEntry, recorded])
  ext1
  · rw [(toKeyed_acknowledge state occurrence receipt).1, congrArg Prod.fst h]
  · apply toKeyedState_inj
    rw [(toKeyed_acknowledge state occurrence receipt).2, congrArg Prod.snd h]

/-- A different receipt for the same recorded occurrence cannot replace the
receipt that first removed it from the pending journal. -/
theorem State.acknowledge_conflict (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) {prior receipt : Receipt}
    (recorded : state occurrence.id = some ⟨occurrence.binding, some prior⟩)
    (different : prior ≠ receipt) :
    state.acknowledge occurrence receipt = (.conflict, state) := by
  have h := TwoStageLedger.Keyed.State.acknowledge_conflict (toKeyedState state) occurrence.id
    occurrence.binding (by simp [toKeyedState, toKeyedEntry, recorded]) different
  ext1
  · rw [(toKeyed_acknowledge state occurrence receipt).1, congrArg Prod.fst h]
  · apply toKeyedState_inj
    rw [(toKeyed_acknowledge state occurrence receipt).2, congrArg Prod.snd h]

/-- Project any receipt operation to the corresponding journal
acknowledgement. The exact receipt comparison remains observable at the
interface, even when neither replay nor conflict changes the abstract
acknowledgement set. -/
theorem State.journal_acknowledge (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  apply toPairJournal_inj
  rw [toPairJournal_state, (toKeyed_acknowledge state occurrence receipt).2,
    toPairJournal_acknowledge, toPairJournal_state]
  exact TwoStageLedger.Keyed.State.journal_acknowledge (toKeyedState state) occurrence.id
    occurrence.binding receipt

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
