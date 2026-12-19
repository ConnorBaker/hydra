module

public import HydraCompletionApi.Delivery
public import Mathlib.Data.Set.Lattice.Indexed
import all HydraCompletionApi.Delivery
import Mathlib.Tactic.Tauto

/-! Recovery, commutation, and replay laws for delivery obligations. -/

namespace Hydra.Delivery

variable {Event : Type u}

namespace Journal

/-- At a fixed journal, a family of hints recovers the polled set exactly when it covers it. -/
public theorem candidates_cover_iff (journal : Journal Event) {Index : Sort v}
    (hints : Index → Set Event) :
    (⋃ index, journal.candidates (hints index)) = journal.pending ↔
      journal.pending ⊆ ⋃ index, hints index := by
  simp only [candidates, ← Set.iUnion_inter, Set.inter_eq_right]

/-- The observations commute for a commit and acknowledgement on disjoint identities. -/
public theorem record_acknowledge_comm (journal : Journal Event) (entries receipts : Set Event)
    (independent : Disjoint entries receipts) :
    (journal.record entries).acknowledge receipts = (journal.acknowledge receipts).record entries := by
  have noOverlap : receipts ∩ entries = ∅ := Set.disjoint_iff_inter_eq_empty.mp independent.symm
  apply Journal.ext
  · rfl
  · simp [record, acknowledge, Set.inter_union_distrib_left, noOverlap]

/-- Rebuilding after a commit agrees with inserting its previously unacknowledged obligations. -/
public theorem recover_record (journal : Journal Event) (events : Set Event) :
    (journal.record events).recover = journal.recover.record events := by
  apply Queue.ext
  · exact Set.union_sdiff_distrib
  · rfl

end Journal

/-- The representations agree after replay of any finite sequence of durable changes. -/
public theorem Journal.recover_applyChanges (journal : Journal Event) (changes : List (Change Event)) :
    (changes.foldl Change.journal journal).recover = changes.foldl Change.queue journal.recover := by
  symm
  apply List.foldl_hom Journal.recover
  intro state change
  cases change with
  | record events => exact (state.recover_record events).symm
  | acknowledge events => exact (state.recover_acknowledge events).symm

/-- Retaining only the pending set cannot distinguish a fresh commit from an acknowledged replay. -/
public theorem no_record_from_pending (event : Event) :
    ¬ ∃ update : Set Event → Set Event → Set Event, ∀ (journal : Journal Event) (events : Set Event),
      update journal.pending events = (journal.record events).pending := by
  rintro ⟨update, law⟩
  let empty : Journal Event := ⟨∅, ∅, fun _ member => member⟩
  let delivered : Journal Event := (empty.record {event}).acknowledge {event}
  have fresh := law empty {event}
  have replay := law delivered {event}
  simp [empty, Journal.pending, Journal.record] at fresh
  simp [delivered, empty, Journal.pending, Journal.record, Journal.acknowledge] at replay
  exact (Set.singleton_nonempty event).ne_empty (fresh.symm.trans replay)

end Hydra.Delivery
