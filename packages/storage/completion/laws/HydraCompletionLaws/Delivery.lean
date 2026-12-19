module

public import HydraCompletionApi.Delivery
public import Mathlib.Data.Set.Lattice.Indexed
import HydraSemantics.TwoStageLedger
import all HydraCompletionApi.Delivery
import Mathlib.Tactic.Tauto

/-! Recovery, commutation, and replay laws for delivery obligations. -/

namespace Hydra.Delivery

open Hydra.Semantics

variable {Event : Type u}

private def Journal.toLedger (journal : Journal Event) : TwoStageLedger.Journal Event :=
  ⟨journal.occurred, journal.acknowledged, journal.known⟩

private def Queue.toLedger (queue : Queue Event) : TwoStageLedger.Queue Event :=
  ⟨queue.pending, queue.acknowledged, queue.separated⟩

private def Change.toLedger : Change Event → TwoStageLedger.Change Event
  | .record events => .record events
  | .acknowledge events => .acknowledge events

private theorem Journal.toLedger_inj {a b : Journal Event} (h : a.toLedger = b.toLedger) : a = b := by
  cases a
  cases b
  simp only [Journal.toLedger, TwoStageLedger.Journal.mk.injEq] at h
  simp [h]

private theorem Queue.toLedger_inj {a b : Queue Event} (h : a.toLedger = b.toLedger) : a = b := by
  cases a
  cases b
  simp only [Queue.toLedger, TwoStageLedger.Queue.mk.injEq] at h
  simp [h]

private theorem Journal.toLedger_pending (j : Journal Event) :
    j.toLedger.pending = j.pending := rfl

private theorem Journal.toLedger_record (j : Journal Event) (events : Set Event) :
    (j.record events).toLedger = j.toLedger.record events := rfl

private theorem Journal.toLedger_acknowledge (j : Journal Event) (events : Set Event) :
    (j.acknowledge events).toLedger = j.toLedger.acknowledge events := rfl

private theorem Journal.toLedger_recover (j : Journal Event) :
    j.recover.toLedger = j.toLedger.recover := rfl

private theorem Journal.toLedger_candidates (j : Journal Event) (hint : Set Event) :
    j.candidates hint = j.toLedger.candidates hint := rfl

private theorem Queue.toLedger_record (q : Queue Event) (events : Set Event) :
    (q.record events).toLedger = q.toLedger.record events := rfl

private theorem Queue.toLedger_acknowledge (q : Queue Event) (events : Set Event) :
    (q.acknowledge events).toLedger = q.toLedger.acknowledge events := rfl

private theorem Journal.toLedger_applyChanges (j : Journal Event) (changes : List (Change Event)) :
    (changes.foldl Change.journal j).toLedger =
      (changes.map Change.toLedger).foldl TwoStageLedger.Change.journal j.toLedger := by
  induction changes generalizing j with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | record events =>
      simp only [List.foldl_cons, List.map_cons, Change.journal, Change.toLedger,
        TwoStageLedger.Change.journal]
      rw [← Journal.toLedger_record]
      exact ih _
    | acknowledge events =>
      simp only [List.foldl_cons, List.map_cons, Change.journal, Change.toLedger,
        TwoStageLedger.Change.journal]
      rw [← Journal.toLedger_acknowledge]
      exact ih _

private theorem Queue.toLedger_applyChanges (q : Queue Event) (changes : List (Change Event)) :
    (changes.foldl Change.queue q).toLedger =
      (changes.map Change.toLedger).foldl TwoStageLedger.Change.queue q.toLedger := by
  induction changes generalizing q with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | record events =>
      simp only [List.foldl_cons, List.map_cons, Change.queue, Change.toLedger,
        TwoStageLedger.Change.queue]
      rw [← Queue.toLedger_record]
      exact ih _
    | acknowledge events =>
      simp only [List.foldl_cons, List.map_cons, Change.queue, Change.toLedger,
        TwoStageLedger.Change.queue]
      rw [← Queue.toLedger_acknowledge]
      exact ih _

namespace Journal

/-- At a fixed journal, a family of hints recovers the polled set exactly when it covers it. -/
public theorem candidates_cover_iff (journal : Journal Event) {Index : Sort v}
    (hints : Index → Set Event) :
    (⋃ index, journal.candidates (hints index)) = journal.pending ↔
      journal.pending ⊆ ⋃ index, hints index := by
  simpa [Journal.toLedger_candidates, Journal.toLedger_pending] using
    TwoStageLedger.Journal.candidates_cover_iff journal.toLedger hints

/-- The observations commute for a commit and acknowledgement on disjoint identities. -/
public theorem record_acknowledge_comm (journal : Journal Event) (entries receipts : Set Event)
    (independent : Disjoint entries receipts) :
    (journal.record entries).acknowledge receipts = (journal.acknowledge receipts).record entries := by
  apply Journal.toLedger_inj
  simpa [Journal.toLedger_record, Journal.toLedger_acknowledge] using
    TwoStageLedger.Journal.record_acknowledge_comm journal.toLedger entries receipts independent

/-- Rebuilding after a commit agrees with inserting its previously unacknowledged obligations. -/
public theorem recover_record (journal : Journal Event) (events : Set Event) :
    (journal.record events).recover = journal.recover.record events := by
  apply Queue.toLedger_inj
  simpa [Journal.toLedger_recover, Journal.toLedger_record, Queue.toLedger_record] using
    TwoStageLedger.Journal.recover_record journal.toLedger events

end Journal

/-- The representations agree after replay of any finite sequence of durable changes. -/
public theorem Journal.recover_applyChanges (journal : Journal Event) (changes : List (Change Event)) :
    (changes.foldl Change.journal journal).recover = changes.foldl Change.queue journal.recover := by
  apply Queue.toLedger_inj
  rw [Journal.toLedger_recover, Journal.toLedger_applyChanges, Queue.toLedger_applyChanges,
    Journal.toLedger_recover]
  exact TwoStageLedger.Journal.recover_applyChanges journal.toLedger (changes.map Change.toLedger)

/-- Retaining only the pending set cannot distinguish a fresh commit from an acknowledged replay. -/
public theorem no_record_from_pending (event : Event) :
    ¬ ∃ update : Set Event → Set Event → Set Event, ∀ (journal : Journal Event) (events : Set Event),
      update journal.pending events = (journal.record events).pending := by
  rintro ⟨update, law⟩
  refine TwoStageLedger.no_record_from_pending event ⟨update, fun ledger events => ?_⟩
  exact law ⟨ledger.occurred, ledger.acknowledged, ledger.known⟩ events

end Hydra.Delivery
