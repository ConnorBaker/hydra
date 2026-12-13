module

public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Tauto

/-!
# Recoverable delivery obligations

The operation that creates an obligation commits enough information to recover
its occurrence. Each identity binds an immutable payload and destination and is
reused for retries of that obligation. An accepted acknowledgement is durable
evidence for a recorded occurrence. The caller supplies receipts that it has
verified as evidence of the required effect for that payload and destination.

The same outstanding work can be maintained as an explicit set or recovered
from the occurrence and acknowledgement records. Wake-ups provide candidates
to reconcile against that state. The destination still checks any authority
required at the effect, since it may change after the pending read. Eventual
service requires fair reconciliation and available authority and destinations.
An interruption after the receiver's effect can leave an obligation outstanding.
Exactly-once effects need a separate receiver contract, such as durable
deduplication at the effect.
-/

namespace Hydra.Delivery

variable {Event : Type u}

/-- Durable observations of obligation occurrences and accepted acknowledgements. -/
@[ext]
public structure Journal (Event : Type u) where
  /-- Obligations committed by their producers. -/
  occurred : Set Event
  /-- Obligations with accepted acknowledgements. -/
  acknowledged : Set Event
  /-- Acknowledgements refer to recorded obligations. -/
  known : acknowledged ⊆ occurred

/-- A representation with the outstanding set maintained explicitly. -/
@[ext]
public structure Queue (Event : Type u) where
  /-- Obligations still awaiting acknowledgement. -/
  pending : Set Event
  /-- Acknowledgements retained for reconciliation and replay. -/
  acknowledged : Set Event
  /-- Acknowledged obligations have left the pending set. -/
  separated : Disjoint pending acknowledged

namespace Journal

/-- Outstanding obligations can be reconstructed after interruption. -/
public def pending (journal : Journal Event) : Set Event :=
  journal.occurred \ journal.acknowledged

/-- Record committed obligations, retaining any accepted acknowledgements. -/
public def record (journal : Journal Event) (events : Set Event) : Journal Event where
  occurred := journal.occurred ∪ events
  acknowledged := journal.acknowledged
  known := fun _ member => Or.inl (journal.known member)

/-- Record validated receipts for known obligations. The caller matches the receipt to the
immutable obligation and verifies the evidence for its required effect. -/
public def acknowledge (journal : Journal Event) (events : Set Event) : Journal Event where
  occurred := journal.occurred
  acknowledged := journal.acknowledged ∪ (events ∩ journal.occurred)
  known := fun _ member => member.elim (fun receipt => journal.known receipt) And.right

/-- Rebuild an explicit pending set from the durable records. -/
public def recover (journal : Journal Event) : Queue Event where
  pending := journal.pending
  acknowledged := journal.acknowledged
  separated := Set.disjoint_left.mpr fun _ member => member.2

/-- A durable read filters a wake-up to outstanding candidates. The effect may require its own
authority check at the destination. -/
public def candidates (journal : Journal Event) (hint : Set Event) : Set Event :=
  hint ∩ journal.pending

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

end Journal

namespace Queue

/-- Insert only obligations that still lack accepted acknowledgements. -/
public def record (queue : Queue Event) (events : Set Event) : Queue Event where
  pending := queue.pending ∪ (events \ queue.acknowledged)
  acknowledged := queue.acknowledged
  separated := Set.disjoint_left.mpr fun _ member =>
    member.elim (fun pending => Set.disjoint_left.mp queue.separated pending) And.right

/-- Move acknowledged obligations out of the pending set, retaining their acknowledgements. -/
public def acknowledge (queue : Queue Event) (events : Set Event) : Queue Event where
  pending := queue.pending \ events
  acknowledged := queue.acknowledged ∪ (events ∩ queue.pending)
  separated := Set.disjoint_left.mpr fun _ member receipt =>
    receipt.elim (Set.disjoint_left.mp queue.separated member.1) fun accepted => member.2 accepted.1

end Queue

namespace Journal

/-- Rebuilding after a commit agrees with inserting its previously unacknowledged obligations. -/
public theorem recover_record (journal : Journal Event) (events : Set Event) :
    (journal.record events).recover = journal.recover.record events := by
  apply Queue.ext
  · exact Set.union_sdiff_distrib
  · rfl

/-- Rebuilding after acknowledgement agrees with the corresponding explicit queue update. -/
public theorem recover_acknowledge (journal : Journal Event) (events : Set Event) :
    (journal.acknowledge events).recover = journal.recover.acknowledge events := by
  apply Queue.ext <;> ext event <;>
    simp only [recover, pending, acknowledge, Queue.acknowledge, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff] <;> tauto

end Journal

/-- The two durable changes to a set of identified delivery obligations. -/
public inductive Change (Event : Type u) where
  /-- An obligation producer commits these occurrences. -/
  | record (events : Set Event)
  /-- The delivery authority accepts acknowledgements for these identities. -/
  | acknowledge (events : Set Event)

namespace Change

/-- Apply a change to the occurrence and acknowledgement records. -/
public def journal (state : Journal Event) : Change Event → Journal Event
  | .record events => state.record events
  | .acknowledge events => state.acknowledge events

/-- Apply a change to the explicitly maintained set and acknowledgement records. -/
public def queue (state : Queue Event) : Change Event → Queue Event
  | .record events => state.record events
  | .acknowledge events => state.acknowledge events

end Change

/-- The representations agree after replay of any finite sequence of durable changes. -/
public theorem Journal.recover_applyChanges (journal : Journal Event) (changes : List (Change Event)) :
    (changes.foldl Change.journal journal).recover = changes.foldl Change.queue journal.recover := by
  induction changes generalizing journal with
  | nil => rfl
  | cons change changes ih =>
    simp only [List.foldl_cons, ih]
    cases change <;>
      simp only [Change.journal, Change.queue, Journal.recover_record, Journal.recover_acknowledge]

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
