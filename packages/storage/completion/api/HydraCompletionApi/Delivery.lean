module

public import Mathlib.Data.Set.Lattice.Disjoint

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
@[expose] public def pending (journal : Journal Event) : Set Event :=
  journal.occurred \ journal.acknowledged

/-- Record committed obligations, retaining any accepted acknowledgements. -/
@[expose] public def record (journal : Journal Event) (events : Set Event) : Journal Event where
  occurred := journal.occurred ∪ events
  acknowledged := journal.acknowledged
  known := fun _ member => Or.inl (journal.known member)

/-- Record validated receipts for known obligations. The caller matches the receipt to the
immutable obligation and verifies the evidence for its required effect. -/
@[expose] public def acknowledge (journal : Journal Event) (events : Set Event) : Journal Event where
  occurred := journal.occurred
  acknowledged := journal.acknowledged ∪ (events ∩ journal.occurred)
  known := fun _ member => member.elim (fun receipt => journal.known receipt) And.right

/-- Rebuild an explicit pending set from the durable records. -/
@[expose] public def recover (journal : Journal Event) : Queue Event where
  pending := journal.pending
  acknowledged := journal.acknowledged
  separated := Set.disjoint_left.mpr fun _ member => member.2

/-- A durable read filters a wake-up to outstanding candidates. The effect may require its own
authority check at the destination. -/
@[expose] public def candidates (journal : Journal Event) (hint : Set Event) : Set Event :=
  hint ∩ journal.pending

end Journal

namespace Queue

/-- Insert only obligations that still lack accepted acknowledgements. -/
@[expose] public def record (queue : Queue Event) (events : Set Event) : Queue Event where
  pending := queue.pending ∪ (events \ queue.acknowledged)
  acknowledged := queue.acknowledged
  separated := Set.disjoint_left.mpr fun _ member =>
    member.elim (fun pending => Set.disjoint_left.mp queue.separated pending) And.right

/-- Move acknowledged obligations out of the pending set, retaining their acknowledgements. -/
@[expose] public def acknowledge (queue : Queue Event) (events : Set Event) : Queue Event where
  pending := queue.pending \ events
  acknowledged := queue.acknowledged ∪ (events ∩ queue.pending)
  separated := Set.disjoint_left.mpr fun _ member receipt =>
    receipt.elim (Set.disjoint_left.mp queue.separated member.1) fun accepted => member.2 accepted.1

end Queue

namespace Journal

/-- Rebuilding after acknowledgement agrees with the corresponding explicit queue update. -/
public theorem recover_acknowledge (journal : Journal Event) (events : Set Event) :
    (journal.acknowledge events).recover = journal.recover.acknowledge events := by
  apply Queue.ext <;> ext event <;>
    simp only [recover, pending, acknowledge, Queue.acknowledge, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff] <;>
    by_cases h1 : event ∈ journal.occurred <;>
    by_cases h2 : event ∈ journal.acknowledged <;>
    by_cases h3 : event ∈ events <;>
    simp [h1, h2, h3]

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

end Hydra.Delivery
