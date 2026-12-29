module

public import HydraFoundationAlgebras.TwoStageLedger
public import HydraSemantics.WithReceipts
public import Init.Data.List.Perm
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-! Two-stage delivery ledger: durable occurrences and acknowledgements,
explicit queue recovery, and keyed entries with immutable bindings and receipts. -/

namespace Hydra.Semantics.TwoStageLedger

section SetLedger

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

/-- Record validated receipts for known obligations. -/
@[expose] public def acknowledge (journal : Journal Event) (events : Set Event) : Journal Event where
  occurred := journal.occurred
  acknowledged := journal.acknowledged ∪ (events ∩ journal.occurred)
  known := fun _ member => member.elim (fun receipt => journal.known receipt) And.right

/-- Rebuild an explicit pending set from the durable records. -/
@[expose] public def recover (journal : Journal Event) : Queue Event where
  pending := journal.pending
  acknowledged := journal.acknowledged
  separated := Set.disjoint_left.mpr fun _ member => member.2

/-- Filter a wake-up hint to outstanding candidates. -/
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

/-- Rebuilding after a commit agrees with inserting its previously unacknowledged obligations. -/
public theorem recover_record (journal : Journal Event) (events : Set Event) :
    (journal.record events).recover = journal.recover.record events := by
  apply Queue.ext
  · exact Set.union_sdiff_distrib
  · rfl

/-- Rebuilding after acknowledgement agrees with the corresponding explicit queue update. -/
public theorem recover_acknowledge (journal : Journal Event) (events : Set Event) :
    (journal.acknowledge events).recover = journal.recover.acknowledge events := by
  apply Queue.ext
  · change journal.occurred \ (journal.acknowledged ∪ events ∩ journal.occurred) =
      (journal.occurred \ journal.acknowledged) \ events
    rw [← Set.sdiff_inter_sdiff, Set.sdiff_inter_self_eq_sdiff, Set.sdiff_inter_sdiff,
      Set.sdiff_sdiff]
  · change journal.acknowledged ∪ events ∩ journal.occurred =
      journal.acknowledged ∪ events ∩ (journal.occurred \ journal.acknowledged)
    rw [← Set.inter_sdiff_assoc, Set.union_sdiff_self]

/-- The observations commute for a commit and acknowledgement on disjoint identities. -/
public theorem record_acknowledge_comm (journal : Journal Event) (entries receipts : Set Event)
    (independent : Disjoint entries receipts) :
    (journal.record entries).acknowledge receipts = (journal.acknowledge receipts).record entries := by
  have noOverlap : receipts ∩ entries = ∅ := Set.disjoint_iff_inter_eq_empty.mp independent.symm
  apply Journal.ext
  · rfl
  · simp [record, acknowledge, Set.inter_union_distrib_left, noOverlap]

/-- At a fixed journal, a family of hints recovers the polled set exactly when it covers it. -/
public theorem candidates_cover_iff (journal : Journal Event) {Index : Sort v}
    (hints : Index → Set Event) :
    (⋃ index, journal.candidates (hints index)) = journal.pending ↔
      journal.pending ⊆ ⋃ index, hints index := by
  simp only [candidates, ← Set.iUnion_inter, Set.inter_eq_right]

end Journal

/-- The two durable changes to a set of identified delivery obligations. -/
public inductive Change (Event : Type u) where
  /-- An obligation producer commits these occurrences. -/
  | record (events : Set Event)
  /-- The delivery authority accepts acknowledgements for these identities. -/
  | acknowledge (events : Set Event)

namespace Change

/-- Apply a change to the occurrence and acknowledgement records. -/
@[expose] public def journal (state : Journal Event) : Change Event → Journal Event
  | .record events => state.record events
  | .acknowledge events => state.acknowledge events

/-- Apply a change to the explicitly maintained set and acknowledgement records. -/
@[expose] public def queue (state : Queue Event) : Change Event → Queue Event
  | .record events => state.record events
  | .acknowledge events => state.acknowledge events

end Change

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

/-- A committed, unacknowledged occurrence remains pending. No replay policy using only the
reconstructed queue and occurrence identity can add exactly enough non-idempotent effects
when either zero or one effect could already have happened without an acknowledgement. -/
public theorem no_exactly_once_from_recovered_pending (journal : Journal Event)
    (event : Event) (unacknowledged : event ∉ journal.acknowledged) :
    let committed := journal.record {event}
    event ∈ committed.recover.pending ∧
      ¬ ∃ furtherEffects : Queue Event → Event → Nat,
        ∀ priorEffects ≤ 1, priorEffects + furtherEffects committed.recover event = 1 := by
  dsimp only
  constructor
  · exact ⟨Or.inr (Set.mem_singleton event), unacknowledged⟩
  · rintro ⟨furtherEffects, exactlyOnce⟩
    have beforeSend := exactlyOnce 0 (by decide)
    have afterEffect := exactlyOnce 1 (by decide)
    omega

end SetLedger

namespace Keyed

open _root_.Hydra.Semantics.WithReceipts (Map Hom)

section Model

variable {Key Value Receipt : Type*}

public theorem updateEntry_eq_update [DecidableEq Key]
    (state : State Key Value Receipt) (key : Key) (value : Option (Entry Value Receipt)) :
    updateEntry state key value = Function.update state key value := by
  exact funext fun k => (Function.update_apply state key value k).symm

/-- Interpret the keyed records as a set-level `Journal` over `(Key × Value)`. -/
@[expose] public def State.journal (state : State Key Value Receipt) : Journal (Key × Value) where
  occurred := { pair | ∃ entry, state pair.1 = some entry ∧ entry.binding = pair.2 }
  acknowledged := { pair | ∃ receipt, state pair.1 = some ⟨pair.2, some receipt⟩ }
  known := fun _ ⟨receipt, found⟩ => ⟨⟨_, some receipt⟩, found, rfl⟩

/-- Transitions of a keyed two-stage ledger. -/
public inductive Step [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt] :
    State Key Value Receipt → State Key Value Receipt → Prop where
  | record (state : State Key Value Receipt) (key : Key) (binding : Value) :
      Step state (state.record key binding).2
  | acknowledge (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
      Step state (state.acknowledge key binding receipt).2

/-- Acknowledging an entry has no effect on other keys. -/
private theorem State.acknowledge_other [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) {k key : Key} (diff : k ≠ key) (binding : Value) (receipt : Receipt) :
    (state.acknowledge key binding receipt).2 k = state k := by
  unfold State.acknowledge
  split <;> try rfl
  split <;> try rfl
  split <;> first | rfl | exact ite_eq_right diff

/-- Every step preserves all previously accepted receipts. -/
@[expose] public def receiptsHom [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt] :
    Hom (State Key Value Receipt) Key Value Receipt where
  records := State.receipts
  step := Step
  preserves {before after} step k rec h := by
    suffices after k = before k by unfold State.receipts; rw [this]; exact h
    cases step with
    | record key binding =>
      unfold State.record
      split
      · rename_i missing
        have different : k ≠ key := fun eq => by simp [State.receipts, eq, missing] at h
        exact ite_eq_right different
      · rfl
    | acknowledge key binding receipt =>
      by_cases same : k = key
      · subst k
        rcases found : before key with _ | ⟨b, _ | prior⟩ <;> simp [State.receipts, found] at h
        simp [State.acknowledge, found]; split <;> exact found
      · exact before.acknowledge_other same binding receipt

/-- A pending pair has its binding at `key` and no accepted receipt. -/
public theorem State.mem_pending_iff (state : State Key Value Receipt) (key : Key) (binding : Value) :
    (key, binding) ∈ state.journal.pending ↔ state key = some ⟨binding, none⟩ := by
  rcases lookup : state key with _ | ⟨b, _ | prior⟩ <;> simp [State.journal, Journal.pending, lookup]

/-- Exact replay of an accepted receipt preserves the durable entry. -/
public theorem State.acknowledge_replay [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt)
    (recorded : state key = some ⟨binding, some receipt⟩) :
    state.acknowledge key binding receipt = (.replayed, state) := by
  simp [State.acknowledge, recorded]

private theorem acknowledge_unchanged {Event : Type*} (journal : Journal Event) (event : Event)
    (known : event ∈ journal.occurred → event ∈ journal.acknowledged) :
    journal.acknowledge {event} = journal := by
  apply Journal.ext
  · rfl
  · apply Set.union_eq_left.mpr
    rintro candidate ⟨member, occurred⟩
    obtain rfl := Set.mem_singleton_iff.mp member
    exact known occurred

/-- First acceptance changes the journal by acknowledging `(key, binding)`. -/
private theorem State.journal_acknowledge_fresh [DecidableEq Key] [DecidableEq Value]
    [DecidableEq Receipt] (state : State Key Value Receipt) (key : Key) (binding : Value)
    (receipt : Receipt) (pending : state key = some ⟨binding, none⟩) :
    (state.acknowledge key binding receipt).2.journal =
      state.journal.acknowledge {(key, binding)} := by
  apply Journal.ext <;> ext ⟨k, b⟩ <;> by_cases same : k = key
  case neg | neg => simp [State.journal, Journal.acknowledge, state.acknowledge_other same, same]
  all_goals simp [State.journal, Journal.acknowledge, same, pending, State.acknowledge, updateEntry, eq_comm]

/-- Only a pending occurrence can change either representation. -/
public theorem State.journal_acknowledge [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    (state.acknowledge key binding receipt).2.journal =
      state.journal.acknowledge {(key, binding)} := by
  by_cases pending : (key, binding) ∈ state.journal.pending
  · exact state.journal_acknowledge_fresh key binding receipt ((state.mem_pending_iff ..).mp pending)
  rw [acknowledge_unchanged _ _ (fun occurred => by
    by_contra absent
    exact pending ⟨occurred, absent⟩)]
  rw [state.mem_pending_iff] at pending
  unfold State.acknowledge
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i entry stored same _ missing
  exact (pending (stored.trans (congrArg some (Entry.ext (not_ne_iff.mp same) missing)))).elim

private theorem record_replayed [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) :
    (state.record key binding).1 = .replayed ↔ ∃ prior, state key = some ⟨binding, prior⟩ := by
  rcases found : state key with _ | ⟨b, prior⟩ <;> simp [State.record, found]

private theorem acknowledgement_replayed [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    (state.acknowledge key binding receipt).1 = .replayed ↔
      state key = some ⟨binding, some receipt⟩ := by
  rcases found : state key with _ | ⟨b, _ | prior⟩
  · simp [State.acknowledge, found]
  all_goals by_cases same : b = binding <;> simp [State.acknowledge, found, same]

/-- At one key the two replay tests characterize the whole retained entry. -/
public theorem replay_tests_iff [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (left right : State Key Value Receipt) (key : Key) :
    (∀ binding,
      ((left.record key binding).1 = .replayed ↔ (right.record key binding).1 = .replayed) ∧
      ∀ receipt, (left.acknowledge key binding receipt).1 = .replayed ↔
        (right.acknowledge key binding receipt).1 = .replayed) ↔ left key = right key := by
  simp only [record_replayed, acknowledgement_replayed]
  refine ⟨fun agree => Option.ext ?_, fun same => by simp [same]⟩
  rintro ⟨b, _ | receipt⟩
  · have pending_iff (state : State Key Value Receipt) :
        state key = some ⟨b, none⟩ ↔ (∃ r, state key = some ⟨b, r⟩) ∧
          ¬ ∃ r, state key = some ⟨b, some r⟩ := by
      rcases state key with _ | ⟨v, _ | r⟩ <;> simp
    rw [pending_iff, pending_iff, (agree b).1]
    exact and_congr_right' (not_congr (exists_congr (agree b).2))
  · exact (agree b).2 receipt

/-- Permuting proposals of different receipts for the same key can change its retained evidence. -/
public theorem conflicting_receipts_are_order_sensitive :
    let pending : State Unit Unit Bool := fun _ => some ⟨(), none⟩
    let first := (pending.acknowledge () () false).2
    let second := (pending.acknowledge () () true).2
    (first.acknowledge () () true).2 () = some ⟨(), some false⟩ ∧
      (second.acknowledge () () false).2 () = some ⟨(), some true⟩ := by
  exact ⟨rfl, rfl⟩

/-- Two acknowledged entries have the same occurrence and acknowledgement sets, yet
a consumer retry of its original receipt distinguishes them. -/
public theorem same_journal_different_retry :
    let pending : State Unit Unit Bool := fun _ => some ⟨(), none⟩
    let left := (pending.acknowledge () () false).2
    let right := (pending.acknowledge () () true).2
    left.journal = right.journal ∧
    left.record () () = (.replayed, left) ∧ right.record () () = (.replayed, right) ∧
    left.acknowledge () () false = (.replayed, left) ∧ right.acknowledge () () false = (.conflict, right) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [State.journal_acknowledge]

end Model

end Keyed

end Hydra.Semantics.TwoStageLedger
