module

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
  apply Queue.ext <;> ext event <;>
    simp only [recover, pending, acknowledge, Queue.acknowledge, Set.mem_union, Set.mem_sdiff,
      Set.mem_inter_iff] <;>
    by_cases h1 : event ∈ journal.occurred <;>
    by_cases h2 : event ∈ journal.acknowledged <;>
    by_cases h3 : event ∈ events <;>
    simp [h1, h2, h3]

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

/-- Outcome of recording an entry or acknowledging it with a receipt. -/
public inductive WriteResult where
  /-- The operation first recorded this binding or receipt. -/
  | recorded
  /-- This exact value already has a durable record. -/
  | replayed
  /-- A durable binding or receipt differs from the supplied value. -/
  | conflict
  /-- The acknowledgement has no recorded occurrence. -/
  | unknown
  deriving DecidableEq, Repr

/-- One committed binding and any receipt already accepted for it. -/
@[ext]
public structure Entry (Value Receipt : Type*) where
  /-- Immutable binding for the entry's key. -/
  binding : Value
  /-- The exact accepted acknowledgement, if one was recorded. -/
  receipt : Option Receipt
  deriving DecidableEq, Repr

/-- Reference representation of the immutable entry at each key. -/
public abbrev State (Key Value Receipt : Type*) := Key → Option (Entry Value Receipt)

section Model

variable {Key Value Receipt : Type*}

/-- Interpret the keyed records as a set-level `Journal` over `(Key × Value)`. -/
@[expose] public def State.journal (state : State Key Value Receipt) : Journal (Key × Value) where
  occurred := { pair | ∃ entry, state pair.1 = some entry ∧ entry.binding = pair.2 }
  acknowledged := { pair | ∃ receipt, state pair.1 = some ⟨pair.2, some receipt⟩ }
  known := fun _ ⟨receipt, found⟩ => ⟨⟨_, some receipt⟩, found, rfl⟩

/-- Record a binding at `key` if that slot is fresh, or classify against the existing entry. -/
@[expose] public def State.record [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) :
    WriteResult × State Key Value Receipt :=
  match state key with
  | none => (.recorded, Function.update state key (some ⟨binding, none⟩))
  | some entry => (if entry.binding = binding then .replayed else .conflict, state)

/-- Acknowledge a binding at `key` with `receipt`, preserving the first accepted receipt. -/
@[expose] public def State.acknowledge [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    WriteResult × State Key Value Receipt :=
  match state key with
  | none => (.unknown, state)
  | some entry =>
    if entry.binding ≠ binding then (.conflict, state)
    else match entry.receipt with
      | none => (.recorded, Function.update state key (some ⟨entry.binding, some receipt⟩))
      | some prior => (if prior = receipt then .replayed else .conflict, state)

/-- Project acknowledged entries to a `WithReceipts.Map`. -/
@[expose] public def State.receipts (state : State Key Value Receipt) :
    Map Key Value Receipt :=
  fun key => match state key with
    | some ⟨binding, some receipt⟩ => some ⟨binding, receipt⟩
    | _ => none

/-- Transitions of a keyed two-stage ledger. -/
public inductive Step [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt] :
    State Key Value Receipt → State Key Value Receipt → Prop where
  | record (state : State Key Value Receipt) (key : Key) (binding : Value) :
      Step state (state.record key binding).2
  | acknowledge (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
      Step state (state.acknowledge key binding receipt).2

/-- Every step preserves all previously accepted receipts. -/
@[expose] public def receiptsHom [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt] :
    Hom (State Key Value Receipt) Key Value Receipt where
  records := State.receipts
  step := Step
  preserves := by
    intro before after step k rec h
    cases step with
    | record key binding =>
      cases atKey : before key with
      | none =>
        have diff : k ≠ key := by
          intro same
          subst same
          simp [State.receipts, atKey] at h
        simpa [State.record, atKey, State.receipts, Function.update_of_ne diff] using h
      | some entry =>
        simpa [State.record, atKey] using h
    | acknowledge key binding receipt =>
      cases atKey : before key with
      | none => simpa [State.acknowledge, atKey] using h
      | some entry =>
        obtain ⟨b, r⟩ := entry
        by_cases sameBinding : b = binding
        · cases r with
          | none =>
            have diff : k ≠ key := by
              intro same
              subst same
              simp [State.receipts, atKey] at h
            simpa [State.acknowledge, atKey, sameBinding, State.receipts,
              Function.update_of_ne diff] using h
          | some prior =>
            simpa [State.acknowledge, atKey, sameBinding] using h
        · simpa [State.acknowledge, atKey, sameBinding] using h

/-- A pending pair has its binding at `key` and no accepted receipt. -/
public theorem State.mem_pending_iff (state : State Key Value Receipt) (key : Key) (binding : Value) :
    (key, binding) ∈ state.journal.pending ↔ state key = some ⟨binding, none⟩ := by
  cases lookup : state key with
  | none => simp [State.journal, Journal.pending, lookup]
  | some entry =>
    cases entry with
    | mk b receipt =>
      cases receipt <;> simp [State.journal, Journal.pending, lookup]

/-- A fresh slot changes the journal by recording `(key, binding)`. -/
public theorem State.journal_record_fresh [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (fresh : state key = none) :
    (state.record key binding).2.journal = state.journal.record {(key, binding)} := by
  simp only [State.record, fresh]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.1 = key
    · have old : state candidate.1 = none := by rw [same, fresh]
      obtain ⟨id, b⟩ := candidate
      change id = key at same
      subst id
      simp [State.journal, Journal.record, old, eq_comm]
    · have different : candidate ≠ (key, binding) := fun equal => same (congrArg Prod.fst equal)
      simp [State.journal, Journal.record, Function.update_of_ne same, different]
  · ext candidate
    by_cases same : candidate.1 = key
    · simp [State.journal, Journal.record, same, fresh]
    · simp [State.journal, Journal.record, Function.update_of_ne same]

/-- Recording a known key compares the binding and preserves the entry. -/
public theorem State.record_known [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (entry : Entry Value Receipt)
    (known : state key = some entry) :
    state.record key binding =
      (if entry.binding = binding then .replayed else .conflict, state) := by
  simp [State.record, known]

/-- First acceptance changes the journal by acknowledging `(key, binding)`. -/
public theorem State.journal_acknowledge_fresh [DecidableEq Key] [DecidableEq Value]
    [DecidableEq Receipt] (state : State Key Value Receipt) (key : Key) (binding : Value)
    (receipt : Receipt) (pending : state key = some ⟨binding, none⟩) :
    (state.acknowledge key binding receipt).2.journal =
      state.journal.acknowledge {(key, binding)} := by
  simp only [State.acknowledge, pending, ne_eq, not_true_eq_false, ite_false]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.1 = key
    · simp [State.journal, Journal.acknowledge, same, pending]
    · simp [State.journal, Journal.acknowledge, Function.update_of_ne same]
  · ext candidate
    by_cases same : candidate.1 = key
    · obtain ⟨id, b⟩ := candidate
      change id = key at same
      subst id
      simp [State.journal, Journal.acknowledge, pending, eq_comm]
    · have different : candidate ≠ (key, binding) := fun equal => same (congrArg Prod.fst equal)
      simp [State.journal, Journal.acknowledge, Function.update_of_ne same, different]

/-- Exact replay of an accepted receipt preserves the durable entry. -/
public theorem State.acknowledge_replay [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt)
    (recorded : state key = some ⟨binding, some receipt⟩) :
    state.acknowledge key binding receipt = (.replayed, state) := by
  simp [State.acknowledge, recorded]

/-- A different receipt for the same binding conflicts and preserves the original receipt. -/
public theorem State.acknowledge_conflict [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) {prior receipt : Receipt}
    (recorded : state key = some ⟨binding, some prior⟩) (different : prior ≠ receipt) :
    state.acknowledge key binding receipt = (.conflict, state) := by
  simp [State.acknowledge, recorded, different]

/-- Acknowledging an unknown key returns `.unknown` and preserves the state. -/
public theorem State.acknowledge_unknown [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt)
    (absent : state key = none) :
    state.acknowledge key binding receipt = (.unknown, state) := by
  simp [State.acknowledge, absent]

/-- Acknowledging with a mismatched binding returns `.conflict` and preserves the state. -/
public theorem State.acknowledge_mismatch [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt)
    (entry : Entry Value Receipt) (recorded : state key = some entry)
    (different : entry.binding ≠ binding) :
    state.acknowledge key binding receipt = (.conflict, state) := by
  simp [State.acknowledge, recorded, different]

private theorem acknowledge_unchanged {Event : Type*} (journal : Journal Event) (event : Event)
    (known : event ∈ journal.occurred → event ∈ journal.acknowledged) :
    journal.acknowledge {event} = journal := by
  apply Journal.ext
  · rfl
  · apply Set.union_eq_left.mpr
    rintro candidate ⟨member, occurred⟩
    obtain rfl := Set.mem_singleton_iff.mp member
    exact known occurred

/-- Project any receipt operation to the corresponding journal acknowledgement. -/
public theorem State.journal_acknowledge [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    (state.acknowledge key binding receipt).2.journal =
      state.journal.acknowledge {(key, binding)} := by
  cases found : state key with
  | none =>
    rw [acknowledge_unchanged]
    · simp [State.acknowledge, found]
    · simp [State.journal, found]
  | some entry =>
    by_cases sameBinding : entry.binding = binding
    · cases existing : entry.receipt with
      | none =>
        apply State.journal_acknowledge_fresh
        have equal : entry = ⟨binding, none⟩ := by cases entry; simp_all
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

private theorem Step.preserves_present [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    {before after : State Key Value Receipt} (step : Step before after)
    {key : Key} {binding : Value} {receipt : Option Receipt}
    (present : before key = some ⟨binding, receipt⟩) :
    ∃ receipt', after key = some ⟨binding, receipt'⟩ ∧ (receipt = none ∨ receipt' = receipt) := by
  cases step with
  | record k b =>
    by_cases eq : k = key
    · subst k
      exact ⟨receipt, by simp [State.record, present], .inr rfl⟩
    · cases atK : before k with
      | none =>
        exact ⟨receipt, by simp [State.record, atK, Function.update_of_ne (Ne.symm eq), present],
          .inr rfl⟩
      | some _ =>
        exact ⟨receipt, by simp [State.record, atK, present], .inr rfl⟩
  | acknowledge k b r =>
    by_cases eq : k = key
    · subst k
      cases receipt with
      | none =>
        by_cases same : binding = b
        · exact ⟨some r, by simp [State.acknowledge, present, same], .inl rfl⟩
        · exact ⟨none, by simp [State.acknowledge, present, same], .inl rfl⟩
      | some prior =>
        by_cases same : binding = b
        · by_cases sameR : prior = r
          · exact ⟨some prior, by simp [State.acknowledge, present, same, sameR], .inr rfl⟩
          · exact ⟨some prior, by simp [State.acknowledge, present, same, sameR], .inr rfl⟩
        · exact ⟨some prior, by simp [State.acknowledge, present, same], .inr rfl⟩
    · cases atK : before k with
      | none =>
        exact ⟨receipt, by simp [State.acknowledge, atK, present], .inr rfl⟩
      | some e =>
        by_cases sameB : e.binding = b
        · cases prior : e.receipt with
          | none =>
            exact ⟨receipt, by
              simp [State.acknowledge, atK, sameB, prior, Function.update_of_ne (Ne.symm eq), present],
              .inr rfl⟩
          | some _ =>
            exact ⟨receipt, by simp [State.acknowledge, atK, sameB, prior, present], .inr rfl⟩
        · exact ⟨receipt, by simp [State.acknowledge, atK, sameB, present], .inr rfl⟩

/-- Any recorded binding remains present through arbitrary finite histories, and any
accepted receipt remains immutable. -/
public theorem present_survives_steps [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    {before after : State Key Value Receipt} (steps : Relation.ReflTransGen Step before after)
    {key : Key} {binding : Value} {receipt : Option Receipt}
    (present : before key = some ⟨binding, receipt⟩) :
    ∃ receipt', after key = some ⟨binding, receipt'⟩ ∧ (receipt = none ∨ receipt' = receipt) := by
  induction steps with
  | refl => exact ⟨receipt, present, .inr rfl⟩
  | tail _ step ih =>
    obtain ⟨rMid, hMid, keep1⟩ := ih
    obtain ⟨rEnd, hEnd, keep2⟩ := step.preserves_present hMid
    refine ⟨rEnd, hEnd, ?_⟩
    rcases keep1 with rfl | rfl
    · exact .inl rfl
    · exact keep2

private theorem record_replayed [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) :
    (state.record key binding).1 = .replayed ↔ ∃ prior, state key = some ⟨binding, prior⟩ := by
  cases found : state key with
  | none => simp [State.record, found]
  | some entry =>
    obtain ⟨b, prior⟩ := entry
    simp [State.record, found]

private theorem acknowledgement_replayed [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    (state.acknowledge key binding receipt).1 = .replayed ↔
      state key = some ⟨binding, some receipt⟩ := by
  cases found : state key with
  | none => simp [State.acknowledge, found]
  | some entry =>
    obtain ⟨b, prior⟩ := entry
    by_cases same : b = binding
    · cases prior <;> simp [State.acknowledge, found, same]
    · simp [State.acknowledge, found, same]

/-- At one key the two replay tests characterize the whole retained entry. -/
public theorem replay_tests_iff [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (left right : State Key Value Receipt) (key : Key) :
    (∀ binding,
      ((left.record key binding).1 = .replayed ↔ (right.record key binding).1 = .replayed) ∧
      ∀ receipt, (left.acknowledge key binding receipt).1 = .replayed ↔
        (right.acknowledge key binding receipt).1 = .replayed) ↔ left key = right key := by
  simp only [record_replayed, acknowledgement_replayed]
  constructor
  · intro agree
    cases l : left key with
    | none =>
      cases r : right key with
      | none => rfl
      | some e =>
        obtain ⟨b, p⟩ := e
        obtain ⟨_, bad⟩ := (agree b).1.mpr ⟨p, r⟩
        cases l.symm.trans bad
    | some e =>
      obtain ⟨b, p⟩ := e
      obtain ⟨q, found⟩ := (agree b).1.mp ⟨p, l⟩
      cases p with
      | some receipt => exact ((agree b).2 receipt |>.mp l).symm
      | none =>
        cases q with
        | none => exact found.symm
        | some receipt => cases l.symm.trans ((agree b).2 receipt |>.mpr found)
  · intro same
    simp [same]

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

/-- Permuting a batch preserves its final state when each command depends only on its
own key and the batch assigns at most one distinct command to each key. -/
public theorem foldl_eq_of_permutation {Key Slot Command : Type*} [DecidableEq Key]
    (key : Command → Key) (change : Command → Slot → Slot)
    (step : (Key → Slot) → Command → (Key → Slot)) (initial : Key → Slot)
    {original reordered : List Command} (permutation : original.Perm reordered)
    (consistent : ∀ first ∈ original, ∀ second ∈ original, key first = key second → first = second)
    (localStep : ∀ state command,
      step state command = Function.update state (key command) (change command (state (key command)))) :
    original.foldl step initial = reordered.foldl step initial := by
  refine permutation.foldl_eq' ?_ initial
  intro first firstMember second secondMember state
  by_cases same : key first = key second
  · rw [consistent first firstMember second secondMember same]
  · rw [localStep (step state first) second, localStep (step state second) first,
      localStep state first, localStep state second, Function.update_of_ne (Ne.symm same),
      Function.update_of_ne same]
    exact Function.update_comm same _ _ _

end Keyed

end Hydra.Semantics.TwoStageLedger
