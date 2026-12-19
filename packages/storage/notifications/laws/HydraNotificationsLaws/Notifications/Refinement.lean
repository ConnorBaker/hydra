module

public import HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
public import HydraNotificationsLaws.Notifications.KeyedUpdate
import all HydraNotifications.Notifications
import Mathlib.Data.List.Nodup

/-! Order independence of the journal effect of verified notification receipts. -/

namespace Hydra.Controller.Notifications

variable {Id Destination Payload Receipt : Type}
variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]

/-- Submit each occurrence's independently verified receipt to the model
journal. Absence represents a row supplying no receipt for acceptance. -/
public def acceptVerified
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (state : State Id Destination Payload Receipt) (occurrence : Occurrence Id Destination Payload) :
    State Id Destination Payload Receipt :=
  match receiptFor occurrence with
  | none => state
  | some receipt => (state.acknowledge occurrence receipt).2

private theorem acceptVerified_local
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (state : State Id Destination Payload Receipt) (occurrence : Occurrence Id Destination Payload) :
    acceptVerified receiptFor state occurrence = Function.update state occurrence.id
      (acceptVerified receiptFor (fun _ => state occurrence.id) occurrence occurrence.id) := by
  cases returned : receiptFor occurrence with
  | none => simp [acceptVerified, returned, Function.update_eq_self]
  | some _ =>
    cases found : state occurrence.id with
    | none => simp [acceptVerified, returned, State.acknowledge, found]
    | some entry =>
      by_cases sameBinding : entry.binding = occurrence.binding
      · cases prior : entry.receipt <;>
          simp [acceptVerified, returned, State.acknowledge, found, sameBinding, prior]
      · simp [acceptVerified, returned, State.acknowledge, found, sameBinding]

/-- With one row per identity and a fixed receipt observation per row,
permuting the authoritative inventory preserves the exact final journal.
The caller establishes receipt validity and the inventory's accuracy. -/
public theorem verified_batch_perm
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (initial : State Id Destination Payload Receipt)
    {inventory reordered : List (Occurrence Id Destination Payload)}
    (unique : (inventory.map Occurrence.id).Nodup) (order : inventory.Perm reordered) :
    inventory.foldl (acceptVerified receiptFor) initial =
      reordered.foldl (acceptVerified receiptFor) initial :=
  KeyedUpdate.foldl_eq_of_permutation Occurrence.id
    (fun occurrence entry => acceptVerified receiptFor (fun _ => entry) occurrence occurrence.id)
    (acceptVerified receiptFor) initial order
    (fun _ firstMember _ secondMember => List.inj_on_of_nodup_map unique firstMember secondMember)
    (acceptVerified_local receiptFor)

/-- With fixed receipts per row, arbitrary wake-up hints leave the same
exact journal after one complete sweep of an inventory without repeated keys. -/
public theorem hint_order_preserves_journal [BEq Id]
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (initial : State Id Destination Payload Receipt)
    (inventory : List (Occurrence Id Destination Payload)) (unique : (inventory.map Occurrence.id).Nodup)
    (hints : List Id) :
    (prioritize hints inventory).foldl (acceptVerified receiptFor) initial =
      inventory.foldl (acceptVerified receiptFor) initial :=
  (verified_batch_perm receiptFor initial unique (prioritize_perm hints inventory).symm).symm

section Recovery

local notation "Row" => Occurrence Id Destination Payload
local notation "Ledger" => State Id Destination Payload Receipt

/-- At a pending key, only the matching occurrence can supply a receipt.
All copies propose the same value. Entries with earlier receipts stay put. -/
private theorem batch_entry (receiptFor : Row → Option Receipt)
    (initial : Ledger) (rows : List Row) (id : Id) :
    rows.foldl (acceptVerified receiptFor) initial id =
      match initial id with
      | some ⟨binding, none⟩ =>
        let row : Row := ⟨id, binding⟩
        some ⟨binding, if row ∈ rows then receiptFor row else none⟩
      | prior => prior := by
  induction rows generalizing initial with
  | nil =>
    rw [List.foldl_nil]
    cases initial id with
    | none => rfl
    | some entry => cases entry with | mk _ prior => cases prior <;> simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨key, binding⟩ := row
    by_cases same : id = key
    · subst key
      cases found : initial id with
      | none =>
        cases offer : receiptFor ⟨id, binding⟩ <;>
          simp [acceptVerified, offer, State.acknowledge, found]
      | some entry =>
        obtain ⟨stored, prior⟩ := entry
        by_cases good : stored = binding
        · subst stored
          cases prior <;> cases offer : receiptFor ⟨id, binding⟩ <;>
            simp [acceptVerified, offer, State.acknowledge, found]
        · cases prior <;> cases offer : receiptFor ⟨id, binding⟩ <;>
            simp [acceptVerified, offer, State.acknowledge, found, good]
    · rw [acceptVerified_local, Function.update_of_ne same]
      simp [same]

/-- Two batches leave identical bindings and exact receipts precisely
when they offer the same optional receipt for every initially pending
occurrence. An omitted occurrence offers none. Each batch fixes its own
receipt function. This compares final states only. -/
public theorem verified_batch_eq_iff (initial : Ledger)
    (left right : Row → Option Receipt) (xs ys : List Row) :
    xs.foldl (acceptVerified left) initial = ys.foldl (acceptVerified right) initial ↔
      ∀ row ∈ initial.journal.pending,
        (if row ∈ xs then left row else none) = (if row ∈ ys then right row else none) := by
  constructor
  · intro eq row pending
    obtain ⟨id, binding⟩ := row
    have found : initial id = some ⟨binding, none⟩ := (initial.mem_pending_iff _).mp pending
    simpa only [batch_entry, found, Option.some.injEq, Entry.mk.injEq, true_and]
      using congrFun eq id
  · intro agree
    funext id
    rw [batch_entry, batch_entry]
    cases found : initial id with
    | none => rfl
    | some entry =>
      obtain ⟨binding, _ | receipt⟩ := entry
      · simp only [agree ⟨id, binding⟩ ((initial.mem_pending_iff _).mpr found)]
      · rfl

variable (receipt : Occurrence Id Destination Payload → Receipt)

local notation "accept" => acceptVerified (fun row => some (receipt row))

/-- Only the actual committed sender writes remove occurrences from pending.
A missing reply by itself identifies no such write. -/
public theorem pending_after_receipts (initial : Ledger) (committed : List Row) (row : Row) :
    row ∈ (committed.foldl accept initial).journal.pending ↔
    row ∈ initial.journal.pending ∧ row ∉ committed := by
  induction committed generalizing initial with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    have pending := congrArg Hydra.Delivery.Queue.pending
      (initial.journal.recover_acknowledge {first})
    change (initial.journal.acknowledge {first}).pending =
      initial.journal.pending \ {first} at pending
    simp only [acceptVerified, State.journal_acknowledge, pending, Set.mem_sdiff,
      Set.mem_singleton_iff, List.mem_cons]
    tauto

/-- Starting with a complete unique pending inventory, commit a subset of
its exact receipts and make no other sender changes. Processing the remaining
complete inventory with the same receipts then recovers the exact sender
state of an uninterrupted batch, regardless of the recovery hints. -/
public theorem replay_remaining (initial : Ledger) (inventory committed remaining : List Row)
    (hints : List Id)
    (complete : ∀ row, row ∈ inventory ↔ row ∈ initial.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (subset : committed ⊆ inventory) (once : committed.Nodup)
    (current : ∀ row, row ∈ remaining ↔ row ∈ (committed.foldl accept initial).journal.pending)
    (dedup : (remaining.map Occurrence.id).Nodup) :
    let recovered := (prioritize hints remaining).foldl accept (committed.foldl accept initial)
    recovered = inventory.foldl accept initial ∧ recovered.journal.pending = ∅ := by
  have exactRows (r : Row) : r ∈ remaining ↔ r ∈ inventory ∧ r ∉ committed := by
    rw [current, pending_after_receipts, complete]
  have distinct : (committed ++ remaining).Nodup := by
    refine List.nodup_append.mpr ⟨once, List.Nodup.of_map _ dedup, ?_⟩
    rintro r member _ later rfl
    exact ((exactRows _).mp later).2 member
  have order : inventory.Perm (committed ++ remaining) := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ unique) distinct).mpr
    intro r
    rw [List.mem_append, exactRows]
    have : r ∈ committed → r ∈ inventory := fun member => subset member
    tauto
  have same := verified_batch_perm (fun r => some (receipt r)) initial unique order
  rw [List.foldl_append] at same
  dsimp only
  rw [hint_order_preserves_journal _ _ _ dedup, ← same]
  refine ⟨rfl, Set.eq_empty_of_forall_notMem fun r => ?_⟩
  rw [pending_after_receipts, complete]
  exact fun pair => pair.2 pair.1

end Recovery

/-- Permuting proposals of different receipts for the same occurrence can
change its retained evidence. Both executions retain the first receipt. -/
public theorem conflicting_receipts_are_order_sensitive :
    let occurrence : Occurrence Unit Unit Unit := ⟨(), (), ()⟩
    let pending : State Unit Unit Unit Bool := fun _ => some ⟨occurrence.binding, none⟩
    let first := (pending.acknowledge occurrence false).2
    let second := (pending.acknowledge occurrence true).2
    (first.acknowledge occurrence true).2 () = some ⟨occurrence.binding, some false⟩ ∧
      (second.acknowledge occurrence false).2 () = some ⟨occurrence.binding, some true⟩ := by
  exact ⟨rfl, rfl⟩

omit [DecidableEq Receipt] in
/-- The replay bit of a record tests only the binding, whether pending
or already acknowledged. -/
private theorem record_replayed (state : State Id Destination Payload Receipt)
    (row : Occurrence Id Destination Payload) :
    (state.record row).1 = .replayed ↔ ∃ prior, state row.id = some ⟨row.binding, prior⟩ := by
  cases found : state row.id with
  | none => simp [State.record, found]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    simp [State.record, found]

/-- The replay bit of an acknowledgement also tests the exact receipt. -/
private theorem acknowledgement_replayed (state : State Id Destination Payload Receipt)
    (row : Occurrence Id Destination Payload) (receipt : Receipt) :
    (state.acknowledge row receipt).1 = .replayed ↔
      state row.id = some ⟨row.binding, some receipt⟩ := by
  cases found : state row.id with
  | none => simp [State.acknowledge, found]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · cases prior <;> simp [State.acknowledge, found, same]
    · simp [State.acknowledge, found, same]

/-- At one identity the two replay tests characterize the whole retained
entry. Each proposal starts independently from the compared state. No
lookup, inventory, post-state or failed write outcome is observed. -/
public theorem replay_tests_iff (left right : State Id Destination Payload Receipt) (id : Id) :
    (∀ binding, let row := (⟨id, binding⟩ : Occurrence Id Destination Payload)
      ((left.record row).1 = .replayed ↔ (right.record row).1 = .replayed) ∧
      ∀ receipt, (left.acknowledge row receipt).1 = .replayed ↔
        (right.acknowledge row receipt).1 = .replayed) ↔ left id = right id := by
  simp only [record_replayed, acknowledgement_replayed]
  constructor
  · intro agree
    cases l : left id with
    | none =>
      cases r : right id with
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

/-- Two acknowledged entries have the same occurrence and acknowledgement
sets. A consumer retry of its original receipt still distinguishes them. -/
public theorem same_journal_different_retry :
    let row : Occurrence Unit Unit Unit := ⟨(), (), ()⟩
    let pending : State Unit Unit Unit Bool := fun _ => some ⟨row.binding, none⟩
    let left := (pending.acknowledge row false).2
    let right := (pending.acknowledge row true).2
    left.journal = right.journal ∧
    left.record row = (.replayed, left) ∧ right.record row = (.replayed, right) ∧
    left.acknowledge row false = (.replayed, left) ∧ right.acknowledge row false = (.conflict, right) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [State.journal_acknowledge]

end Hydra.Controller.Notifications
