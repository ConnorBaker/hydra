module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications
public import HydraNotifications.Notifications.Runtime
public import HydraSemantics.TwoStageLedger
public import Mathlib.Logic.Relation
public import HydraFoundationProof.WP
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Runtime
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.List.Nodup

/-! Abstract model, inventory permutation, refinement, runtime walk,
free-monad, and sweep observation laws for durable notifications. -/

namespace Hydra.Controller.Notifications

open Hydra.Semantics
open Hydra.Semantics.TwoStageLedger

/-- Hint loss, repetition, or references to unknown keys cannot add or remove
any work from the sweep's authoritative inventory. This preserves multiplicity,
so an inventory with one row per identity still has one row per identity. -/
public theorem prioritize_perm {Id Destination Payload : Type} [BEq Id]
    (hints : List Id) (inventory : List (Occurrence Id Destination Payload)) :
    (prioritize hints inventory).Perm inventory :=
  List.filter_append_perm _ _

/-- Coverage by a union of historical hints does not imply coverage by
the candidates observed at those times. An early hint can precede its durable
occurrence and a subsequent wake-up can be lost. -/
public theorem historical_hints_insufficient {Event : Type} (event : Event) :
    ∃ views : Bool → Journal Event, ∃ hints : Bool → Set Event,
      (views true).pending ⊆ ⋃ time, hints time ∧
      event ∈ (views true).pending ∧
      event ∉ ⋃ time, (views time).candidates (hints time) := by
  let empty : Journal Event := ⟨∅, ∅, fun _ member => member⟩
  let views := fun time : Bool => if time then empty.record {event} else empty
  let hints : Bool → Set Event := fun time => if time then ∅ else {event}
  refine ⟨views, hints, fun c pending => ?_, by simp [views, Journal.record, Journal.pending, empty], ?_⟩
  · have same : c = event := by simpa [views, Journal.record, Journal.pending, empty] using pending
    subst c; exact Set.mem_iUnion.mpr ⟨false, by simp [hints]⟩
  · rintro member; obtain ⟨time, found⟩ := Set.mem_iUnion.mp member
    cases time <;> simp [Journal.candidates, Journal.pending, empty, views, hints] at found

section Refinement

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
  | some receipt => (state.acknowledge occurrence.id occurrence.binding receipt).2

private theorem acceptVerified_local
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (state : State Id Destination Payload Receipt) (occurrence : Occurrence Id Destination Payload) :
    acceptVerified receiptFor state occurrence = Function.update state occurrence.id
      (acceptVerified receiptFor (fun _ => state occurrence.id) occurrence occurrence.id) := by
  cases returned : receiptFor occurrence with
  | none => simp [acceptVerified, returned, Function.update_eq_self]
  | some _ =>
    cases found : state occurrence.id with
    | none => simp [acceptVerified, returned, TwoStageLedger.Keyed.State.acknowledge, found]
    | some entry =>
      by_cases sameBinding : entry.binding = occurrence.binding
      · cases prior : entry.receipt with
        | none =>
          funext k; by_cases hk : k = occurrence.id <;>
            simp [acceptVerified, returned, TwoStageLedger.Keyed.State.acknowledge,
              TwoStageLedger.Keyed.updateEntry, found, sameBinding, prior, hk, Function.update]
        | some prior => simp [acceptVerified, returned, TwoStageLedger.Keyed.State.acknowledge, found, sameBinding, prior]
      · simp [acceptVerified, returned, TwoStageLedger.Keyed.State.acknowledge, found, sameBinding]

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
  TwoStageLedger.Keyed.foldl_eq_of_permutation Occurrence.id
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
          simp [acceptVerified, offer, TwoStageLedger.Keyed.State.acknowledge, found]
      | some entry =>
        obtain ⟨stored, prior⟩ := entry
        by_cases good : stored = binding
        · subst stored; cases prior <;> cases offer : receiptFor ⟨id, binding⟩ <;>
            simp [acceptVerified, offer, TwoStageLedger.Keyed.State.acknowledge,
              TwoStageLedger.Keyed.updateEntry, found]
        · cases prior <;> cases offer : receiptFor ⟨id, binding⟩ <;>
            simp [acceptVerified, offer, TwoStageLedger.Keyed.State.acknowledge, found, good]
    · rw [acceptVerified_local, Function.update_of_ne same]; simp [same]

/-- Two batches leave identical bindings and exact receipts precisely
when they offer the same optional receipt for every initially pending
occurrence. An omitted occurrence offers none. Each batch fixes its own
receipt function. This compares final states only. -/
public theorem verified_batch_eq_iff (initial : Ledger)
    (left right : Row → Option Receipt) (xs ys : List Row) :
    xs.foldl (acceptVerified left) initial = ys.foldl (acceptVerified right) initial ↔
      ∀ row : Row, (row.id, row.binding) ∈ initial.journal.pending →
        (if row ∈ xs then left row else none) = (if row ∈ ys then right row else none) := by
  constructor
  · intro eq ⟨id, binding⟩ pending
    have found : initial id = some ⟨binding, none⟩ := (TwoStageLedger.Keyed.State.mem_pending_iff initial id binding).mp pending
    simpa only [batch_entry, found, Option.some.injEq, TwoStageLedger.Keyed.Entry.mk.injEq, true_and] using congrFun eq id
  · intro agree; funext id; rw [batch_entry, batch_entry]
    cases found : initial id with
    | none => rfl
    | some entry =>
      obtain ⟨binding, _ | receipt⟩ := entry
      · simp only [agree ⟨id, binding⟩ ((TwoStageLedger.Keyed.State.mem_pending_iff initial id binding).mpr found)]
      · rfl

variable (receipt : Occurrence Id Destination Payload → Receipt)
local notation "accept" => acceptVerified (fun row => some (receipt row))

/-- Only the actual committed sender writes remove occurrences from pending.
A missing reply by itself identifies no such write. -/
public theorem pending_after_receipts (initial : Ledger) (committed : List Row) (row : Row) :
    (row.id, row.binding) ∈ (committed.foldl accept initial).journal.pending ↔
    (row.id, row.binding) ∈ initial.journal.pending ∧ row ∉ committed := by
  induction committed generalizing initial with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    have pending := congrArg TwoStageLedger.Queue.pending
      (initial.journal.recover_acknowledge {(first.id, first.binding)})
    change (initial.journal.acknowledge {(first.id, first.binding)}).pending =
      initial.journal.pending \ {(first.id, first.binding)} at pending
    simp only [acceptVerified, TwoStageLedger.Keyed.State.journal_acknowledge, pending, Set.mem_sdiff,
      Set.mem_singleton_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨hmem, hne⟩, hnot⟩; exact ⟨hmem, fun h => h.elim (fun heq => hne (by cases heq; rfl)) hnot⟩
    · rintro ⟨hmem, hnot⟩; refine ⟨⟨hmem, fun heq => hnot (.inl ?_)⟩, fun h => hnot (.inr h)⟩
      cases row; cases first; simp_all

/-- Starting with a complete unique pending inventory, commit a subset of
its exact receipts and make no other sender changes. Processing the remaining
complete inventory with the same receipts then recovers the exact sender
state of an uninterrupted batch, regardless of the recovery hints. -/
public theorem replay_remaining (initial : Ledger) (inventory committed remaining : List Row)
    (hints : List Id)
    (complete : ∀ row, row ∈ inventory ↔ (row.id, row.binding) ∈ initial.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (subset : committed ⊆ inventory) (once : committed.Nodup)
    (current : ∀ row, row ∈ remaining ↔
      (row.id, row.binding) ∈ (committed.foldl accept initial).journal.pending)
    (dedup : (remaining.map Occurrence.id).Nodup) :
    let recovered := (prioritize hints remaining).foldl accept (committed.foldl accept initial)
    recovered = inventory.foldl accept initial ∧ recovered.journal.pending = ∅ := by
  have exactRows (r : Row) : r ∈ remaining ↔ r ∈ inventory ∧ r ∉ committed := by
    rw [current, pending_after_receipts, complete]
  have distinct : (committed ++ remaining).Nodup := by
    refine List.nodup_append.mpr ⟨once, List.Nodup.of_map _ dedup, ?_⟩
    rintro r member _ later rfl; exact ((exactRows _).mp later).2 member
  have order : inventory.Perm (committed ++ remaining) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ unique) distinct).mpr fun r => ?_
    rw [List.mem_append, exactRows]; have : r ∈ committed → r ∈ inventory := fun m => subset m; tauto
  have same := verified_batch_perm (fun r => some (receipt r)) initial unique order
  rw [List.foldl_append] at same; dsimp only
  rw [hint_order_preserves_journal _ _ _ dedup, ← same]
  refine ⟨rfl, Set.eq_empty_of_forall_notMem fun ⟨id, binding⟩ => ?_⟩
  have h := pending_after_receipts receipt initial inventory ⟨id, binding⟩
  rw [complete] at h; exact fun mem => (h.mp mem).2 (h.mp mem).1

end Recovery
end Refinement

export Hydra.Semantics.TwoStageLedger.Keyed
  (conflicting_receipts_are_order_sensitive replay_tests_iff same_journal_different_retry)

namespace Runtime

open Hydra.WP Std.WP

section Execution

variable {Id Destination Payload Receipt : Type}

local notation "Row" => Occurrence Id Destination Payload
local notation "Result" => Except IO.Error AttemptResult
local notation "Results" => List (Id × Result)
local notation "Ledger" => State Id Destination Payload Receipt

variable [DecidableEq Destination] [DecidableEq Payload]
  (store : Store Id Destination Payload Receipt)
  (receiver : Receiver Id Destination Payload Receipt)

/-- The attempts and results in execution order. Even an error on a row
threads the resulting IO state through the rest of the sweep. -/
public inductive Walk : World → List Row → Results → World → Prop where
  /-- Nothing remains to attempt. -/
  | nil {s} : Walk s [] [] s
  /-- Process the next occurrence, continuing after any returned error. -/
  | cons {s u t row rows result results}
      (first : (attempt store receiver row).toBaseIO s = ⟨result, u⟩)
      (rest : Walk u rows results t) :
      Walk s (row :: rows) ((row.id, result) :: results) t

section
set_option experimental.vcgen true

private theorem loop (s : World) (rows : List Row) (acc : Results) :
    ∃ results t, List.mapM.loop (one store receiver) rows acc s = ⟨acc.reverse ++ results, t⟩ ∧
      Walk store receiver s rows results t := by
  induction rows generalizing acc s with
  | nil => exact ⟨[], s, by rw [List.append_nil, List.mapM.loop]; exact BaseIO.pure_eq _ _, .nil⟩
  | cons row rows ih =>
    cases first : (attempt store receiver row).toBaseIO s with
    | mk result u =>
      obtain ⟨results, t, run, rest⟩ := ih u ((row.id, result) :: acc)
      have hone : one store receiver row s = ⟨(row.id, result), u⟩ := by
        apply Triple.BaseIO_of; unfold one; vcgen <;>
          (first | rw [EIO.toBaseIO_eq_ok.mpr ‹_›] at first | rw [EIO.toBaseIO_eq_error.mpr ‹_›] at first
           obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj first; rfl)
      refine ⟨_, _, ?_, .cons first rest⟩
      rw [List.mapM.loop]; apply Triple.BaseIO_of; vcgen <;>
        (rename_i r1 u1 h1 r2 u2 h2; rw [hone] at h1; obtain ⟨hpair, rfl⟩ := ST.Out.mk.inj h1
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; rw [run] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; simp)

end

variable {store receiver} {s t : World} {rows : List (Occurrence Id Destination Payload)}
  {results : List (Id × Except IO.Error AttemptResult)}

/-- The sweep's returned keys preserve exact order and multiplicity. -/
public theorem Walk.ids (walk : Walk store receiver s rows results t) :
    results.map Prod.fst = rows.map Occurrence.id := by
  induction walk with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Each covered row has an actual attempt and a corresponding result.
This includes failures of individual recipients. -/
public theorem Walk.attempted (walk : Walk store receiver s rows results t)
    (row : Row) (member : row ∈ rows) :
    ∃ u v result, (attempt store receiver row).toBaseIO u = ⟨result, v⟩ ∧ (row.id, result) ∈ results := by
  induction walk with
  | nil => cases member
  | cons first _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, _, _, first, .head _⟩
    · obtain ⟨_, _, _, step, found⟩ := ih later; exact ⟨_, _, _, step, .tail _ found⟩

variable [BEq Id] (store receiver) (hints : List Id)

/-- A failed inventory read returns the same error without running the loop.
On success every inventory row contributes one attempt in priority order. -/
public theorem reconcile_trace (s : World) :
    match store.pending s with
    | .error e u => reconcile store receiver hints s = ⟨.error e, u⟩
    | .ok inventory u => ∃ results t, reconcile store receiver hints s = ⟨.ok results, t⟩ ∧
        Walk store receiver u (prioritize hints inventory) results t := by
  unfold reconcile
  cases read : store.pending s with
  | error e u => exact (BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_error.mpr read)).trans (BaseIO.pure_eq _ _)
  | ok inventory u =>
    obtain ⟨out, v, run, walk⟩ := loop store receiver u (prioritize hints inventory) []
    have hrun : (List.mapM (one store receiver) (prioritize hints inventory)) u = ⟨out, v⟩ := by
      simpa [List.mapM] using run
    exact ⟨out, v, (BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr read)).trans
      ((BaseIO.bind_of_mk _ hrun).trans (BaseIO.pure_eq _ _)), walk⟩

omit [BEq Id] in
/-- A returned acknowledgement, including a refusal, required precisely
the current pending binding, delivery, successful verification and the
journal reply to that exact receipt. -/
public theorem acknowledgement_iff (row : Row) (reply : WriteResult) :
    attempt store receiver row s = .ok (.acknowledgement reply) t ↔
      ∃ a b c receipt, store.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        receiver.deliver row a = .ok (some receipt) b ∧
        receiver.verify row receipt b = .ok true c ∧
        store.acknowledge row receipt c = .ok reply t := by
  unfold attempt
  constructor
  · intro h
    obtain ⟨entry, a, hlook, h⟩ := EIO.bind_ok h
    cases entry with
    | none => cases (EIO.pure_ok h).1
    | some e =>
      dsimp only at h; split at h; · cases (EIO.pure_ok h).1
      rename_i same; obtain ⟨binding, prior⟩ := e
      have eq : binding = row.binding := of_not_not same; subst binding
      cases prior with
      | some _ => simp only [Option.isSome_some, ↓reduceIte] at h; cases (EIO.pure_ok h).1
      | none =>
        obtain ⟨receipt, b, hdel, h⟩ := EIO.bind_ok h
        cases receipt with
        | none => cases (EIO.pure_ok h).1
        | some rc =>
          obtain ⟨ver, c, hchk, h⟩ := EIO.bind_ok h
          cases ver with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases (EIO.pure_ok h).1
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨reply', t', hack, heq⟩ := EIO.bind_ok h
            obtain ⟨hrep, rfl⟩ := EIO.pure_ok heq; cases hrep
            exact ⟨a, b, c, rc, hlook, hdel, hchk, hack⟩
  · rintro ⟨a, b, c, receipt, found, sent, checked, ack⟩
    rw [EIO.bind_of_ok _ found]
    simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ sent]; dsimp only
    rw [EIO.bind_of_ok _ checked]; simp only [↓reduceIte]
    rw [EIO.bind_of_ok _ ack]; exact EIO.pure_eq _ _

variable {store receiver hints}

omit [BEq Id] in
/-- Recover the exact inventory occurrence and verified receipt behind
an acknowledgement result in a sweep, including the actual IO calls. -/
public theorem Walk.acknowledged (walk : Walk store receiver s rows results t)
    (id : Id) (reply : WriteResult) (member : (id, .ok (.acknowledgement reply)) ∈ results) :
    ∃ row ∈ rows, row.id = id ∧ ∃ u a b c v receipt,
      store.lookup row.id u = .ok (some ⟨row.binding, none⟩) a ∧
      receiver.deliver row a = .ok (some receipt) b ∧
      receiver.verify row receipt b = .ok true c ∧
      store.acknowledge row receipt c = .ok reply v := by
  induction walk with
  | nil => cases member
  | @cons x y _ row _ result _ first _ ih =>
    rcases List.mem_cons.mp member with current | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj current
      obtain ⟨a, b, c, receipt, calls⟩ := (acknowledgement_iff ..).mp (EIO.toBaseIO_eq_ok.mp first)
      exact ⟨row, .head _, rfl, x, a, b, c, y, receipt, calls⟩
    · obtain ⟨r, found, calls⟩ := ih rest; exact ⟨r, .tail _ found, calls⟩

/-- From a complete inventory with one occurrence per key, the returned
keys are exactly the pending keys, once each. Every pending occurrence
has a corresponding attempt on its immutable destination and payload. -/
public theorem complete_sweep {inventory : List Row} {u : World}
    (state : Ledger)
    (read : store.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ (row.id, row.binding) ∈ state.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩) :
    (results.map Prod.fst).Nodup ∧
      (∀ id, id ∈ results.map Prod.fst ↔ ∃ binding, state id = some ⟨binding, none⟩) ∧
      ∀ row : Row, (row.id, row.binding) ∈ state.journal.pending → ∃ x y result,
        (attempt store receiver row).toBaseIO x = ⟨result, y⟩ ∧ (row.id, result) ∈ results := by
  have trace := reconcile_trace store receiver hints s; rw [read] at trace
  obtain ⟨out, v, eq, walk⟩ := trace; cases eq.symm.trans run
  have perm : (results.map Prod.fst).Perm (inventory.map Occurrence.id) := by
    rw [walk.ids]; exact (prioritize_perm ..).map _
  refine ⟨perm.symm.nodup_iff.mp unique, fun id => ?_, fun row pending => ?_⟩
  · rw [perm.mem_iff, List.mem_map]
    exact ⟨fun ⟨⟨_, b⟩, m, e⟩ => ⟨b, e ▸ (TwoStageLedger.Keyed.State.mem_pending_iff ..).mp ((complete _).mp m)⟩,
      fun ⟨b, f⟩ => ⟨⟨id, b⟩, (complete _).mpr ((TwoStageLedger.Keyed.State.mem_pending_iff ..).mpr f), rfl⟩⟩
  · exact walk.attempted row ((prioritize_perm ..).mem_iff.mpr ((complete row).mpr pending))

section Preservation

variable [DecidableEq Id] [DecidableEq Receipt]
  {initial later : State Id Destination Payload Receipt} {id : Id}
  {binding : Binding Destination Payload} {receipt : Receipt}

omit [BEq Id] in
public theorem retained (steps : Relation.ReflTransGen Update initial later)
    (known : initial id = some ⟨binding, some receipt⟩) :
    later id = some ⟨binding, some receipt⟩ := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    cases step with
    | record row =>
      by_cases same : row.id = id
      · simp [TwoStageLedger.Keyed.State.record, same, ih]
      · unfold TwoStageLedger.Keyed.State.record
        split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, ih]
    | acknowledge row r =>
      by_cases same : row.id = id
      · simp only [TwoStageLedger.Keyed.State.acknowledge, same, ih]; split <;> exact ih
      · unfold TwoStageLedger.Keyed.State.acknowledge
        repeat split <;> try exact ih
        simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, ih]

/-- A committed receipt survives every modeled update even if the writer's
reply was lost. A replacement with a complete current inventory omits its
key regardless of hints. An exact acknowledgement would replay unchanged. -/
public theorem retained_receipt {inventory : List Row} {u : World} (row : Row)
    (known : initial row.id = some ⟨row.binding, some receipt⟩)
    (steps : Relation.ReflTransGen Update initial later)
    (read : store.pending s = .ok inventory u)
    (complete : ∀ r : Row, r ∈ inventory ↔ (r.id, r.binding) ∈ later.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩) :
    later row.id = some ⟨row.binding, some receipt⟩ ∧
      later.acknowledge row.id row.binding receipt = (.replayed, later) ∧
      row.id ∉ results.map Prod.fst := by
  have same := retained steps known
  refine ⟨same, TwoStageLedger.Keyed.State.acknowledge_replay later row.id row.binding receipt same,
    fun included => ?_⟩
  obtain ⟨_, found⟩ := ((complete_sweep later read complete unique run).2.1 row.id).mp included
  cases same.symm.trans found

end Preservation

section MonadLaws

/-- Effect signature for durable notification store and receiver operations. -/
public inductive NotifyOp (Id Destination Payload Receipt : Type) : Type → Type where
  | record (occ : Occurrence Id Destination Payload) : NotifyOp Id Destination Payload Receipt WriteResult
  | acknowledge (occ : Occurrence Id Destination Payload) (receipt : Receipt) :
      NotifyOp Id Destination Payload Receipt WriteResult
  | lookup (id : Id) :
      NotifyOp Id Destination Payload Receipt (Option (Entry Destination Payload Receipt))
  | pending : NotifyOp Id Destination Payload Receipt (List (Occurrence Id Destination Payload))
  | deliver (occ : Occurrence Id Destination Payload) :
      NotifyOp Id Destination Payload Receipt (Option Receipt)
  | verify (occ : Occurrence Id Destination Payload) (receipt : Receipt) :
      NotifyOp Id Destination Payload Receipt Bool

/-- Interpret `NotifyOp` into any monad `m` using a `StoreM` and `ReceiverM`. -/
@[expose] public def NotifyOp.interp {m : Type → Type _}
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt) :
    {ι : Type} → NotifyOp Id Destination Payload Receipt ι → m ι
  | _, .record occ => store.record occ
  | _, .acknowledge occ receipt => store.acknowledge occ receipt
  | _, .lookup id => store.lookup id
  | _, .pending => store.pending
  | _, .deliver occ => receiver.deliver occ
  | _, .verify occ receipt => receiver.verify occ receipt

/-- Canonical free-monad store lifting every operation into `FreeM (NotifyOp ...)`. -/
@[expose] public def freeStore (Id Destination Payload Receipt : Type) :
    StoreM (Cslib.FreeM (NotifyOp Id Destination Payload Receipt)) Id Destination Payload Receipt where
  record occ := Cslib.FreeM.lift (.record occ)
  acknowledge occ receipt := Cslib.FreeM.lift (.acknowledge occ receipt)
  lookup id := Cslib.FreeM.lift (.lookup id)
  pending := Cslib.FreeM.lift .pending

/-- Canonical free-monad receiver lifting every operation into `FreeM (NotifyOp ...)`. -/
@[expose] public def freeReceiver (Id Destination Payload Receipt : Type) :
    ReceiverM (Cslib.FreeM (NotifyOp Id Destination Payload Receipt)) Id Destination Payload Receipt where
  deliver occ := Cslib.FreeM.lift (.deliver occ)
  verify occ receipt := Cslib.FreeM.lift (.verify occ receipt)

/-- Free-monad syntax tree of `attemptM`. -/
@[expose] public def attemptFree (row : Row) :
    Cslib.FreeM (NotifyOp Id Destination Payload Receipt) AttemptResult :=
  attemptM (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) row

/-- Free-monad syntax tree of `reconcileM`. -/
@[expose] public def reconcileFree (hints : List Id) :
    Cslib.FreeM (NotifyOp Id Destination Payload Receipt) (List (Id × AttemptResult)) :=
  reconcileM (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) hints

omit [BEq Id] in
/-- Any monad homomorphism commutes with `attemptM`. -/
public theorem map_attemptM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) :
    f (attemptM store receiver row) =
      attemptM (store.map f) (receiver.map f) row := by
  simp only [attemptM, StoreM.map, ReceiverM.map, hf.map_bind]; congr 1; funext entry
  cases entry with
  | none => exact hf.map_pure _
  | some _ =>
    dsimp only; split; · exact hf.map_pure _
    split; · exact hf.map_pure _
    simp only [hf.map_bind]; congr 1; funext receipt
    cases receipt with
    | none => exact hf.map_pure _
    | some _ =>
      simp only [hf.map_bind]; congr 1; funext ok
      cases ok
      · exact hf.map_pure _
      · simp only [ite_true, hf.map_bind]; congr 1; funext _; exact hf.map_pure _

/-- Any monad homomorphism commutes with `reconcileM`. -/
public theorem map_reconcileM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    f (reconcileM store receiver hints) =
      reconcileM (store.map f) (receiver.map f) hints := by
  simp only [reconcileM, StoreM.map, hf.map_bind]; congr 1; funext _; rw [hf.map_listMapM]
  congr 1; funext row; simp only [Function.comp_apply, hf.map_map]; rw [map_attemptM f hf]; rfl

/-- Monad homomorphisms commuting with the error catcher commute with `sweepWithM`. -/
public theorem map_sweepWithM {m : Type → Type _} {m' : Type → Type _}
    {n : Type → Type _} {n' : Type → Type _} [Monad m] [Monad m'] [Monad n] [Monad n']
    {ε : Type}
    (f : ∀ {α}, m α → m' α) (hf : Cslib.IsMonadHom m m' f)
    (g : ∀ {α}, n α → n' α) (hg : Cslib.IsMonadHom n n' g)
    (catchErr : ∀ {α}, m α → n (Except ε α))
    (catchErr' : ∀ {α}, m' α → n' (Except ε α))
    (hcatch : ∀ {α} (x : m α), g (catchErr x) = catchErr' (f x))
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    g (sweepWithM catchErr store receiver hints) =
      sweepWithM catchErr' (store.map f) (receiver.map f) hints := by
  simp only [sweepWithM, StoreM.map, hg.map_bind, hcatch]; congr 1; funext inventory
  cases inventory with
  | error => exact hg.map_pure _
  | ok =>
    simp only [hg.map_bind, hg.map_pure]; congr 1; rw [hg.map_listMapM]
    congr 1; funext row; simp only [Function.comp_apply, hg.map_map, hcatch]
    rw [map_attemptM f hf]; rfl

omit [BEq Id] in
/-- Interpreting `attemptFree` into any lawful monad `m` equals `attemptM`. -/
public theorem liftM_attemptFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) :
    (attemptFree row).liftM (NotifyOp.interp store receiver) = attemptM store receiver row := by
  unfold attemptFree
  refine (map_attemptM (fun {α} x => x.liftM (NotifyOp.interp store receiver))
    (Cslib.FreeM.isMonadHom_liftM (NotifyOp.interp store receiver))
    (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) row).trans ?_
  congr 1 <;> simp [freeStore, freeReceiver, StoreM.map, ReceiverM.map, NotifyOp.interp]

/-- Interpreting `reconcileFree` into any lawful monad `m` equals `reconcileM`. -/
public theorem liftM_reconcileFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    (reconcileFree hints).liftM (NotifyOp.interp store receiver) = reconcileM store receiver hints := by
  unfold reconcileFree
  refine (map_reconcileM (fun {α} x => x.liftM (NotifyOp.interp store receiver))
    (Cslib.FreeM.isMonadHom_liftM (NotifyOp.interp store receiver))
    (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) hints).trans ?_
  congr 1 <;> simp [freeStore, freeReceiver, StoreM.map, ReceiverM.map, NotifyOp.interp]

omit [BEq Id] in
/-- Universal property of `attemptFree`: any interpreter extending `NotifyOp.interp` agrees with `attemptM`. -/
public theorem attemptFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row)
    {interp : Cslib.FreeM (NotifyOp Id Destination Payload Receipt) AttemptResult → m AttemptResult}
    (h : Cslib.FreeM.Interprets (NotifyOp.interp store receiver) interp) :
    interp (attemptFree row) = attemptM store receiver row := by
  rw [h.eq]; exact liftM_attemptFree store receiver row

/-- Universal property of `reconcileFree`: any interpreter extending `NotifyOp.interp` agrees with `reconcileM`. -/
public theorem reconcileFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id)
    {interp : Cslib.FreeM (NotifyOp Id Destination Payload Receipt) (List (Id × AttemptResult)) →
      m (List (Id × AttemptResult))}
    (h : Cslib.FreeM.Interprets (NotifyOp.interp store receiver) interp) :
    interp (reconcileFree hints) = reconcileM store receiver hints := by
  rw [h.eq]; exact liftM_reconcileFree store receiver hints

section
omit [BEq Id] [DecidableEq Destination] [DecidableEq Payload]

/-- `EIO.toBaseIO` is a monad homomorphism from `EIO ε` to `ExceptT ε BaseIO`. -/
public theorem isMonadHom_toBaseIO (ε : Type) :
    Cslib.IsMonadHom (EIO ε) (ExceptT ε BaseIO)
      (fun {α} (x : EIO ε α) => (x.toBaseIO : ExceptT ε BaseIO α)) := by
  refine Cslib.IsMonadHom.mk' (fun a => funext fun s => ?_) (fun x y => ?_)
  · change (EIO.toBaseIO (pure a) : BaseIO _) s = (pure (f := BaseIO) (Except.ok a)) s
    rw [EIO.toBaseIO_eq, EIO.pure_eq, BaseIO.pure_eq]
  · change (EIO.toBaseIO (x >>= y) : BaseIO _) =
        ((x.toBaseIO : BaseIO _) >>= ExceptT.bindCont (fun a => (y a).toBaseIO))
    funext s
    cases hx : x s with
    | error e s' =>
      rw [EIO.toBaseIO_eq, EIO.bind_of_error _ hx]
      exact ((BaseIO.bind_of_mk (ExceptT.bindCont _) (EIO.toBaseIO_eq_error.mpr hx)).trans
        (BaseIO.pure_eq _ _)).symm
    | ok a s' =>
      rw [EIO.toBaseIO_eq, EIO.bind_of_ok _ hx]
      cases hy : (y a) s' with
      | error e t => exact ((BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr hx)).trans (EIO.toBaseIO_eq_error.mpr hy)).symm
      | ok b t => exact ((BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr hx)).trans (EIO.toBaseIO_eq_ok.mpr hy)).symm

end

/-- When `store.pending` succeeds, `reconcile` partitions the inventory into the hinted
prefix followed by the unhinted suffix via `List.mapM_append`. -/
public theorem reconcile_partition {store : Store Id Destination Payload Receipt}
    {receiver : Receiver Id Destination Payload Receipt}
    {hints : List Id} {s u : World} {inventory : List Row}
    (read : store.pending s = .ok inventory u) :
    reconcile store receiver hints s =
      (do
        let hinted ← (inventory.filter fun occ : Row => hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store receiver)
        let rest ← (inventory.filter fun occ : Row => !hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store receiver)
        pure (Except.ok (hinted ++ rest)) : BaseIO _) u := by
  unfold reconcile
  rw [BaseIO.bind_of_mk _ (EIO.toBaseIO_eq_ok.mpr read)]
  unfold prioritize
  change ((List.filter (fun occ : Row => hints.contains occ.id) inventory ++
      List.filter (fun occ : Row => !hints.contains occ.id) inventory).mapM
    (oneWithM EIO.toBaseIO store receiver) >>= fun xs => pure (Except.ok xs) : BaseIO _) u = _
  rw [List.mapM_append]; simp only [bind_assoc, pure_bind]

omit [BEq Id] in
/-- Folding `attemptFree` into any target algebra yields the exact six-branch decision tree. -/
public theorem foldFreeM_attemptFree {β : Type}
    (onValue : AttemptResult → β)
    (onEffect : {ι : Type} → NotifyOp Id Destination Payload Receipt ι → (ι → β) → β)
    (row : Row) :
    Cslib.FreeM.foldFreeM onValue onEffect (attemptFree row) =
      onEffect (.lookup row.id) (fun
        | none => onValue .staleObservation
        | some entry =>
          if entry.binding ≠ row.binding then onValue .staleObservation
          else if entry.receipt.isSome then onValue .alreadyAcknowledged
          else onEffect (.deliver row) (fun
            | none => onValue .noReceipt
            | some receipt => onEffect (.verify row receipt) (fun
              | false => onValue .rejectedReceipt
              | true => onEffect (.acknowledge row receipt) (fun reply =>
                onValue (.acknowledgement reply))))) := by
  simp only [attemptFree, attemptM, freeStore, freeReceiver, Cslib.FreeM.foldFreeM_lift_bind']
  congr 1; funext entry
  cases entry with
  | none => rfl
  | some _ =>
    dsimp only; split; · rfl
    split; · rfl
    simp only [Cslib.FreeM.foldFreeM_lift_bind']; congr 1; funext receipt
    cases receipt with
    | none => rfl
    | some _ => simp only [Cslib.FreeM.foldFreeM_lift_bind']; congr 1; funext ok; cases ok <;> rfl

end MonadLaws
end Execution

section Observation

variable {Id Destination Payload View : Type} [BEq Id]
local notation "Row" => Occurrence Id Destination Payload

section Order
variable [LawfulBEq Id]

private theorem priority_swap (pre tail : List Row) (x y : Row)
    (unique : ((pre ++ y :: x :: tail).map Occurrence.id).Nodup) :
    prioritize (x.id :: pre.map Occurrence.id) (pre ++ y :: x :: tail) = pre ++ x :: y :: tail := by
  rw [List.map_append, List.nodup_append] at unique
  obtain ⟨_, rest, separated⟩ := unique
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at rest
  let hinted := fun r : Row => (x.id :: pre.map Occurrence.id).contains r.id
  have before (r : Row) (member : r ∈ pre) : hinted r = true :=
    List.contains_iff_mem.mpr (.tail _ (List.mem_map_of_mem member))
  have after (r : Row) (member : r ∈ tail) : hinted r = false := by
    have inTail : r.id ∈ tail.map Occurrence.id := List.mem_map_of_mem member
    have notBefore : r.id ∉ pre.map Occurrence.id := fun h => separated _ h _ (by simp [inTail]) rfl
    have ne : r.id ≠ x.id := fun h => rest.2.1 (h ▸ inTail)
    simp [hinted, ne, notBefore]
  have noY : y.id ∉ pre.map Occurrence.id := fun h => separated _ h _ (by simp) rfl
  have yFalse : hinted y = false := by simp [hinted, rest.1.1, noY]
  have xTrue : hinted x = true := by simp [hinted]
  change (pre ++ y :: x :: tail).filter hinted ++ (pre ++ y :: x :: tail).filter (fun r => !hinted r) = _
  have allPre : pre.filter hinted = pre := List.filter_eq_self.mpr before
  have noPre : pre.filter (fun r => !hinted r) = [] := List.filter_eq_nil_iff.mpr (fun r h => by simp [before r h])
  have noTail : tail.filter hinted = [] := List.filter_eq_nil_iff.mpr (fun r h => by simp [after r h])
  have allTail : tail.filter (fun r => !hinted r) = tail := List.filter_eq_self.mpr (fun r h => by simp [after r h])
  simp [List.filter_append, allPre, noPre, noTail, allTail, yFalse, xTrue]

private theorem invariant_after_prefix (view : List Row → View) (inventory : List Row)
    (unique : (inventory.map Occurrence.id).Nodup)
    (stable : ∀ rows, inventory.Perm rows → ∀ hints, view (prioritize hints rows) = view rows)
    {a b : List Row} (order : a.Perm b) (pre : List Row) (scope : inventory.Perm (pre ++ a)) :
    view (pre ++ a) = view (pre ++ b) := by
  induction order generalizing pre with
  | nil => rfl
  | cons x _ ih => simpa using ih (pre ++ [x]) (by simpa using scope)
  | swap x y tail =>
    rw [← priority_swap pre tail x y ((scope.map Occurrence.id).nodup_iff.mp unique), stable _ scope]
  | trans h _ ih₁ ih₂ => exact (ih₁ pre scope).trans (ih₂ pre (scope.trans (h.append_left pre)))

/-- For unique keys, invariance under hints at *every* ordering of the
same rows is equivalent to invariance under reordering. A single partition
of one fixed input need not realize every permutation. -/
public theorem hint_invariant_iff (view : List Row → View) (inventory : List Row)
    (unique : (inventory.map Occurrence.id).Nodup) :
    (∀ rows, inventory.Perm rows → ∀ hints, view (prioritize hints rows) = view rows) ↔
    (∀ rows, inventory.Perm rows → view rows = view inventory) :=
  ⟨fun rowsStable rows order => by simpa using (invariant_after_prefix view inventory unique rowsStable order [] (by simp)).symm,
   fun invariant rows order hints => (invariant _ (order.trans (prioritize_perm hints rows).symm)).trans (invariant rows order).symm⟩

end Order

local notation "Result" => Except IO.Error AttemptResult
variable {Receipt Report : Type} [DecidableEq Destination] [DecidableEq Payload]
  {store : Store Id Destination Payload Receipt} {receiver : Receiver Id Destination Payload Receipt}
  {s t u : World} {rows : List (Occurrence Id Destination Payload)} {results : List (Id × Result)}

omit [BEq Id] in
private theorem Walk.reports (walk : Walk store receiver s rows results t)
    (publish : Id × Result → Report) (report : Row → Report)
    (fixed : ∀ row ∈ rows, ∀ result, (row.id, result) ∈ results → publish (row.id, result) = report row) :
    results.map publish = rows.map report := by
  induction walk with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, List.map_cons, fixed _ (.head _) _ (.head _)]
    exact congrArg (_ :: ·) (ih fun row mem result found => fixed row (.tail _ mem) result (.tail _ found))

/-- A returned sweep has the reference client observation when it reads
the same scoped inventory in any order, each reported result projects to
the fixed report for that occurrence, and priority changes preserve the
client view. Two sweeps may use different stores, routes and hints if they
meet these premises for the same reference inventory, reports and client.
The projection can include errors. Receipt agreement alone does not fix it. -/
public theorem returned_observation [LawfulBEq Id] (inventory : List Row) (hints : List Id)
    (unique : (inventory.map Occurrence.id).Nodup)
    (order : inventory.Perm rows)
    (read : store.pending s = .ok rows u)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩)
    (publish : Id × Result → Report) (report : Row → Report)
    (fixed : ∀ row ∈ rows, ∀ result, (row.id, result) ∈ results → publish (row.id, result) = report row)
    (client : List Report → View)
    (stable : ∀ batch, inventory.Perm batch → ∀ priority,
      client ((prioritize priority batch).map report) = client (batch.map report)) :
    client (results.map publish) = client (inventory.map report) := by
  have trace := reconcile_trace store receiver hints s; rw [read] at trace
  obtain ⟨out, v, eq, walk⟩ := trace; cases eq.symm.trans run
  have perm := prioritize_perm hints rows
  rw [walk.reports publish report (fun row mem => fixed row (perm.mem_iff.mp mem))]
  exact (hint_invariant_iff (fun batch => client (batch.map report)) inventory unique).mp
    stable _ (order.trans perm.symm)

/-- Even with identical pending bindings, no accepted receipts and the same
report at each key, a client reading the first key can distinguish a lost
wake-up from a repeated wake-up for the second key. -/
public theorem ordered_results_distinguish :
    ∃ (sender : Store Bool Unit Unit Unit) (receiver : Receiver Bool Unit Unit Unit), ∀ s : World,
      sender.pending s = .ok [⟨false, (), ()⟩, ⟨true, (), ()⟩] s ∧
      (∀ i, sender.lookup i s = .ok (some ⟨⟨(), ()⟩, none⟩) s) ∧
      reconcile sender receiver [] s = ⟨.ok [(false, .ok .noReceipt), (true, .ok .noReceipt)], s⟩ ∧
      reconcile sender receiver [true, true] s = ⟨.ok [(true, .ok .noReceipt), (false, .ok .noReceipt)], s⟩ := by
  let row0 : Occurrence Bool Unit Unit := ⟨false, (), ()⟩
  let row1 : Occurrence Bool Unit Unit := ⟨true, (), ()⟩
  let sender : Store Bool Unit Unit Unit :=
    ⟨fun _ => pure .replayed, fun _ _ => throw (IO.userError "unavailable"),
      fun _ => pure (some ⟨⟨(), ()⟩, none⟩), pure [row0, row1]⟩
  let receiver : Receiver Bool Unit Unit Unit := ⟨fun _ => pure none, fun _ _ => pure false⟩
  refine ⟨sender, receiver, fun s => ?_⟩
  have hpend : sender.pending s = .ok [row0, row1] s := by
    set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  have hlook (i : Bool) : sender.lookup i s = .ok (some ⟨⟨(), ()⟩, none⟩) s := by
    set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  have hatt (r : Occurrence Bool Unit Unit) : (attempt sender receiver r).toBaseIO s = ⟨.ok .noReceipt, s⟩ := by
    rw [EIO.toBaseIO_eq_ok]; set_option experimental.vcgen true in
    apply Triple.ok_of; unfold attempt receiver; vcgen <;> simp_all
  have run (hints : List Bool) (a b : Occurrence Bool Unit Unit) (hp : prioritize hints [row0, row1] = [a, b]) :
      reconcile sender receiver hints s = ⟨.ok [(a.id, .ok .noReceipt), (b.id, .ok .noReceipt)], s⟩ := by
    have hwalk := Runtime.reconcile_trace sender receiver hints s
    rw [hpend] at hwalk; dsimp only at hwalk; rw [hp] at hwalk
    obtain ⟨_, _, hrec, walk⟩ := hwalk
    cases walk with | cons first rest =>
      rw [hatt] at first; cases first
      cases rest with | cons second tail => rw [hatt] at second; cases second; cases tail; exact hrec
  exact ⟨hpend, hlook, run [] row0 row1 rfl, run [true, true] row1 row0 rfl⟩

end Observation

end Runtime

end Hydra.Controller.Notifications