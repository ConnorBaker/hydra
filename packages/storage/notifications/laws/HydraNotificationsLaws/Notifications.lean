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

section Recovery

local notation "Row" => Occurrence Id Destination Payload
local notation "Ledger" => State Id Destination Payload Receipt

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

section
omit [BEq Id] [DecidableEq Destination] [DecidableEq Payload]

end

end MonadLaws
end Execution

section Observation

variable {Id Destination Payload View : Type} [BEq Id]
local notation "Row" => Occurrence Id Destination Payload

section Order
variable [LawfulBEq Id]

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

end Observation

end Runtime

end Hydra.Controller.Notifications