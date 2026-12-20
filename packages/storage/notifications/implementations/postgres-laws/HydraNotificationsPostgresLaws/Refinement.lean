module

public import HydraNotificationsPostgres.Refinement
public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsJson.Recovery
public import HydraFoundationProof.WP
import all HydraNotificationsPostgres.Postgres
import all HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import all HydraNotificationsJson.Recovery
import all HydraSqlApi.Batch
import all HydraNotificationsPostgres.Refinement
public import HydraNotificationsJsonLaws.Recovery

namespace Hydra.Controller.Notifications.Postgres

open JournalJson

open Lean (ToJson FromJson)
open Hydra.WP Std.WP Hydra.Semantics

section
set_option experimental.vcgen true

/-- The guard applies even to a handle that has already passed its startup probe. -/
public theorem resume_pinned {service : Hydra.Sql.Postgres.Service} {pin : String}
    {history : History} {s t : World} (opened : resume service pin s = .ok history t) :
    Pinned history service pin := by
  unfold resume at opened
  by_cases valid : (pin.length == 64 && (Sql.decodeBlob pin).isSome) = true
  · rw [ite_eq_left valid] at opened
    apply Triple.of_ok opened
    vcgen
    subst_vars
    exact ⟨rfl, fun _ => rfl⟩
  · rw [ite_eq_right valid] at opened
    exfalso; apply Triple.of_ok opened; vcgen

end

/-- No intervening commit can change the target of the conditional write. -/
public theorem Locked.stable {hash : String → Int} {key : String} {snapshot before : Raw}
    (lock : Locked hash key snapshot before) : snapshot key = before key := by
  induction lock with
  | start => rfl
  | peer _ other _ ih =>
    have diff : key ≠ _ := fun eq => other (congrArg _ eq.symm)
    simp [TwoStageLedger.Keyed.updateEntry, diff, ih]

/-- The post-lock READ COMMITTED snapshot suffices for both the exact
reply and the resulting table. The earlier lineage check has no such role. -/
public theorem Mutation.refines (op : Mutation) {hash : String → Int} {snapshot before : Raw}
    (lock : Locked hash op.row.id snapshot before) :
    op.answer snapshot = tag (op.change before).1 ∧
      op.commit snapshot before = (op.change before).2 := by
  have stable := lock.stable
  obtain ⟨row, evidence⟩ := op
  dsimp only at stable
  cases found : before row.id with
  | none =>
    cases evidence <;>
      simp [answer, fallback, commit, written, change, stable, found,
        TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases evidence <;> cases prior <;>
        simp [answer, fallback, commit, written, change, stable, found,
          TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, tag]
      split <;> simp_all
    · cases evidence <;>
        simp [answer, fallback, commit, written, change, stable, found,
          TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge,
          same, tag]

/-- With a stale snapshot an INSERT can lose the uniqueness race
(no RETURNING row) while its fallback still sees no winner. The resulting
unknown reply is impossible for the corresponding committed record. -/
public theorem stale_snapshot (row : RawRow) (snapshot before : Raw)
    (stale : snapshot row.id = none) (winner : before row.id = some ⟨row.binding, none⟩) :
    (Mutation.mk row none).written before = none ∧
    fallback ⟨row, none⟩ snapshot = "unknown" ∧
    (before.record row.id row.binding).1 = .replayed ∧
    ∀ hash, ¬Locked hash row.id snapshot before := by
  refine ⟨by simp [Mutation.written, winner], by simp [fallback, stale],
    by simp [TwoStageLedger.Keyed.State.record, winner], ?_⟩
  intro hash held
  have same := held.stable
  simp [stale, winner] at same

/-- The raw result remains fixed even if the client loses the reply. -/
public theorem Committed.effect {op : Mutation} {before after : Raw} {answer : String}
    (done : Committed op before after answer) :
    answer = tag (op.change before).1 ∧ after = (op.change before).2 := by
  obtain ⟨snapshot, _, lock, rfl, rfl⟩ := done.transaction
  exact op.refines lock

/-- Lifting the committed effect to its own encoded scope preserves all
other scopes. The physical writer must implement this single-scope update. -/
public theorem Committed.scoped {op : Mutation} {scope : String} {table : String → Raw}
    {after : Raw} {answer : String}
    (done : Committed op (table (encodeScope scope)) after answer) (other : String)
    (different : encodeScope other ≠ encodeScope scope) :
    Function.update table (encodeScope scope) after (encodeScope other) = table (encodeScope other) ∧
    Function.update table (encodeScope scope) after (encodeScope scope) =
      (op.change (table (encodeScope scope))).2 :=
  ⟨Function.update_of_ne different _ _, (Function.update_self ..).trans done.effect.2⟩

section
set_option experimental.vcgen true

private theorem pure_bind_io {α β : Type} (x : α) (f : α → IO β) :
    (pure x >>= f) = f x := pure_bind x f

private theorem literal_ok {α : Type} [DecidableEq α] [ToJson α] [FromJson α]
    (valid : Canonical α) (value : α) : literal value = pure (blob (encode value)) := by
  simp [literal, valid value invalid, blob]

private theorem write_ok {history : History} {statement : String} {s t : World}
    {reply : WriteResult} (run : history.run statement s = .ok (tag reply) t) :
    write history statement s = .ok reply t := by
  unfold write
  rw [EIO.bind_of_ok _ run]
  apply Triple.ok_of
  cases reply <;> vcgen <;> simp_all [tag]

private theorem write_error {history : History} {statement : String} {s t : World}
    {error : IO.Error} (run : history.run statement s = .error error t) :
    write history statement s = .error error t := by
  unfold write
  rw [EIO.bind_of_error _ run]

end

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- A committed mutation and the corresponding guarded client success. -/
public def Returned (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (s t : World) : Prop :=
  ∃ answer, Committed op raw after answer ∧
    history.run (op.sql scope) s = .ok answer t

/-- A committed mutation with a failed client observation. -/
public def Lost (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (error : IO.Error) (s t : World) : Prop :=
  ∃ answer, Committed op raw after answer ∧
    history.run (op.sql scope) s = .error error t

/-- Successful INSERT transaction, including an occupied slot. -/
public structure Record (history : History) (scope : String) (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (s t : World) : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, none⟩ s t

/-- Successful conditional receipt transaction, including refusal. -/
public structure Acknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (s t : World)
    : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, some (encode receipt)⟩ s t

/-- The INSERT transaction committed but the client failed. -/
public structure LostRecord (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (error : IO.Error) (s t : World)
    : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, none⟩ error s t

/-- The UPDATE transaction committed but the client failed. -/
public structure LostAcknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (error : IO.Error) (s t : World)
    : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, some (encode receipt)⟩ error s t

/-- The matching guarded call returned this raw text. -/
public def Read (history : History) (statement answer : String) (s t : World) : Prop :=
  history.run statement s = .ok answer t

/-- Raw scalar SELECT on the current statement snapshot. -/
public structure Lookup (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (id : I) (s t : World) : Prop extends Journal raw state where
  run : ∃ answer, LookupAnswer (raw (encode id)) answer ∧
    Read history (readKey scope (encode id)) answer s t

/-- Raw count and rows from one statement snapshot. -/
public structure Pending (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (s t : World) : Prop extends Journal raw state where
  run : ∃ (table : String → Raw) (rows : TableRows) (lines : List String) (answer : String),
    raw = table (encodeScope scope) ∧
    (∀ scope key entry, ((scope, key), entry) ∈ rows ↔ table scope key = some entry) ∧
    (rows.map Prod.fst).Nodup ∧
    Read history (readScope scope) answer s t ∧
    answer.splitOn "\n" = toString lines.length :: lines ∧
    List.Forall₂ (fun r (line : String) => line.splitOn ":" =
      [r.id, r.binding.destination, r.binding.payload]) (selected (scopedEntries rows scope)) lines

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {history : History} {scope : String} {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {id : I} {s t : World} {error : IO.Error}

private theorem record_sql (journal : Journal raw state) (history : History) (scope : String)
    (row : Occurrence I D P) :
    (history.store scope : Store I D P R).record row =
      write history (Mutation.sql ⟨encodeRow row, none⟩ scope) := by
  simp only [History.store, literal_ok journal.key, literal_ok journal.destination,
    literal_ok journal.payload, pure_bind_io]
  rfl

private theorem acknowledge_sql (journal : Journal raw state) (history : History) (scope : String)
    (row : Occurrence I D P) (receipt : R) :
    (history.store scope : Store I D P R).acknowledge row receipt =
      write history (Mutation.sql ⟨encodeRow row, some (encode receipt)⟩ scope) := by
  simp only [History.store, literal_ok journal.key, literal_ok journal.destination,
    literal_ok journal.payload, literal_ok journal.evidence, pure_bind_io]
  rfl

/-- Successful guarded SELECT decodes the exact retained binding and receipt. -/
public theorem Lookup.result (h : Lookup history scope raw state id s t) :
    (history.store scope : Store I D P R).lookup id s = .ok (state id) t := by
  obtain ⟨answer, frame, run⟩ := h.run
  simp only [History.store, literal_ok h.key, pure_bind_io]
  erw [EIO.bind_of_ok _ run, h.represents.lookup h.destination h.payload h.evidence id invalid frame]
  set_option experimental.vcgen true in
  apply Triple.ok_of; vcgen

/-- Complete inventory from the single SELECT, with no duplicate identity. -/
public theorem Pending.inventory (h : Pending history scope raw state s t) :
    ∃ rows, (history.store scope : Store I D P R).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧
      (rows.map Occurrence.id).Nodup := by
  obtain ⟨_, _, _, answer, rfl, scan, primary, run, count, fields⟩ := h.run
  obtain ⟨entries, keys⟩ := scopedEntries_scan scope scan primary
  have frame := PendingAnswer.of_table entries keys count fields
  obtain ⟨rows, decoded, complete, unique⟩ :=
    h.represents.pending h.key h.destination h.payload invalid frame
  refine ⟨rows, ?_, complete, unique⟩
  simp only [History.store]
  erw [EIO.bind_of_ok _ run, decoded]
  set_option experimental.vcgen true in
  apply Triple.ok_of; vcgen

section

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- The commit table is determined by the raw INSERT rule. -/
public theorem Record.effect (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- A reply loss does not undo an independently established INSERT commit. -/
public theorem LostRecord.effect (h : LostRecord history scope raw after state row error s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- A committed UPDATE retains every prior receipt. -/
public theorem Acknowledge.effect (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- The post-state of an independently established UPDATE commit also
determines retry behavior when the first client saw an error. -/
public theorem LostAcknowledge.effect
    (h : LostAcknowledge history scope raw after state row receipt error s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

end

/-- Typed result of the production INSERT operation. -/
public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row.id row.binding).1 t := by
  obtain ⟨answer, done, run⟩ := h.run
  rw [record_sql h.toJournal, ← (h.represents.record h.key h.destination h.payload row).1]
  rw [done.effect.1] at run
  exact write_ok run

/-- Typed result of the production conditional UPDATE operation. -/
public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s =
      .ok (state.acknowledge row.id row.binding receipt).1 t := by
  obtain ⟨answer, done, run⟩ := h.run
  rw [acknowledge_sql h.toJournal,
    ← (h.represents.acknowledge h.key h.destination h.payload h.evidence row receipt).1]
  rw [done.effect.1] at run
  exact write_ok run

/-- A client failure after INSERT propagates to the publisher. -/
public theorem LostRecord.result (h : LostRecord history scope raw after state row error s t) :
    (history.store scope : Store I D P R).record row s = .error error t := by
  obtain ⟨_, _, run⟩ := h.run
  rw [record_sql h.toJournal]
  exact write_error run

/-- A client failure after UPDATE propagates to the caller. -/
public theorem LostAcknowledge.result
    (h : LostAcknowledge history scope raw after state row receipt error s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error error t := by
  obtain ⟨_, _, run⟩ := h.run
  rw [acknowledge_sql h.toJournal]
  exact write_error run

section

omit [DecidableEq R] in
/-- The typed ledger represents this exact raw post-state. -/
public theorem Record.committed (h : Record history scope raw after state row s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect.symm ▸ (h.represents.record h.key h.destination h.payload row).2

omit [DecidableEq R] in
/-- Retain an unobserved INSERT commit as the next starting state. -/
public theorem LostRecord.committed (h : LostRecord history scope raw after state row error s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect.symm ▸ (h.represents.record h.key h.destination h.payload row).2

end

/-- The typed ledger carries the first exact receipt across this commit. -/
public theorem Acknowledge.committed (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect.symm ▸ (h.represents.acknowledge h.key h.destination h.payload h.evidence row receipt).2

/-- Retain an unobserved UPDATE commit as the next starting state. -/
public theorem LostAcknowledge.committed
    (h : LostAcknowledge history scope raw after state row receipt error s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect.symm ▸ (h.represents.acknowledge h.key h.destination h.payload h.evidence row receipt).2

/-- The database aborted this transaction. Equality concerns the cuts
immediately bracketing its own effect. Peer commits have separate cuts.
An error alone establishes neither abortion nor commitment. -/
public def Aborted (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (error : IO.Error) (s t : World) : Prop :=
  after = raw ∧ history.run (op.sql scope) s = .error error t

/-- An aborted INSERT leaves the occurrence state unchanged. -/
public theorem record_aborted (journal : Journal raw state)
    (abort : Aborted history scope raw after ⟨encodeRow row, none⟩ error s t) :
    (history.store scope : Store I D P R).record row s = .error error t ∧
      Represents after state := by
  rw [record_sql journal]
  exact ⟨write_error abort.2, abort.1.symm ▸ journal.represents⟩

/-- An aborted UPDATE cannot settle a pending obligation. -/
public theorem acknowledge_aborted (journal : Journal raw state)
    (abort : Aborted history scope raw after ⟨encodeRow row, some (encode receipt)⟩ error s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error error t ∧
      Represents after state := by
  rw [acknowledge_sql journal]
  exact ⟨write_error abort.2, abort.1.symm ▸ journal.represents⟩

/-- After the first receipt committed without a reply, a replacement
starting at the retained table can only replay that receipt or refuse a
different one. The first receipt is still present in either case. -/
public theorem LostAcknowledge.retry
    (lost : LostAcknowledge history scope raw after state row receipt error s t)
    (pending : state row.id = some ⟨row.binding, none⟩)
    {replacement : History} {next : State I D P R} {final : Raw} {offer : R} {u v : World}
    (retry : Acknowledge replacement scope after final next row offer u v) :
    (replacement.store scope : Store I D P R).acknowledge row offer u =
      .ok (if receipt = offer then .replayed else .conflict) v ∧
      next row.id = some ⟨row.binding, some receipt⟩ ∧ Represents final next := by
  have eq := retry.represents.unique lost.committed lost.destination lost.payload lost.evidence
  have retained : next row.id = some ⟨row.binding, some receipt⟩ := by
    simp [eq, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, pending]
  have result := retry.result
  have kept := retry.committed
  simp [TwoStageLedger.Keyed.State.acknowledge, retained] at result kept
  exact ⟨result, retained, kept⟩

end Hydra.Controller.Notifications.Postgres
