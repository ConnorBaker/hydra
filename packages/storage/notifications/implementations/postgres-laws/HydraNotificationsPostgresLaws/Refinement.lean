module

public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsJson.Recovery
public import HydraFoundationProof.WP
public import HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsPostgres.Postgres
import all HydraNotifications.Notifications
import all HydraNotificationsLaws.Notifications
import all HydraNotificationsJson.Recovery
import all HydraSqlApi.Batch

namespace Hydra.Controller.Notifications.Postgres

open Lean (ToJson FromJson)
open JournalJson Hydra.WP Std.WP Hydra.Semantics

/-- No intervening commit can change the target of the conditional write. -/
public theorem Locked.stable {hash : String → Int} {key : String} {snapshot before : Raw}
    (lock : Locked hash key snapshot before) : snapshot key = before key := by
  induction lock with
  | start => rfl
  | peer _ other _ ih =>
    have diff : key ≠ _ := fun eq => other (congrArg _ eq.symm)
    simp [TwoStageLedger.Keyed.updateEntry, diff, ih]

/-- The post-lock READ COMMITTED snapshot suffices for both reply and table. -/
public theorem Mutation.refines (op : Mutation) {hash : String → Int} {snapshot before : Raw}
    (lock : Locked hash op.row.id snapshot before) :
    op.answer snapshot = tag (op.change before).1 ∧ op.commit snapshot before = (op.change before).2 := by
  have stable := lock.stable; obtain ⟨row, evidence⟩ := op; dsimp only at stable
  cases found : before row.id with
  | none => cases evidence <;> simp [answer, fallback, commit, written, change, stable, found,
      TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases evidence <;> cases prior <;> simp [answer, fallback, commit, written, change, stable, found,
        TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, tag]
      split <;> simp_all
    · cases evidence <;> simp [answer, fallback, commit, written, change, stable, found,
        TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, same, tag]

/-- With a stale snapshot an INSERT can lose the uniqueness race and return unknown. -/
public theorem stale_snapshot (row : RawRow) (snapshot before : Raw)
    (stale : snapshot row.id = none) (winner : before row.id = some ⟨row.binding, none⟩) :
    (Mutation.mk row none).written before = none ∧ fallback ⟨row, none⟩ snapshot = "unknown" ∧
    (before.record row.id row.binding).1 = .replayed ∧ ∀ hash, ¬Locked hash row.id snapshot before :=
  ⟨by simp [Mutation.written, winner], by simp [fallback, stale],
   by simp [TwoStageLedger.Keyed.State.record, winner],
   fun _ held => by have same := held.stable; simp [stale, winner] at same⟩

/-- The raw result remains fixed even if the client loses the reply. -/
public theorem Committed.effect {op : Mutation} {before after : Raw} {answer : String}
    (done : Committed op before after answer) :
    answer = tag (op.change before).1 ∧ after = (op.change before).2 :=
  let ⟨_, _, lock, h1, h2⟩ := done.transaction; h1 ▸ h2 ▸ op.refines lock

/-- Lifting the committed effect to its own encoded scope preserves all other scopes. -/
public theorem Committed.scoped {op : Mutation} {scope : String} {table : String → Raw}
    {after : Raw} {answer : String}
    (done : Committed op (table (encodeScope scope)) after answer) (other : String)
    (different : encodeScope other ≠ encodeScope scope) :
    Function.update table (encodeScope scope) after (encodeScope other) = table (encodeScope other) ∧
    Function.update table (encodeScope scope) after (encodeScope scope) =
      (op.change (table (encodeScope scope))).2 :=
  ⟨Function.update_of_ne different _ _, (Function.update_self ..).trans done.effect.2⟩

private theorem literal_ok {α : Type} [DecidableEq α] [ToJson α] [FromJson α]
    (valid : Canonical α) (value : α) : literal value = pure (blob (encode value)) := by
  simp [literal, valid value invalid, blob]

private theorem decodeWriteResult_eq : decodeWriteResult = RawSql.decodeTag invalid :=
  RawSql.decodeTag_eq (fun a => by unfold decodeWriteResult; rfl)

private theorem tag_eq_encodeTag (r : WriteResult) : tag r = RawSql.encodeTag r := by
  cases r <;> rfl

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

private theorem toJournalSpec {raw : Raw} {state : State I D P R} (j : Journal raw state) :
    RawSql.JournalSpec raw state :=
  ⟨j.represents, j.key, j.destination, j.payload, j.evidence⟩

public def Returned (history : History) (scope : String) (raw after : Raw) (op : Mutation) (s t : World) : Prop :=
  ∃ answer, Committed op raw after answer ∧ history.run (op.sql scope) s = .ok answer t
public def Lost (history : History) (scope : String) (raw after : Raw) (op : Mutation) (error : IO.Error) (s t : World) : Prop :=
  ∃ answer, Committed op raw after answer ∧ history.run (op.sql scope) s = .error error t
public structure Record (history : History) (scope : String) (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (s t : World) : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, none⟩ s t
public structure Acknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (s t : World) : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, some (encode receipt)⟩ s t
public structure LostRecord (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (error : IO.Error) (s t : World) : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, none⟩ error s t
public structure LostAcknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (error : IO.Error) (s t : World) : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, some (encode receipt)⟩ error s t
public def Read (history : History) (statement answer : String) (s t : World) : Prop :=
  history.run statement s = .ok answer t
public structure Lookup (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (id : I) (s t : World) : Prop extends Journal raw state where
  run : ∃ answer, LookupAnswer (raw (encode id)) answer ∧ Read history (readKey scope (encode id)) answer s t
public structure Pending (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (s t : World) : Prop extends Journal raw state where
  run : RawSql.PendingFrameOf ":" scope raw (fun answer => Read history (readScope scope) answer s t)

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {history : History} {scope : String} {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {id : I} {s t : World} {error : IO.Error}

private theorem record_sql (journal : Journal raw state) (history : History) (scope : String) (row : Occurrence I D P) :
    (history.store scope : Store I D P R).record row =
      (history.run (Mutation.sql ⟨encodeRow row, none⟩ scope) >>= RawSql.decodeTag invalid) := by
  simp only [History.store, literal_ok journal.key, literal_ok journal.destination,
    literal_ok journal.payload, pure_bind, write, decodeWriteResult_eq]; rfl

private theorem acknowledge_sql (journal : Journal raw state) (history : History) (scope : String)
    (row : Occurrence I D P) (receipt : R) :
    (history.store scope : Store I D P R).acknowledge row receipt =
      (history.run (Mutation.sql ⟨encodeRow row, some (encode receipt)⟩ scope) >>= RawSql.decodeTag invalid) := by
  simp only [History.store, literal_ok journal.key, literal_ok journal.destination,
    literal_ok journal.payload, literal_ok journal.evidence, pure_bind, write, decodeWriteResult_eq]; rfl

section
omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
private theorem Record.toSpec (h : Record history scope raw after state row s t) :
    RawSql.RecordSpec raw after state row (history.run (Mutation.sql ⟨encodeRow row, none⟩ scope)) s t :=
  let ⟨_, done, run⟩ := h.run
  ⟨toJournalSpec h.toJournal, done.effect.2, (tag_eq_encodeTag _).symm ▸ done.effect.1 ▸ run⟩
private theorem LostRecord.toSpec (h : LostRecord history scope raw after state row error s t) :
    RawSql.LostRecordSpec raw after state row (history.run (Mutation.sql ⟨encodeRow row, none⟩ scope)) error s t :=
  let ⟨_, done, run⟩ := h.run
  ⟨toJournalSpec h.toJournal, done.effect.2, run⟩
private theorem Acknowledge.toSpec (h : Acknowledge history scope raw after state row receipt s t) :
    RawSql.AcknowledgeSpec raw after state row receipt (history.run (Mutation.sql ⟨encodeRow row, some (encode receipt)⟩ scope)) s t :=
  let ⟨_, done, run⟩ := h.run
  ⟨toJournalSpec h.toJournal, done.effect.2, (tag_eq_encodeTag _).symm ▸ done.effect.1 ▸ run⟩
private theorem LostAcknowledge.toSpec (h : LostAcknowledge history scope raw after state row receipt error s t) :
    RawSql.LostAcknowledgeSpec raw after state row receipt (history.run (Mutation.sql ⟨encodeRow row, some (encode receipt)⟩ scope)) error s t :=
  let ⟨_, done, run⟩ := h.run
  ⟨toJournalSpec h.toJournal, done.effect.2, run⟩
end

public theorem Lookup.result (h : Lookup history scope raw state id s t) :
    (history.store scope : Store I D P R).lookup id s = .ok (state id) t :=
  RawSql.LookupSpec.result (invalid := invalid) ⟨toJournalSpec h.toJournal, h.run⟩
    (by simp only [History.store, literal_ok h.key, pure_bind]; rfl)
public theorem Pending.inventory (h : Pending history scope raw state s t) :
    ∃ rows, (history.store scope : Store I D P R).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup :=
  RawSql.PendingSpec.inventory (invalid := invalid) ⟨toJournalSpec h.toJournal, h.run⟩ rfl

section
omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
public theorem Record.effect (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := h.run.choose_spec.1.effect.2
public theorem LostRecord.effect (h : LostRecord history scope raw after state row error s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := h.run.choose_spec.1.effect.2
public theorem Acknowledge.effect (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := h.run.choose_spec.1.effect.2
public theorem LostAcknowledge.effect (h : LostAcknowledge history scope raw after state row receipt error s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := h.run.choose_spec.1.effect.2
end

public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row.id row.binding).1 t :=
  h.toSpec.result (record_sql h.toJournal history scope row)
public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s =
      .ok (state.acknowledge row.id row.binding receipt).1 t :=
  h.toSpec.result (acknowledge_sql h.toJournal history scope row receipt)
public theorem LostRecord.result (h : LostRecord history scope raw after state row error s t) :
    (history.store scope : Store I D P R).record row s = .error error t :=
  h.toSpec.result (record_sql h.toJournal history scope row)
public theorem LostAcknowledge.result (h : LostAcknowledge history scope raw after state row receipt error s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error error t :=
  h.toSpec.result (acknowledge_sql h.toJournal history scope row receipt)
section
omit [DecidableEq R]
public theorem Record.committed (h : Record history scope raw after state row s t) :
    Represents after (state.record row.id row.binding).2 := h.toSpec.committed
public theorem LostRecord.committed (h : LostRecord history scope raw after state row error s t) :
    Represents after (state.record row.id row.binding).2 := h.toSpec.committed
end
public theorem Acknowledge.committed (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 := h.toSpec.committed
public theorem LostAcknowledge.committed (h : LostAcknowledge history scope raw after state row receipt error s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 := h.toSpec.committed

/-- After a lost first receipt commit, a retry can only replay it or conflict. -/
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
  have result := retry.result; have kept := retry.committed
  simp [TwoStageLedger.Keyed.State.acknowledge, retained] at result kept
  exact ⟨result, retained, kept⟩

end Hydra.Controller.Notifications.Postgres
