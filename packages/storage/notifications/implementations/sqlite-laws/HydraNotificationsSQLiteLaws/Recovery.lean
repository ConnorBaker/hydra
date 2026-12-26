module

public import HydraNotificationsSQLite.SQLite
public import HydraNotificationsSQLite.BuildDecisions
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsJson.Recovery
public import HydraSqlSQLite.Lineage
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
public import HydraFoundationProof.WP
public import HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsSQLite.SQLite
import all HydraNotificationsJson.Recovery
import all HydraNotifications.Notifications
import all HydraNotificationsLaws.Notifications
import all HydraSqlApi.Batch
import all HydraNotificationsSQLite.BuildDecisions

namespace Hydra.Controller.Notifications.SQLite

open Lean (ToJson FromJson)
open JournalJson Hydra.WP Std.WP Hydra.Semantics

private theorem effect_record (raw : Raw) (row : RawRow) :
    effect raw row none = Prod.map tag id (raw.record row.id row.binding) := by
  cases found : raw row.id with
  | none => simp [effect, TwoStageLedger.Keyed.State.record, found, tag]
  | some entry => by_cases same : entry.binding = row.binding <;>
      simp [effect, TwoStageLedger.Keyed.State.record, found, same, tag]

private theorem effect_acknowledge (raw : Raw) (row : RawRow) (receipt : String) :
    effect raw row (some receipt) = Prod.map tag id (raw.acknowledge row.id row.binding receipt) := by
  cases found : raw row.id with
  | none => simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases prior with
      | none => simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, tag]
      | some r => by_cases eq : r = receipt <;> simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, eq, tag]
    · simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, same, tag]

private theorem literal_ok {α : Type} [ToJson α] [FromJson α] [DecidableEq α]
    (h : Canonical α) (a : α) : literal a = pure (blob (encode a)) := by
  simp [literal, h a invalid, blob]

private theorem decodeWriteResult_eq : decodeWriteResult = RawSql.decodeTag invalid := by
  funext a; unfold decodeWriteResult RawSql.decodeTag; split <;> first | rfl | (split <;> simp_all)

private theorem decodeTag_ok (w : World) (result : WriteResult) :
    RawSql.decodeTag invalid (tag result) w = .ok result w :=
  RawSql.decodeTag_ok (by intro r; cases r <;> rfl) w result

section
variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

local notation "Ledger" => State I D P R
local notation "Row" => Occurrence I D P

public def Record (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s = .ok (effect raw (encodeRow row) none).1 t

public def LostRecord (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (cause : IO.Error) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s = .error cause t

public def Acknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s =
    .ok (effect raw (encodeRow row) (some (encode receipt))).1 t

public def LostAcknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (cause : IO.Error) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s = .error cause t

public def Lookup (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (key : I) (s t : World) : Prop :=
  Snapshot raw state ∧ ∃ answer,
    history.run (selectEntry (encodeScope scope) (encode key)) s = .ok answer t ∧
      LookupAnswer (raw (encode key)) answer

public def Pending (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (s t : World) : Prop :=
  Snapshot raw state ∧
    RawSql.PendingFrameOf "|" scope raw (fun answer => history.run (selectPending (encodeScope scope)) s = .ok answer t)

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {history : History} {scope : String} {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {s t : World}

private theorem record_eq (snap : Snapshot raw state) :
    (history.store scope : Store I D P R).record row =
      (history.run (mutation (encodeScope scope) (encodeRow row) none) >>= RawSql.decodeTag invalid) := by
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    pure_bind, write, decodeWriteResult_eq]; rfl

private theorem acknowledge_eq (snap : Snapshot raw state) :
    (history.store scope : Store I D P R).acknowledge row receipt =
      (history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) >>= RawSql.decodeTag invalid) := by
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    literal_ok snap.evidence, pure_bind, write, decodeWriteResult_eq]; rfl

public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row.id row.binding).1 t := by
  have run := h.2.2; rw [effect_record] at run
  exact RawSql.record_result h.1.rep h.1.key h.1.dest h.1.payload (record_eq h.1) run decodeTag_ok

public theorem LostRecord.result {cause : IO.Error} (h : LostRecord history scope raw after state row cause s t) :
    (history.store scope : Store I D P R).record row s = .error cause t :=
  RawSql.lost_result (record_eq h.1) h.2.2

public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s =
      .ok (state.acknowledge row.id row.binding receipt).1 t := by
  have run := h.2.2; rw [effect_acknowledge] at run
  exact RawSql.acknowledge_result h.1.rep h.1.key h.1.dest h.1.payload h.1.evidence
    (acknowledge_eq h.1) run decodeTag_ok

public theorem Lookup.result {key : I} (h : Lookup history scope raw state key s t) :
    (history.store scope : Store I D P R).lookup key s = .ok (state key) t := by
  obtain ⟨snap, _, run, frame⟩ := h; unfold selectEntry encodeScope at run
  exact RawSql.lookup_result (invalid := invalid) snap.rep snap.dest snap.payload snap.evidence
    (by simp only [History.store, literal_ok snap.key, Hydra.Sql.encodeBlob, pure_bind]) run frame

public theorem LostAcknowledge.result {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error cause t :=
  RawSql.lost_result (acknowledge_eq h.1) h.2.2

public theorem Pending.inventory (h : Pending history scope raw state s t) :
    ∃ rows, (history.store scope : Store I D P R).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup :=
  RawSql.pending_inventory h.1.rep h.1.key h.1.dest h.1.payload rfl h.2

section
omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
public theorem Record.effect (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by rw [h.2.1, effect_record]; rfl
public theorem LostRecord.effect {cause : IO.Error} (h : LostRecord history scope raw after state row cause s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by rw [h.2.1, effect_record]; rfl
public theorem Acknowledge.effect (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by rw [h.2.1, effect_acknowledge]; rfl
public theorem LostAcknowledge.effect {cause : IO.Error} (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by rw [h.2.1, effect_acknowledge]; rfl
end

section
omit [DecidableEq R]
public theorem Record.committed (h : Record history scope raw after state row s t) :
    Represents after (state.record row.id row.binding).2 :=
  RawSql.record_committed h.1.rep h.1.key h.1.dest h.1.payload h.effect
public theorem LostRecord.committed {cause : IO.Error} (h : LostRecord history scope raw after state row cause s t) :
    Represents after (state.record row.id row.binding).2 :=
  RawSql.record_committed h.1.rep h.1.key h.1.dest h.1.payload h.effect
end

public theorem Acknowledge.committed (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  RawSql.acknowledge_committed h.1.rep h.1.key h.1.dest h.1.payload h.1.evidence h.effect
public theorem LostAcknowledge.committed {cause : IO.Error} (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  RawSql.acknowledge_committed h.1.rep h.1.key h.1.dest h.1.payload h.1.evidence h.effect

end

namespace BuildDecisions
open Lean Hydra.Controller.Notifications.BuildDecisions
export Hydra.Controller.Notifications.BuildDecisions.V1 (inboxScope outboxScope)
namespace Pin
export Hydra.Controller.Notifications.BuildDecisions.V1.Pin (sqlite remote file identity)
end Pin

set_option experimental.vcgen true in
/-- Opening the SQLite receiver first resumes the pinned inbox. -/
public theorem Route.opened {route : Route} {sqlite : System.FilePath} {history : String}
    {s t : World} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver sqlite history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume sqlite s = .ok inbox t ∧
        handler = Notifications.BuildDecisions.receiver history ⟨route.name, route.generation⟩
          (inbox.publisher "build-decisions-v1") := by
  unfold Route.receiver Route.subscriber
  exact ⟨fun h => by apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩,
    fun ⟨_, hres, heq⟩ => by subst heq; rw [EIO.bind_of_ok _ hres]; apply Triple.ok_of; vcgen; rfl⟩

end BuildDecisions

end Hydra.Controller.Notifications.SQLite
