module

public import HydraNotificationsSQLite.Recovery
public import HydraNotificationsSQLite.SQLite
public import HydraNotificationsSQLite.BuildDecisions
public import HydraNotificationsJson.BuildDecisions
public import HydraNotificationsJson.Recovery
public import HydraSqlSQLite.Lineage
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
import all HydraNotificationsSQLite.SQLite
import all HydraNotificationsJson.Recovery
import all HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import all HydraSqlApi.Batch
public import HydraFoundationProof.WP
import all HydraNotificationsSQLite.Recovery
import all HydraNotificationsSQLite.BuildDecisions
public import HydraNotificationsJsonLaws.Recovery
public import HydraSqlSQLiteLaws.Client

namespace Hydra.Controller.Notifications.SQLite

open Lean (ToJson FromJson)
open JournalJson Hydra.WP Std.WP Hydra.Semantics

section
set_option experimental.vcgen true

/-- A successful resume records the path and checks the lineage guard
again on every transaction, including reads. The caller must exclude forks. -/
public theorem resume_pinned {executable database : System.FilePath} {pin : String}
    {history : History} {s t : World} (opened : resume executable database pin s = .ok history t) :
    ∃ resolved u, Hydra.Sql.SQLite.absoluteDatabasePath database s = .ok resolved u ∧
      Pinned history executable resolved pin := by
  apply Triple.of_ok opened; unfold resume; vcgen; subst_vars; exact ⟨_, _, ‹_›, rfl, fun _ => rfl⟩

end

/-- The selected scope sees exactly the write effect. Every other scope
retains its entire history, even at an identical encoded occurrence ID. -/
public theorem commit_scope (table : String → Raw) (scope : String) (row : RawRow)
    (receipt : Option String) (distinct : Function.Injective encodeScope) :
    commit table scope row receipt (encodeScope scope) =
      (effect (table (encodeScope scope)) row receipt).2 ∧
    ∀ other, other ≠ scope →
      commit table scope row receipt (encodeScope other) = table (encodeScope other) :=
  ⟨by simp [commit], fun other ne => by simp [commit, distinct.ne ne]⟩

/-- The conflict check for a repeated insert ignores a later receipt. -/
public theorem effect_record (raw : Raw) (row : RawRow) :
    effect raw row none = Prod.map tag id (raw.record row.id row.binding) := by
  cases found : raw row.id with
  | none => simp [effect, TwoStageLedger.Keyed.State.record, found, tag]
  | some entry => by_cases same : entry.binding = row.binding <;>
      simp [effect, TwoStageLedger.Keyed.State.record, found, same, tag]

/-- The update requires a matching binding and a null receipt. Replaying
the first acknowledgement compares all three retained fields. -/
public theorem effect_acknowledge (raw : Raw) (row : RawRow) (receipt : String) :
    effect raw row (some receipt) = Prod.map tag id (raw.acknowledge row.id row.binding receipt) := by
  cases found : raw row.id with
  | none => simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases prior with
      | none => simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, tag]
      | some r => by_cases eq : r = receipt <;>
          simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, eq, tag]
    · simp [effect, TwoStageLedger.Keyed.State.acknowledge, found, same, tag]

section
set_option experimental.vcgen true

private theorem literal_ok {α : Type} [ToJson α] [FromJson α] [DecidableEq α]
    (h : Canonical α) (a : α) : literal a = pure (blob (encode a)) := by
  simp [literal, h a invalid, blob]

private theorem write_ok {history : History} {command key exact : String} {s t : World}
    {result : WriteResult} (run : history.run (transaction command key exact) s = .ok (tag result) t) :
    write history command key exact s = .ok result t := by
  unfold write; erw [EIO.bind_of_ok _ run]; apply Triple.ok_of
  cases result <;> vcgen <;> simp_all [tag]

end

section
variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

local notation "Ledger" => State I D P R
local notation "Row" => Occurrence I D P

/-- The exact protected INSERT returned the status read in its transaction.
Supply one durable commit at this cut, including on a replay or refusal. -/
public def Record (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s =
    .ok (effect raw (encodeRow row) none).1 t

/-- A transport error at the INSERT. The caller must independently identify
a committed cut to apply the post-state law after reply loss. -/
public def LostRecord (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (cause : IO.Error) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s = .error cause t

/-- A committed guarded UPDATE and the line emitted under its write lock. -/
public def Acknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s =
    .ok (effect raw (encodeRow row) (some (encode receipt))).1 t

/-- Lost observation of an UPDATE with a separately witnessed commit. -/
public def LostAcknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (cause : IO.Error) (s t : World) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s = .error cause t

/-- One successful scoped key query and the raw BLOB columns it returned. -/
public def Lookup (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (key : I) (s t : World) : Prop :=
  Snapshot raw state ∧ ∃ answer,
    history.run (selectEntry (encodeScope scope) (encode key)) s = .ok answer t ∧
      LookupAnswer (raw (encode key)) answer

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {history : History} {scope : String} {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {s t : World}

/-- Convert the status from the insert or its fallback SELECT. -/
public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row.id row.binding).1 t := by
  obtain ⟨snap, _, run⟩ := h
  rw [effect_record] at run; rw [← (snap.rep.record snap.key snap.dest snap.payload row).1]
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload, pure_bind]
  exact write_ok run

/-- An error instead of the transaction result propagates unchanged. -/
public theorem LostRecord.result {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    (history.store scope : Store I D P R).record row s = .error cause t := by
  obtain ⟨snap, _, run⟩ := h
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload, pure_bind]
  unfold write; erw [EIO.bind_of_error _ run]

/-- The actual result distinguishes exact replay from conflict and absence. -/
public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s =
      .ok (state.acknowledge row.id row.binding receipt).1 t := by
  obtain ⟨snap, _, run⟩ := h
  rw [effect_acknowledge] at run; rw [← (snap.rep.acknowledge snap.key snap.dest snap.payload snap.evidence row receipt).1]
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    literal_ok snap.evidence, pure_bind]
  exact write_ok run

/-- The three retained fields or absence determine the lookup result. -/
public theorem Lookup.result {key : I} (h : Lookup history scope raw state key s t) :
    (history.store scope : Store I D P R).lookup key s = .ok (state key) t := by
  obtain ⟨snap, answer, run, frame⟩ := h
  simp only [History.store, literal_ok snap.key, pure_bind]
  erw [EIO.bind_of_ok _ run, snap.rep.lookup snap.dest snap.payload snap.evidence key invalid frame]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

/-- Failure after the receipt transaction leaves the caller uncertain. -/
public theorem LostAcknowledge.result {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error cause t := by
  obtain ⟨snap, _, run⟩ := h
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    literal_ok snap.evidence, pure_bind]
  unfold write; erw [EIO.bind_of_error _ run]

section
omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]

/-- Project the witnessed commit to the encoded journal. -/
public theorem Record.effect (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by
  rw [h.2.1, effect_record]; rfl

/-- Project the witnessed commit to the encoded journal. -/
public theorem LostRecord.effect {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    after = (raw.record (encodeRow row).id (encodeRow row).binding).2 := by
  rw [h.2.1, effect_record]; rfl

/-- Project the witnessed commit to the encoded journal. -/
public theorem Acknowledge.effect (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by
  rw [h.2.1, effect_acknowledge]; rfl

/-- Project the witnessed commit to the encoded journal. -/
public theorem LostAcknowledge.effect {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2 := by
  rw [h.2.1, effect_acknowledge]; rfl

end

section
omit [DecidableEq R]

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem Record.committed (h : Record history scope raw after state row s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect ▸ (h.1.rep.record h.1.key h.1.dest h.1.payload row).2

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem LostRecord.committed {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect ▸ (h.1.rep.record h.1.key h.1.dest h.1.payload row).2

end

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem Acknowledge.committed (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect ▸ (h.1.rep.acknowledge h.1.key h.1.dest h.1.payload h.1.evidence row receipt).2

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem LostAcknowledge.committed {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect ▸ (h.1.rep.acknowledge h.1.key h.1.dest h.1.payload h.1.evidence row receipt).2

/-- Count and output lines must come from one primary-key scan. A correct
count alone admits duplicate lines or substitutions from another read. -/
public def Pending (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (s t : World) : Prop :=
  Snapshot raw state ∧ ∃ (table : String → Raw) (entries : TableRows) (lines : List String) (answer : String),
    table (encodeScope scope) = raw ∧
    (∀ j k e, ((j, k), e) ∈ entries ↔ table j k = some e) ∧
    (entries.map Prod.fst).Nodup ∧
    history.run (selectPending (encodeScope scope)) s = .ok answer t ∧
    answer.splitOn "\n" = toString lines.length :: lines ∧
    List.Forall₂ (fun r (line : String) => line.splitOn "|" =
      [r.id, r.binding.destination, r.binding.payload]) (selected (scopedEntries entries scope)) lines

/-- Recover the actual IO list, complete at the read cut, with no repeated
keys. The read may return an empty inventory. -/
public theorem Pending.inventory (h : Pending history scope raw state s t) :
    ∃ rows, (history.store scope : Store I D P R).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧
      (rows.map Occurrence.id).Nodup := by
  obtain ⟨snap, _, entries, lines, answer, rfl, scan, unique, run, count, fields⟩ := h
  obtain ⟨filtered, keys⟩ := scopedEntries_scan scope scan unique
  obtain ⟨rows, decoded, complete, distinct⟩ :=
    snap.rep.pending snap.key snap.dest snap.payload invalid (PendingAnswer.of_table filtered keys count fields)
  refine ⟨rows, ?_, complete, distinct⟩
  simp only [History.store]; erw [EIO.bind_of_ok _ run, decoded]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

end

namespace BuildDecisions

open Lean Hydra.Controller.Notifications.BuildDecisions

export Hydra.Controller.Notifications.BuildDecisions.V1 (inboxScope outboxScope)

namespace Pin

export Hydra.Controller.Notifications.BuildDecisions.V1.Pin (sqlite remote file identity)

end Pin

section
set_option experimental.vcgen true

/-- Opening the SQLite receiver first resumes the pinned inbox. The guard
uses this route's subscriber and the publisher supplied by the caller. -/
public theorem Route.opened {route : Route} {sqlite : System.FilePath} {history : String}
    {s t : World} {handler : Receiver (Event × Subscriber) Subscriber Payload Row} :
    route.receiver sqlite history s = .ok handler t ↔
      ∃ inbox, route.inbox.resume sqlite s = .ok inbox t ∧
        handler = Notifications.BuildDecisions.receiver history ⟨route.name, route.generation⟩
          (inbox.publisher "build-decisions-v1") := by
  unfold Route.receiver Route.subscriber
  constructor
  · intro h; apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩
  · rintro ⟨inbox, hres, rfl⟩; rw [EIO.bind_of_ok _ hres]; apply Triple.ok_of; vcgen; rfl

end

end BuildDecisions

end Hydra.Controller.Notifications.SQLite