module

public import HydraNotificationsSQLite.SQLite
public import HydraNotificationsJson.Recovery
public import HydraSqlSQLite.Lineage
import all HydraNotificationsSQLite.SQLite
import all HydraNotificationsJson.Recovery
import all HydraNotifications.Notifications
import all HydraSql.Batch
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

/-! A transaction witnesses a cut in one protected SQLite history. BLOBs
are indexed by their lowercase hex spelling. The provider owes schema and
locking fidelity, output framing, actual commits and durable continuity.
An identity match alone cannot exclude a rollback or a divergent copy. -/

namespace Hydra.Controller.Notifications.SQLite

open Lean (ToJson FromJson)
open JournalJson

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The guarded runner and the expected pin are retained at every use.
The path is the one resolved at resume time. -/
public def Pinned (history : History) (executable database : System.FilePath)
    (pin : String) : Prop :=
  history.identity = pin ∧ ∀ sql, history.run sql =
    Hydra.Sql.SQLite.Lineage.guarded domain pin executable database sql 5000 retained

/-- A successful resume records the path and checks the lineage guard
again on every transaction, including reads. The caller must exclude forks. -/
public theorem resume_pinned {executable database : System.FilePath} {pin : String}
    {history : History} {s t : Token} (opened : resume executable database pin s = .ok history t) :
    ∃ resolved u, Hydra.Sql.SQLite.absoluteDatabasePath database s = .ok resolved u ∧
      Pinned history executable resolved pin := by
  unfold resume at opened
  obtain ⟨resolved, u, path, run⟩ := Hydra.EST.bind_ok.mp opened
  obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp run
  cases done
  exact ⟨resolved, u, path, rfl, fun _ => rfl⟩

-- Independently reconstruct the bytes submitted to the guarded runner.
-- Each IO theorem checks the production renderer by definitional equality.
private def blob (hex : String) := s!"X'{hex}'"

private def slot (scope id : String) := s!"scope = {blob scope} AND id = {blob id}"

private def transaction (command key exact : String) := s!"
    BEGIN IMMEDIATE;
    {command};
    SELECT CASE WHEN changes() = 1 THEN 'recorded' ELSE COALESCE((
      SELECT CASE WHEN {exact} THEN 'replayed' ELSE 'conflict' END
      FROM hydra_notifications WHERE {key}
    ), 'unknown') END;
    COMMIT;"

private def mutation (scope : String) (row : Occurrence String String String)
    (receipt : Option String) : String :=
  let key := slot scope row.id
  let binding := s!"destination = {blob row.binding.destination} AND payload = {blob row.binding.payload}"
  match receipt with
  | none => transaction s!"
        INSERT INTO hydra_notifications (scope, id, destination, payload)
          VALUES ({blob scope}, {blob row.id}, {blob row.binding.destination}, {blob row.binding.payload})
          ON CONFLICT (scope, id) DO NOTHING" key binding
  | some evidence => transaction s!"
        UPDATE hydra_notifications SET receipt = {blob evidence}
          WHERE {key} AND {binding} AND receipt IS NULL"
        key s!"{binding} AND receipt = {blob evidence}"

private def selectEntry (scope id : String) := s!"
        SELECT COALESCE((
          SELECT lower(hex(destination)) || ':' || lower(hex(payload)) || ':' ||
            CASE WHEN receipt IS NULL THEN '-' ELSE lower(hex(receipt)) END
          FROM hydra_notifications WHERE {slot scope id}
        ), 'absent');"

private def selectPending (scope : String) :=
  let pending := s!"scope = {blob scope} AND receipt IS NULL"
  s!"
        BEGIN;
        SELECT count(*) FROM hydra_notifications WHERE {pending};
        SELECT lower(hex(id)), lower(hex(destination)), lower(hex(payload))
          FROM hydra_notifications WHERE {pending} ORDER BY id;
        COMMIT;"

/-- A write may affect one row under the primary key or none. The query
inspects the post-write row only when SQLite reports no change. -/
public def effect (raw : Raw) (row : RawRow) (receipt : Option String) : String × Raw :=
  let old := raw row.id
  let changes : Bool := match receipt with
    | none => decide (old = none)
    | some _ => decide (old = some ⟨row.binding, none⟩)
  if changes then
    ("recorded", Function.update raw row.id (some ⟨row.binding, receipt⟩))
  else
    let answer := match old with
      | none => "unknown"
      | some e =>
        if e.binding = row.binding ∧ (receipt = none ∨ e.receipt = receipt)
        then "replayed" else "conflict"
    (answer, raw)

/-- Execute a scoped write in a full table. This is an atomic transaction
under the SQLite write lock. The caller supplies the actual commit order. -/
public def commit (table : String → Raw) (scope : String) (row : RawRow)
    (receipt : Option String) : String → Raw :=
  let key := encodeScope scope
  Function.update table key (effect (table key) row receipt).2

/-- The selected scope sees exactly the write effect. Every other scope
retains its entire history, even at an identical encoded occurrence ID. -/
public theorem commit_scope (table : String → Raw) (scope : String) (row : RawRow)
    (receipt : Option String) (distinct : Function.Injective encodeScope) :
    commit table scope row receipt (encodeScope scope) =
      (effect (table (encodeScope scope)) row receipt).2 ∧
    ∀ other, other ≠ scope →
      commit table scope row receipt (encodeScope other) = table (encodeScope other) := by
  refine ⟨Function.update_self .., fun other ne => ?_⟩
  exact Function.update_of_ne (fun eq => ne (distinct eq)) _ _

/-- Output spelling of a successful transaction. -/
public def tag : WriteResult → String
  | .recorded => "recorded"
  | .replayed => "replayed"
  | .conflict => "conflict"
  | .unknown => "unknown"

/-- The conflict check for a repeated insert ignores a later receipt. -/
public theorem effect_record (raw : Raw) (row : RawRow) :
    effect raw row none = Prod.map tag id (raw.record row) := by
  cases found : raw row.id with
  | none => simp [effect, State.record, found, tag]
  | some entry =>
    by_cases same : entry.binding = row.binding <;>
      simp [effect, State.record, found, same, tag]

/-- The update requires a matching binding and a null receipt. Replaying
the first acknowledgement compares all three retained fields. -/
public theorem effect_acknowledge (raw : Raw) (row : RawRow) (receipt : String) :
    effect raw row (some receipt) = Prod.map tag id (raw.acknowledge row receipt) := by
  cases found : raw row.id with
  | none => simp [effect, State.acknowledge, found, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases prior with
      | none => simp [effect, State.acknowledge, found, tag]
      | some r =>
        by_cases eq : r = receipt <;> simp [effect, State.acknowledge, found, eq, tag]
    · simp [effect, State.acknowledge, found, same, tag]

private theorem bind_pure {α β : Type} (a : α) (f : α → IO β) :
    ((pure a : IO α) >>= f) = f a := rfl

private theorem literal_ok {α : Type} [ToJson α] [FromJson α] [DecidableEq α]
    (h : Canonical α) (a : α) : literal a = pure (blob (encode a)) := by
  simp [literal, h a invalid, bind_pure, blob]

private theorem write_ok {history : History} {command key exact : String} {s t : Token}
    {result : WriteResult} (run : history.run (transaction command key exact) s = .ok (tag result) t) :
    write history command key exact s = .ok result t := by
  unfold write
  change EST.bind (history.run (transaction command key exact)) _ s = _
  unfold EST.bind
  rw [run]
  cases result <;> rfl

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

local notation "Ledger" => State I D P R
local notation "Row" => Occurrence I D P

/-- Representation at the selected scope and fixed round-tripping codecs. -/
public structure Snapshot (raw : Raw) (state : Ledger) : Prop where
  rep : Represents raw state
  key : Canonical I
  dest : Canonical D
  payload : Canonical P
  evidence : Canonical R

/-- The exact protected INSERT returned the status read in its transaction.
Supply one durable commit at this cut, including on a replay or refusal. -/
public def Record (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (s t : Token) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s =
    .ok (effect raw (encodeRow row) none).1 t

/-- A transport error at the INSERT. The caller must independently identify
a committed cut to apply the post-state law after reply loss. -/
public def LostRecord (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (cause : IO.Error) (s t : Token) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) none).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) none) s = .error cause t

/-- A committed guarded UPDATE and the line emitted under its write lock. -/
public def Acknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (s t : Token) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s =
    .ok (effect raw (encodeRow row) (some (encode receipt))).1 t

/-- Lost observation of an UPDATE with a separately witnessed commit. -/
public def LostAcknowledge (history : History) (scope : String) (raw after : Raw) (state : Ledger)
    (row : Row) (receipt : R) (cause : IO.Error) (s t : Token) : Prop :=
  Snapshot raw state ∧ after = (effect raw (encodeRow row) (some (encode receipt))).2 ∧
  history.run (mutation (encodeScope scope) (encodeRow row) (some (encode receipt))) s = .error cause t

/-- One successful scoped key query and the raw BLOB columns it returned. -/
public def Lookup (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (key : I) (s t : Token) : Prop :=
  Snapshot raw state ∧ ∃ answer,
    history.run (selectEntry (encodeScope scope) (encode key)) s = .ok answer t ∧
      LookupAnswer (raw (encode key)) answer

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {history : History} {scope : String} {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {s t : Token}


/-- Convert the status from the insert or its fallback SELECT. -/
public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row).1 t := by
  obtain ⟨snap, _, run⟩ := h
  rw [effect_record] at run
  rw [← (snap.rep.record snap.key snap.dest snap.payload row).1]
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload, bind_pure]
  apply write_ok
  exact run

/-- An error instead of the transaction result propagates unchanged. -/
public theorem LostRecord.result {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    (history.store scope : Store I D P R).record row s = .error cause t := by
  obtain ⟨snap, _, run⟩ := h
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload, bind_pure]
  unfold write
  change EST.bind (history.run (mutation (encodeScope scope) (encodeRow row) none)) _ s = _
  unfold EST.bind
  rw [run]

/-- The actual result distinguishes exact replay from conflict and absence. -/
public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .ok (state.acknowledge row receipt).1 t := by
  obtain ⟨snap, _, run⟩ := h
  rw [effect_acknowledge] at run
  rw [← (snap.rep.acknowledge snap.key snap.dest snap.payload snap.evidence row receipt).1]
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    literal_ok snap.evidence, bind_pure]
  apply write_ok
  exact run

/-- The three retained fields or absence determine the lookup result. -/
public theorem Lookup.result {key : I} (h : Lookup history scope raw state key s t) :
    (history.store scope : Store I D P R).lookup key s = .ok (state key) t := by
  obtain ⟨snap, answer, run, frame⟩ := h
  simp only [History.store, literal_ok snap.key, bind_pure]
  change EST.bind (history.run (selectEntry (encodeScope scope) (encode key))) _ s = _
  unfold EST.bind
  rw [run]
  exact congrFun (snap.rep.lookup snap.dest snap.payload snap.evidence key invalid frame) t

/-- Failure after the receipt transaction leaves the caller uncertain. -/
public theorem LostAcknowledge.result {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s = .error cause t := by
  obtain ⟨snap, _, run⟩ := h
  simp only [History.store, literal_ok snap.key, literal_ok snap.dest, literal_ok snap.payload,
    literal_ok snap.evidence, bind_pure]
  unfold write
  change EST.bind (history.run (mutation (encodeScope scope) (encodeRow row)
    (some (encode receipt)))) _ s = _
  unfold EST.bind
  rw [run]

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- Project the witnessed commit to the encoded journal. -/
public theorem Record.effect
    (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row)).2 := by
  rw [h.2.1, effect_record]
  rfl

omit [DecidableEq R] in
/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem Record.committed
    (h : Record history scope raw after state row s t) :
    Represents after (state.record row).2 := by
  rw [h.effect]
  have snap := h.1
  exact (snap.rep.record snap.key snap.dest snap.payload row).2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- Project the witnessed commit to the encoded journal. -/
public theorem LostRecord.effect {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    after = (raw.record (encodeRow row)).2 := by
  rw [h.2.1, effect_record]
  rfl

omit [DecidableEq R] in
/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem LostRecord.committed {cause : IO.Error}
    (h : LostRecord history scope raw after state row cause s t) :
    Represents after (state.record row).2 := by
  rw [h.effect]
  have snap := h.1
  exact (snap.rep.record snap.key snap.dest snap.payload row).2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- Project the witnessed commit to the encoded journal. -/
public theorem Acknowledge.effect
    (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row) (encode receipt)).2 := by
  rw [h.2.1, effect_acknowledge]
  rfl

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem Acknowledge.committed
    (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row receipt).2 := by
  rw [h.effect]
  have snap := h.1
  exact (snap.rep.acknowledge snap.key snap.dest snap.payload snap.evidence row receipt).2

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- Project the witnessed commit to the encoded journal. -/
public theorem LostAcknowledge.effect {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    after = (raw.acknowledge (encodeRow row) (encode receipt)).2 := by
  rw [h.2.1, effect_acknowledge]
  rfl

/-- Interpret the durable cut independently of delivery of its reply. -/
public theorem LostAcknowledge.committed {cause : IO.Error}
    (h : LostAcknowledge history scope raw after state row receipt cause s t) :
    Represents after (state.acknowledge row receipt).2 := by
  rw [h.effect]
  have snap := h.1
  exact (snap.rep.acknowledge snap.key snap.dest snap.payload snap.evidence row receipt).2

/-- Count and output lines must come from one primary-key scan. A correct
count alone admits duplicate lines or substitutions from another read. -/
public def Pending (history : History) (scope : String) (raw : Raw) (state : Ledger)
    (s t : Token) : Prop :=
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
      (∀ r, r ∈ rows ↔ r ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup := by
  obtain ⟨snap, table, entries, lines, answer, rfl, scan, unique, run, count, fields⟩ := h
  obtain ⟨filtered, keys⟩ := scopedEntries_scan scope scan unique
  have frame := PendingAnswer.of_table filtered keys count fields
  obtain ⟨rows, decoded, complete, distinct⟩ :=
    snap.rep.pending snap.key snap.dest snap.payload invalid frame
  refine ⟨rows, ?_, complete, distinct⟩
  change EST.bind (history.run (selectPending (encodeScope scope))) _ s = _
  unfold EST.bind
  rw [run]
  exact congrFun decoded t

end Hydra.Controller.Notifications.SQLite
