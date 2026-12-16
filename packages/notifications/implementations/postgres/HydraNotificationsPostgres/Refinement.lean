module

public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsJson.Recovery
import HydraFoundation.EST
import all HydraNotificationsPostgres.Postgres
import all HydraNotifications.Notifications
import all HydraNotificationsJson.Recovery
import all HydraSql.Batch
import all Init.System.IO
import all Init.System.ST

/-!
# PostgreSQL notification transactions

Work in one encoded scope on one retained lineage. The database premises
describe the rows seen by a statement, changes by other transactions, and
the corresponding psql answer at the actual IO tokens. They require PostgreSQL
semantics for the emitted SQL, intact client framing, durable commits and
cooperating writers. Supply the actual before and after tables from the
same commit history. The hash in a witness models contention, and any
hash suffices for safety if all peers use it. No hash identity is inferred. Checking lineage cannot detect a rollback or fence a
second physical copy carrying the same identity.
-/

namespace Hydra.Controller.Notifications.Postgres

open JournalJson
open Lean (ToJson FromJson)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Every operation on this handle executes the startup guard again in
its own writable transaction. -/
public def Pinned (history : History) (service : Hydra.Sql.Postgres.Service) (pin : String) : Prop :=
  history.identity = pin ∧ ∀ command,
    history.run command = service.transaction (guarded pin command) false

/-- The guard applies even to a handle that has already passed its startup probe. -/
public theorem resume_pinned {service : Hydra.Sql.Postgres.Service} {pin : String}
    {history : History} {s t : Token} (opened : resume service pin s = .ok history t) :
    Pinned history service pin := by
  unfold resume at opened
  by_cases valid : (pin.length == 64 && (Sql.decodeBlob pin).isSome) = true
  · rw [ite_eq_left valid] at opened
    obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp opened
    cases ok
    exact ⟨rfl, fun _ => rfl⟩
  · rw [ite_eq_right valid] at opened
    cases opened

/-- Peer writes in the selected scope between the snapshot of the WITH
statement and COMMIT. The hash includes the fixed scope. Its collisions
only rule out additional simultaneous writers. -/
public inductive Locked (hash : String → Int) (key : String) : Raw → Raw → Prop where
  | start (raw) : Locked hash key raw raw
  | peer {snapshot before id} (prior : Locked hash key snapshot before)
      (other : hash id ≠ hash key) (entry : Entry String String String) :
      Locked hash key snapshot (Function.update before id (some entry))

/-- No intervening commit can change the target of the conditional write. -/
public theorem Locked.stable {hash : String → Int} {key : String} {snapshot before : Raw}
    (lock : Locked hash key snapshot before) : snapshot key = before key := by
  induction lock with
  | start => rfl
  | peer _ other _ ih =>
    rw [Function.update_of_ne (fun eq => other (congrArg _ eq.symm)), ih]

/-- The two statements share one key lock. A missing receipt argument
requests INSERT, a supplied receipt requests the conditional UPDATE. -/
public structure Mutation where
  row : RawRow
  receipt : Option String

private def blob (hex : String) : String := s!"decode('{hex}', 'hex')"

/-- The exact lock and mutation submitted to the guarded client. -/
public def Mutation.sql (op : Mutation) (scope : String) : String :=
  let id := blob op.row.id
  let dest := blob op.row.binding.destination
  let payload := blob op.row.binding.payload
  match op.receipt with
  | none => insertSQL (blob (encodeScope scope)) id dest payload
  | some receipt => acknowledgeSQL (blob (encodeScope scope)) id dest payload (blob receipt)

/-- The row contributing RETURNING 1. An existing key blocks INSERT.
UPDATE needs both matching columns and a null receipt. -/
public def Mutation.written (op : Mutation) (snapshot : Raw) :
    Option (Entry String String String) :=
  match op.receipt, snapshot op.row.id with
  | none, none => some ⟨op.row.binding, none⟩
  | some receipt, some entry =>
    if entry.binding = op.row.binding ∧ entry.receipt = none then
      some ⟨entry.binding, some receipt⟩
    else none
  | _, _ => none

/-- Fallback CASE expression when no row contributed RETURNING 1. -/
public def fallback (op : Mutation) (snapshot : Raw) : String :=
  match snapshot op.row.id with
  | none => "unknown"
  | some entry =>
    if entry.binding = op.row.binding ∧ (op.receipt = none ∨ entry.receipt = op.receipt)
      then "replayed" else "conflict"

/-- SQL CASE tests RETURNING first. The fallback subquery sees the
original snapshot. A null receipt cannot equal a supplied value. -/
public def Mutation.answer (op : Mutation) (snapshot : Raw) : String :=
  if (op.written snapshot).isSome then "recorded"
  else fallback op snapshot

/-- Apply only the row actually written, retaining disjoint peer commits. -/
public def Mutation.commit (op : Mutation) (snapshot before : Raw) : Raw :=
  match op.written snapshot with
  | none => before
  | some entry => Function.update before op.row.id (some entry)

/-- The four successful output spellings accepted by the client. -/
public def tag : WriteResult → String
  | .recorded => "recorded"
  | .replayed => "replayed"
  | .conflict => "conflict"
  | .unknown => "unknown"

/-- Scoped raw journal operation observed at commit. -/
public def Mutation.change (op : Mutation) (raw : Raw) : WriteResult × Raw :=
  match op.receipt with
  | none => raw.record op.row
  | some receipt => raw.acknowledge op.row receipt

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
      simp [answer, fallback, commit, written, change, stable, found, State.record, State.acknowledge, tag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases evidence <;> cases prior <;>
        simp [answer, fallback, commit, written, change, stable, found, State.record, State.acknowledge, tag]
      split <;> simp_all
    · cases evidence <;>
        simp [answer, fallback, commit, written, change, stable, found, State.record, State.acknowledge,
          same, tag]

/-- With a stale snapshot an INSERT can lose the uniqueness race
(no RETURNING row) while its fallback still sees no winner. The resulting
unknown reply is impossible for the corresponding committed record. -/
public theorem stale_snapshot (row : RawRow) (snapshot before : Raw)
    (stale : snapshot row.id = none) (winner : before row.id = some ⟨row.binding, none⟩) :
    (Mutation.mk row none).written before = none ∧
    fallback ⟨row, none⟩ snapshot = "unknown" ∧
    (before.record row).1 = .replayed ∧
    ∀ hash, ¬Locked hash row.id snapshot before := by
  refine ⟨by simp [Mutation.written, winner], by simp [fallback, stale],
    by simp [State.record, winner], ?_⟩
  intro hash held
  have same := held.stable
  simp [stale, winner] at same

/-- The transaction's raw post-state and exact CASE result. At this cut
the WITH statement has a fresh snapshot after lock acquisition, and peers
respect the same transaction-level lock until this commit. -/
public structure Committed (op : Mutation) (before after : Raw) (answer : String) : Prop where
  transaction : ∃ (snapshot : Raw) (hash : String → Int),
    Locked hash op.row.id snapshot before ∧
    answer = op.answer snapshot ∧ after = op.commit snapshot before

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

private theorem pure_bind_io {α β : Type} (x : α) (f : α → IO β) :
    (pure x >>= f) = f x := rfl

private theorem literal_ok {α : Type} [DecidableEq α] [ToJson α] [FromJson α]
    (valid : Canonical α) (value : α) : literal value = pure (blob (encode value)) := by
  simp [literal, valid value invalid, blob, pure_bind_io]

private theorem write_ok {history : History} {statement : String} {s t : Token}
    {reply : WriteResult} (run : history.run statement s = .ok (tag reply) t) :
    write history statement s = .ok reply t := by
  unfold write
  apply Hydra.EST.bind_ok.mpr
  refine ⟨_, _, run, ?_⟩
  cases reply <;> rfl

private theorem write_error {history : History} {statement : String} {s t : Token}
    {error : IO.Error} (run : history.run statement s = .error error t) :
    write history statement s = .error error t := by
  unfold write
  exact Hydra.EST.bind_error.mpr (.inl run)

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- The representation invariant and the independently checked field codecs. -/
public structure Journal (raw : Raw) (state : State I D P R) : Prop where
  represents : Represents raw state
  key : Canonical I
  destination : Canonical D
  payload : Canonical P
  evidence : Canonical R

/-- A committed mutation and the corresponding guarded client success. -/
public def Returned (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (s t : Token) : Prop :=
  ∃ answer, Committed op raw after answer ∧
    history.run (op.sql scope) s = .ok answer t

/-- A committed mutation with a failed client observation. -/
public def Lost (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (error : IO.Error) (s t : Token) : Prop :=
  ∃ answer, Committed op raw after answer ∧
    history.run (op.sql scope) s = .error error t

/-- Successful INSERT transaction, including an occupied slot. -/
public structure Record (history : History) (scope : String) (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (s t : Token) : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, none⟩ s t

/-- Successful conditional receipt transaction, including refusal. -/
public structure Acknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (s t : Token)
    : Prop extends Journal raw state where
  run : Returned history scope raw after ⟨encodeRow row, some (encode receipt)⟩ s t

/-- The INSERT transaction committed but the client failed. -/
public structure LostRecord (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (error : IO.Error) (s t : Token)
    : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, none⟩ error s t

/-- The UPDATE transaction committed but the client failed. -/
public structure LostAcknowledge (history : History) (scope : String) (raw after : Raw)
    (state : State I D P R) (row : Occurrence I D P) (receipt : R) (error : IO.Error) (s t : Token)
    : Prop extends Journal raw state where
  run : Lost history scope raw after ⟨encodeRow row, some (encode receipt)⟩ error s t

/-- The matching guarded call returned this raw text. -/
public def Read (history : History) (statement answer : String) (s t : Token) : Prop :=
  history.run statement s = .ok answer t

/-- Render the point query for an encoded key. -/
public def readKey (scope key : String) := lookupSQL (blob (encodeScope scope)) (blob key)

/-- Render the inventory query for this scope. -/
public def readScope (scope : String) := pendingSQL (blob (encodeScope scope))

/-- Raw scalar SELECT on the current statement snapshot. -/
public structure Lookup (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (id : I) (s t : Token) : Prop extends Journal raw state where
  run : ∃ answer, LookupAnswer (raw (encode id)) answer ∧
    Read history (readKey scope (encode id)) answer s t

/-- Raw count and rows from one statement snapshot. -/
public structure Pending (history : History) (scope : String) (raw : Raw) (state : State I D P R)
    (s t : Token) : Prop extends Journal raw state where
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
  {row : Occurrence I D P} {receipt : R} {id : I} {s t : Token} {error : IO.Error}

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
  apply Hydra.EST.bind_ok.mpr
  refine ⟨answer, t, run, ?_⟩
  rw [h.represents.lookup h.destination h.payload h.evidence id invalid frame]
  rfl

/-- Complete inventory from the single SELECT, with no duplicate identity. -/
public theorem Pending.inventory (h : Pending history scope raw state s t) :
    ∃ rows, (history.store scope : Store I D P R).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ r ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup := by
  obtain ⟨_, _, _, answer, rfl, scan, primary, run, count, fields⟩ := h.run
  obtain ⟨entries, keys⟩ := scopedEntries_scan scope scan primary
  have frame := PendingAnswer.of_table entries keys count fields
  obtain ⟨rows, decoded, complete, unique⟩ :=
    h.represents.pending h.key h.destination h.payload invalid frame
  refine ⟨rows, ?_, complete, unique⟩
  simp only [History.store]
  apply Hydra.EST.bind_ok.mpr
  refine ⟨answer, t, run, ?_⟩
  rw [decoded]
  rfl

section
omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]

/-- The commit table is determined by the raw INSERT rule. -/
public theorem Record.effect (h : Record history scope raw after state row s t) :
    after = (raw.record (encodeRow row)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

/-- A reply loss does not undo an independently established INSERT commit. -/
public theorem LostRecord.effect (h : LostRecord history scope raw after state row error s t) :
    after = (raw.record (encodeRow row)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

/-- A committed UPDATE retains every prior receipt. -/
public theorem Acknowledge.effect (h : Acknowledge history scope raw after state row receipt s t) :
    after = (raw.acknowledge (encodeRow row) (encode receipt)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

/-- The post-state of an independently established UPDATE commit also
determines retry behavior when the first client saw an error. -/
public theorem LostAcknowledge.effect
    (h : LostAcknowledge history scope raw after state row receipt error s t) :
    after = (raw.acknowledge (encodeRow row) (encode receipt)).2 := by
  obtain ⟨_, done, _⟩ := h.run
  exact done.effect.2

end

/-- Typed result of the production INSERT operation. -/
public theorem Record.result (h : Record history scope raw after state row s t) :
    (history.store scope : Store I D P R).record row s = .ok (state.record row).1 t := by
  obtain ⟨answer, done, run⟩ := h.run
  rw [record_sql h.toJournal, ← (h.represents.record h.key h.destination h.payload row).1]
  rw [done.effect.1] at run
  exact write_ok run

/-- Typed result of the production conditional UPDATE operation. -/
public theorem Acknowledge.result (h : Acknowledge history scope raw after state row receipt s t) :
    (history.store scope : Store I D P R).acknowledge row receipt s =
      .ok (state.acknowledge row receipt).1 t := by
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
omit [DecidableEq R]

/-- The typed ledger represents this exact raw post-state. -/
public theorem Record.committed (h : Record history scope raw after state row s t) :
    Represents after (state.record row).2 :=
  h.effect.symm ▸ (h.represents.record h.key h.destination h.payload row).2

/-- Retain an unobserved INSERT commit as the next starting state. -/
public theorem LostRecord.committed (h : LostRecord history scope raw after state row error s t) :
    Represents after (state.record row).2 :=
  h.effect.symm ▸ (h.represents.record h.key h.destination h.payload row).2

end

/-- The typed ledger carries the first exact receipt across this commit. -/
public theorem Acknowledge.committed (h : Acknowledge history scope raw after state row receipt s t) :
    Represents after (state.acknowledge row receipt).2 :=
  h.effect.symm ▸ (h.represents.acknowledge h.key h.destination h.payload h.evidence row receipt).2

/-- Retain an unobserved UPDATE commit as the next starting state. -/
public theorem LostAcknowledge.committed
    (h : LostAcknowledge history scope raw after state row receipt error s t) :
    Represents after (state.acknowledge row receipt).2 :=
  h.effect.symm ▸ (h.represents.acknowledge h.key h.destination h.payload h.evidence row receipt).2

/-- The database aborted this transaction. Equality concerns the cuts
immediately bracketing its own effect. Peer commits have separate cuts.
An error alone establishes neither abortion nor commitment. -/
public def Aborted (history : History) (scope : String) (raw after : Raw) (op : Mutation)
    (error : IO.Error) (s t : Token) : Prop :=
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
    {replacement : History} {next : State I D P R} {final : Raw} {offer : R} {u v : Token}
    (retry : Acknowledge replacement scope after final next row offer u v) :
    (replacement.store scope : Store I D P R).acknowledge row offer u =
      .ok (if receipt = offer then .replayed else .conflict) v ∧
      next row.id = some ⟨row.binding, some receipt⟩ ∧ Represents final next := by
  have eq := retry.represents.unique lost.committed lost.destination lost.payload lost.evidence
  have retained : next row.id = some ⟨row.binding, some receipt⟩ := by
    simp [eq, State.acknowledge, pending]
  have result := retry.result
  have kept := retry.committed
  simp [State.acknowledge, retained] at result kept
  exact ⟨result, retained, kept⟩

end Hydra.Controller.Notifications.Postgres
