module

public import HydraNotificationsJson.Recovery
public import Batteries.Data.List.Basic
public import HydraFoundation.Hex
public import HydraNotificationsJson.Journal
public import HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
public import HydraFoundationProof.WP
import all HydraNotificationsJson.Journal
import all HydraNotifications.Notifications
import all HydraNotificationsJson.Recovery

namespace Hydra.Controller.Notifications.JournalJson

open Lean (FromJson ToJson toJson fromJson? Json)
open Hydra.WP Std.WP Hydra.Semantics

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]
  {raw : Raw} {state : State I D P R}

/-- Equality of canonical fields reflects equality of the original values. -/
public theorem Canonical.injective {α : Type} [ToJson α] [FromJson α] (h : Canonical α) :
    Function.Injective (encode (α := α)) := by
  intro a b eq
  have same : (pure a : IO α) = pure b := by rw [← h a (.userError ""), ← h b (.userError ""), eq]
  obtain ⟨w⟩ := (inferInstance : Nonempty World)
  have ok := congrFun same w
  set_option experimental.vcgen true in
  have ha : (pure a : IO α) w = .ok a w := by apply Triple.ok_of; vcgen
  set_option experimental.vcgen true in
  have hb : (pure b : IO α) w = .ok b w := by apply Triple.ok_of; vcgen
  rw [ha, hb] at ok; exact (EST.Out.ok.inj ok).1

private theorem binding_injective (dest : Canonical D) (payload : Canonical P) :
    Function.Injective (encodeBinding (D := D) (P := P)) := by
  rintro ⟨d, p⟩ ⟨d', p'⟩ eq; obtain ⟨hd, hp⟩ := Binding.mk.inj eq
  exact (Binding.mk.injEq ..).mpr ⟨dest.injective hd, payload.injective hp⟩

omit [FromJson I] in
/-- Reopening the same raw history with unchanged codecs fixes every entry. -/
public theorem Represents.unique (rep : Represents raw state) {other : State I D P R}
    (rep' : Represents raw other) (dest : Canonical D) (payload : Canonical P)
    (receipt : Canonical R) : state = other := by
  funext id
  have inj : Function.Injective (encodeEntry (D := D) (P := P) (R := R)) := by
    rintro ⟨b, r⟩ ⟨b', r'⟩ same; obtain ⟨hb, hr⟩ := TwoStageLedger.Keyed.Entry.mk.inj same
    exact (TwoStageLedger.Keyed.Entry.mk.injEq ..).mpr ⟨binding_injective dest payload hb, Option.map_injective receipt.injective hr⟩
  exact Option.map_injective inj ((rep.atKey id).symm.trans (rep'.atKey id))

omit [FromJson I] in
/-- The shared lookup decoder returns the original entry including its receipt. -/
public theorem Represents.lookup (rep : Represents raw state)
    (dest : Canonical D) (payload : Canonical P) (receipt : Canonical R)
    (id : I) (invalid : IO.Error) {answer : String}
    (frame : LookupAnswer (raw (encode id)) answer) :
    JournalJson.lookup invalid answer = pure (state id) := by
  rw [rep.atKey] at frame
  cases found : state id with
  | none => simp only [found, Option.map_none, LookupAnswer] at frame; simp [JournalJson.lookup, frame]
  | some entry =>
    obtain ⟨b, r⟩ := entry
    simp only [found, Option.map_some, LookupAnswer, encodeEntry, encodeBinding] at frame
    obtain ⟨present, fields, marker⟩ := frame
    simp only [JournalJson.lookup, beq_iff_eq, present, ↓reduceIte, fields]
    cases r with
    | none => simp [dest b.destination invalid, payload b.payload invalid]
    | some r => simp [marker (encode r) rfl, dest b.destination invalid, payload b.payload invalid, receipt r invalid]

section Writes
variable [DecidableEq I]

omit [FromJson D] [FromJson P] [FromJson R] in
private theorem Represents.update (rep : Represents raw state) (key : Canonical I)
    (id : I) (entry : Entry D P R) :
    Represents (Function.update raw (encode id) (some (encodeEntry entry)))
      (Function.update state id (some entry)) where
  atKey other := by
    by_cases eq : other = id
    · subst other; simp
    · rw [Function.update_of_ne eq, Function.update_of_ne (key.injective.ne eq), rep.atKey]
  covered other e found := by
    by_cases eq : other = encode id
    · exact ⟨id, eq.symm⟩
    · rw [Function.update_of_ne eq] at found; exact rep.covered _ _ found

private theorem updateEntry_eq_update {α β γ : Type} [DecidableEq α]
    (f : TwoStageLedger.Keyed.State α β γ) (k : α) (v : Option (TwoStageLedger.Keyed.Entry β γ)) :
    TwoStageLedger.Keyed.updateEntry f k v = Function.update f k v := by
  funext x; by_cases hx : x = k <;> simp [TwoStageLedger.Keyed.updateEntry, Function.update, hx]

variable [DecidableEq D] [DecidableEq P]
omit [FromJson R] in
/-- Comparing encoded bindings yields the same insert, replay or conflict. -/
public theorem Represents.record (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (row : Occurrence I D P) :
    (raw.record (encodeRow row).id (encodeRow row).binding).1 = (state.record row.id row.binding).1 ∧
    Represents (raw.record (encodeRow row).id (encodeRow row).binding).2 (state.record row.id row.binding).2 := by
  simp only [TwoStageLedger.Keyed.State.record, encodeRow, rep.atKey]
  cases state row.id with
  | none => simp only [Option.map_none, updateEntry_eq_update]; exact ⟨trivial, by simpa [encodeEntry] using rep.update key row.id ⟨row.binding, none⟩⟩
  | some _ => simp only [Option.map_some, encodeEntry, (binding_injective dest payload).eq_iff]; exact ⟨trivial, rep⟩

variable [DecidableEq R]
/-- A replay must match the original receipt as well as the binding. -/
public theorem Represents.acknowledge (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (evidence : Canonical R)
    (row : Occurrence I D P) (receipt : R) :
    (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).1 =
      (state.acknowledge row.id row.binding receipt).1 ∧
    Represents (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2
      (state.acknowledge row.id row.binding receipt).2 := by
  simp only [TwoStageLedger.Keyed.State.acknowledge, encodeRow, rep.atKey]
  cases state row.id with
  | none => exact ⟨rfl, rep⟩
  | some entry =>
    obtain ⟨b, r⟩ := entry
    simp only [Option.map_some, encodeEntry, ne_eq, (binding_injective dest payload).eq_iff]
    split; · exact ⟨rfl, rep⟩
    cases r with
    | none => simp only [updateEntry_eq_update]; exact ⟨rfl, by simpa [encodeEntry] using rep.update key row.id ⟨b, some receipt⟩⟩
    | some _ => simp only [Option.map_some, evidence.injective.eq_iff]; exact ⟨trivial, rep⟩

end Writes

omit [FromJson I] [FromJson D] [FromJson P] [FromJson R] in
private theorem Represents.pending_row (rep : Represents raw state) (r : RawRow)
    (present : (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending) :
    ∃ row : Occurrence I D P, encodeRow row = r := by
  rw [TwoStageLedger.Keyed.State.mem_pending_iff] at present
  obtain ⟨id, eq⟩ := rep.covered _ _ present; rw [← eq, rep.atKey] at present
  obtain ⟨e, _, he⟩ := Option.map_eq_some_iff.mp present
  exact ⟨⟨id, e.binding⟩, (Occurrence.mk.injEq ..).mpr ⟨eq, (TwoStageLedger.Keyed.Entry.mk.inj he).1⟩⟩

omit [FromJson R] in
private theorem Represents.decode_lines (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (invalid : IO.Error)
    {separator : String} {rows : List RawRow} {lines : List String}
    (sound : ∀ r ∈ rows, (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) rows lines) :
    ∃ typed : List (Occurrence I D P), typed.map encodeRow = rows ∧
      ∀ acc, List.mapM.loop (fun line => do
        let [id, dest, payload] := line.splitOn separator | throw invalid
        return Occurrence.mk (← decode invalid id) ⟨← decode invalid dest, ← decode invalid payload⟩) lines acc =
        pure (acc.reverse ++ typed) := by
  induction fields with
  | nil => exact ⟨[], rfl, fun acc => by rw [List.append_nil]; rfl⟩
  | @cons r _ _ _ frame _ ih =>
    obtain ⟨row, rfl⟩ := rep.pending_row r (sound r (by simp))
    obtain ⟨tail, mapped, decoded⟩ := ih fun x hx => sound x (List.mem_cons_of_mem _ hx)
    refine ⟨row :: tail, by rw [List.map_cons, mapped], fun acc => ?_⟩
    rw [List.mapM.loop]
    simp only [decoded, List.reverse_cons, List.append_assoc, List.singleton_append, frame, encodeRow,
      encodeBinding, key row.id invalid, dest row.binding.destination invalid, payload row.binding.payload invalid, pure_bind]

omit [FromJson R] in
/-- Recover the complete, duplicate-free inventory required by a sweep. -/
public theorem Represents.pending (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator answer : String} (frame : PendingAnswer raw separator answer) :
    ∃ rows : List (Occurrence I D P),
      JournalJson.pending invalid separator answer = pure rows ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal state).pending) ∧
      (rows.map Occurrence.id).Nodup := by
  obtain ⟨rows, lines, complete, once, header, fields⟩ := frame.snapshot
  have complete' := fun r => (complete r).trans (TwoStageLedger.Keyed.State.mem_pending_iff raw r.id r.binding).symm
  obtain ⟨typed, mapped, decoded⟩ := rep.decode_lines key dest payload invalid (fun r => (complete' r).mp) fields
  refine ⟨typed, by simp only [JournalJson.pending, header, beq_self_eq_true, ↓reduceIte]; exact decoded [], fun row => ?_, ?_⟩
  · have inj : Function.Injective (encodeRow (I := I) (D := D) (P := P)) := fun _ _ eq => by
      obtain ⟨a, b⟩ := Occurrence.mk.inj eq
      exact (Occurrence.mk.injEq ..).mpr ⟨key.injective a, binding_injective dest payload b⟩
    have mem : encodeRow row ∈ typed.map encodeRow ↔ row ∈ typed := by simp [List.mem_map, inj.eq_iff]
    rw [← mem, mapped, complete', TwoStageLedger.Keyed.State.mem_pending_iff, TwoStageLedger.Keyed.State.mem_pending_iff]
    simp only [encodeRow, rep.atKey]
    cases state row.id with
    | none => simp
    | some entry => obtain ⟨_, r⟩ := entry; cases r <;> simp [encodeEntry, (binding_injective dest payload).eq_iff]
  · rw [← mapped, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (congrArg encode eq)) once

private theorem selected_inventory {entries : Entries}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e) (unique : (entries.map Prod.fst).Nodup) :
    (∀ r, r ∈ selected entries ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending) ∧
    ((selected entries).map Occurrence.id).Nodup := by
  refine ⟨fun ⟨k, b⟩ => ?_, by rw [selected, List.map_map]; exact unique.sublist (List.filter_sublist.map Prod.fst)⟩
  rw [TwoStageLedger.Keyed.State.mem_pending_iff, selected, List.mem_map]
  exact ⟨fun ⟨⟨_, ⟨_, receipt⟩⟩, good, eq⟩ => by
      obtain ⟨hit, _⟩ := List.mem_filter.mp good; cases eq; cases receipt <;> [exact (scan _ _).mp hit; contradiction],
    fun hit => ⟨(k, ⟨b, none⟩), List.mem_filter.mpr ⟨(scan _ _).mpr hit, rfl⟩, rfl⟩⟩

/-- Applying the null filter to a primary-key scan supplies the raw inventory. -/
public theorem PendingAnswer.of_table {entries : Entries} {lines : List String} {separator answer : String}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e) (unique : (entries.map Prod.fst).Nodup)
    (count : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) (selected entries) lines) :
    PendingAnswer raw separator answer :=
  let ⟨all, once⟩ := selected_inventory scan unique
  ⟨_, lines, fun r => (all r).trans (TwoStageLedger.Keyed.State.mem_pending_iff raw r.id r.binding), once, count, fields⟩

/-- The composite primary key supplies unique IDs after restricting to one scope. -/
public theorem scopedEntries_scan {rows : TableRows} {table : String → Raw} (scope : String)
    (scan : ∀ s k e, ((s, k), e) ∈ rows ↔ table s k = some e) (unique : (rows.map Prod.fst).Nodup) :
    (∀ k e, (k, e) ∈ scopedEntries rows scope ↔ table (encodeScope scope) k = some e) ∧
    ((scopedEntries rows scope).map Prod.fst).Nodup := by
  refine ⟨fun k e => by simp [scopedEntries, scan], ?_⟩
  have keys := unique.sublist ((List.filter_sublist (p := fun p : (String × String) × Entry String String String =>
    p.1.1 == encodeScope scope)).map Prod.fst)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at keys
  rw [scopedEntries, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (Prod.ext
    ((beq_iff_eq.mp (List.mem_filter.mp ha).2).trans (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm) eq)) keys

/-! ## Shared raw SQL adapter recovery kernel -/

namespace RawSql

/-- Every canonical SQL tag decodes without changing world state. -/
public theorem decodeTag_ok {invalid : IO.Error} (result : WriteResult) :
    decodeTag invalid (encodeTag result) = pure result := by
  cases result <;> rfl

/-- A batch of canonical replies preserves order, multiplicity and cardinality. -/
public theorem decodeBatch_ok (invalid : IO.Error) (results : Array WriteResult) :
    decodeBatch invalid results.size (results.map encodeTag).toList = pure results := by
  simp only [decodeBatch, Array.length_toList, Array.size_map, beq_self_eq_true, ↓reduceIte,
    Array.toArray_toList, Array.mapM_map, Function.comp_def, decodeTag_ok]
  exact (Array.mapM_pure (f := id) (xs := results)).trans (congrArg pure (Array.map_id results))

/-- Shared single-snapshot pending-inventory framing contract parameterized by the read predicate. -/
public def PendingFrameOf (separator scope : String) (raw : Raw) (read : String → Prop) : Prop :=
  ∃ (table : String → Raw) (entries : TableRows) (lines : List String) (answer : String),
    table (encodeScope scope) = raw ∧
    (∀ j k e, ((j, k), e) ∈ entries ↔ table j k = some e) ∧
    (entries.map Prod.fst).Nodup ∧ read answer ∧
    answer.splitOn "\n" = toString lines.length :: lines ∧
    List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) (selected (scopedEntries entries scope)) lines

/-- Shared raw-SQL codecs and representation invariant for both SQLite and PostgreSQL. -/
public structure JournalSpec
    (raw : Raw) (state : State I D P R) : Prop where
  rep : Represents raw state
  key : Canonical I
  dest : Canonical D
  payload : Canonical P
  evidence : Canonical R

/-- Parameterized conditional-write contract for any SQL notification adapter. -/
public structure RecordSpec
    (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (op : IO String) (s t : World) : Prop extends JournalSpec raw state where
  effect : after = (raw.record (encodeRow row).id (encodeRow row).binding).2
  run : op s = .ok (encodeTag (raw.record (encodeRow row).id (encodeRow row).binding).1) t

/-- Parameterized lost-reply conditional-record contract. -/
public structure LostRecordSpec
    (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (op : IO String) (cause : IO.Error) (s t : World) : Prop extends JournalSpec raw state where
  effect : after = (raw.record (encodeRow row).id (encodeRow row).binding).2
  run : op s = .error cause t

/-- Parameterized conditional-acknowledge contract. -/
public structure AcknowledgeSpec
    (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (receipt : R) (op : IO String) (s t : World) : Prop extends JournalSpec raw state where
  effect : after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2
  run : op s = .ok (encodeTag (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).1) t

/-- Parameterized lost-reply conditional-acknowledge contract. -/
public structure LostAcknowledgeSpec
    (raw after : Raw) (state : State I D P R)
    (row : Occurrence I D P) (receipt : R) (op : IO String) (cause : IO.Error) (s t : World) : Prop extends JournalSpec raw state where
  effect : after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2
  run : op s = .error cause t

/-- Parameterized single-key lookup contract. -/
public structure LookupSpec
    (raw : Raw) (state : State I D P R) (id : I) (query : IO String) (s t : World) : Prop extends JournalSpec raw state where
  run : ∃ answer, LookupAnswer (raw (encode id)) answer ∧ query s = .ok answer t

/-- Parameterized pending-inventory scan contract. -/
public structure PendingSpec
    (separator scope : String) (raw : Raw) (state : State I D P R)
    (query : IO String) (s t : World) : Prop extends JournalSpec raw state where
  run : PendingFrameOf separator scope raw (fun answer => query s = .ok answer t)

section
variable {after : Raw} {row : Occurrence I D P} {receipt : R} {s t : World}

/-- Generic lookup soundness shared by SQLite and PostgreSQL notification stores. -/
public theorem LookupSpec.result {id : I} {query : IO String} {action : IO (Option (Entry D P R))}
    {invalid : IO.Error} (h : LookupSpec raw state id query s t)
    (haction : action = (query >>= JournalJson.lookup invalid)) :
    action s = .ok (state id) t := by
  obtain ⟨_, frame, run⟩ := h.run
  rw [haction, EIO.bind_of_ok _ run, h.rep.lookup h.dest h.payload h.evidence id invalid frame]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

/-- Generic pending-inventory soundness shared by SQLite and PostgreSQL notification stores. -/
public theorem PendingSpec.inventory {scope separator : String} {invalid : IO.Error}
    {query : IO String} {action : IO (List (Occurrence I D P))}
    (h : PendingSpec separator scope raw state query s t)
    (haction : action = (query >>= JournalJson.pending invalid separator)) :
    ∃ rows, action s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup := by
  obtain ⟨table, entries, lines, answer, htable, scan, unique, run, count, fields⟩ := h.run
  subst htable
  obtain ⟨filtered, keys⟩ := scopedEntries_scan scope scan unique
  obtain ⟨rows, decoded, complete, distinct⟩ :=
    h.rep.pending h.key h.dest h.payload invalid (PendingAnswer.of_table filtered keys count fields)
  refine ⟨rows, ?_, complete, distinct⟩
  rw [haction, EIO.bind_of_ok _ run, decoded]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

/-- Propagate a transport error on a write operation. -/
public theorem lost_result {action : IO WriteResult} {op : IO String}
    {decode : String → IO WriteResult} {cause : IO.Error}
    (haction : action = (op >>= decode)) (run : op s = .error cause t) :
    action s = .error cause t := haction ▸ EIO.bind_of_error _ run

variable [DecidableEq I] [DecidableEq D] [DecidableEq P]

/-- Interpret a durable record cut independently of reply delivery. -/
public theorem RecordSpec.committed {op : IO String}
    (h : RecordSpec raw after state row op s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect.symm ▸ (h.rep.record h.key h.dest h.payload row).2

/-- Interpret a lost-reply durable record cut independently of reply delivery. -/
public theorem LostRecordSpec.committed {op : IO String} {cause : IO.Error}
    (h : LostRecordSpec raw after state row op cause s t) :
    Represents after (state.record row.id row.binding).2 :=
  h.effect.symm ▸ (h.rep.record h.key h.dest h.payload row).2

/-- Typed result of a committed record operation. -/
public theorem RecordSpec.result {invalid : IO.Error} {op : IO String} {action : IO WriteResult}
    (h : RecordSpec raw after state row op s t)
    (haction : action = (op >>= decodeTag invalid)) :
    action s = .ok (state.record row.id row.binding).1 t := by
  rw [haction, ← (h.rep.record h.key h.dest h.payload row).1, EIO.bind_of_ok _ h.run, decodeTag_ok, EIO.pure_eq]

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] in
/-- Propagate a transport error on a record operation. -/
public theorem LostRecordSpec.result {invalid : IO.Error} {op : IO String} {action : IO WriteResult}
    {cause : IO.Error} (h : LostRecordSpec raw after state row op cause s t)
    (haction : action = (op >>= decodeTag invalid)) :
    action s = .error cause t := lost_result haction h.run

variable [DecidableEq R]

/-- Interpret a durable acknowledge cut independently of reply delivery. -/
public theorem AcknowledgeSpec.committed {op : IO String}
    (h : AcknowledgeSpec raw after state row receipt op s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect.symm ▸ (h.rep.acknowledge h.key h.dest h.payload h.evidence row receipt).2

/-- Interpret a lost-reply durable acknowledge cut independently of reply delivery. -/
public theorem LostAcknowledgeSpec.committed {op : IO String} {cause : IO.Error}
    (h : LostAcknowledgeSpec raw after state row receipt op cause s t) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  h.effect.symm ▸ (h.rep.acknowledge h.key h.dest h.payload h.evidence row receipt).2

/-- Typed result of a committed conditional acknowledge operation. -/
public theorem AcknowledgeSpec.result {invalid : IO.Error} {op : IO String} {action : IO WriteResult}
    (h : AcknowledgeSpec raw after state row receipt op s t)
    (haction : action = (op >>= decodeTag invalid)) :
    action s = .ok (state.acknowledge row.id row.binding receipt).1 t := by
  rw [haction, ← (h.rep.acknowledge h.key h.dest h.payload h.evidence row receipt).1, EIO.bind_of_ok _ h.run, decodeTag_ok, EIO.pure_eq]

omit [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R] in
/-- Propagate a transport error on an acknowledge operation. -/
public theorem LostAcknowledgeSpec.result {invalid : IO.Error} {op : IO String} {action : IO WriteResult}
    {cause : IO.Error} (h : LostAcknowledgeSpec raw after state row receipt op cause s t)
    (haction : action = (op >>= decodeTag invalid)) :
    action s = .error cause t := lost_result haction h.run

end

/-- Backend-neutral raw SQL operations backing a notification `Store` adapter. -/
public structure Ops (I D P R : Type) where
  separator : String
  invalid : IO.Error
  recordOp : Occurrence I D P → IO String
  acknowledgeOp : Occurrence I D P → R → IO String
  recordBatchOp : Array (Occurrence I D P) → IO (List String)
  acknowledgeBatchOp : Array (Occurrence I D P × R) → IO (List String)
  lookupOp : I → IO String
  pendingOp : IO String

/-- The raw calls on canonical rows, without the runtime round-trip checks. -/
public def Backend.ops (sql : Backend) : Ops I D P R where
  separator := sql.separator
  invalid := sql.invalid
  recordOp row := sql.write (encodeRow row) none
  acknowledgeOp row receipt := sql.write (encodeRow row) (some (encode receipt))
  recordBatchOp rows := sql.runBatch (rows.map fun row => (encodeRow row, none))
  acknowledgeBatchOp rows := sql.runBatch (rows.map fun pair => (encodeRow pair.1, some (encode pair.2)))
  lookupOp id := sql.lookup (encode id)
  pendingOp := sql.pending

/-- Soundness witness tying a backend `Store` to its raw SQL operations
under canonical codecs (`JournalSpec`). -/
public structure Refines
    [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
    (store : Store I D P R) (ops : Ops I D P R) : Prop where
  record_eq : ∀ {raw : Raw} {state : State I D P R}, JournalSpec raw state → ∀ row,
    store.record row = (ops.recordOp row >>= decodeTag ops.invalid)
  acknowledge_eq : ∀ {raw : Raw} {state : State I D P R}, JournalSpec raw state → ∀ row receipt,
    store.acknowledge row receipt = (ops.acknowledgeOp row receipt >>= decodeTag ops.invalid)
  recordBatch_eq : ∀ {raw : Raw} {state : State I D P R}, JournalSpec raw state →
    store.recordBatch? = some fun rows => ops.recordBatchOp rows >>= decodeBatch ops.invalid rows.size
  acknowledgeBatch_eq : ∀ {raw : Raw} {state : State I D P R}, JournalSpec raw state →
    store.acknowledgeBatch? = some fun rows => ops.acknowledgeBatchOp rows >>= decodeBatch ops.invalid rows.size
  lookup_eq : ∀ {raw : Raw} {state : State I D P R}, JournalSpec raw state → ∀ id,
    store.lookup id = (ops.lookupOp id >>= JournalJson.lookup ops.invalid)
  pending_eq : store.pending = (ops.pendingOp >>= JournalJson.pending ops.invalid ops.separator)

section
variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]
  {store : Store I D P R} {ops : Ops I D P R} {after : Raw}
  {row : Occurrence I D P} {receipt : R} {id : I} {cause : IO.Error} {s t : World}

private theorem encodeLiteral_ok {α : Type} [DecidableEq α] [ToJson α] [FromJson α]
    (valid : Canonical α) (sql : Backend) (value : α) : encodeLiteral sql value = pure (encode value) := by
  simp [encodeLiteral, valid value sql.invalid]

omit [DecidableEq R] in
private theorem checkedRow_ok (j : JournalSpec raw state) (sql : Backend) (row : Occurrence I D P) :
    checkedRow sql row = pure (encodeRow row) := by
  simp only [checkedRow, encodeLiteral_ok j.key, encodeLiteral_ok j.dest, encodeLiteral_ok j.payload,
    pure_bind, encodeRow, encodeBinding]

/-- The checked store makes exactly the canonical raw calls, including one
ordered backend call for each nonempty batch, not a loop of single writes. -/
public theorem storeOf_refines (sql : Backend) :
    Refines (storeOf sql : Store I D P R) sql.ops where
  record_eq j row := by simp only [storeOf, Backend.ops, checkedRow_ok j, pure_bind]
  acknowledge_eq j row receipt := by
    simp only [storeOf, Backend.ops, checkedRow_ok j, encodeLiteral_ok j.evidence, pure_bind]
  recordBatch_eq j := by simp only [storeOf, Backend.ops, checkedRow_ok j, pure_bind, Array.mapM_pure]
  acknowledgeBatch_eq j := by
    simp only [storeOf, Backend.ops, checkedRow_ok j, encodeLiteral_ok j.evidence, pure_bind, Array.mapM_pure]
  lookup_eq j id := by simp only [storeOf, Backend.ops, encodeLiteral_ok j.key, pure_bind]
  pending_eq := rfl

public theorem RecordSpec.result_of (hr : Refines store ops)
    (h : RecordSpec raw after state row (ops.recordOp row) s t) :
    store.record row s = .ok (state.record row.id row.binding).1 t :=
  h.result (hr.record_eq h.toJournalSpec row)

public theorem LostRecordSpec.result_of (hr : Refines store ops)
    (h : LostRecordSpec raw after state row (ops.recordOp row) cause s t) :
    store.record row s = .error cause t :=
  h.result (hr.record_eq h.toJournalSpec row)

public theorem AcknowledgeSpec.result_of (hr : Refines store ops)
    (h : AcknowledgeSpec raw after state row receipt (ops.acknowledgeOp row receipt) s t) :
    store.acknowledge row receipt s = .ok (state.acknowledge row.id row.binding receipt).1 t :=
  h.result (hr.acknowledge_eq h.toJournalSpec row receipt)

public theorem LostAcknowledgeSpec.result_of (hr : Refines store ops)
    (h : LostAcknowledgeSpec raw after state row receipt (ops.acknowledgeOp row receipt) cause s t) :
    store.acknowledge row receipt s = .error cause t :=
  h.result (hr.acknowledge_eq h.toJournalSpec row receipt)

public theorem LookupSpec.result_of (hr : Refines store ops)
    (h : LookupSpec raw state id (ops.lookupOp id) s t) :
    store.lookup id s = .ok (state id) t :=
  h.result (hr.lookup_eq h.toJournalSpec id)

public theorem PendingSpec.inventory_of (hr : Refines store ops)
    (h : PendingSpec ops.separator scope raw state ops.pendingOp s t) :
    ∃ rows, store.pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup :=
  h.inventory hr.pending_eq

end

end RawSql

end Hydra.Controller.Notifications.JournalJson
