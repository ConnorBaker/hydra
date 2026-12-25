module

public import HydraNotificationsJson.Recovery
public import Batteries.Data.List.Basic
public import HydraFoundation.Hex
public import HydraNotificationsJson.Journal
public import HydraNotifications.Notifications
import all HydraNotificationsJson.Journal
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotificationsJson.Recovery
import HydraFoundationProof.WP

namespace Hydra.Controller.Notifications.JournalJson

open Lean (FromJson ToJson toJson fromJson? Json)
open Hydra.WP Std.WP Hydra.Semantics

section Journal
variable {Destination Payload Receipt : Type}
  [ToJson Destination] [FromJson Destination]
  [ToJson Payload] [FromJson Payload]
  [ToJson Receipt] [FromJson Receipt]

private def Uniform {α : Type} (f : IO.Error → IO α) : Prop :=
  (∃ result, ∀ e, f e = pure result) ∨ (∀ e, f e = throw e)

private theorem throw_bind_io {α β : Type} (e : IO.Error) (f : α → IO β) :
    (throw e >>= f) = (throw e : IO β) :=
  funext fun s => (EIO.bind_throw_eq e f s).trans (EIO.throw_eq e s).symm

private theorem Uniform.bind {α β : Type} {f : IO.Error → IO α} {g : IO.Error → α → IO β}
    (first : Uniform f) (next : ∀ a, Uniform fun e => g e a) :
    Uniform fun e => f e >>= g e := by
  rcases first with ⟨a, ok⟩ | error
  · rcases next a with ⟨b, good⟩ | bad
    · exact .inl ⟨b, fun e => by simp only [ok, pure_bind]; exact good e⟩
    · exact .inr fun e => by simp only [ok, pure_bind]; exact bad e
  · exact .inr fun e => by simp only [error, throw_bind_io]

private theorem fields {α : Type} [FromJson α] [ToJson α] (field : String) :
    Uniform (α := α) fun e => decode e field := by
  unfold decode
  repeat' first | split | exact .inl ⟨_, fun _ => rfl⟩ | exact .inr fun _ => rfl | exact .inr fun _ => throw_bind_io _ _

end Journal

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]
  {raw : Raw} {state : State I D P R}

section
set_option experimental.vcgen true

/-- Equality of canonical fields reflects equality of the original values. -/
public theorem Canonical.injective {α : Type} [ToJson α] [FromJson α] (h : Canonical α) :
    Function.Injective (encode (α := α)) := by
  intro a b eq
  have same : (pure a : IO α) = pure b := by rw [← h a (.userError ""), ← h b (.userError ""), eq]
  obtain ⟨w⟩ := (inferInstance : Nonempty World)
  have ok := congrFun same w
  have ha : (pure a : IO α) w = .ok a w := by apply Triple.ok_of; vcgen
  have hb : (pure b : IO α) w = .ok b w := by apply Triple.ok_of; vcgen
  rw [ha, hb] at ok; exact (EST.Out.ok.inj ok).1

end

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
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (row : Occurrence I D P) :
    (raw.record (encodeRow row).id (encodeRow row).binding).1 = (state.record row.id row.binding).1 ∧
    Represents (raw.record (encodeRow row).id (encodeRow row).binding).2
      (state.record row.id row.binding).2 := by
  simp only [TwoStageLedger.Keyed.State.record, encodeRow, rep.atKey]
  cases state row.id with
  | none =>
    simp only [Option.map_none, updateEntry_eq_update]
    exact ⟨trivial, by simpa [encodeEntry] using rep.update key row.id ⟨row.binding, none⟩⟩
  | some entry =>
    simp only [Option.map_some, encodeEntry, (binding_injective dest payload).eq_iff]; exact ⟨trivial, rep⟩

variable [DecidableEq R]

/-- A replay must match the original receipt as well as the binding.
The caller remains responsible for validating the evidence on first acceptance. -/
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
    | none =>
      simp only [updateEntry_eq_update]
      exact ⟨rfl, by simpa [encodeEntry] using rep.update key row.id ⟨b, some receipt⟩⟩
    | some prior => simp only [Option.map_some, evidence.injective.eq_iff]; exact ⟨trivial, rep⟩

end Writes

omit [FromJson I] [FromJson D] [FromJson P] [FromJson R] in
private theorem Represents.pending_row (rep : Represents raw state) (r : RawRow)
    (present : (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending) :
    ∃ row : Occurrence I D P, encodeRow row = r := by
  rw [TwoStageLedger.Keyed.State.mem_pending_iff] at present
  obtain ⟨id, eq⟩ := rep.covered _ _ present
  rw [← eq, rep.atKey] at present
  obtain ⟨e, _, he⟩ := Option.map_eq_some_iff.mp present
  exact ⟨⟨id, e.binding⟩, (Occurrence.mk.injEq ..).mpr ⟨eq, (TwoStageLedger.Keyed.Entry.mk.inj he).1⟩⟩

omit [FromJson R] in
private theorem Represents.decode_lines (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator : String}
    {rows : List RawRow} {lines : List String}
    (sound : ∀ r ∈ rows, (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) rows lines) :
    ∃ typed : List (Occurrence I D P), typed.map encodeRow = rows ∧
      ∀ acc, List.mapM.loop (fun line => do
        let [id, dest, payload] := line.splitOn separator | throw invalid
        return Occurrence.mk (← decode invalid id)
          ⟨← decode invalid dest, ← decode invalid payload⟩) lines acc = pure (acc.reverse ++ typed) := by
  induction fields with
  | nil => exact ⟨[], rfl, fun acc => by rw [List.append_nil]; rfl⟩
  | @cons r line rs ls frame _ ih =>
    obtain ⟨row, rfl⟩ := rep.pending_row r (sound r (by simp))
    obtain ⟨tail, mapped, decoded⟩ := ih fun x hx => sound x (List.mem_cons_of_mem _ hx)
    refine ⟨row :: tail, by rw [List.map_cons, mapped], fun acc => ?_⟩
    rw [List.mapM.loop]
    simp only [decoded, List.reverse_cons, List.append_assoc, List.singleton_append,
      frame, encodeRow, encodeBinding, key row.id invalid,
      dest row.binding.destination invalid, payload row.binding.payload invalid, pure_bind]

omit [FromJson R] in
/-- Decoding preserves the order supplied by the query along with exact
membership and key uniqueness. No particular database ordering is assumed. -/
private theorem Represents.pending_ordered (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator answer : String}
    {rows : List RawRow} {lines : List String}
    (complete : ∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending)
    (once : (rows.map Occurrence.id).Nodup)
    (header : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) rows lines) :
    ∃ typed : List (Occurrence I D P),
      JournalJson.pending invalid separator answer = pure typed ∧
      (∀ r, r ∈ typed ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal state).pending) ∧
      (typed.map Occurrence.id).Nodup ∧ typed.map encodeRow = rows := by
  obtain ⟨typed, mapped, decoded⟩ := rep.decode_lines key dest payload invalid (fun r => (complete r).mp) fields
  refine ⟨typed, by simp only [JournalJson.pending, header, beq_self_eq_true, ↓reduceIte]; exact decoded [],
    fun row => ?_, ?_, mapped⟩
  · have inj : Function.Injective (encodeRow (I := I) (D := D) (P := P)) := fun r r' eq => by
      obtain ⟨a, b⟩ := Occurrence.mk.inj eq
      exact (Occurrence.mk.injEq ..).mpr ⟨key.injective a, binding_injective dest payload b⟩
    have mem : encodeRow row ∈ typed.map encodeRow ↔ row ∈ typed := by simp [List.mem_map, inj.eq_iff]
    rw [← mem, mapped, complete, TwoStageLedger.Keyed.State.mem_pending_iff, TwoStageLedger.Keyed.State.mem_pending_iff]
    simp only [encodeRow, rep.atKey]
    cases state row.id with
    | none => simp
    | some entry => obtain ⟨b, r⟩ := entry; cases r <;> simp [encodeEntry, (binding_injective dest payload).eq_iff]
  · rw [← mapped, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (congrArg encode eq)) once

omit [FromJson R] in
/-- Recover the complete, duplicate-free inventory required by a sweep. -/
public theorem Represents.pending (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator answer : String}
    (frame : PendingAnswer raw separator answer) :
    ∃ rows : List (Occurrence I D P),
      JournalJson.pending invalid separator answer = pure rows ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal state).pending) ∧
      (rows.map Occurrence.id).Nodup := by
  obtain ⟨rows, _, complete, once, header, fields⟩ := frame.snapshot
  obtain ⟨typed, decoded, exactRows, distinct, _⟩ := rep.pending_ordered key dest payload invalid
    (fun r => (complete r).trans (TwoStageLedger.Keyed.State.mem_pending_iff raw r.id r.binding).symm) once header fields
  exact ⟨typed, decoded, exactRows, distinct⟩

/-- Filtering and projection of the scan preserve key uniqueness and
cover the pending inventory of the selected scope. -/
private theorem selected_inventory {entries : Entries}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e)
    (unique : (entries.map Prod.fst).Nodup) :
    (∀ r, r ∈ selected entries ↔ (r.id, r.binding) ∈ (TwoStageLedger.Keyed.State.journal raw).pending) ∧
    ((selected entries).map Occurrence.id).Nodup := by
  refine ⟨fun ⟨k, b⟩ => ?_, ?_⟩
  · rw [TwoStageLedger.Keyed.State.mem_pending_iff, selected, List.mem_map]
    constructor
    · rintro ⟨⟨id, ⟨binding, receipt⟩⟩, good, eq⟩
      obtain ⟨hit, null⟩ := List.mem_filter.mp good
      cases eq; cases receipt
      · exact (scan _ _).mp hit
      · contradiction
    · exact fun hit => ⟨(k, ⟨b, none⟩), List.mem_filter.mpr ⟨(scan _ _).mpr hit, rfl⟩, rfl⟩
  · rw [selected, List.map_map]; exact unique.sublist (List.filter_sublist.map Prod.fst)

/-- Applying the null filter to a primary-key scan and faithfully framing
its projected rows supplies the raw inventory needed by the decoder. -/
public theorem PendingAnswer.of_table {entries : Entries} {lines : List String}
    {separator answer : String}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e)
    (unique : (entries.map Prod.fst).Nodup)
    (count : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) (selected entries) lines) :
    PendingAnswer raw separator answer :=
  let ⟨all, once⟩ := selected_inventory scan unique
  ⟨_, lines, fun r => (all r).trans (TwoStageLedger.Keyed.State.mem_pending_iff raw r.id r.binding),
    once, count, fields⟩

/-- The composite primary key supplies unique IDs after restricting to one
scope. Other journals can reuse the same ID. -/
public theorem scopedEntries_scan {rows : TableRows} {table : String → Raw}
    (scope : String)
    (scan : ∀ s k e, ((s, k), e) ∈ rows ↔ table s k = some e)
    (unique : (rows.map Prod.fst).Nodup) :
    (∀ k e, (k, e) ∈ scopedEntries rows scope ↔ table (encodeScope scope) k = some e) ∧
    ((scopedEntries rows scope).map Prod.fst).Nodup := by
  refine ⟨fun k e => by simp [scopedEntries, scan], ?_⟩
  have keys := unique.sublist ((List.filter_sublist (p := fun p : (String × String) × Entry String String String =>
    p.1.1 == encodeScope scope)).map Prod.fst)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at keys
  rw [scopedEntries, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ keys
  intro a b ha hb ne eq
  exact ne (Prod.ext ((beq_iff_eq.mp (List.mem_filter.mp ha).2).trans (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm) eq)

/-! ## Shared raw SQL adapter recovery kernel -/

namespace RawSql

/-- Engine-independent raw mutation operation carried by SQL notification adapters. -/
public inductive Op where
  | record (row : RawRow)
  | acknowledge (row : RawRow) (receipt : String)

/-- Raw ledger effect of a `RawSql.Op`. -/
@[expose] public def Op.apply (raw : Raw) : Op → WriteResult × Raw
  | .record row => raw.record row.id row.binding
  | .acknowledge row receipt => raw.acknowledge row.id row.binding receipt

section
set_option experimental.vcgen true

/-- Decoding a tagged write result preserves the world state after the SQL runner returns. -/
public theorem write_ok_of_tag {tag : WriteResult → String}
    {op : IO String} {decode : String → IO WriteResult}
    {s t : World} {result : WriteResult}
    (run : op s = .ok (tag result) t)
    (hdec : ∀ w, decode (tag result) w = .ok result w) :
    (op >>= decode) s = .ok result t := by
  rw [EIO.bind_of_ok _ run, hdec]

/-- A transport error returned by the SQL runner propagates unchanged through decoding. -/
public theorem write_error {op : IO String} {decode : String → IO WriteResult}
    {s t : World} {cause : IO.Error}
    (run : op s = .error cause t) :
    (op >>= decode) s = .error cause t :=
  EIO.bind_of_error _ run

end

section
variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]
  {raw after : Raw} {state : State I D P R}
  {row : Occurrence I D P} {receipt : R} {s t : World}

omit [FromJson I] in
/-- Generic lookup soundness shared by SQLite and PostgreSQL notification stores. -/
public theorem lookup_result {action : IO (Option (Entry D P R))} {query : IO String}
    {id : I} {answer : String} {invalid : IO.Error}
    (rep : Represents raw state)
    (dest : Canonical D) (payload : Canonical P) (evidence : Canonical R)
    (haction : action = (query >>= JournalJson.lookup invalid))
    (run : query s = .ok answer t)
    (frame : LookupAnswer (raw (encode id)) answer) :
    action s = .ok (state id) t := by
  rw [haction, EIO.bind_of_ok _ run, rep.lookup dest payload evidence id invalid frame]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

omit [FromJson R] in
/-- Generic pending-inventory soundness shared by SQLite and PostgreSQL notification stores. -/
public theorem pending_inventory {scope separator : String} {invalid : IO.Error}
    {action : IO (List (Occurrence I D P))} {query : IO String}
    (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (haction : action = (query >>= JournalJson.pending invalid separator))
    (table : String → Raw) (entries : TableRows) (lines : List String) (answer : String)
    (htable : table (encodeScope scope) = raw)
    (scan : ∀ j k e, ((j, k), e) ∈ entries ↔ table j k = some e)
    (unique : (entries.map Prod.fst).Nodup)
    (run : query s = .ok answer t)
    (count : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) (selected (scopedEntries entries scope)) lines) :
    ∃ rows, action s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧
      (rows.map Occurrence.id).Nodup := by
  subst htable
  obtain ⟨filtered, keys⟩ := scopedEntries_scan scope scan unique
  obtain ⟨rows, decoded, complete, distinct⟩ :=
    rep.pending key dest payload invalid (PendingAnswer.of_table filtered keys count fields)
  refine ⟨rows, ?_, complete, distinct⟩
  rw [haction, EIO.bind_of_ok _ run, decoded]
  set_option experimental.vcgen true in apply Triple.ok_of; vcgen

/-- Propagate a transport error on a write operation. -/
public theorem lost_result {action : IO WriteResult} {op : IO String}
    {decode : String → IO WriteResult} {cause : IO.Error}
    (haction : action = (op >>= decode))
    (run : op s = .error cause t) :
    action s = .error cause t :=
  haction ▸ write_error run

variable [DecidableEq I] [DecidableEq D] [DecidableEq P]

omit [FromJson R] in
/-- Interpret a durable record cut independently of reply delivery. -/
public theorem record_committed (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (heff : after = (raw.record (encodeRow row).id (encodeRow row).binding).2) :
    Represents after (state.record row.id row.binding).2 :=
  heff.symm ▸ (rep.record key dest payload row).2

omit [FromJson R] in
/-- Typed result of a committed record operation. -/
public theorem record_result {tag : WriteResult → String}
    {action : IO WriteResult} {op : IO String}
    {decode : String → IO WriteResult}
    (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (haction : action = (op >>= decode))
    (run : op s = .ok (tag (raw.record (encodeRow row).id (encodeRow row).binding).1) t)
    (hdec : ∀ w r, decode (tag r) w = .ok r w) :
    action s = .ok (state.record row.id row.binding).1 t := by
  rw [haction, ← (rep.record key dest payload row).1]
  exact write_ok_of_tag run (fun w => hdec w _)

variable [DecidableEq R]

/-- Interpret a durable acknowledge cut independently of reply delivery. -/
public theorem acknowledge_committed (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (evidence : Canonical R)
    (heff : after = (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).2) :
    Represents after (state.acknowledge row.id row.binding receipt).2 :=
  heff.symm ▸ (rep.acknowledge key dest payload evidence row receipt).2

/-- Typed result of a committed conditional acknowledge operation. -/
public theorem acknowledge_result {tag : WriteResult → String}
    {action : IO WriteResult} {op : IO String}
    {decode : String → IO WriteResult}
    (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (evidence : Canonical R)
    (haction : action = (op >>= decode))
    (run : op s = .ok (tag (raw.acknowledge (encodeRow row).id (encodeRow row).binding (encode receipt)).1) t)
    (hdec : ∀ w r, decode (tag r) w = .ok r w) :
    action s = .ok (state.acknowledge row.id row.binding receipt).1 t := by
  rw [haction, ← (rep.acknowledge key dest payload evidence row receipt).1]
  exact write_ok_of_tag run (fun w => hdec w _)

end

end RawSql

end Hydra.Controller.Notifications.JournalJson
