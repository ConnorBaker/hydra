module

public import Batteries.Data.List.Basic
public import HydraFoundation.Hex
public import HydraNotificationsJson.Journal
import all HydraNotificationsJson.Journal
import all HydraNotifications.Notifications
import all Init.System.IO
import all Init.System.ST

/-! Compare the SQL journal's hexadecimal fields with the notification state.
The provider selects one scope and supplies a snapshot and faithful output
framing. Replacement requires continuity of that scope and its codecs.
The write laws concern the raw comparisons at one committed state. -/

namespace Hydra.Controller.Notifications.JournalJson

open Lean (ToJson FromJson)

/-- The entries for a single encoded scope, keyed by encoded identity. -/
public abbrev Raw := State String String String String

/-- The three fields selected for a pending entry. -/
public abbrev RawRow := Occurrence String String String

/-- Scope uses the UTF-8 bytes of the name without a JSON wrapper. -/
public def encodeScope (scope : String) := Hex.encode scope.toUTF8

/-- Assume the configured codec reads its own output exactly. This says
nothing about other spellings or whether external rows belong to this journal. -/
public def Canonical (α : Type) [ToJson α] [FromJson α] : Prop :=
  ∀ (a : α) (e : IO.Error), decode e (encode a) = pure a

/-- Output framing for absence, a null receipt or the actual stored receipt. -/
public def LookupAnswer (entry : Option (Entry String String String)) (answer : String) : Prop :=
  match entry with
  | none => answer = "absent"
  | some e => answer ≠ "absent" ∧
      answer.splitOn ":" = [e.binding.destination, e.binding.payload, e.receipt.getD "-"] ∧
      ∀ r, e.receipt = some r → r ≠ "-"

/-- The query enumerates every pending raw row once. A matching count
alone cannot exclude a duplicate in place of an omitted row. -/
public structure PendingAnswer (raw : Raw) (separator answer : String) : Prop where
  snapshot : ∃ (rows : List RawRow) (lines : List String),
    (∀ r, r ∈ rows ↔ r ∈ raw.journal.pending) ∧
    (rows.map Occurrence.id).Nodup ∧
    answer.splitOn "\n" = toString lines.length :: lines ∧
    List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) rows lines

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- The two immutable columns checked on both writes. -/
public def encodeBinding (b : Binding D P) : Binding String String :=
  ⟨encode b.destination, encode b.payload⟩

/-- Encode the key and both binding columns independently. -/
public def encodeRow (row : Occurrence I D P) : RawRow :=
  ⟨encode row.id, encodeBinding row.binding⟩

/-- A SQL null marks a missing receipt. Preserve the exact first receipt otherwise. -/
public def encodeEntry (entry : Entry D P R) : Entry String String String :=
  ⟨encodeBinding entry.binding, entry.receipt.map encode⟩

/-- Every typed lookup agrees, including absence. Coverage also excludes
foreign keys invisible to typed lookup that a full scan would encounter. -/
public structure Represents (raw : Raw) (state : State I D P R) : Prop where
  /-- Lookup at each encoded key agrees with encoding the typed entry, including absence. -/
  atKey : ∀ id, raw (encode id) = (state id).map encodeEntry
  /-- Every stored key comes from a typed identifier, so a scan cannot reveal an extra key. -/
  covered : ∀ key e, raw key = some e → ∃ id : I, encode id = key

variable {raw : Raw} {state : State I D P R}

/-- Equality of canonical fields reflects equality of the original values. -/
public theorem Canonical.injective {α : Type} [ToJson α] [FromJson α] (h : Canonical α) :
    Function.Injective (encode (α := α)) := by
  intro a b eq
  have same : (pure a : IO α) = pure b := by
    rw [← h a (.userError ""), ← h b (.userError ""), eq]
  obtain ⟨w⟩ := (inferInstance : Nonempty (ST.Internal.Void IO.RealWorld))
  have ok := congrFun same w
  change EST.Out.ok (ε := IO.Error) a w = .ok b w at ok
  exact (EST.Out.ok.inj ok).1

/-- A hexadecimal round trip on scope bytes suffices to separate journal names. -/
public theorem encodeScope_injective
    (hex : ∀ s : String, Hex.decode (Hex.encode s.toUTF8) = some s.toUTF8) :
    Function.Injective encodeScope := by
  intro a b eq
  have bytes := congrArg Hex.decode eq
  unfold encodeScope at bytes
  rw [hex, hex] at bytes
  exact String.toByteArray_inj.mp (Option.some.inj bytes)

private theorem binding_injective (dest : Canonical D) (payload : Canonical P) :
    Function.Injective (encodeBinding (D := D) (P := P)) := by
  rintro ⟨d, p⟩ ⟨d', p'⟩ eq
  obtain ⟨hd, hp⟩ := Binding.mk.inj eq
  exact (Binding.mk.injEq ..).mpr ⟨dest.injective hd, payload.injective hp⟩

omit [FromJson I] in
/-- Reopening the same raw history with unchanged codecs fixes every entry. -/
public theorem Represents.unique (rep : Represents raw state) {other : State I D P R}
    (rep' : Represents raw other) (dest : Canonical D) (payload : Canonical P)
    (receipt : Canonical R) : state = other := by
  funext id
  have eq := (rep.atKey id).symm.trans (rep'.atKey id)
  have inj : Function.Injective (encodeEntry (D := D) (P := P) (R := R)) := by
    rintro ⟨b, r⟩ ⟨b', r'⟩ same
    obtain ⟨hb, hr⟩ := Entry.mk.inj same
    exact (Entry.mk.injEq ..).mpr
      ⟨binding_injective dest payload hb, Option.map_injective receipt.injective hr⟩
  exact Option.map_injective inj eq

omit [FromJson I] in
/-- The shared lookup decoder returns the original entry including its receipt. -/
public theorem Represents.lookup (rep : Represents raw state)
    (dest : Canonical D) (payload : Canonical P) (receipt : Canonical R)
    (id : I) (invalid : IO.Error) {answer : String}
    (frame : LookupAnswer (raw (encode id)) answer) :
    JournalJson.lookup invalid answer = pure (state id) := by
  rw [rep.atKey] at frame
  cases found : state id with
  | none =>
    simp only [found, Option.map_none, LookupAnswer] at frame
    simp only [JournalJson.lookup, frame, beq_self_eq_true, ↓reduceIte]
  | some entry =>
    obtain ⟨b, r⟩ := entry
    simp only [found, Option.map_some, LookupAnswer, encodeEntry, encodeBinding] at frame
    obtain ⟨present, fields, marker⟩ := frame
    simp only [JournalJson.lookup, beq_iff_eq, present, ↓reduceIte, fields]
    cases r with
    | none =>
      simp only [Option.map_none, Option.getD_none, ↓reduceIte,
        dest b.destination invalid, payload b.payload invalid]
      rfl
    | some r =>
      have ne := marker (encode r) rfl
      simp only [Option.map_some, Option.getD_some, ne, ↓reduceIte,
        dest b.destination invalid, payload b.payload invalid, receipt r invalid]
      rfl

section Writes

variable [DecidableEq I]
omit [FromJson D] [FromJson P] [FromJson R] in
private theorem Represents.update (rep : Represents raw state) (key : Canonical I)
    (id : I) (entry : Entry D P R) :
    Represents (Function.update raw (encode id) (some (encodeEntry entry)))
      (Function.update state id (some entry)) where
  atKey other := by
    by_cases eq : other = id
    · subst other
      simp
    · rw [Function.update_of_ne eq, Function.update_of_ne (key.injective.ne eq), rep.atKey]
  covered other e found := by
    by_cases eq : other = encode id
    · exact ⟨id, eq.symm⟩
    rw [Function.update_of_ne eq] at found
    exact rep.covered _ _ found

variable [DecidableEq D] [DecidableEq P]
omit [FromJson R] in
/-- Comparing encoded bindings yields the same insert, replay or conflict. -/
public theorem Represents.record (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (row : Occurrence I D P) :
    (raw.record (encodeRow row)).1 = (state.record row).1 ∧
    Represents (raw.record (encodeRow row)).2 (state.record row).2 := by
  simp only [State.record, encodeRow, rep.atKey]
  cases state row.id with
  | none => exact ⟨rfl, rep.update key row.id ⟨row.binding, none⟩⟩
  | some entry =>
    simp only [Option.map_some, encodeEntry, (binding_injective dest payload).eq_iff]
    exact ⟨trivial, rep⟩

variable [DecidableEq R]
/-- A replay must match the original receipt as well as the binding.
The caller remains responsible for validating the evidence on first acceptance. -/
public theorem Represents.acknowledge (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P) (evidence : Canonical R)
    (row : Occurrence I D P) (receipt : R) :
    (raw.acknowledge (encodeRow row) (encode receipt)).1 = (state.acknowledge row receipt).1 ∧
    Represents (raw.acknowledge (encodeRow row) (encode receipt)).2
      (state.acknowledge row receipt).2 := by
  simp only [State.acknowledge, encodeRow, rep.atKey]
  cases state row.id with
  | none => exact ⟨rfl, rep⟩
  | some entry =>
    obtain ⟨b, r⟩ := entry
    simp only [Option.map_some, encodeEntry, ne_eq, (binding_injective dest payload).eq_iff]
    split
    · exact ⟨rfl, rep⟩
    cases r with
    | none => exact ⟨rfl, rep.update key row.id ⟨b, some receipt⟩⟩
    | some prior =>
      simp only [Option.map_some, evidence.injective.eq_iff]
      exact ⟨trivial, rep⟩

end Writes

omit [FromJson I] [FromJson D] [FromJson P] [FromJson R] in
private theorem Represents.pending_row (rep : Represents raw state) (r : RawRow)
    (present : r ∈ raw.journal.pending) :
    ∃ row : Occurrence I D P, encodeRow row = r := by
  rw [State.mem_pending_iff] at present
  obtain ⟨id, eq⟩ := rep.covered _ _ present
  rw [← eq, rep.atKey] at present
  obtain ⟨e, _, he⟩ := Option.map_eq_some_iff.mp present
  exact ⟨⟨id, e.binding⟩, (Occurrence.mk.injEq ..).mpr ⟨eq, (Entry.mk.inj he).1⟩⟩

omit [FromJson R] in
private theorem Represents.decode_lines (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator : String}
    {rows : List RawRow} {lines : List String}
    (sound : ∀ r ∈ rows, r ∈ raw.journal.pending)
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
    refine ⟨row :: tail, by rw [List.map_cons, mapped], ?_⟩
    intro acc
    rw [List.mapM.loop]
    simp only [decoded, List.reverse_cons, List.append_assoc, List.singleton_append]
    simp only [frame, encodeRow, encodeBinding, key row.id invalid,
      dest row.binding.destination invalid, payload row.binding.payload invalid]
    rfl

omit [FromJson R] in
/-- Decoding preserves the order supplied by the query along with exact
membership and key uniqueness. No particular database ordering is assumed. -/
public theorem Represents.pending_ordered (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator answer : String}
    {rows : List RawRow} {lines : List String}
    (complete : ∀ r, r ∈ rows ↔ r ∈ raw.journal.pending)
    (once : (rows.map Occurrence.id).Nodup)
    (header : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) rows lines) :
    ∃ typed : List (Occurrence I D P),
      JournalJson.pending invalid separator answer = pure typed ∧
      (∀ r, r ∈ typed ↔ r ∈ state.journal.pending) ∧
      (typed.map Occurrence.id).Nodup ∧ typed.map encodeRow = rows := by
  obtain ⟨typed, mapped, decoded⟩ := rep.decode_lines key dest payload invalid
    (fun r => (complete r).mp) fields
  refine ⟨typed, ?_, ?_, ?_, mapped⟩
  · simp only [JournalJson.pending, header, beq_self_eq_true, ↓reduceIte]
    exact decoded []
  · intro row
    have inj : Function.Injective (encodeRow (I := I) (D := D) (P := P)) := by
      intro r r' eq
      obtain ⟨a, b⟩ := Occurrence.mk.inj eq
      exact (Occurrence.mk.injEq ..).mpr ⟨key.injective a, binding_injective dest payload b⟩
    have mem : encodeRow row ∈ typed.map encodeRow ↔ row ∈ typed := by
      simp [List.mem_map, inj.eq_iff]
    rw [← mem, mapped, complete, State.mem_pending_iff,
      State.mem_pending_iff]
    simp only [encodeRow, rep.atKey]
    cases state row.id with
    | none => simp
    | some entry =>
      obtain ⟨b, r⟩ := entry
      cases r <;> simp [encodeEntry, (binding_injective dest payload).eq_iff]
  · rw [← mapped, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map] at once
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp _ once
    exact fun ne eq => ne (congrArg encode eq)

omit [FromJson R] in
/-- Recover the complete, duplicate-free inventory required by a sweep. -/
public theorem Represents.pending (rep : Represents raw state)
    (key : Canonical I) (dest : Canonical D) (payload : Canonical P)
    (invalid : IO.Error) {separator answer : String}
    (frame : PendingAnswer raw separator answer) :
    ∃ rows : List (Occurrence I D P),
      JournalJson.pending invalid separator answer = pure rows ∧
      (∀ r, r ∈ rows ↔ r ∈ state.journal.pending) ∧
      (rows.map Occurrence.id).Nodup := by
  obtain ⟨_, _, complete, once, header, fields⟩ := frame.snapshot
  obtain ⟨typed, decoded, exactRows, distinct, _⟩ :=
    rep.pending_ordered key dest payload invalid complete once header fields
  exact ⟨typed, decoded, exactRows, distinct⟩

/-- The scoped primary-key scan before applying the receipt filter. -/
public abbrev Entries := List (String × Entry String String String)

/-- Project only unacknowledged entries to the three returned BLOBs. -/
public def selected (entries : Entries) : List RawRow :=
  (entries.filter (fun p => p.2.receipt.isNone)).map (fun p => ⟨p.1, p.2.binding⟩)

/-- Filtering and projection of the scan preserve key uniqueness and
cover the pending inventory of the selected scope. -/
public theorem selected_inventory {entries : Entries}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e)
    (unique : (entries.map Prod.fst).Nodup) :
    (∀ r, r ∈ selected entries ↔ r ∈ raw.journal.pending) ∧
    ((selected entries).map Occurrence.id).Nodup := by
  constructor
  · rintro ⟨k, b⟩
    rw [State.mem_pending_iff, selected, List.mem_map]
    constructor
    · rintro ⟨⟨id, ⟨binding, receipt⟩⟩, good, eq⟩
      obtain ⟨hit, null⟩ := List.mem_filter.mp good
      cases eq
      cases receipt
      · exact (scan _ _).mp hit
      · contradiction
    · intro hit
      exact ⟨(k, ⟨b, none⟩), List.mem_filter.mpr ⟨(scan _ _).mpr hit, rfl⟩, rfl⟩
  · rw [selected, List.map_map]
    exact unique.sublist (List.filter_sublist.map Prod.fst)

/-- Applying the null filter to a primary-key scan and faithfully framing
its projected rows supplies the raw inventory needed by the decoder. -/
public theorem PendingAnswer.of_table {entries : Entries} {lines : List String}
    {separator answer : String}
    (scan : ∀ k e, (k, e) ∈ entries ↔ raw k = some e)
    (unique : (entries.map Prod.fst).Nodup)
    (count : answer.splitOn "\n" = toString lines.length :: lines)
    (fields : List.Forall₂ (fun r (line : String) => line.splitOn separator =
      [r.id, r.binding.destination, r.binding.payload]) (selected entries) lines) :
    PendingAnswer raw separator answer := by
  obtain ⟨all, once⟩ := selected_inventory scan unique
  exact ⟨_, lines, all, once, count, fields⟩

/-- A scan of the full table in any order, keyed by encoded scope and ID. -/
public abbrev TableRows := List ((String × String) × Entry String String String)

/-- Restrict the scan to the configured scope before erasing the scope column. -/
public def scopedEntries (rows : TableRows) (scope : String) : Entries :=
  (rows.filter fun p => p.1.1 == encodeScope scope).map fun p => (p.1.2, p.2)

/-- The composite primary key supplies unique IDs after restricting to one
scope. Other journals can reuse the same ID. -/
public theorem scopedEntries_scan {rows : TableRows} {table : String → Raw}
    (scope : String)
    (scan : ∀ s k e, ((s, k), e) ∈ rows ↔ table s k = some e)
    (unique : (rows.map Prod.fst).Nodup) :
    (∀ k e, (k, e) ∈ scopedEntries rows scope ↔ table (encodeScope scope) k = some e) ∧
    ((scopedEntries rows scope).map Prod.fst).Nodup := by
  constructor
  · intro k e
    simp [scopedEntries, scan]
  · let keep := fun p : (String × String) × Entry String String String =>
      p.1.1 == encodeScope scope
    have keys := unique.sublist ((List.filter_sublist (p := keep)).map Prod.fst)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at keys
    rw [scopedEntries, List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ keys
    intro a b ha hb ne eq
    have sa := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have sb := beq_iff_eq.mp (List.mem_filter.mp hb).2
    exact ne (Prod.ext (sa.trans sb.symm) eq)

end Hydra.Controller.Notifications.JournalJson
