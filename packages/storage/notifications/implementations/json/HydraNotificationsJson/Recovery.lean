module

public import Batteries.Data.List.Basic
public import HydraFoundation.Hex
public import HydraNotificationsJson.Journal
import all HydraNotificationsJson.Journal
import HydraNotifications.Notifications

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
    (∀ r, r ∈ rows ↔ raw r.id = some ⟨r.binding, none⟩) ∧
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

/-- The scoped primary-key scan before applying the receipt filter. -/
public abbrev Entries := List (String × Entry String String String)

/-- Project only unacknowledged entries to the three returned BLOBs. -/
public def selected (entries : Entries) : List RawRow :=
  (entries.filter (fun p => p.2.receipt.isNone)).map (fun p => ⟨p.1, p.2.binding⟩)

/-- A scan of the full table in any order, keyed by encoded scope and ID. -/
public abbrev TableRows := List ((String × String) × Entry String String String)

/-- Restrict the scan to the configured scope before erasing the scope column. -/
public def scopedEntries (rows : TableRows) (scope : String) : Entries :=
  (rows.filter fun p => p.1.1 == encodeScope scope).map fun p => (p.1.2, p.2)

end Hydra.Controller.Notifications.JournalJson
