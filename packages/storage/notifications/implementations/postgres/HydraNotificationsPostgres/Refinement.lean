module

public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsJson.Recovery
import all HydraNotificationsPostgres.Postgres
import HydraNotifications.Notifications
import HydraSqlApi.Batch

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

open JournalJson Hydra.Semantics

open Lean (ToJson FromJson)

/-- Every operation on this handle executes the startup guard again in
its own writable transaction. -/
public def Pinned (history : History) (service : Hydra.Sql.Postgres.Service) (pin : String) : Prop :=
  history.identity = pin ∧ ∀ command,
    history.run command = service.transaction (guarded pin command) false

/-- Peer writes in the selected scope between the snapshot of the WITH
statement and COMMIT. The hash includes the fixed scope. Its collisions
only rule out additional simultaneous writers. -/
public inductive Locked (hash : String → Int) (key : String) : Raw → Raw → Prop where
  | start (raw) : Locked hash key raw raw
  | peer {snapshot before id} (prior : Locked hash key snapshot before)
      (other : hash id ≠ hash key) (entry : Entry String String String) :
      Locked hash key snapshot (TwoStageLedger.Keyed.updateEntry before id (some entry))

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
  | some entry => TwoStageLedger.Keyed.updateEntry before op.row.id (some entry)

/-- The four successful output spellings accepted by the client. -/
public def tag : WriteResult → String
  | .recorded => "recorded"
  | .replayed => "replayed"
  | .conflict => "conflict"
  | .unknown => "unknown"

/-- Scoped raw journal operation observed at commit. -/
public def Mutation.change (op : Mutation) (raw : Raw) : WriteResult × Raw :=
  match op.receipt with
  | none => raw.record op.row.id op.row.binding
  | some receipt => raw.acknowledge op.row.id op.row.binding receipt

/-- The transaction's raw post-state and exact CASE result. At this cut
the WITH statement has a fresh snapshot after lock acquisition, and peers
respect the same transaction-level lock until this commit. -/
public structure Committed (op : Mutation) (before after : Raw) (answer : String) : Prop where
  transaction : ∃ (snapshot : Raw) (hash : String → Int),
    Locked hash op.row.id snapshot before ∧
    answer = op.answer snapshot ∧ after = op.commit snapshot before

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

/-- Render the point query for an encoded key. -/
public def readKey (scope key : String) := lookupSQL (blob (encodeScope scope)) (blob key)

/-- Render the inventory query for this scope. -/
public def readScope (scope : String) := pendingSQL (blob (encodeScope scope))

end Hydra.Controller.Notifications.Postgres
