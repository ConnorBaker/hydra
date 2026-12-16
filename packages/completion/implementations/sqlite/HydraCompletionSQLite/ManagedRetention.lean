module

public import HydraCompletionApi.ManagedRetention
import HydraCompletionSQLite.Evidence.History
public import HydraCompletionSQLite.History
import all Init.System.ST
import HydraCompletionSql.Codec

/-!
The reference lifetime and guarded completion share one SQLite history.
Physical reclamation runs after the authoritative fence commits.
-/

namespace Hydra.Completion.SQLiteManagedRetention

open ManagedRetention SQLiteHistory

private def tablePrefix := "hydra_retained"

-- A normal admission refusal must leave the request pending. Use the same
-- condition in the transaction and in the database's defensive trigger.
private def confirmedReference (row reference : String) : String := s!"EXISTS (
    SELECT 1 FROM {tablePrefix}_references AS p
    WHERE (p.request_id, p.generation, p.operation) =
      ({row}.request_id, {row}.generation, {row}.winning_operation)
      AND p.reference = {reference} AND p.closed = 0 AND p.confirmed = 1
  )"

private def schema : String := SQLiteEvidence.History.schemaAt tablePrefix ++ s!"
  BEGIN IMMEDIATE;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_references (
    reference BLOB PRIMARY KEY CHECK (length(reference) <= 16384),
    request_id TEXT NOT NULL,
    generation TEXT NOT NULL,
    operation TEXT NOT NULL,
    closed INTEGER NOT NULL DEFAULT 0 CHECK (closed IN (0, 1)),
    confirmed INTEGER NOT NULL DEFAULT 0 CHECK (confirmed IN (0, 1)),
    UNIQUE (request_id, generation, operation),
    FOREIGN KEY (request_id, generation, operation)
      REFERENCES {tablePrefix}_grants (request_id, generation, operation)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS {tablePrefix}_holds (
    reference BLOB NOT NULL REFERENCES {tablePrefix}_references,
    consumer TEXT NOT NULL,
    operation TEXT NOT NULL,
    active INTEGER NOT NULL CHECK (active IN (0, 1)),
    PRIMARY KEY (reference, consumer, operation)
  ) STRICT;
  CREATE TRIGGER IF NOT EXISTS {tablePrefix}_require_open_reference
  BEFORE UPDATE OF state, success_reference ON {tablePrefix}_requests
  WHEN OLD.state = 'pending' AND NEW.state = 'succeeded' AND NOT {confirmedReference "NEW" "NEW.success_reference"}
  BEGIN SELECT RAISE(IGNORE); END;
  COMMIT;"

private def referenceLiteral (reference : ByteArray) : IO String := do
  if reference.size > 16384 then throw (IO.userError "SQLite retention reference exceeds 16384 bytes")
  return s!"X'{Sql.encodeBlob reference}'"

private def stage (execute : String → IO String) (key : Key)
    (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) (reference : ByteArray) :
    IO Staging := do
  let literal ← referenceLiteral reference
  let descriptor ← Sql.encodeDispatchDescriptor dispatch.descriptor
  let matchingGrant := s!"{keyCondition key "g."} AND g.operation = '{dispatch.operation}'
      AND g.claimant = '{dispatch.claimant}' AND g.assignment = '{dispatch.assignment}'
      AND g.descriptor = X'{descriptor}'"
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_references (reference, request_id, generation, operation)
    SELECT {literal}, g.request_id, g.generation, g.operation
      FROM {tablePrefix}_grants AS g WHERE {matchingGrant}
      ON CONFLICT DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN p.closed = 0 THEN 'staged' ELSE 'closed' END
      FROM {tablePrefix}_references AS p
      JOIN {tablePrefix}_grants AS g USING (request_id, generation, operation)
      WHERE p.reference = {literal} AND {matchingGrant}
    ), 'conflict');
    COMMIT;"
  match answer with
  | "staged" => return .staged
  | "closed" => return .closed
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid SQLite retention staging reply")

private def confirm (execute : String → IO String) (reference : ByteArray) : IO Bool := do
  let literal ← referenceLiteral reference
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_references SET confirmed = 1 WHERE reference = {literal} AND closed = 0;
    SELECT changes();
    COMMIT;"
  match answer with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "invalid SQLite retention confirmation reply")

private def acquire (execute : String → IO String) (reference : ByteArray) (id : HoldId) :
    IO Holding := do
  let literal ← referenceLiteral reference
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_holds (reference, consumer, operation, active)
    SELECT p.reference, '{id.consumer}', '{id.operation}', 1
      FROM {tablePrefix}_references AS p
      JOIN {tablePrefix}_requests AS r USING (request_id, generation)
      WHERE p.reference = {literal} AND p.closed = 0
        AND r.state = 'succeeded' AND r.winning_operation = p.operation
        AND r.success_reference = p.reference
      ON CONFLICT (reference, consumer, operation) DO NOTHING;
    SELECT COALESCE((
      SELECT CASE WHEN active = 1 THEN 'held' ELSE 'ended' END FROM {tablePrefix}_holds
      WHERE reference = {literal} AND consumer = '{id.consumer}' AND operation = '{id.operation}'
    ), 'unavailable');
    COMMIT;"
  match answer with
  | "held" => return .held
  | "ended" => return .ended
  | "unavailable" => return .unavailable
  | _ => throw (IO.userError "invalid SQLite retention hold reply")

private def endUse (execute : String → IO String) (reference : ByteArray) (id : HoldId) :
    IO Bool := do
  let literal ← referenceLiteral reference
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    INSERT INTO {tablePrefix}_holds (reference, consumer, operation, active)
    SELECT reference, '{id.consumer}', '{id.operation}', 0
      FROM {tablePrefix}_references WHERE reference = {literal}
      ON CONFLICT (reference, consumer, operation) DO UPDATE SET active = 0;
    SELECT EXISTS (SELECT 1 FROM {tablePrefix}_references WHERE reference = {literal});
    COMMIT;"
  match answer with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "invalid SQLite retention end-use reply")

private def decodeId (raw : String) : IO UInt64 := do
  let some value := raw.toNat? | throw (IO.userError "invalid SQLite retention owner")
  unless value < UInt64.size do throw (IO.userError "invalid SQLite retention owner")
  return value.toUInt64

private def retire (execute : String → IO String) (reference : ByteArray) :
    IO (Retirement UInt64) := do
  let literal ← referenceLiteral reference
  let answer ← execute s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_references AS p SET closed = 1
    WHERE p.reference = {literal} AND p.closed = 0 AND NOT EXISTS (
      SELECT 1 FROM {tablePrefix}_requests AS r
      WHERE (r.request_id, r.generation, r.winning_operation) =
        (p.request_id, p.generation, p.operation)
        AND r.state = 'pending'
    );
    SELECT COALESCE((
      SELECT CASE WHEN p.closed = 0 THEN 'pending'
        WHEN EXISTS (SELECT 1 FROM {tablePrefix}_holds h WHERE h.reference = p.reference AND h.active = 1)
          THEN 'held'
        ELSE p.request_id || ':' || p.generation || ':' || p.operation END
      FROM {tablePrefix}_references AS p WHERE p.reference = {literal}
    ), 'unknown');
    COMMIT;"
  match answer.splitOn ":" with
  | ["unknown"] => return .unknown
  | ["pending"] => return .completionPending
  | ["held"] => return .consumersActive
  | [request, generation, operation] =>
    return .ready ⟨⟨← decodeId request, ← decodeId generation⟩, ← decodeId operation⟩
  | _ => throw (IO.userError "invalid SQLite retention retirement reply")

/-- Build the retention authority from a transactional executor for the fixed schema. -/
public def commands (execute : String → IO String) : Authority UInt64 UInt64 String ByteArray :=
  {
    completion := {
      reserve := reserveCheckedUsing execute tablePrefix
      grant := grantRecoverableUsing execute tablePrefix
      dispatch := dispatchRecoverableUsing execute tablePrefix
      resolve := fun key claimant assignment decision =>
        resolveUsing execute tablePrefix key claimant assignment
          (.inr decision) (confirmedReference "r")
      read := SQLiteEvidence.History.readAtUsing execute tablePrefix
    }
    stage := stage execute
    confirm := confirm execute
    acquire := acquire execute
    endUse := endUse execute
    retire := retire execute
  }

/-- Retain this value for one roster entry across restarts. The path is
resolved independently and may change when moving the same history. -/
public structure Identity where
  /-- The persisted SQLite lineage, encoded as hexadecimal. -/
  value : String
  deriving DecidableEq

/-- The fixed executor for all completion and retention commands in one
history. Each transaction checks the saved identity before its work. -/
public def executeAt (sqlite database : System.FilePath) (identity : Identity) : String → IO String :=
  queryPinnedLines (atIdentity tablePrefix identity.value sqlite database) sqlite database

/-- Recover a saved roster entry. A missing database or identity fails
without creating a new history. Keep writable copies mutually exclusive. -/
public def reopenStore (sqlite database : System.FilePath) (identity : Identity) :
    IO (Authority UInt64 UInt64 String ByteArray) := do
  let path ← absoluteDatabasePath database
  let execute := executeAt sqlite path identity
  if (← execute "SELECT 1;") = "1" then return commands execute
  else throw (IO.userError "missing SQLite retention history")

/-- A recovered authority uses the same executable, resolved path and
identity as the successful check, including for hold endings and replay. -/
public theorem reopenStore_commands {sqlite database : System.FilePath} {identity : Identity}
    {authority : Authority UInt64 UInt64 String ByteArray} {s t : ST.Internal.Void IO.RealWorld}
    (opened : reopenStore sqlite database identity s = .ok authority t) :
    ∃ path mid, absoluteDatabasePath database s = .ok path mid ∧
      executeAt sqlite path identity "SELECT 1;" mid = .ok "1" t ∧
      authority = commands (executeAt sqlite path identity) := by
  unfold reopenStore at opened
  change EST.bind _ _ _ = _ at opened
  unfold EST.bind at opened
  split at opened
  · rename_i path mid resolved
    change EST.bind _ _ _ = _ at opened
    unfold EST.bind at opened
    split at opened
    · rename_i answer after checked
      by_cases same : answer = "1"
      · subst answer
        cases opened
        exact ⟨path, mid, resolved, checked, rfl⟩
      · simp only [same, ↓reduceIte] at opened
        cases opened
    · contradiction
  · contradiction

/-- Provision or enroll a history at a trusted path. Retain the identity
with the roster for recovery. Enrollment cannot authenticate an earlier
history that lacked an identity. -/
public def openPinned (sqlite database : System.FilePath) :
    IO (Identity × Authority UInt64 UInt64 String ByteArray) := do
  let path ← Hydra.Sql.SQLite.initializeStoreLines sqlite database schema
  let lineage ← pinLines sqlite path tablePrefix
  let identity : Identity := ⟨lineage.identity⟩
  return (identity, commands (executeAt sqlite path identity))

/-- Open the history currently provisioned here, creating it if needed.
Use reopenStore with a retained identity for restart continuity. -/
public def openStore (sqlite database : System.FilePath) :
    IO (Authority UInt64 UInt64 String ByteArray) := do
  return (← openPinned sqlite database).2

/-- One nonempty, ordered roster of enrolled histories for one binding.
Keep this value through retries. The caller owns roster completeness,
custody of the plan and the choice of physical release capability. -/
public structure ReleasePlan where
  private mk ::
  /-- First history to retire. -/
  first : Identity
  /-- Subsequent histories, in retirement order. -/
  others : List Identity
  /-- Dispatch expected in every history. -/
  owner : Owner UInt64
  /-- Exact shared registration bytes. -/
  reference : ByteArray

namespace ReleasePlan

/-- The lowercase, 32-byte encoding returned by enrollment. This rejects
case variants that SQLite would otherwise read as the same identity. -/
public def canonical (id : Identity) : Bool :=
  id.value.utf8ByteSize == 64 && id.value.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Capture identities independently of their current filesystem routes. -/
public def capture (members : List Identity) (owner : Owner UInt64) (reference : ByteArray) :
    Option ReleasePlan := do
  let first :: others := members | none
  guard (members.all canonical && decide members.Nodup)
  return ⟨first, others, owner, reference⟩

/-- Capture preserves the exact order, owner and bytes. No member is
removed or repeated, even if two routes currently reach one history. -/
public theorem capture_exact {members : List Identity} {owner : Owner UInt64}
    {reference : ByteArray} {plan : ReleasePlan}
    (saved : capture members owner reference = some plan) :
    members = plan.first :: plan.others ∧ members.Nodup ∧
      (∀ id ∈ members, canonical id = true) ∧ plan.owner = owner ∧ plan.reference = reference := by
  cases members with
  | nil => cases saved
  | cons first rest =>
    by_cases checks : (first :: rest).all canonical && decide (first :: rest).Nodup
    · simp only [capture, checks, guard, pure, Option.bind_eq_bind, Option.bind] at saved
      cases saved
      obtain ⟨valid, unique⟩ := Bool.and_eq_true_iff.mp checks
      exact ⟨rfl, of_decide_eq_true unique, List.all_eq_true.mp valid, rfl, rfl⟩
    · simp only [capture, guard, checks, pure, Option.bind_eq_bind, Option.bind] at saved
      cases saved

local notation "Member" => Authority UInt64 UInt64 String ByteArray
local notation "World" => ST.Internal.Void IO.RealWorld

private def reopenMembers (sqlite : System.FilePath) (locate : Identity → Option System.FilePath) :
    List Identity → IO (List Member)
  | [] => pure []
  | id :: ids => do
    let some path := locate id | throw (IO.userError "missing retention roster route")
    let member ← reopenStore sqlite path id
    let rest ← reopenMembers sqlite locate ids
    return member :: rest

/-- Reopen the entire saved roster before fencing its first member.
Location changes require the same saved identities. A blocked retirement
can still leave earlier histories closed. -/
public def reclaim (plan : ReleasePlan) (sqlite : System.FilePath)
    (locate : Identity → Option System.FilePath) (backend : Releaser UInt64 ByteArray) :
    IO (Retirement UInt64) := do
  let first :: others ← reopenMembers sqlite locate (plan.first :: plan.others)
    | throw (IO.userError "empty retention roster")
  reclaimTogether first others backend plan.owner plan.reference

/-- Exact sequence of successful recovery calls, with no omitted or
extra authorities, before any retirement. -/
public def Reopened (sqlite : System.FilePath) (locate : Identity → Option System.FilePath) :
    List Identity → List Member → World → World → Prop
  | [], [], s, t => s = t
  | id :: ids, member :: rest, s, t => ∃ path mid, locate id = some path ∧
      reopenStore sqlite path id s = .ok member mid ∧ Reopened sqlite locate ids rest mid t
  | _, _, _, _ => False

variable {sqlite : System.FilePath} {locate : Identity → Option System.FilePath} {s t : World}

private theorem reopened {ids : List Identity} {members : List Member}
    (done : reopenMembers sqlite locate ids s = .ok members t) :
    Reopened sqlite locate ids members s t := by
  induction ids generalizing members s with
  | nil =>
    rw [reopenMembers] at done
    cases done
    rfl
  | cons id ids ih =>
    rw [reopenMembers] at done
    cases found : locate id with
    | none => rw [found] at done; cases done
    | some path =>
      rw [found] at done
      change EST.bind _ _ _ = _ at done
      unfold EST.bind at done
      split at done
      · rename_i member mid opened
        change EST.bind _ _ _ = _ at done
        unfold EST.bind at done
        split at done
        · rename_i rest final resumed
          cases done
          exact ⟨path, mid, found, opened, ih resumed⟩
        · contradiction
      · contradiction

/-- Every returned outcome comes from coordinated reclamation on the
complete sequence recovered for this plan, with its exact owner and bytes. -/
public theorem reclaim_calls {plan : ReleasePlan} {backend : Releaser UInt64 ByteArray}
    {result : Retirement UInt64} (done : plan.reclaim sqlite locate backend s = .ok result t) :
    ∃ first others mid, Reopened sqlite locate (plan.first :: plan.others) (first :: others) s mid ∧
      reclaimTogether first others backend plan.owner plan.reference mid = .ok result t := by
  unfold reclaim at done
  change EST.bind _ _ _ = _ at done
  unfold EST.bind at done
  split at done
  · rename_i members mid opened
    cases members with
    | nil => cases done
    | cons first others => exact ⟨first, others, mid, reopened opened, done⟩
  · contradiction

private theorem Reopened.execute {ids : List Identity} {members : List Member}
    (checked : Reopened sqlite locate ids members s t) :
    reopenMembers sqlite locate ids s = .ok members t := by
  induction ids generalizing members s with
  | nil =>
    cases members with
    | nil =>
      change s = t at checked
      cases checked
      rfl
    | cons => contradiction
  | cons id ids ih =>
    cases members with
    | nil => contradiction
    | cons member rest =>
      obtain ⟨path, mid, found, opened, next⟩ := checked
      rw [reopenMembers, found]
      change EST.bind _ _ _ = _
      unfold EST.bind
      rw [opened]
      change EST.bind _ _ _ = _
      unfold EST.bind
      rw [ih next]
      rfl

/-- Once every member has reopened, even an error from coordinated
reclamation is returned with its exact final state. -/
public theorem reclaim_after_reopen {plan : ReleasePlan} {first : Member} {others : List Member}
    (checked : Reopened sqlite locate (plan.first :: plan.others) (first :: others) s t)
    (backend : Releaser UInt64 ByteArray) :
    plan.reclaim sqlite locate backend s =
      reclaimTogether first others backend plan.owner plan.reference t := by
  unfold reclaim
  change EST.bind _ _ _ = _
  unfold EST.bind
  rw [checked.execute]

end ReleasePlan

end Hydra.Completion.SQLiteManagedRetention
