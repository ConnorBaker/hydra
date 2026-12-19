module

public import HydraAdmissionSQLite.SharedRealization
public import HydraAdmission.SharedSubscribers
import all HydraAdmissionSQLite.SharedRealization
public import HydraAuthority.SharedAdmission
import all HydraAdmission.SharedRealization
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlApi.Batch
import Lean.Data.Json
public import HydraCompletionSqlLaws.Codec

/-! Closed one-shot groups in a dedicated evidenced realization pool.
Only this adapter may issue work in the pool. Callers authenticate principals,
supply the complete compatible roster and verify delivery receipts. Windows
stay open until withdrawal or payment. Only unused calls may be interrupted. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion Hydra.SharedAdmission Lean

public abbrev Member := Subscriber String String
public abbrev Submission := GrantProposal.Call UInt64 UInt64 String
private abbrev SubscriberRoster := Ledger String String UInt64 UInt64 String
private abbrev IdPair := UInt64 × UInt64
private def idOf (key : Key) : IdPair := (key.request, key.generation)

open Hydra.Controller.SharedSubscribers (Handoff)

deriving instance FromJson, ToJson for Handoff

private structure Snapshot where
  withdrawn : List IdPair := []
  paid : List (IdPair × String) := []
  issued : Bool := false
  -- Absent from legacy canonical bytes. Only an issued offer installs this field.
  handoff? : Option Handoff := none
  deriving FromJson, ToJson

private def Snapshot.encode (state : Snapshot) : String :=
  Hydra.Sql.encodeBlob (toJson state).compress.toUTF8

private def Snapshot.ledger (state : Snapshot) (group : SubscriberRoster) : SubscriberRoster :=
  {group with withdrawn := state.withdrawn.map fun p => ⟨p.1, p.2⟩}

private def Snapshot.receipts (state : Snapshot) : List (Key × String) :=
  state.paid.map fun (p, token) => (⟨p.1, p.2⟩, token)

/-- The execution and all its subscribers share one reservation history.
Registration retry preserves the original member order. -/
public structure Group where
  private mk ::
  private pool : Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)
  private roster : SubscriberRoster
  private query : Array String → IO String
  private condition : String

private def schema : String := "
  CREATE TABLE IF NOT EXISTS hydra_shared_groups (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, terms BLOB NOT NULL,
    snapshot BLOB NOT NULL, PRIMARY KEY (request_id, generation)
  ) STRICT;
  CREATE TABLE IF NOT EXISTS hydra_shared_keys (
    request_id TEXT NOT NULL, generation TEXT NOT NULL, PRIMARY KEY (request_id, generation)
  ) STRICT;
  CREATE TEMP TABLE checked (ok INTEGER NOT NULL CHECK (ok = 1));"

/-- Register a nonempty roster and its exact initial call once. Keys cannot
move between groups, even after payment. Reopening requires identical terms. -/
public def openGroupSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64)
    (key : Key) (descriptor : String) (entries : List (Member × Submission))
    (history : Option String := none) : IO Group := do
  let call : Submission := ⟨key, 0, ⟨0, none, descriptor⟩⟩
  let some roster := Ledger.register call entries
    | throw (IO.userError "incompatible shared realization terms")
  discard <| Sql.encodeDispatchDescriptor descriptor
  let terms := Hydra.Sql.encodeBlob (toJson (descriptor, roster.members.map fun m =>
    (idOf m.key, m.owner, m.occurrence))).compress.toUTF8
  let database ← SQLiteHistory.absoluteDatabasePath database
  if let some expected := history then
    (SQLiteHistory.atIdentity "hydra_reserved_evidenced" expected sqlite database).verify
  let pool ← evidencePool sqlite database name slots true
  let some pin := pool.store.lineage | throw (IO.userError "unbound realization pool")
  unless history.all (· == pin.identity) do throw (IO.userError "subscriber history mismatch")
  let query := SQLiteHistory.queryPinnedWrite pin sqlite database
  let target := SQLiteHistory.keyCondition key
  let condition := s!"{target} AND terms = X'{terms}'"
  let claims := (key :: roster.members.map (·.key)).toArray.map fun k => s!"
    INSERT INTO hydra_shared_keys SELECT '{k.request}', '{k.generation}'
    WHERE NOT EXISTS (SELECT 1 FROM hydra_shared_groups WHERE {target});"
  let result ← query (#[schema] ++ claims ++ #[s!"
    INSERT INTO hydra_shared_groups
    SELECT '{key.request}', '{key.generation}', X'{terms}', X'{Snapshot.encode {}}'
    WHERE NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests WHERE {target})
    ON CONFLICT DO NOTHING;
    INSERT INTO checked SELECT count(*) FROM hydra_shared_groups WHERE {condition};
    SELECT ok FROM checked;"])
  unless result == "1" do throw (IO.userError "shared realization terms changed or key in use")
  return ⟨pool, roster, query, condition⟩

namespace Group

private def read (group : Group) : IO Snapshot := do
  let hex ← group.query #[s!"SELECT lower(hex(snapshot)) FROM hydra_shared_groups WHERE {group.condition};"]
  let some raw := Hydra.Sql.decodeBlob hex >>= String.fromUTF8?
    | throw (IO.userError "invalid subscriber journal")
  let snapshot : Snapshot ← IO.ofExcept (Json.parse raw >>= fromJson?)
  unless (toJson snapshot).compress == raw do throw (IO.userError "noncanonical subscriber journal")
  return snapshot

private def update (group : Group) (before after : Snapshot) : Array String :=
  #[s!"
      UPDATE hydra_shared_groups SET snapshot = X'{after.encode}'
      WHERE {group.condition} AND snapshot = X'{before.encode}';
      SELECT CASE
        WHEN changes() = 1 AND snapshot = X'{after.encode}' THEN 'applied'
        WHEN changes() = 0 AND snapshot <> X'{before.encode}' THEN 'retry'
        ELSE 'failed' END FROM hydra_shared_groups WHERE {group.condition};"]

-- Keep the read and conditional write together. A conflict must begin
-- again with a new read, even for a previously prepared launch.
private def tryEdit (group : Group) (change : Snapshot → Snapshot × α) : IO (Option α) := do
  let before ← group.read
  let (after, reply) := change before
  let result ← group.query (group.update before after)
  if result == "applied" then return some reply
  unless result == "retry" do throw (IO.userError "invalid subscriber update")
  return none

-- The proof is erased. This records a successful iteration without
-- assuming termination or fixing a bound on concurrent edits.
private def appliedEdit (group : Group) (change : Snapshot → Snapshot × α) :
    IO { reply : α // ∃ s t, group.tryEdit change s = .ok (some reply) t } := do
  repeat
    let step ← MonadAttach.attach (group.tryEdit change)
    if done : step.val.isSome then
      return ⟨step.val.get done, by
        obtain ⟨s, t, ok⟩ := step.property
        exact ⟨s, t, by rw [Option.some_get, ok]⟩⟩

private def edit (group : Group) (change : Snapshot → Snapshot × α) : IO α := do
  return (← group.appliedEdit change).val

/-- Apply a withdrawal by the authenticated principal. No active call is stopped. -/
public def withdraw (group : Group) (key : Key) (owner : String) : IO Unit :=
  group.edit fun state =>
    let updated := (state.ledger group.roster).withdraw key owner
    ({state with withdrawn := updated.withdrawn.map idOf}, ())

/-- Accept a verified receipt only for its exact generation and occurrence.
Withdrawal alone never constitutes a receipt. -/
public def acknowledge (group : Group) (key : Key) (token : String) : IO Bool :=
  group.edit fun state =>
    if group.roster.members.any fun m => m.key == key && m.occurrence == token then
      ({state with paid := state.paid.insert (idOf key, token)}, true)
    else (state, false)

/-- Read all remaining reasons and accepted receipts at the same cut. -/
public def observe (group : Group) : IO (List (Key × String) × List (Key × String)) := do
  let state ← group.read
  return ((state.ledger group.roster).reasons state.receipts, state.receipts)

/-- Observe the execution decision, including the retained success evidence. -/
public def history (group : Group) : IO (Evidenced.Observation ByteArray) :=
  group.pool.read group.roster.execution.key

/-- A pending handle can only compete for the durable issuance update.
Several controllers can hold the same handle. -/
public structure Pending where
  private mk ::
  private group : Group

private def dispatch (group : Group) : GrantRecovery.Dispatch UInt64 UInt64 String :=
  let call := group.roster.execution
  ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩

private def claimed (group : Group) : IO Bool := do
  let key := group.roster.execution.key
  unless (← group.pool.store.dispatch key) == some group.dispatch do return false
  let .claimed ← group.pool.launches.read key group.dispatch | return false
  return true

/-- Reconcile a lost acquisition reply against the exact held dispatch and
claim. Only the subscriber adapter can use this pool. Its initial claim is
tentative and never leaves the adapter as an executable lease. -/
public def prepare (group : Group) : IO (Option Pending) := do
  let state ← group.read
  if state.issued || ((state.ledger group.roster).reasons state.receipts).isEmpty then
    return none
  let call := group.roster.execution
  match ← group.pool.acquire call.key call.request.descriptor with
  | .full => return none
  | .acquired _ | .alreadyAccounted =>
    if ← group.claimed then return some ⟨group⟩
    return none

/-- A closed, unpaid reason can disappear but cannot reappear. After the
last one disappears, a never-issued claim is permanently unusable. This
permits recovery after losing the claim or cancellation reply. A claim
with an uncertain issue reply stays charged when issuance committed. -/
public def cancelUnused (group : Group) : IO Bool := do
  let state ← group.read
  if state.issued || !((state.ledger group.roster).reasons state.receipts).isEmpty then
    return false
  let call := group.roster.execution
  let dispatch := group.dispatch
  if (← group.pool.store.dispatch call.key) == some dispatch then
    -- A crash may have separated the grant from its claim.
    discard <| group.pool.launches.claim call.key dispatch
  group.pool.recoverCompleted call.key call.request.descriptor fun observed =>
    pure (if observed == dispatch then some .cancelled else none)

/-- Recover a lost decision or release reply for issued work. The caller
must verify completion and quiescence of this execution and dispatch.
Declining to attest leaves the charge in place. -/
public def recoverCompleted (group : Group)
    (inspect : Key → GrantRecovery.Dispatch UInt64 UInt64 String →
      IO (Option (Evidenced.Decision ByteArray))) : IO Bool := do
  let state ← group.read
  unless state.issued && state.handoff?.all (· == .begun) do return false
  let call := group.roster.execution
  group.pool.recoverCompleted call.key call.request.descriptor fun observed => do
    unless observed == ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩ do
      return none
    inspect call.key observed

/-- Only an unissued claim with live demand may cross the launch boundary. -/
@[expose] public def mayIssue (ledger : Ledger String String UInt64 UInt64 String)
    (receipts : List (Key × String)) (issued : Bool) : Bool :=
  !issued && !(ledger.reasons receipts).isEmpty

public theorem mayIssue_iff (ledger : Ledger String String UInt64 UInt64 String)
    (receipts : List (Key × String)) (issued : Bool) :
    mayIssue ledger receipts issued ↔ issued = false ∧
      ∃ reason, reason ∈ ledger.reasons receipts := by
  simp [mayIssue, List.eq_nil_iff_forall_not_mem]

/-- With fixed membership, growing withdrawals and exact receipts cannot
turn an empty check into a later issue. This justifies the separate release
of an unused claim after a successful empty check. -/
public theorem empty_prevents_issue
    (before after : Ledger String String UInt64 UInt64 String)
    (paid later : List (Key × String)) (issued : Bool)
    (fixed : after.members = before.members) (gone : before.withdrawn ⊆ after.withdrawn)
    (retained : paid ⊆ later) (empty : before.reasons paid = []) :
    ¬ mayIssue after later issued := by
  rw [mayIssue_iff]
  rintro ⟨_, reason, live⟩
  have earlier : reason ∈ before.reasons paid := by
    simp only [Ledger.reasons, List.mem_filter, decide_eq_true_eq, fixed] at live ⊢
    exact ⟨live.1, fun h => live.2.1 (gone h), fun h => live.2.2 (retained h)⟩
  simp [empty] at earlier

/-- Linearize launch at the durable issuance update. A withdrawal before
that cut participates in the check. A withdrawal after it cannot stop or
settle the call. The executor may complete its lease only on quiescence. -/
public def Pending.issue (pending : Pending) :
    IO (Option (Lease (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray))) := do
  let group := pending.group
  unless ← group.claimed do return none
  let issued ← group.edit fun state =>
    if mayIssue (state.ledger group.roster) state.receipts state.issued then
      ({state with issued := true}, true)
    else (state, false)
  if issued then return some ⟨group.pool, group.roster.execution.key, group.dispatch⟩
  discard <| group.cancelUnused
  return none

end Group

end Hydra.Controller.SharedRealization
