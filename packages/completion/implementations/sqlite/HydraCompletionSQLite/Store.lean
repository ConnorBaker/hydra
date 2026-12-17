module

public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionSql.Codec
public import HydraCompletionSQLite.History
import all HydraCompletionSql.Codec
import all HydraCompletionSQLite.History
import all Init.System.IO
import all Init.System.ST

/-! A completion store backed by a local SQLite database. Each command opens a
fresh connection. SQLite serializes writes, and a resolve classifies the result
inside the transaction that conditionally records it. -/

namespace Hydra.Completion.SQLite

open SQLiteHistory
open Hydra.Sql.SQLite (queryLines initializeStoreLines)

/-- Bootstrap statement for the basic table. -/
public def basicSchema : String := "
    CREATE TABLE IF NOT EXISTS hydra_completion (
      request_id TEXT NOT NULL,
      generation TEXT NOT NULL,
      state TEXT NOT NULL CHECK (state IN ('pending', 'succeeded', 'failed', 'cancelled')),
      PRIMARY KEY (request_id, generation)
    );"

/-- Exact scalar read issued against the basic table. -/
public def readStatement (key : Key) : String := s!"
    SELECT COALESCE((SELECT state FROM hydra_completion WHERE {keyCondition key}), 'unknown');"

/-- Serialized update and classification. The line-oriented client
checks its completion marker after the batch commits. -/
public def basicResolution (key : Key) (outcome : Outcome) : String :=
  let condition := keyCondition key
  let outcome := Sql.outcomeName outcome
  s!"
        BEGIN IMMEDIATE;
        CREATE TEMP TABLE resolving (ok INTEGER NOT NULL CHECK (ok = 1));
        INSERT INTO resolving SELECT 1 FROM hydra_completion
          WHERE {condition} AND state = 'pending';
        UPDATE hydra_completion SET state = '{outcome}'
          WHERE {condition} AND state = 'pending';
        UPDATE OR ROLLBACK resolving SET ok = changes() = 1 AND EXISTS (
          SELECT 1 FROM hydra_completion WHERE {condition} AND state = '{outcome}');
        SELECT CASE WHEN EXISTS (SELECT 1 FROM resolving) THEN 'committed' ELSE COALESCE((
          SELECT CASE state WHEN '{outcome}' THEN 'already-committed' ELSE 'conflict' END
            FROM hydra_completion WHERE {condition}
        ), 'unknown') END;
        COMMIT;"

/-- Open the completion table in a local SQLite file, creating it if needed.
The adapter uses the DELETE rollback journal and EXTRA synchronization for
commits on storage that honors SQLite's filesystem durability assumptions.
It stores key components as decimal text to cover the full unsigned range. -/
public def openStore (executable database : System.FilePath) : IO Store := do
  let database ← initializeStoreLines executable database basicSchema
  return {
    reserve := fun key => do
      discard <| queryLines executable database s!"
        BEGIN IMMEDIATE;
        CREATE TEMP TABLE reservation (ok INTEGER NOT NULL CHECK (ok = 1));
        INSERT INTO reservation SELECT 1 WHERE NOT EXISTS (
          SELECT 1 FROM hydra_completion WHERE {keyCondition key});
        INSERT INTO hydra_completion (request_id, generation, state)
        VALUES ('{key.request}', '{key.generation}', 'pending')
        ON CONFLICT (request_id, generation) DO NOTHING;
        UPDATE OR ROLLBACK reservation SET ok = changes() = 1 AND EXISTS (
          SELECT 1 FROM hydra_completion WHERE {keyCondition key} AND state = 'pending');
        COMMIT;"
    resolve := fun key outcome => do
      let line ← queryLines executable database (basicResolution key outcome)
      Sql.parseResolveResult line
    read := readFrom executable database "hydra_completion"
  }

/-- The installed callbacks share the path returned by initialization.
Each decodes only a successful client answer. -/
public theorem basic_queries {exe db : System.FilePath} {store : Store}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db basicSchema s = .ok path t ∧
      (∀ k, store.read k = (query exe path (readStatement k) >>= Sql.parseObservation)) ∧
      ∀ k d, store.resolve k d =
        (queryLines exe path (basicResolution k d) >>= Sql.parseResolveResult) := by
  unfold openStore at opened
  change EST.bind _ _ s = _ at opened
  unfold EST.bind at opened
  split at opened
  · rename_i path _ init
    cases opened
    exact ⟨path, init, fun _ => rfl, fun _ _ => rfl⟩
  · contradiction

private def guardedTable := "hydra_authorized_requests"

/-- Read a guarded decision using the caller's SQLite snapshot checks. -/
public def readGuardedUsing (execute : String → IO String) (key : Key) : IO Observation :=
  readFromUsing execute guardedTable key

private def assignGuarded (executable database : System.FilePath) (key : Key)
    (expected : Option Authorized.Assignment) : IO (Option Authorized.Assignment) := do
  let before := Sql.assignmentLiteral expected
  let next := expected.elim 0 Nat.succ
  let result ← query executable database s!"
    BEGIN IMMEDIATE;
    UPDATE {guardedTable} SET assignment = '{next}'
    WHERE {keyCondition key} AND state = 'pending' AND assignment IS {before};
    SELECT CASE WHEN changes() = 1 THEN '{next}' ELSE 'not-granted' END;
    COMMIT;"
  if result == "not-granted" then return none
  unless result == toString next do throw (IO.userError "invalid assignment from SQLite completion store")
  return some next

private def resolveGuarded (executable database : System.FilePath) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome) : IO Authorized.ResolveResult := do
  let condition := keyCondition key
  let outcome := Sql.outcomeName outcome
  let result ← query executable database s!"
    BEGIN IMMEDIATE;
    UPDATE {guardedTable} SET state = '{outcome}'
    WHERE {condition} AND state = 'pending' AND assignment IS '{assignment}';
    SELECT CASE WHEN changes() = 1 THEN 'committed' ELSE COALESCE((
      SELECT CASE WHEN assignment IS NOT '{assignment}' THEN 'stale'
        WHEN state = '{outcome}' THEN 'already-committed' ELSE 'conflict' END
      FROM {guardedTable} WHERE {condition}
    ), 'unknown') END;
    COMMIT;"
  Sql.parseAuthorizedResolveResult result

/-- Open guarded completion on a local SQLite file. Assignment changes use
canonical decimal text, with the successor computed by Lean. Successful
assignment replies identify a fresh comparison and commit. A caller that loses
such a reply cannot infer ownership from a subsequent refused comparison. -/
public def openGuardedStore (executable database : System.FilePath) : IO GuardedStore := do
  let database ← initializeStore executable database s!"
    CREATE TABLE IF NOT EXISTS {guardedTable} (
      request_id TEXT NOT NULL,
      generation TEXT NOT NULL,
      state TEXT NOT NULL CHECK (state IN ('pending', 'succeeded', 'failed', 'cancelled')),
      assignment TEXT,
      CHECK (state = 'pending' OR assignment IS NOT NULL),
      PRIMARY KEY (request_id, generation)
    ) STRICT;"
  return {
    reserve := fun key => do
      discard <| query executable database s!"
        INSERT INTO {guardedTable} (request_id, generation, state)
        VALUES ('{key.request}', '{key.generation}', 'pending')
        ON CONFLICT (request_id, generation) DO NOTHING;"
    assign := assignGuarded executable database
    resolve := resolveGuarded executable database
    read := readFrom executable database guardedTable
  }

private def tablePrefix := "hydra_recoverable"

/-- Open a local recoverable completion history with a rollback journal and
EXTRA synchronization. Trusted controllers supply the claimant established by
their protocol. Assignment stamps use canonical decimal text and descriptors
can occupy up to 16384 UTF-8 bytes. The database retains receipts and queries
pending dispatch by generation key. -/
public def openRecoverableStore (executable database : System.FilePath) : IO RecoverableStore := do
  let database ← initializeStoreLines executable database (recoverableSchema tablePrefix)
  return {
    reserve := reserveRecoverable executable database tablePrefix
    grant := grantRecoverable executable database tablePrefix
    dispatch := fun key => dispatchRecoverable executable database tablePrefix key
    resolve := resolveRecoverable executable database tablePrefix
    read := readFrom executable database "hydra_recoverable_requests"
  }

private theorem pure_then {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

/-- The ordinary transaction sent to the SQLite CLI for a guarded resolution. -/
public def resolutionBatch (key : Key) (claimant : UInt64) (assignment : Authorized.Assignment)
    (outcome : Outcome) : String :=
  SQLiteHistory.resolutionBatch tablePrefix key claimant assignment outcome none "1"

/-- Every resolution on this store executes the ordinary guarded transaction
on the path obtained at open and passes its text to the shared decoder. -/
public theorem resolution_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, Hydra.Sql.SQLite.initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s =
      .ok path t ∧ ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome),
      store.resolve k who a d =
        (Hydra.Sql.SQLite.queryLines exe path (resolutionBatch k who a d) >>= Sql.parseAuthorizedResolveResult) := by
  unfold openRecoverableStore at opened
  change EST.bind _ _ s = _ at opened
  unfold EST.bind at opened
  split at opened
  · rename_i path _ init
    cases opened
    refine ⟨path, init, ?_⟩
    intro k who a d
    change resolveRecoverable exe path tablePrefix k who a d = _
    simp only [resolveRecoverable, resolveRecoverableUsing, resolveUsing, resolutionBatch]
    rw [pure_then]
  · contradiction

/-- Text required for each guarded result from SQLite. -/
public def resolutionToken : Authorized.ResolveResult → String
  | .committed => "committed"
  | .alreadyCommitted => "already-committed"
  | .conflict => "conflict"
  | .stale => "stale"
  | .unknown => "unknown"

private theorem parse_iff (text : String) (s t : ST.Internal.Void IO.RealWorld)
    (answer : Authorized.ResolveResult) :
    Sql.parseAuthorizedResolveResult text s = .ok answer t ↔
      text = resolutionToken answer ∧ s = t := by
  have pure_ok (x : Authorized.ResolveResult) :
      (pure x : IO Authorized.ResolveResult) s = .ok x s := rfl
  have failed (e : IO.Error) :
      (throw e : IO Authorized.ResolveResult) s = .error e s := rfl
  unfold Sql.parseAuthorizedResolveResult
  split <;> cases answer <;> simp_all [resolutionToken]

/-- Each typed resolution on an opened store requires the exact input
exchange on the initialized file, including the marker after COMMIT. -/
public theorem resolve_returned_iff {exe db : System.FilePath} {store : RecoverableStore}
    {start opened : ST.Internal.Void IO.RealWorld}
    (init : openRecoverableStore exe db start = .ok store opened) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") start = .ok path opened ∧
      ∀ (k : Key) (who : UInt64) (a : Authorized.Assignment) (d : Outcome)
        (s t : ST.Internal.Void IO.RealWorld) (answer : Authorized.ResolveResult),
        store.resolve k who a d s = .ok answer t ↔
          ∃ output, Hydra.Sql.SQLite.linesInput exe path (resolutionBatch k who a d) s = .ok output t ∧
            Hydra.Sql.SQLite.markedReply output (resolutionToken answer) := by
  obtain ⟨path, openedPath, eq⟩ := resolution_query init
  refine ⟨path, openedPath, ?_⟩
  intro k who a d s t answer
  rw [eq, ← Hydra.Sql.SQLite.queryLines_returned_iff _ _ _ _ (by cases answer <;> decide)]
  change EST.bind _ _ s = _ ↔ _
  unfold EST.bind
  split <;> simp_all [parse_iff]

/-- The opened ordinary store validates the descriptor before sending
the grant batch to the initialized file, then decodes its receipt. -/
public theorem grant_query {exe db : System.FilePath} {store : RecoverableStore}
    {s t : ST.Internal.Void IO.RealWorld} (opened : openRecoverableStore exe db s = .ok store t) :
    ∃ path, initializeStoreLines exe db (recoverableSchema "hydra_recoverable") s = .ok path t ∧
      ∀ (k : Key) (op : UInt64) (req : GrantRecovery.Request UInt64 String),
        store.grant k op req = (Sql.encodeDispatchDescriptor req.descriptor >>= fun descriptor =>
          queryLines exe path (grantBatch "hydra_recoverable" k op req descriptor) >>=
            Sql.parseGrantResult) := by
  unfold openRecoverableStore at opened
  change EST.bind _ _ s = _ at opened
  unfold EST.bind at opened
  split at opened
  · rename_i path _ init
    cases opened
    exact ⟨path, init, fun _ _ _ => rfl⟩
  · contradiction

/-- Observe an initialized recoverable history in a SQLite file. `none` selects
the whole history. `some request` selects that request's generations. -/
public def openDispatchDiscovery (executable database : System.FilePath) (request : Option UInt64) :
    IO DispatchDiscovery := do
  let database ← absoluteDatabasePath database
  let requestFilter := request.elim "" fun id => s!" AND r.request_id = '{id}'"
  let command := s!"SELECT r.request_id || ':' || r.generation
    FROM hydra_recoverable_requests AS r {winningGrantJoin tablePrefix}
    WHERE r.state = 'pending' AND g.assignment IS NOT NULL{requestFilter};"
  return ⟨do Sql.parseDispatchKeys (← query executable database command)⟩

end Hydra.Completion.SQLite
