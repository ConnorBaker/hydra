module

public import Hydra.Completion.Discovery
public import Hydra.Completion.Store
import Hydra.Completion.Sql
import Hydra.Completion.SQLiteHistory

/-! A completion store backed by a local SQLite database. Each command opens a
fresh connection. SQLite serializes writes, and a resolve classifies the result
inside the transaction that conditionally records it. -/

namespace Hydra.Completion.SQLite

open SQLiteHistory

/-- Open the completion table in a local SQLite file, creating it if needed.
The adapter uses the DELETE rollback journal and EXTRA synchronization for
commits on storage that honors SQLite's filesystem durability assumptions.
It stores key components as decimal text to cover the full unsigned range. -/
public def openStore (executable database : System.FilePath) : IO Store := do
  let database ← initializeStore executable database "
    CREATE TABLE IF NOT EXISTS hydra_completion (
      request_id TEXT NOT NULL,
      generation TEXT NOT NULL,
      state TEXT NOT NULL CHECK (state IN ('pending', 'succeeded', 'failed', 'cancelled')),
      PRIMARY KEY (request_id, generation)
    );"
  return {
    reserve := fun key => do
      discard <| query executable database s!"
        INSERT INTO hydra_completion (request_id, generation, state)
        VALUES ('{key.request}', '{key.generation}', 'pending')
        ON CONFLICT (request_id, generation) DO NOTHING;"
    resolve := fun key outcome => do
      let condition := keyCondition key
      let outcome := Sql.outcomeName outcome
      let line ← query executable database s!"
        BEGIN IMMEDIATE;
        UPDATE hydra_completion SET state = '{outcome}'
          WHERE {condition} AND state = 'pending';
        SELECT CASE WHEN changes() = 1 THEN 'committed' ELSE COALESCE((
          SELECT CASE state WHEN '{outcome}' THEN 'already-committed' ELSE 'conflict' END
            FROM hydra_completion WHERE {condition}
        ), 'unknown') END;
        COMMIT;"
      Sql.parseResolveResult line
    read := readFrom executable database "hydra_completion"
  }

private def guardedTable := "hydra_authorized_requests"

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

private def grantRecoverable (executable database : System.FilePath) (key : Key)
    (operation : UInt64) (request : GrantRecovery.Request UInt64 String) :
    IO GrantRecovery.Result := do
  let descriptor ← Sql.encodeDispatchDescriptor request.descriptor
  let expected := Sql.assignmentLiteral request.expected
  -- Compute the exact successor in Lean, and install it only if the
  -- transaction still sees the expected predecessor.
  let next := request.expected.elim 0 Nat.succ
  let command := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_recoverable_requests (request_id, generation, state)
    VALUES ('{key.request}', '{key.generation}', 'unknown')
    ON CONFLICT (request_id, generation) DO NOTHING;
    INSERT INTO hydra_recoverable_grants
      (request_id, generation, operation, claimant, expected, descriptor, assignment)
    SELECT r.request_id, r.generation, '{operation}', '{request.claimant}', {expected}, X'{descriptor}',
      CASE WHEN r.state = 'pending' AND g.assignment IS {expected} THEN '{next}' ELSE NULL END
    FROM hydra_recoverable_requests AS r {winningGrantJoin tablePrefix}
    WHERE {keyCondition key "r."}
    ON CONFLICT (request_id, generation, operation) DO NOTHING;
    SELECT CASE WHEN claimant <> '{request.claimant}' THEN 'claimant-mismatch'
      WHEN expected IS NOT {expected} OR descriptor <> X'{descriptor}' THEN 'conflict'
      ELSE COALESCE(assignment, 'rejected') END
    FROM hydra_recoverable_grants
    WHERE {keyCondition key} AND operation = '{operation}';
    COMMIT;"
  Sql.parseGrantResult (← query executable database command)

/-- Open a local recoverable completion history with a rollback journal and
EXTRA synchronization. Trusted controllers supply the claimant established by
their protocol. Assignment stamps use canonical decimal text and descriptors
can occupy up to 16384 UTF-8 bytes. The database retains receipts and queries
pending dispatch by generation key. -/
public def openRecoverableStore (executable database : System.FilePath) : IO RecoverableStore := do
  let database ← initializeStore executable database (recoverableSchema tablePrefix)
  return {
    reserve := reserveRecoverable executable database tablePrefix
    grant := grantRecoverable executable database
    dispatch := fun key => dispatchRecoverable executable database tablePrefix key
    resolve := resolveRecoverable executable database tablePrefix
    read := readFrom executable database "hydra_recoverable_requests"
  }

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
