module

public import HydraCompletionApi.Evidence
import HydraCompletionSql.Codec
import HydraCompletionSql.SQLiteHistory

/-! Evidence-bearing status and receipt operations shared by SQLite adapters.
The table prefix is a fixed identifier supplied by each adapter. -/

namespace Hydra.Completion.SQLiteEvidence.History

open SQLiteHistory

private def referenceLimit : Nat := 16384

/-- Request columns for adapters recording a success reference with its terminal status. -/
public def requestColumns : String := s!"
    success_reference BLOB
      CHECK ((state = 'succeeded') = (success_reference IS NOT NULL))
      CHECK (length(success_reference) <= {referenceLimit}),
    "

/-- Create a recoverable evidence history under the adapter's fixed prefix. -/
public def schemaAt (tablePrefix : String) : String :=
  recoverableSchema tablePrefix (requestColumns := requestColumns)

private def referenceLiteral : Evidenced.Decision ByteArray → IO String
  | .succeeded reference => do
    if reference.size > referenceLimit then
      throw (IO.userError s!"SQLite success reference exceeds {referenceLimit} bytes")
    return s!"X'{Sql.encodeBlob reference}'"
  | .failed | .cancelled => pure "NULL"

/-- Guard a terminal decision in one transaction, checking exact evidence on replay.
The supplied prefix names the adapter's fixed completion tables. -/
public def resolveAtUsing (execute : String → IO String) (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment)
    (decision : Evidenced.Decision ByteArray) : IO Authorized.ResolveResult := do
  let outcome := Sql.outcomeName decision.status
  let reference ← referenceLiteral decision
  let sql := s!"
    BEGIN IMMEDIATE;
    UPDATE {tablePrefix}_requests AS r SET state = '{outcome}', success_reference = {reference}
    WHERE {keyCondition key "r."} AND r.state = 'pending' AND EXISTS (
      SELECT 1 FROM {tablePrefix}_grants AS g
      WHERE (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)
        AND g.claimant = '{claimant}' AND g.assignment = '{assignment}'
    );
    SELECT CASE WHEN changes() = 1 THEN 'committed' ELSE COALESCE((
      SELECT CASE WHEN r.state = 'unknown' THEN 'unknown'
        WHEN g.claimant IS NOT '{claimant}' OR g.assignment IS NOT '{assignment}' THEN 'stale'
        WHEN r.state = '{outcome}' AND r.success_reference IS {reference} THEN 'already-committed'
        ELSE 'conflict' END
      FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
      WHERE {keyCondition key "r."}
    ), 'unknown') END;
    COMMIT;"
  Sql.parseAuthorizedResolveResult (← execute sql)

public def resolveAt (executable database : System.FilePath) (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment)
    (decision : Evidenced.Decision ByteArray) : IO Authorized.ResolveResult :=
  resolveAtUsing (fun sql => query executable database sql) tablePrefix key claimant assignment decision

private def parseObservation (answer : String) : IO (Evidenced.Observation ByteArray) :=
  let invalid := IO.userError "unexpected evidenced completion observation from SQLite"
  match answer.splitOn ":" with
  | ["unknown"] => pure .unknown
  | ["pending"] => pure .pending
  | ["failed"] => pure (.terminal .failed)
  | ["cancelled"] => pure (.terminal .cancelled)
  | ["succeeded", encoded] =>
    match Sql.decodeBlob encoded with
    | some reference => pure (.terminal (.succeeded reference))
    | none => throw invalid
  | _ => throw invalid

/-- Read history including an exact success reference under the adapter's fixed prefix. -/
public def readAtUsing (execute : String → IO String) (tablePrefix : String) (key : Key) :
    IO (Evidenced.Observation ByteArray) := do
  parseObservation (← execute s!"
    SELECT COALESCE((
      SELECT CASE WHEN state = 'succeeded' AND success_reference IS NOT NULL
        THEN state || ':' || lower(hex(success_reference)) ELSE state END
      FROM {tablePrefix}_requests WHERE {keyCondition key}
    ), 'unknown');")

public def readAt (executable database : System.FilePath) (tablePrefix : String) (key : Key) :
    IO (Evidenced.Observation ByteArray) :=
  readAtUsing (fun sql => query executable database sql) tablePrefix key

end Hydra.Completion.SQLiteEvidence.History
