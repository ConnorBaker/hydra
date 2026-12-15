module

public import HydraCompletionApi.Evidence
import HydraCompletionSql.Codec
import HydraCompletionSQLite.History

/-! Evidence-bearing status and receipt operations shared by SQLite adapters.
The table prefix is a fixed identifier supplied by each adapter. -/

namespace Hydra.Completion.SQLiteEvidence.History

open SQLiteHistory

/-- Request columns for adapters recording a success reference with its terminal status. -/
public def requestColumns : String := s!"
    success_reference BLOB
      CHECK ((state = 'succeeded') = (success_reference IS NOT NULL))
      CHECK (length(success_reference) <= {referenceLimit}),
    "

/-- Create a recoverable evidence history under the adapter's fixed prefix. -/
public def schemaAt (tablePrefix : String) : String :=
  recoverableSchema tablePrefix (requestColumns := requestColumns)

/-- Guard a terminal decision in one transaction, checking exact evidence on replay.
The supplied prefix names the adapter's fixed completion tables. -/
public def resolveAtUsing (execute : String → IO String) (tablePrefix : String) (key : Key)
    (claimant : UInt64) (assignment : Authorized.Assignment)
    (decision : Evidenced.Decision ByteArray) : IO Authorized.ResolveResult :=
  resolveUsing execute tablePrefix key claimant assignment (.inr decision)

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
