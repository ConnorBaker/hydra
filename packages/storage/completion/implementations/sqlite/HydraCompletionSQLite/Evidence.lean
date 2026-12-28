module

public import HydraCompletionApi.Store
public import HydraCompletionApi.DispatchHandle
import HydraCompletionSql.Codec
import HydraCompletionSQLite.History

/-! Evidence-bearing completion in its own SQLite history. The installed
assignment authorizes the transition that records both terminal status and
the exact success reference. -/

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

/-- Read history including an exact success reference under the adapter's fixed prefix. -/
public def readAtUsing (execute : String → IO String) (tablePrefix : String) (key : Key) :
    IO (Observation (Evidenced.Decision ByteArray)) :=
  let invalid := "unexpected evidenced completion observation from SQLite"
  Sql.readEvidencedUsing invalid invalid execute s!"
    SELECT COALESCE((
      SELECT CASE WHEN state = 'succeeded' AND success_reference IS NOT NULL
        THEN state || ':' || lower(hex(success_reference)) ELSE state END
      FROM {tablePrefix}_requests WHERE {keyCondition key}
    ), 'unknown');"

public def readAt (executable database : System.FilePath) (tablePrefix : String) (key : Key) :
    IO (Observation (Evidenced.Decision ByteArray)) :=
  readAtUsing (fun sql => query executable database sql) tablePrefix key

end Hydra.Completion.SQLiteEvidence.History

namespace Hydra.Completion.SQLiteEvidence

open SQLiteHistory

private def tablePrefix := "hydra_evidenced"

/-- Open a local evidenced completion history. The adapter commits success
and up to 16384 bytes of opaque reference in the same transaction. Replay
requires an exact reference under the original authority. Each call uses a
fresh connection and commits with DELETE journaling and EXTRA synchronization.
The configured file must keep designating the same history. Callers establish
claimant identity, validate the cited record, and preserve access to it
according to their evidence policy. -/
public def openStore (executable database : System.FilePath) :
    IO (RecoverableStore UInt64 UInt64 String (Evidenced.Decision ByteArray)) := do
  let database ← initializeStore executable database (History.schemaAt tablePrefix)
  return {
    reserve := reserveRecoverable executable database tablePrefix
    grant := grantRecoverable executable database tablePrefix
    dispatch := dispatchRecoverable executable database tablePrefix
    resolve := History.resolveAt executable database tablePrefix
    read := History.readAt executable database tablePrefix
  }

/-- Evidenced completion with a first-grant handoff for a gateway which
cannot reissue work from a replayed assignment. -/
public structure FreshStore where
  /-- The authoritative decisions and recoverable dispatch observations. -/
  history : RecoverableStore UInt64 UInt64 String (Evidenced.Decision ByteArray)
  /-- Acquire the first assignment only if this call writes its grant. An
  exact repeat can observe the dispatch through `history`. -/
  assign : Key → String → IO (Option Agent.Control.DispatchHandle)

/-- Open the evidenced history with a fixed operation and claimant for the
gateway's initial grant. The gateway owns this history's assignment policy. -/
public def openFresh (executable database : System.FilePath) : IO FreshStore := do
  let database ← absoluteDatabasePath database
  let history ← openStore executable database
  return ⟨history, fun key description => do
    history.reserve key
    return (← grantFresh executable database tablePrefix key 0 0 description).map (⟨key, ·⟩)⟩

end Hydra.Completion.SQLiteEvidence
