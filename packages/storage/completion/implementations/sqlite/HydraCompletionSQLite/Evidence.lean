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

/-- Read history including an exact success reference under the adapter's fixed prefix. -/
public def readAtUsing (execute : String → IO String) (tablePrefix : String) (key : Key) :
    IO (Observation (Evidenced.Decision ByteArray)) :=
  let invalid := "unexpected evidenced completion observation from SQLite"
  execute s!"
    SELECT COALESCE((
      SELECT CASE WHEN state = 'succeeded' AND success_reference IS NOT NULL
        THEN state || ':' || lower(hex(success_reference)) ELSE state END
      FROM {tablePrefix}_requests WHERE {keyCondition key}
    ), 'unknown');" >>= Sql.parseEvidencedObservation invalid invalid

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
  let plain := fun sql => query executable database sql
  let lines := fun sql => Hydra.Sql.SQLite.queryLinesPooled executable database sql
  return {
    reserve := reserveCheckedUsing lines tablePrefix
    grant := grantRecoverableUsing lines tablePrefix
    dispatch := dispatchRecoverableUsing plain tablePrefix
    resolve := resolveEvidencedUsing plain tablePrefix
    read := History.readAtUsing plain tablePrefix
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
