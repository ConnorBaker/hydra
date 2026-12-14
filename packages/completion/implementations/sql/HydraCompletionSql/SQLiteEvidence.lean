module

public import HydraCompletionApi.Evidence
import HydraCompletionSql.SQLiteEvidence.History
import HydraCompletionSql.SQLiteHistory

/-! Evidence-bearing completion in its own SQLite history. The installed
assignment authorizes the transition that records both terminal status and
the exact success reference. -/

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
    IO (EvidenceStore UInt64 UInt64 String ByteArray) := do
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
  history : EvidenceStore UInt64 UInt64 String ByteArray
  /-- Acquire the first assignment only if this call writes its grant. An
  exact repeat can observe the dispatch through `history`. -/
  assign : Key → String → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))

/-- Open the evidenced history with a fixed operation and claimant for the
gateway's initial grant. The gateway owns this history's assignment policy. -/
public def openFresh (executable database : System.FilePath) : IO FreshStore := do
  let database ← absoluteDatabasePath database
  let history ← openStore executable database
  return ⟨history, fun key description => do
    history.reserve key
    grantFresh executable database tablePrefix key 0 0 description⟩

end Hydra.Completion.SQLiteEvidence
