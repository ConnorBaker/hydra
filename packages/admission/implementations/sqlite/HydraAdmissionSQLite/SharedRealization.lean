module

public import HydraAdmission.SharedRealization
import all HydraAdmission.SharedRealization
public import HydraCompletionApi.ReservedEvidence
import HydraCompletionSQLite.Reserved
import HydraWorkerRecoverySQLite.Recovery

namespace Hydra.Controller.SharedRealization

open Hydra.Completion

/-- Reopen the same local SQLite ledger, quota, and exact launch journal.
Every executor for this configured gateway scope must use this pool. -/
public def openSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) : IO Pool := do
  let store ← ReservedSQLite.openStore sqlite database name slots
  return ⟨store, ← Hydra.Agent.Recovery.openSQLite sqlite database store.lineage⟩

/-- Open the evidenced reservation authority and its own durable launch
journal. The exact guarded decision names the artifact evidence accepted by
the caller. Physical settlement still requires a known end to that call. -/
public def openEvidenceSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) :
    IO (Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database name slots
  return ⟨store, ← Hydra.Agent.Recovery.openEvidenceSQLite sqlite database store.lineage⟩

end Hydra.Controller.SharedRealization
