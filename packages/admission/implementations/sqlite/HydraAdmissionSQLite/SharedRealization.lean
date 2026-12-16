module

public import HydraAdmission.SharedRealization
import all HydraAdmission.SharedRealization
public import HydraCompletionApi.ReservedEvidence
import HydraCompletionSQLite.History
import HydraCompletionSQLite.Reserved
import HydraWorkerRecoverySQLite.Recovery

namespace Hydra.Controller.SharedRealization

open Hydra.Completion

/-- Reopen the same local SQLite ledger, quota, and exact launch journal.
Every executor for this configured gateway scope must use this pool. -/
public def openSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) : IO Pool := do
  let store ← ReservedSQLite.openStore sqlite database name slots
  return ⟨store, ← Hydra.Agent.Recovery.openSQLite sqlite database store.lineage⟩

-- Pin one mode before returning any handle. A direct controller could
-- bypass the subscriber check. Requests predating this choice are direct.
private def evidencePool (sqlite database : System.FilePath) (name : String) (slots : UInt64)
    (subscribers : Bool) :
    IO (Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) := do
  let database ← SQLiteHistory.absoluteDatabasePath database
  let store ← ReservedSQLite.openEvidenceStore sqlite database name slots
  let some pin := store.lineage | throw (IO.userError "unbound realization pool")
  let mode := if subscribers then "subscribers" else "direct"
  let actual ← SQLiteHistory.queryPinnedWrite pin sqlite database #[
    "CREATE TABLE IF NOT EXISTS hydra_shared_mode (
       singleton INTEGER PRIMARY KEY CHECK (singleton = 1), mode TEXT NOT NULL) STRICT;",
    s!"INSERT INTO hydra_shared_mode VALUES (1,
      CASE WHEN EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests)
      THEN 'direct' ELSE '{mode}' END) ON CONFLICT DO NOTHING;",
    "SELECT mode FROM hydra_shared_mode WHERE singleton = 1;"]
  unless actual == mode do throw (IO.userError "incompatible shared realization mode")
  return ⟨store, ← Hydra.Agent.Recovery.openEvidenceSQLite sqlite database store.lineage⟩

/-- Open the evidenced reservation authority and its own durable launch
journal. The exact guarded decision names the artifact evidence accepted by
the caller. Physical settlement still requires a known end to that call. -/
public def openEvidenceSQLite (sqlite database : System.FilePath) (name : String) (slots : UInt64) :
    IO (Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) := do
  evidencePool sqlite database name slots false

end Hydra.Controller.SharedRealization
