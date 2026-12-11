module

public import Init.System.IO
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql

/-! The retained correlation identity of a logical reservation authority.
An address is a way to reach its worker. An identity does not authenticate
that transport or permit a second writable copy of the authority. -/

namespace Hydra.Agent.ReservationScope

/-- The canonical text emitted by the SQLite authority and used on the wire. -/
public def valid (value : String) : Bool :=
  value.utf8ByteSize == 64 && (Hydra.Completion.Sql.decodeBlob value).isSome

/-- Scoped commands require both the retained ledger identity and the allowed
claimant. An empty value is available in the legacy mode before activation. -/
public def permits (retained : Option String) (allowed actual : UInt64) (submitted : String) : Bool :=
  match retained with
  | none => submitted.isEmpty
  | some identity => identity == submitted && allowed == actual

/-- A scoped command accepted by the local check carries the exact retention
identity and claimant observed at that worker. -/
public theorem permits_scoped_iff {identity submitted : String} {allowed actual : UInt64} :
    permits (some identity) allowed actual submitted = true ↔
      identity = submitted ∧ allowed = actual := by
  simp [permits]

/-- The scope row is provisioned only by the registry's activation transaction. -/
private def schema (table : String) : String := s!"
  CREATE TABLE IF NOT EXISTS {table} (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    identity BLOB NOT NULL CHECK (length(identity) = 32)
  ) STRICT;"

public def sqliteSchema : String := schema "hydra_native_worker_scope"

/-- The evidenced native route has its own protected reservation namespace. -/
public def evidencedSQLiteSchema : String := schema "hydra_native_worker_evidenced_scope"

/-- Read the scope of the actual SQLite reservation ledger used by the worker.
An absent row denotes the address-bound legacy deployment. -/
private def readFrom (sqlite database : System.FilePath) (table : String) : IO (Option String) := do
  let identity ← Hydra.Completion.SQLiteHistory.query sqlite database
    s!"SELECT lower(hex(identity)) FROM {table} WHERE singleton = 1;"
  if identity.isEmpty then return none
  unless valid identity do throw (IO.userError "malformed native worker ledger identity")
  return some identity

public def readSQLite (sqlite database : System.FilePath) : IO (Option String) :=
  readFrom sqlite database "hydra_native_worker_scope"

/-- Prepare an older reservation database for scope observation without
activating the address-independent mode. -/
public def openSQLite (sqlite database : System.FilePath) : IO (IO (Option String)) := do
  discard <| Hydra.Completion.SQLiteHistory.query sqlite database sqliteSchema
  return readSQLite sqlite database

/-- Observe the independently activated evidenced authority's scope. -/
public def openEvidencedSQLite (sqlite database : System.FilePath) : IO (IO (Option String)) := do
  discard <| Hydra.Completion.SQLiteHistory.query sqlite database evidencedSQLiteSchema
  return readFrom sqlite database "hydra_native_worker_evidenced_scope"

end Hydra.Agent.ReservationScope
