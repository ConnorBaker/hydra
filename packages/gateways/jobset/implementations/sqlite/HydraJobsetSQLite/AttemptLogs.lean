module

public import HydraJobsetApi.AttemptLogs
public import HydraJobsetApi.Service
import HydraFoundation.Hex
import HydraSqlApi.Batch
import HydraSqlApi.Reply
import HydraSqlSQLite.Client

/-! A protected local SQLite archive. The operator owns a private directory,
the binary and the sole history. Copies of the database inherit its identity. -/

namespace Hydra.Jobset.SQLite.AttemptLogs

open Lean Hydra.Jobset.AttemptLogs

/-- Non-live terminal command outcome persisted in the attempt archive. -/
public inductive TerminalStatus where
  | succeeded
  | failed
  | cancelled
  | unconfirmed
  deriving DecidableEq, Repr

public def TerminalStatus.toStatus : TerminalStatus → Status
  | .succeeded => .succeeded
  | .failed => .failed
  | .cancelled => .cancelled
  | .unconfirmed => .unconfirmed

public def TerminalStatus.ofStatus? : Status → Option TerminalStatus
  | .succeeded => some .succeeded
  | .failed => some .failed
  | .cancelled => some .cancelled
  | .unconfirmed => some .unconfirmed
  | .running | .pending => none

public instance : ToJson TerminalStatus where
  toJson s := toJson s.toStatus

public instance : FromJson TerminalStatus where
  fromJson? j :=
    match ([.succeeded, .failed, .cancelled, .unconfirmed] : List TerminalStatus).find?
        (fun value => toJson value == j) with
    | some t => .ok t
    | none => .error "expected terminal attempt status"

/-- Provision once, then retain the configuration separately from the archive. -/
public structure Config where
  sqlite : System.FilePath
  database : System.FilePath
  authority : String
  deriving FromJson, ToJson

private def paths (sqlite database : System.FilePath) : IO Unit := do
  unless sqlite.isAbsolute && database.isAbsolute do
    throw (IO.userError "expected absolute SQLite executable and archive paths")

private def blob (text : String) : String :=
  Sql.SQLite.sqlUtf8Blob text

private def decode (hex : String) : IO String := do
  let some text := Hydra.Hex.decodeUtf8 hex
    | throw (IO.userError "invalid attempt archive bytes")
  return text

/-- Reject an existing database rather than adopting an unverified history. -/
public def provision (sqlite database : System.FilePath) : IO Config := do
  paths sqlite database
  if ← database.pathExists then throw (IO.userError "expected a fresh archive path")
  let authority ← Hydra.Hex.randomHex 32
  discard <| Sql.SQLite.initializeStoreLinesPooled sqlite database s!"
    BEGIN IMMEDIATE;
    CREATE TABLE attempt_history (singleton INTEGER PRIMARY KEY CHECK(singleton = 1), authority BLOB NOT NULL) STRICT;
    INSERT INTO attempt_history VALUES (1, {blob authority});
    CREATE TABLE attempt_bindings (
      attempt BLOB PRIMARY KEY, lookup BLOB NOT NULL, binding BLOB NOT NULL UNIQUE,
      exit_code INTEGER NOT NULL, outcome BLOB NOT NULL) STRICT;
    CREATE INDEX by_step ON attempt_bindings(lookup);
    CREATE TABLE attempt_streams (
      binding BLOB PRIMARY KEY REFERENCES attempt_bindings(binding), content BLOB NOT NULL
      CHECK(length(content) BETWEEN 1 AND 65536)) STRICT;
    COMMIT;"
  return ⟨sqlite, database, authority⟩

private def pin (c : Config) : String :=
  s!"EXISTS(SELECT 1 FROM attempt_history WHERE singleton=1 AND authority={blob c.authority})"

/-- Read an existing history without provisioning or rewriting its identity. -/
public def validate (c : Config) : IO Unit := do
  paths c.sqlite c.database
  unless Hydra.Hex.isLowerHex 64 c.authority &&
      (← Sql.readOnlySQLite c.sqlite c.database s!"SELECT {pin c};") == "1" do
    throw (IO.userError "unexpected attempt archive history")

private def append (c : Config) (b : LogBinding) (code : UInt32) (status : Status) (text : String) : IO Unit := do
  let some terminal := TerminalStatus.ofStatus? status
    | throw (IO.userError "invalid attempt log")
  unless b.identity.authority == c.authority && !b.identity.attempt.trimAscii.isEmpty &&
      !b.identity.stream.trimAscii.isEmpty && !b.key.epoch.trimAscii.isEmpty &&
      b.key.step.any (·.subject == b.derivationPath) && !b.derivationPath.isEmpty &&
      !text.isEmpty && text.utf8ByteSize ≤ 65536 do
    throw (IO.userError "invalid attempt log")
  let attempt := blob b.identity.attempt
  let key := blob (toJson b.key).compress
  let binding := blob (bindingJson b).compress
  let outcome := blob (toJson terminal).compress
  let bytes := blob text
  -- A replay must find both matching rows. A partial archive cannot be
  -- repaired using the bytes supplied by a later call.
  discard <| Sql.SQLite.queryLinesPooled c.sqlite c.database s!"
    BEGIN IMMEDIATE;
    {Sql.SQLite.tempCheck "verified" s!"({pin c}) AND ((NOT EXISTS(SELECT 1 FROM attempt_bindings WHERE attempt={attempt})
      AND NOT EXISTS(SELECT 1 FROM attempt_streams WHERE binding={binding}))
      OR EXISTS(SELECT 1 FROM attempt_bindings JOIN attempt_streams USING(binding)
        WHERE attempt={attempt} AND lookup={key} AND binding={binding}
        AND exit_code={code} AND outcome={outcome} AND content={bytes}))"}
    INSERT INTO attempt_bindings VALUES({attempt},{key},{binding},{code},{outcome}) ON CONFLICT(attempt) DO NOTHING;
    INSERT INTO attempt_streams VALUES({binding},{bytes}) ON CONFLICT(binding) DO NOTHING;
    COMMIT;"

private def checkedBinding (c : Config) (key : LogKey) (hex : String) : IO LogBinding := do
  let b ← IO.ofExcept (Json.parse (← decode hex) >>= parseBinding)
  unless b.key = key && b.identity.authority == c.authority do
    throw (IO.userError "crossed attempt archive binding")
  return b

/-- The left side contributes one row only for the configured history.
A missing match on that snapshot produces a sentinel outside the hex alphabet.
No rows means that this archive cannot answer even a negative lookup. -/
private def readPinned (c : Config) (query : String) : IO (Array String) := do
  let rows ← Sql.readOnlySQLite c.sqlite c.database s!"
    SELECT coalesce(matches.result, '-') FROM (SELECT 1 WHERE {pin c})
      LEFT JOIN ({query}) AS matches ON TRUE ORDER BY matches.attempt;"
  if rows.isEmpty then throw (IO.userError "unexpected attempt archive history")
  if rows == "-" then return #[]
  return (rows.splitOn "\n").toArray

private def bindings (c : Config) (key : LogKey) : IO (Array LogBinding) := do
  let rows ← readPinned c s!"
    SELECT attempt, lower(hex(binding)) AS result FROM attempt_bindings
    WHERE lookup={blob (toJson key).compress}"
  rows.mapM (checkedBinding c key)

private def lookup (c : Config) (requested : LogBinding) : IO (Option (LogBinding × LogObservation)) := do
  let rows ← readPinned c s!"
    SELECT attempt, lower(hex(binding)) || '|' || lower(hex(content)) AS result
    FROM attempt_bindings JOIN attempt_streams USING(binding)
    WHERE lookup={blob (toJson requested.key).compress}
      AND attempt={blob requested.identity.attempt} AND binding={blob (bindingJson requested).compress}"
  if rows.isEmpty then return none
  let #[row] := rows | throw (IO.userError "ambiguous attempt log")
  let [receipt, bytes] := row.splitOn "|" | throw (IO.userError "ambiguous attempt log")
  let b ← checkedBinding c requested.key receipt
  let text ← decode bytes
  return some (b, ⟨⟨b.key, b.derivationPath, text, false, "direct-nix-activity"⟩, .attempt b.identity⟩)

-- Read the assessment and the full retained binding at one pinned cut.
-- A pruned stream leaves this evidence intact.
private def result (c : Config) (requested : LogBinding) : IO (Option CommandResult) := do
  let rows ← readPinned c s!"
    SELECT attempt, lower(hex(binding)) || '|' || exit_code || '|' || lower(hex(outcome)) AS result
    FROM attempt_bindings WHERE lookup={blob (toJson requested.key).compress}
      AND attempt={blob requested.identity.attempt} AND binding={blob (bindingJson requested).compress}"
  if rows.isEmpty then return none
  let #[row] := rows | throw (IO.userError "ambiguous attempt result")
  let [receipt, code, status] := row.splitOn "|" | throw (IO.userError "invalid attempt result")
  let b ← checkedBinding c requested.key receipt
  let n ← Hydra.Sql.parseNatIO "invalid command exit" code
  unless n < UInt32.size do throw (IO.userError "invalid command exit")
  let encoded ← decode status
  let .ok (assessment : TerminalStatus) := Json.parse encoded >>= fromJson?
    | throw (IO.userError "invalid recorded assessment")
  unless (toJson assessment).compress == encoded do
    throw (IO.userError "invalid recorded assessment")
  return some ⟨b, n.toUInt32, assessment.toStatus⟩

public def reader (c : Config) : IO Reader := do
  validate c
  return ⟨bindings c, lookup c, some (result c)⟩

public def sink (c : Config) : IO Sink := do
  validate c
  return ⟨c.authority, append c⟩

end Hydra.Jobset.SQLite.AttemptLogs
