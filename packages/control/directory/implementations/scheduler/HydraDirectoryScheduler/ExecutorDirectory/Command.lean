module

import HydraQueueSQLite.DurableQueue.Pins
import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryPostgres.ExecutorDirectory
import HydraFoundation.Config
import Lean.Data.Json

/-! Operator changes to a shared executor directory. Read the named pins
from the local queue on every invocation. A saved observation identifies
one comparison, not a lease or a credential. -/

namespace Hydra.Controller.ExecutorDirectory.Command

open Lean

private def usage :=
  "directory QUEUE_JSON provision | show ROLE | register OBSERVATION_JSON INSTANCE HOST PORT | drain OBSERVATION_JSON | withdraw OBSERVATION_JSON\nROLE: evaluation CLAIMANT AUTHORITY | realization CLAIMANT"

private def number (value : String) : Except String Nat := do
  let some n := value.toNat? | throw "expected an unsigned decimal integer"
  unless toString n == value do throw "expected a canonical decimal integer"
  return n

/-- Parse a canonical directory claimant for a scheduler command. -/
public def claimant (value : String) : Except String UInt64 := do
  let n ← number value
  unless n < UInt64.size do throw "claimant exceeds UInt64"
  return n.toUInt64

private def parseRole : List String → Except String Role
  | ["realization", owner] => .realization <$> claimant owner
  | ["evaluation", owner, authority] => do
    if authority.trimAscii.isEmpty then throw "expected an evaluator authority"
    return .evaluation (← claimant owner) authority
  | _ => .error usage

private def key : Role → List String
  | .evaluation owner authority => ["evaluation", toString owner, authority]
  | .realization owner => ["realization", toString owner]

private def observation (snapshot : Snapshot Address) (role : Role) : Json :=
  let entry := (snapshot.lookup role).map fun current =>
    Json.mkObj [("instance", toJson current.worker.text), ("host", toJson current.route.host),
      ("port", toJson current.route.port), ("draining", toJson current.draining)]
  Json.mkObj [("history", toJson snapshot.identity.history), ("scope", toJson snapshot.identity.scope),
    ("role", toJson (key role)), ("revision", toJson (toString (snapshot.revision role))),
    ("entry", toJson entry)]

private def parseChange (queue : Json) (role : Role) : List String → Except String (Change Address)
  | ["register", instanceName, host, port] => do
    let worker ← Hydra.Agent.WorkerInstance.parse instanceName
    let address : Address := ⟨host, ← number port⟩
    unless (← Admission.roster queue)[role]? == some address do
      throw "registration must match the configured executor role and address"
    return .register worker address
  | ["drain"] => .ok .drain
  | ["withdraw"] => .ok .withdraw
  | _ => .error usage

private def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- Compare the entire saved observation before giving the provider the
matching revision. The provider compares again atomically at the write. -/
private def change (queue : Json) (provider : Provider Address) (file : System.FilePath)
    (args : List String) : IO Unit := do
  let saved ← readJson file
  let role ← IO.ofExcept
    ((Hydra.Config.decodeObj saved (Hydra.Config.field (α := List String) · "role")) >>= parseRole)
  let request ← IO.ofExcept (parseChange queue role args)
  let current ← provider.read
  unless saved == observation current role do
    throw (IO.userError "stale or inconsistent directory observation")
  let revision := current.revision role
  unless ← provider.update current.identity role revision request do
    throw (IO.userError "directory comparison refused, read the role again")
  IO.println (Json.mkObj [("revision", toJson (toString (revision + 1)))]).compress

/-- Operate on the directory bound to this initialized, trusted local queue.
Only provision creates directory state. -/
public def runFile (file : System.FilePath) (args : List String) : IO UInt32 := do
  let queue ← readJson file
  let some psql ← IO.ofExcept (Admission.psql queue)
    | throw (IO.userError "expected executorDirectory.psql")
  let id ← DurableQueue.Pins.read (← IO.ofExcept (fromJson? queue))
  let openDirectory := Postgres.openProvider psql id
  match args with
  | ["provision"] =>
    Postgres.provision (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }) id
  | "show" :: fields => do
    let role ← IO.ofExcept (parseRole fields)
    IO.println (observation (← (← openDirectory).read) role).compress
  | ["register", path, worker, host, port] =>
    change queue (← openDirectory) path ["register", worker, host, port]
  | [action, path] =>
    change queue (← openDirectory) path [action]
  | _ => throw (IO.userError usage)
  return 0

end Hydra.Controller.ExecutorDirectory.Command
