import HydraCompletion.Postgres.Service
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistrySql.PostgresJobsetRunRegistry
import HydraRegistrySql.SQLiteJobsetRunRegistry
import Grpc.Health

open Lean Hydra.Controller

private structure Config where
  authority : String
  backend : String
  executable : Option System.FilePath := none
  database : Option System.FilePath := none
  postgres : Option Hydra.Completion.Postgres.ServiceTarget := none
  colocatedGateway : Option Bool := none
  invocationRanges : Option (Array JobsetRunRegistry.InvocationRange) := none
  deriving FromJson

private def usage := "usage: hydra-trigger-registry CONFIG [IPv4:PORT | [IPv6]:PORT] (default 127.0.0.1:50080)"

private def tool (configured : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let some path ← configured.elim (do return (← IO.getEnv environment).map System.FilePath.mk)
      (pure ∘ some) | throw (IO.userError s!"supply the configured tool path or set {environment}")
  unless path.isAbsolute do throw (IO.userError "expected an absolute trigger registry client executable")
  return path

private def openRegistry (config : Config) : IO (JobsetRunRegistry.Grpc.ByteRegistry × ByteArray) := do
  let allocation ← config.invocationRanges.mapM fun ranges => do
    if config.colocatedGateway.getD false then
      throw (IO.userError "invocation ranges require a standalone trigger registry")
    IO.ofExcept (JobsetRunRegistry.Allocation.reserve config.authority ranges)
  match config.backend, config.database, config.postgres with
  | "sqlite", some database, none =>
    unless database.isAbsolute do throw (IO.userError "expected an absolute SQLite trigger registry path")
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_SQLITE"
    if config.colocatedGateway.getD false then
      let history ← JobsetRunRegistry.ColocatedSQLite.openRegistry executable database config.authority
      return (history.registry, history.authority)
    let registry ← match allocation with
      | none => SQLiteJobsetRunRegistry.openRegistry executable database
      | some assigned => SQLiteJobsetRunRegistry.openWithRange executable database assigned
    return (registry, config.authority.toUTF8)
  | "postgres", none, some target =>
    if config.colocatedGateway.getD false then throw (IO.userError "the colocated gateway binding requires SQLite")
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_PSQL"
    let execute := (target.connection executable).transaction
    let registry ← match allocation with
      | none => PostgresJobsetRunRegistry.openWith execute
      | some assigned => PostgresJobsetRunRegistry.openWithRange execute assigned
    return (registry, config.authority.toUTF8)
  | _, _, _ => throw (IO.userError "expected a SQLite database or one explicit PostgreSQL service")

private def serve (file bind : String) : IO Unit := do
  let (host, number) ← if bind.startsWith "[" then do
      let [host, number] := (bind.drop 1).toString.splitOn "]:" | throw (IO.userError usage)
      unless (Std.Net.IPv6Addr.ofString host).isSome do throw (IO.userError usage)
      pure (host, number)
    else do
      let [host, number] := bind.splitOn ":" | throw (IO.userError usage)
      unless (Std.Net.IPv4Addr.ofString host).isSome do throw (IO.userError usage)
      pure (host, number)
  let some port := number.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do throw (IO.userError "expected a port in 1 through 65535")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept json.getObj?
  -- A misspelled or null assignment must not silently start an unbounded allocator.
  for (field, _) in fields.toList do
    unless #["authority", "backend", "executable", "database", "postgres", "colocatedGateway",
        "invocationRanges"].contains field do
      throw (IO.userError s!"unknown trigger registry setting {field}")
  -- Default only an omitted key. An explicit null still fails String decoding.
  let config : Config ← IO.ofExcept (fromJson? (.obj (fields.insertIfNew "backend" (toJson "sqlite"))))
  if fields.contains "invocationRanges" && config.invocationRanges.isNone then
    throw (IO.userError "expected a nonempty invocationRanges array")
  unless !config.authority.trimAscii.isEmpty && config.authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  if config.colocatedGateway.getD false && !JobsetRunRegistry.ColocatedSQLite.localAddress host then
    throw (IO.userError "a colocated gateway trigger listener requires a loopback bind address")
  let (registry, authority) ← openRegistry config
  let listener := JobsetRunRegistry.Grpc.register (Grpc.Health.register Grpc.Server.empty)
    authority registry
  JobsetRunRegistry.Grpc.serveH2c listener { host, port := port.toUInt16 }

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [config] => serve config "127.0.0.1:50080"
  | [config, bind] => serve config bind
  | _ => throw (IO.userError usage)
