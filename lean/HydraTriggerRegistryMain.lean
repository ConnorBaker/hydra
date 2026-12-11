import Hydra.Agent.RecoveryPostgres
import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.SQLiteJobsetRunRegistry
import Grpc.Health

open Lean Hydra.Controller

private structure Config where
  authority : String
  backend : String := "sqlite"
  executable : Option System.FilePath := none
  database : Option System.FilePath := none
  postgres : Option Hydra.Agent.RecoveryPostgres.Target := none
  deriving FromJson

private def usage := "usage: hydra-trigger-registry CONFIG [HOST:PORT] (default 127.0.0.1:50080)"

private def tool (configured : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let some path ← configured.elim (do return (← IO.getEnv environment).map System.FilePath.mk)
      (pure ∘ some) | throw (IO.userError s!"supply the configured tool path or set {environment}")
  unless path.isAbsolute do throw (IO.userError "expected an absolute trigger registry client executable")
  return path

private def openRegistry (config : Config) : IO JobsetRunRegistry.Grpc.ByteRegistry := do
  match config.backend, config.database, config.postgres with
  | "sqlite", some database, none =>
    unless database.isAbsolute do throw (IO.userError "expected an absolute SQLite trigger registry path")
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_SQLITE"
    SQLiteJobsetRunRegistry.openRegistry executable database
  | "postgres", none, some target =>
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_PSQL"
    PostgresJobsetRunRegistry.openWith (target.connection executable).transaction
  | _, _, _ => throw (IO.userError "expected a SQLite database or one explicit PostgreSQL service")

private def serve (file bind : String) : IO Unit := do
  let [host, number] := bind.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  unless (Std.Net.IPv4Addr.ofString host).isSome do throw (IO.userError "expected an IPv4 bind address")
  let some port := number.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do throw (IO.userError "expected a port in 1 through 65535")
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  unless !config.authority.trimAscii.isEmpty && config.authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  let registry ← openRegistry config
  let listener := JobsetRunRegistry.Grpc.register (Grpc.Health.register Grpc.Server.empty)
    config.authority.toUTF8 registry
  JobsetRunRegistry.Grpc.serveH2c listener { host, port := port.toUInt16 }

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [config] => serve config "127.0.0.1:50080"
  | [config, bind] => serve config bind
  | _ => throw (IO.userError usage)
