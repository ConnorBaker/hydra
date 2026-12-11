import Hydra.Agent.Grpc
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Std.Data.HashMap

open Lean Hydra
open Hydra.Agent.ExecutionAuthority Hydra.Completion

private structure LedgerConfig where
  backend : Option String := none
  executable : Option String := none
  database : Option String := none
  pool : String
  slots : Nat
  deriving FromJson

private structure Profile where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  derivationPath : String
  outputName : String
  outputPath : Option String := none
  deriving FromJson

private structure Config where
  nix : Option String := none
  nixStore : Option String := none
  ledger : LedgerConfig
  profiles : Array Profile
  deriving FromJson

private def usage := "usage: hydra-worker CONFIG [HOST:PORT] (default 127.0.0.1:50070)"

private def absoluteTool (configured : Option String) (environment : String) : IO System.FilePath := do
  let some path ← (match configured with | some path => pure (some path) | none => IO.getEnv environment)
    | throw (IO.userError s!"supply the configured tool path or set {environment}")
  let file := System.FilePath.mk path
  unless file.isAbsolute do throw (IO.userError s!"expected an absolute path for {environment}")
  return file

private def listenAddress (bind : String) : IO (String × UInt16) := do
  let [host, portText] := bind.splitOn ":" | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected an IPv4 bind address")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  unless 0 < port && port < UInt16.size do
    throw (IO.userError "expected a port in 1 through 65535")
  return (host, port.toUInt16)

private def openLedger (config : LedgerConfig) : IO ReservedStore := do
  unless 0 < config.slots && config.slots < UInt64.size do
    throw (IO.userError "worker ledger slots must be a positive uint64")
  let slots := config.slots.toUInt64
  match config.backend.getD "sqlite" with
  | "sqlite" =>
    let executable ← absoluteTool config.executable "HYDRA_WORKER_SQLITE"
    let some path := config.database | throw (IO.userError "SQLite requires a ledger database path")
    let database := System.FilePath.mk path
    unless database.isAbsolute do throw (IO.userError "expected an absolute ledger database path")
    ReservedSQLite.openStore executable database config.pool slots
  | "postgres" =>
    let executable ← absoluteTool config.executable "HYDRA_WORKER_PSQL"
    ReservedPostgres.openStore executable config.pool slots
  | _ => throw (IO.userError "worker ledger backend must be sqlite or postgres")

private def supportedStore (store : String) : Bool :=
  !store.trimAscii.isEmpty && !store.startsWith "-" &&
    !store.startsWith "ssh://" && !store.startsWith "ssh-ng://"

private def selections (profiles : Array Profile) (nixStore : System.FilePath) :
    IO (Std.HashMap String NixSelection) := do
  let mut result : Std.HashMap String NixSelection := {}
  for profile in profiles do
    unless Agent.Grpc.validProfile profile.key && !result.contains profile.key do
      throw (IO.userError s!"invalid or duplicate worker profile {repr profile.key}")
    unless supportedStore profile.originStore && supportedStore profile.targetStore do
      throw (IO.userError "worker profiles require non-SSH Nix store selectors")
    let directory := System.FilePath.mk (profile.storeDir.getD "/nix/store")
    let some basename := (System.FilePath.mk profile.derivationPath).fileName
      | throw (IO.userError "worker profile requires an absolute derivation path")
    unless directory.isAbsolute && (directory / basename).toString == profile.derivationPath &&
        basename.endsWith ".drv" && !profile.derivationPath.contains '^' &&
        !profile.derivationPath.contains '#' do
      throw (IO.userError "worker profile derivation must be in the configured store directory")
    unless !profile.outputName.isEmpty && !profile.outputName.contains ',' &&
        !profile.outputName.contains '^' && !profile.outputName.contains '#' && profile.outputName != "*" do
      throw (IO.userError "worker profile must select one named output")
    let job : Evaluator.Iets.Job := ⟨profile.derivationPath, #[(profile.outputName, profile.outputPath)]⟩
    result := result.insert profile.key
      ⟨⟨nixStore, profile.originStore⟩, ⟨nixStore, profile.targetStore⟩,
        directory, job, profile.outputName⟩
  return result

private def serve (file bind : String) : IO Unit := do
  let (host, port) ← listenAddress bind
  let config : Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
  let nix ← absoluteTool config.nix "HYDRA_WORKER_NIX"
  let nixStore ← absoluteTool config.nixStore "HYDRA_WORKER_NIX_STORE"
  let profiles ← selections config.profiles nixStore
  let ledger ← openLedger config.ledger
  let worker ← openNix ledger nix (fun profile => do
    let some selected := profiles[profile]? | throw (IO.userError "unknown worker profile")
    return selected) (fun _ => pure false)
  let server := Agent.Grpc.register _root_.Grpc.Server.empty worker profiles.contains
  _root_.Grpc.Server.serveH2c server { host, port }

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [file] => serve file "127.0.0.1:50070"
  | [file, bind] => serve file bind
  | _ => throw (IO.userError usage)
