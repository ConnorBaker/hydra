module

import HydraFoundation.Cli
import HydraRegistry.JobsetRunRegistry.Allocation
import HydraSqlPostgres.Service
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistrySQLite.JobsetRunRegistry
import Grpc.Health

open Lean Hydra.Controller

private structure Config where
  authority : String
  backend : String
  executable : Option System.FilePath := none
  database : Option System.FilePath := none
  postgres : Option Hydra.Sql.Postgres.ServiceTarget := none
  colocatedGateway : Option Bool := none
  invocationRanges : Option (Array JobsetRunRegistry.InvocationRange) := none
  admissionPolicy : Option JobsetRunRegistry.AdmissionPolicy := none
  deriving FromJson

private def usage := "usage: hydra-trigger-registry [--initialize] CONFIG [IPv4:PORT | [IPv6]:PORT] (default 127.0.0.1:50080)"

private def tool (configured : Option System.FilePath) (environment : String) : IO System.FilePath := do
  let some path ← configured.elim (do return (← IO.getEnv environment).map System.FilePath.mk)
      (pure ∘ some) | throw (IO.userError s!"supply the configured tool path or set {environment}")
  unless path.isAbsolute do throw (IO.userError "expected an absolute trigger registry client executable")
  return path

private def openRegistry (config : Config) (bootstrap : Bool) : IO (JobsetRunRegistry.Grpc.ByteRegistry × ByteArray) := do
  if bootstrap && config.admissionPolicy.isNone then
    throw (IO.userError "--initialize requires an admission policy")
  let policy := config.admissionPolicy
  if policy.isSome && config.invocationRanges.isNone then
    throw (IO.userError "admissionPolicy requires invocationRanges")
  let assignment ← config.invocationRanges.mapM fun ranges => do
    if config.colocatedGateway.getD false then
      throw (IO.userError "invocation ranges require a standalone trigger registry")
    let allocation ← IO.ofExcept (JobsetRunRegistry.Allocation.reserve config.authority ranges)
    match policy with
    | some p => IO.ofExcept (JobsetRunRegistry.Assignment.qualified allocation p)
    | none => pure ⟨allocation, none⟩
  let authority := match assignment with
    | some a => if policy.isSome then a.binding else config.authority.toUTF8
    | none => config.authority.toUTF8
  match config.backend, config.database, config.postgres with
  | "sqlite", some database, none =>
    unless database.isAbsolute do throw (IO.userError "expected an absolute SQLite trigger registry path")
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_SQLITE"
    if config.colocatedGateway.getD false then
      let history ← JobsetRunRegistry.ColocatedSQLite.openRegistry executable database config.authority
      return (history.registry, history.authority)
    let registry ← match assignment with
      | none => SQLiteJobsetRunRegistry.openRegistry executable database
      | some assigned =>
        if policy.isSome && !bootstrap then SQLiteJobsetRunRegistry.recoverAssigned executable database assigned
        else SQLiteJobsetRunRegistry.openAssigned executable database assigned
    return (registry, authority)
  | "postgres", none, some target =>
    if config.colocatedGateway.getD false then throw (IO.userError "the colocated gateway binding requires SQLite")
    let executable ← tool config.executable "HYDRA_TRIGGER_REGISTRY_PSQL"
    let execute := (target.connection executable).transaction
    let registry ← match assignment with
      | none => PostgresJobsetRunRegistry.openWith execute
      | some assigned =>
        if policy.isSome && !bootstrap then PostgresJobsetRunRegistry.recoverAssigned execute assigned
        else PostgresJobsetRunRegistry.openAssigned execute assigned
    return (registry, authority)
  | _, _, _ => throw (IO.userError "expected a SQLite database or one explicit PostgreSQL service")

private def serve (file bind : String) (bootstrap := false) : IO Unit := do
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
  let config : Config ← Hydra.Cli.readJsonWith file fun json => Hydra.Config.decodeObj json fun fields =>
    -- A misspelled or null assignment must not silently start an unbounded allocator.
    let unknownFields := fields.foldl (init := .ok ()) fun acc field _ =>
      if #["authority", "backend", "executable", "database", "postgres", "colocatedGateway",
          "invocationRanges", "admissionPolicy"].contains field then acc
      else acc *> .fail s!"unknown trigger registry setting {field}"
    -- Default only an omitted key. An explicit null still fails String decoding.
    let configCheck := (Hydra.Config.fieldD fields "backend" "sqlite").andThen fun backend =>
      Hydra.Config.Validate.ofExcept (fromJson? (α := Config)
        (.obj (fields.insertIfNew "backend" (toJson backend))))
    (unknownFields *> configCheck).andThen fun parsed =>
      let policyCheck := match fields.get? "admissionPolicy" with
        | none => .ok ()
        | some policy =>
          if parsed.admissionPolicy.isNone then .fail "expected a registration admission policy"
          else match policy.getObj? with
            | .error err => .fail err
            | .ok pFields => pFields.foldl (init := .ok ()) fun acc field _ =>
              if #["ledger", "quota"].contains field then acc
              else acc *> .fail s!"unknown trigger admission policy setting {field}"
      let rangesCheck := Hydra.Config.Validate.guard
        (!fields.contains "invocationRanges" || parsed.invocationRanges.isSome)
        "expected a nonempty invocationRanges array"
      policyCheck *> rangesCheck *> .ok parsed
  unless !config.authority.trimAscii.isEmpty && config.authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  if config.colocatedGateway.getD false && !JobsetRunRegistry.ColocatedSQLite.localAddress host then
    throw (IO.userError "a colocated gateway trigger listener requires a loopback bind address")
  -- The scope filter and the protected assignment come from one policy.
  let (config, owners) ← match config.admissionPolicy, config.invocationRanges with
    | some policy, some ranges => do
      let quota ← IO.ofExcept policy.quota.getObj?
      let owners ← IO.ofExcept <| (quota.get? "scopeOwners").mapM
        (JobsetRunRegistry.ScopeOwners.check config.authority ranges)
      let policy := { policy with quota := JobsetRunRegistry.ScopeOwners.bind owners policy.quota }
      pure ({ config with admissionPolicy := some policy }, owners)
    | _, _ => pure (config, none)
  let (registry, authority) ← openRegistry config bootstrap
  let registry := owners.elim registry fun plan => JobsetRunRegistry.Grpc.restrictScopes plan.allows registry
  if bootstrap then return
  let listener := JobsetRunRegistry.Grpc.register (Grpc.Health.register Grpc.Server.empty)
    authority registry
  JobsetRunRegistry.Grpc.serveH2c listener { host, port := port.toUInt16 }

private def parseArgs : List String → Except String (String × String × Bool)
  | ["--initialize", config] => .ok (config, "127.0.0.1:50080", true)
  | [config] => .ok (config, "127.0.0.1:50080", false)
  | [config, bind] => .ok (config, bind, false)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun (config, bind, bootstrap) =>
    serve config bind bootstrap
