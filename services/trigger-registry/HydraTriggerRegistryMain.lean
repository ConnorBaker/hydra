module

import Grpc.Health
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistrySQLite.JobsetRunRegistry
import HydraSqlPostgres.Service
import HydraSqlSQLite.Client

open Lean Hydra.Controller

private structure Config where
  authority : String
  backend : String := "sqlite"
  executable : Option System.FilePath := none
  database : Option System.FilePath := none
  postgres : Option Hydra.Sql.Postgres.ServiceTarget := none
  colocatedGateway : Option Bool := none
  invocationRanges : Option (Array JobsetRunRegistry.InvocationRange) := none
  admissionPolicy : Option JobsetRunRegistry.AdmissionPolicy := none
  deriving FromJson

private def usage := "usage: hydra-trigger-registry [--initialize] CONFIG [IPv4:PORT | [IPv6]:PORT] (default 127.0.0.1:50080)"

private def resolveTool (configured : Option System.FilePath) (env : String) : IO System.FilePath := do
  let some path ← configured.elim (do return (← IO.getEnv env).map System.FilePath.mk) (pure ∘ some)
    | throw (IO.userError s!"supply the configured tool path or set {env}")
  unless path.isAbsolute do throw (IO.userError "expected an absolute trigger registry client executable")
  return path

private def openRegistry (c : Config) (bootstrap : Bool) : IO (JobsetRunRegistry.Grpc.ByteRegistry × ByteArray) := do
  if bootstrap && c.admissionPolicy.isNone then throw (IO.userError "--initialize requires an admission policy")
  if c.admissionPolicy.isSome && c.invocationRanges.isNone then throw (IO.userError "admissionPolicy requires invocationRanges")
  let assignment ← c.invocationRanges.mapM fun ranges => do
    if c.colocatedGateway.getD false then throw (IO.userError "invocation ranges require a standalone trigger registry")
    let alloc ← IO.ofExcept (JobsetRunRegistry.Allocation.reserve c.authority ranges)
    c.admissionPolicy.elim (pure ⟨alloc, none⟩) (fun p => IO.ofExcept (JobsetRunRegistry.Assignment.qualified alloc p))
  let authority := match assignment with | some a => if c.admissionPolicy.isSome then a.binding else c.authority.toUTF8 | none => c.authority.toUTF8
  let select (plain : IO JobsetRunRegistry.Grpc.ByteRegistry) (recover openAssigned : JobsetRunRegistry.Assignment → IO JobsetRunRegistry.Grpc.ByteRegistry) :=
    match assignment with | none => plain | some a => if c.admissionPolicy.isSome && !bootstrap then recover a else openAssigned a
  match c.backend, c.database, c.postgres with
  | "sqlite", some db, none =>
    unless db.isAbsolute do throw (IO.userError "expected an absolute SQLite trigger registry path")
    let exe ← resolveTool c.executable "HYDRA_TRIGGER_REGISTRY_SQLITE"
    if c.colocatedGateway.getD false then
      let h ← JobsetRunRegistry.ColocatedSQLite.openRegistry exe db c.authority; return (h.registry, h.authority)
    return (← select (SQLiteJobsetRunRegistry.openRegistry exe db) (SQLiteJobsetRunRegistry.recoverAssigned exe db) (SQLiteJobsetRunRegistry.openAssigned exe db), authority)
  | "postgres", none, some target =>
    if c.colocatedGateway.getD false then throw (IO.userError "the colocated gateway binding requires SQLite")
    let tx := (target.connection (← resolveTool c.executable "HYDRA_TRIGGER_REGISTRY_PSQL")).transaction
    return (← select (PostgresJobsetRunRegistry.openWith tx) (PostgresJobsetRunRegistry.recoverAssigned tx) (PostgresJobsetRunRegistry.openAssigned tx), authority)
  | _, _, _ => throw (IO.userError "expected a SQLite database or one explicit PostgreSQL service")

private def serve (file bind : String) (bootstrap := false) : IO Unit := do
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) bind | throw (IO.userError usage)
  let validHost := if bind.startsWith "[" then (Std.Net.IPv6Addr.ofString ep.host).isSome else (Std.Net.IPv4Addr.ofString ep.host).isSome
  unless validHost do throw (IO.userError usage)
  let config : Config ← Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeStrictObj json #["authority", "backend", "executable", "database", "postgres", "colocatedGateway", "invocationRanges", "admissionPolicy"]
      (formatKey := fun f => s!"unknown trigger registry setting {f}") fun fields =>
        ((Hydra.Config.fieldD fields "backend" "sqlite").andThen fun b =>
          Hydra.Config.Validate.ofExcept (fromJson? (α := Config) (.obj (fields.insertIfNew "backend" (toJson b))))).andThen fun parsed =>
          let policyCheck := match fields.get? "admissionPolicy" with
            | none => .ok ()
            | some policy => if parsed.admissionPolicy.isNone then .fail "expected a registration admission policy"
              else Hydra.Config.onlyFieldsJson policy #["ledger", "quota"] (fun f => s!"unknown trigger admission policy setting {f}") *> .ok ()
          policyCheck *> Hydra.Config.Validate.guard (!fields.contains "invocationRanges" || parsed.invocationRanges.isSome) "expected a nonempty invocationRanges array" *> .ok parsed
  unless !config.authority.trimAscii.isEmpty && config.authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  if config.colocatedGateway.getD false && !JobsetRunRegistry.ColocatedSQLite.localAddress ep.host then
    throw (IO.userError "a colocated gateway trigger listener requires a loopback bind address")
  let (config, owners) ← match config.admissionPolicy, config.invocationRanges with
    | some policy, some ranges => do
      let owners ← IO.ofExcept <| ((← IO.ofExcept policy.quota.getObj?).get? "scopeOwners").mapM (JobsetRunRegistry.ScopeOwners.check config.authority ranges)
      pure ({ config with admissionPolicy := some { policy with quota := JobsetRunRegistry.ScopeOwners.bind owners policy.quota } }, owners)
    | _, _ => pure (config, none)
  let (registry, authority) ← openRegistry config bootstrap
  if bootstrap then return
  JobsetRunRegistry.Grpc.serveH2c (JobsetRunRegistry.Grpc.register (Grpc.Health.register Grpc.Server.empty) authority
    (owners.elim registry fun plan => JobsetRunRegistry.Grpc.restrictScopes plan.allows registry)) { host := ep.host, port := ep.port.val }

private def parseArgs : List String → Except String (String × String × Bool)
  | ["--initialize", cfg] => .ok (cfg, "127.0.0.1:50080", true)
  | [cfg] => .ok (cfg, "127.0.0.1:50080", false)
  | [cfg, bind] => .ok (cfg, bind, false)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun (cfg, bind, boot) =>
    try serve cfg bind boot finally try Hydra.Sql.Postgres.closePool finally Hydra.Sql.SQLite.closePool
