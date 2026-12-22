module

import HydraCompletionPostgres.Promotion
import HydraCompletionRouting.Provider
import HydraCompletionSql.RouteObservation
import HydraFoundation.Cli
import HydraSqlSQLite.Client

open Lean (FromJson toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion (Plan backend provision release)
open Hydra.Agent.RecoveryPostgres.Routing (Provider ExternalConfig)

private structure Config where
  request : Request
  old : String
  candidate : String
  systemId : Nat
  sourceTimeline : Nat
  routeAuthority : Option ExternalConfig := none
  deriving FromJson

private structure CliArgs where
  psql : String
  sqlite : String
  command : String
  database : Option String
  configPath : String

private def arguments := "provision|promote [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments
private def fullUsage := "usage: hydra-postgres-promote PSQL SQLITE " ++ arguments

private def parseArgs : List String → Except String CliArgs
  | [psql, sqlite, command, database, configPath] => do
    let command ← Hydra.Cli.requireOneOf usage #["provision", "promote"] command
    return ⟨psql, sqlite, command, some database, configPath⟩
  | [psql, sqlite, command, configPath] => do
    let command ← Hydra.Cli.requireOneOf usage #["provision", "promote"] command
    return ⟨psql, sqlite, command, none, configPath⟩
  | _ => Hydra.Cli.failUsage usage

private def execute (cli : CliArgs) : IO UInt32 := do
  let config : Config ← Hydra.Cli.readJsonFile cli.configPath "invalid PostgreSQL promotion plan"
  let plan : Plan := {
    request := config.request
    old := ⟨cli.psql, config.old⟩
    candidate := ⟨cli.psql, config.candidate⟩
    systemId := config.systemId
    sourceTimeline := config.sourceTimeline
  }
  let provider ← match cli.database, config.routeAuthority with
    | some file, none => do
      let path := System.FilePath.mk file
      let path ← if path.isAbsolute then pure path else do pure ((← IO.currentDir) / path)
      pure (Provider.sqlite cli.sqlite path)
    | none, some authority => do
      unless authority.dataSystemId = config.systemId do
        throw (IO.userError "route provider and promotion plan identify different data clusters")
      authority.resolve cli.psql
    | _, _ => throw (IO.userError "provide either a SQLite route file or a PostgreSQL routeAuthority")
  let store ← provider.openStore
  let request := plan.request
  match cli.command with
  | "provision" =>
    if (← store.observe request.scope) = .unknown then
      unless ← provision plan do
        throw (IO.userError "could not initialize the original PostgreSQL gate")
    match ← store.provision request.scope request.expected request.watermark with
    | .created | .existing => return 0
    | other => throw (IO.userError s!"route provision failed: {repr other}")
  | "promote" =>
    match ← run store.routes (backend plan) request with
    | .published receipt =>
      match ← store.releaseIfCurrent receipt (release plan) with
      | some true => pure ()
      | some false =>
        throw (IO.userError "route receipt committed but PostgreSQL admission awaits exact recovery")
      | none =>
        -- Historical receipt whose candidate or cutoff is no longer active;
        -- return the verified receipt without attempting admission release.
        IO.eprintln "hydra-postgres-promote: historical route receipt is no longer active; skipped PostgreSQL admission release"
      IO.println (toJson receipt).compress
      return 0
    | other => Hydra.Cli.exitError s!"PostgreSQL promotion unobserved: {repr other}"
  | _ => throw (IO.userError "expected provision or promote")

public def main : List String → IO UInt32 :=
  Hydra.Cli.run (Hydra.Cli.parseWrappedHelp fullUsage usage parseArgs) fun cli =>
    try execute cli
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool
