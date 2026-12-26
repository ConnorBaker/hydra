module

import HydraCompletionPostgres.Promotion.Runner
import HydraCompletionRouting.Provider
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraSqlSQLite.Client

/-! Thin CLI entrypoint for `hydra-postgres-promote`. -/

open Lean (FromJson)
open Hydra.Completion.Promotion (Request)
open Hydra.Completion.Postgres.Promotion (Plan)
open Hydra.Completion.Postgres.Promotion.Runner
open Hydra.Agent.RecoveryPostgres.Routing (Provider ExternalConfig discoverPromotionRequest?)

private structure Config where
  request : Request
  old : String
  candidate : String
  systemId : Nat
  sourceTimeline : Nat
  routeAuthority : Option ExternalConfig := none
  fenceEvidence : Option String := none
  intervalMs : Option Nat := none
  deriving FromJson

private structure CliArgs where
  psql : String
  sqlite : String
  mode : PromoteMode
  database : Option String
  configPath : String
  flags : FlagState

private def arguments :=
  "(provision | promote | --promote-fenced) [--fence-evidence ATTESTATION_JSON] [--fence-command PROG] [--auto-promote] [--watch] [--interval MS] [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments
private def fullUsage := "usage: hydra-postgres-promote PSQL SQLITE " ++ arguments

private def parseInterval (text : String) : Except String Nat :=
  match Cli.ParseableType.parse? (τ := UInt32) text with
  | some n => if 0 < n then .ok n.toNat else .error "expected a positive uint32 --interval value in milliseconds"
  | none =>
    match Hydra.ServiceCli.parseCanonicalNat? text with
    | some _ => .error "expected a positive uint32 --interval value in milliseconds"
    | none => .error "invalid --interval value"

private partial def parseFlagsAndPos (psql sqlite : String) (mode : PromoteMode)
    (flags : FlagState) (pos : List String) : List String → Except String CliArgs
  | "--fence-evidence" :: ev :: rest =>
    if flags.fenceEvidence.isSome then .error "duplicate --fence-evidence"
    else parseFlagsAndPos psql sqlite mode { flags with fenceEvidence := some ev } pos rest
  | "--fence-command" :: cmd :: rest =>
    if flags.fenceCommand.isSome then .error "duplicate --fence-command"
    else parseFlagsAndPos psql sqlite mode { flags with fenceCommand := some cmd } pos rest
  | "--auto-promote" :: rest =>
    if flags.autoPromote then .error "duplicate --auto-promote"
    else parseFlagsAndPos psql sqlite mode { flags with autoPromote := true } pos rest
  | "--watch" :: rest =>
    if flags.watch then .error "duplicate --watch"
    else parseFlagsAndPos psql sqlite mode { flags with watch := true } pos rest
  | "--interval" :: msStr :: rest => do
    if flags.intervalMs.isSome then .error "duplicate --interval"
    else parseFlagsAndPos psql sqlite mode { flags with intervalMs := some (← parseInterval msStr) } pos rest
  | tok :: rest =>
    if tok.startsWith "--" then Hydra.Cli.failUsage usage
    else parseFlagsAndPos psql sqlite mode flags (pos ++ [tok]) rest
  | [] => match pos with
    | [cfg] => .ok ⟨psql, sqlite, mode, none, cfg, flags⟩
    | [db, cfg] => .ok ⟨psql, sqlite, mode, some db, cfg, flags⟩
    | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String CliArgs
  | psql :: sqlite :: "provision" :: rest => parseFlagsAndPos psql sqlite .provision {} [] rest
  | psql :: sqlite :: "promote" :: rest => parseFlagsAndPos psql sqlite .promote {} [] rest
  | psql :: sqlite :: "--promote-fenced" :: rest => parseFlagsAndPos psql sqlite .promoteFenced {} [] rest
  | _ => Hydra.Cli.failUsage usage

private def execute (cli : CliArgs) : IO UInt32 := do
  let config : Config ← Hydra.Cli.readJsonFile cli.configPath "invalid PostgreSQL promotion plan"
  let plan : Plan := ⟨config.request, ⟨cli.psql, config.old⟩, ⟨cli.psql, config.candidate⟩,
    config.systemId, config.sourceTimeline⟩
  let provider ← match cli.database, config.routeAuthority with
    | some file, none =>
      let path := System.FilePath.mk file
      let abs ← if path.isAbsolute then pure path else do pure ((← IO.currentDir) / path)
      pure (Provider.sqlite cli.sqlite abs)
    | none, some authority =>
      unless authority.dataSystemId = config.systemId do
        throw (IO.userError "route provider and promotion plan identify different data clusters")
      authority.resolve cli.psql
    | _, _ => throw (IO.userError "provide either a SQLite route file or a PostgreSQL routeAuthority")
  runPlan discoverPromotionRequest? (← provider.openStore) plan cli.mode cli.flags
    config.intervalMs config.fenceEvidence

public def main : List String → IO UInt32 :=
  Hydra.Cli.run (Hydra.Cli.parseWrappedHelp fullUsage usage parseArgs) fun cli =>
    try execute cli
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool
