module

import HydraCompletionPostgres.Promotion
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionRouting.Provider
import HydraCompletionSql.RouteObservation
import HydraFoundation.Cli
import HydraSqlSQLite.Client
import Std.Async.Signal
import Std.Async.Timer

open Lean (FromJson toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion (Plan backend fencedBackend provision release validFenceEvidence)
open Hydra.Completion.PromotionRoute.Postgres (isPromotableView)
open Hydra.Agent.RecoveryPostgres.Routing (Provider ExternalConfig)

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

private inductive PromoteMode where
  | provision
  | promote
  | promoteFenced
  deriving DecidableEq

private structure CliArgs where
  psql : String
  sqlite : String
  mode : PromoteMode
  database : Option String
  configPath : String
  fenceEvidence : Option String
  watch : Bool
  intervalMs : Option Nat

private def arguments :=
  "(provision | promote | --promote-fenced) [--fence-evidence EVID] [--watch] [--interval MS] [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments
private def fullUsage := "usage: hydra-postgres-promote PSQL SQLITE " ++ arguments

private def parseInterval (text : String) : Except String Nat :=
  match text.toNat? with
  | some n =>
    if 0 < n && n < UInt32.size then .ok n
    else .error "expected a positive uint32 --interval value in milliseconds"
  | none => .error "invalid --interval value"

private partial def parseFlagsAndPos (psql sqlite : String) (mode : PromoteMode)
    (fenceEvidence : Option String) (watch : Bool) (intervalMs : Option Nat)
    (positionals : List String) : List String → Except String CliArgs
  | "--fence-evidence" :: ev :: rest =>
    parseFlagsAndPos psql sqlite mode (some ev) watch intervalMs positionals rest
  | "--watch" :: rest =>
    parseFlagsAndPos psql sqlite mode fenceEvidence true intervalMs positionals rest
  | "--interval" :: msStr :: rest => do
    let ms ← parseInterval msStr
    parseFlagsAndPos psql sqlite mode fenceEvidence watch (some ms) positionals rest
  | tok :: rest =>
    if tok.startsWith "--" then Hydra.Cli.failUsage usage
    else parseFlagsAndPos psql sqlite mode fenceEvidence watch intervalMs (positionals ++ [tok]) rest
  | [] =>
    match positionals with
    | [configPath] => .ok ⟨psql, sqlite, mode, none, configPath, fenceEvidence, watch, intervalMs⟩
    | [database, configPath] => .ok ⟨psql, sqlite, mode, some database, configPath, fenceEvidence, watch, intervalMs⟩
    | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String CliArgs
  | psql :: sqlite :: "provision" :: rest =>
    parseFlagsAndPos psql sqlite .provision none false none [] rest
  | psql :: sqlite :: "promote" :: rest =>
    parseFlagsAndPos psql sqlite .promote none false none [] rest
  | psql :: sqlite :: "--promote-fenced" :: rest =>
    parseFlagsAndPos psql sqlite .promoteFenced none false none [] rest
  | _ => Hydra.Cli.failUsage usage

private def runPromotionOnce (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (mode : PromoteMode) (fenceEvidence? : Option String) : IO Bool := do
  let request := plan.request
  let promBackend ← match mode with
    | .promote => pure (backend plan)
    | .promoteFenced =>
      let some ev := fenceEvidence?
        | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
      unless validFenceEvidence ev do
        throw (IO.userError "invalid or non-termination fence evidence for --promote-fenced")
      pure (fencedBackend plan ev)
    | .provision => throw (IO.userError "unexpected provision mode")
  match ← run store.routes promBackend request with
  | .published receipt =>
    match ← store.releaseIfCurrent receipt (release plan) with
    | some true => pure ()
    | some false =>
      throw (IO.userError "route receipt committed but PostgreSQL admission awaits exact recovery")
    | none =>
      IO.eprintln "hydra-postgres-promote: historical route receipt is no longer active; skipped PostgreSQL admission release"
    IO.println (toJson receipt).compress
    return true
  | other =>
    IO.eprintln s!"PostgreSQL promotion unobserved: {repr other}"
    return false

open Std.Async in
private def watchPromotion (interval : Nat) (attempt : IO Bool) : IO UInt32 := do
  unless 0 < interval && interval < UInt32.size do
    throw (IO.userError "expected a positive uint32 watch interval")
  let terminate ← Signal.Waiter.mk .sigterm false
  let interrupt ← Signal.Waiter.mk .sigint false
  let stop : Array (Selectable Bool) := #[
    .case terminate.selector fun () => pure true,
    .case interrupt.selector fun () => pure true]
  try
    discard terminate.wait
    discard interrupt.wait
    if ← IO.checkCanceled then return 1
    (do
      let mut done := false
      let mut stopped := false
      while !done && !stopped do
        if (← Selectable.tryOne stop).isSome then
          stopped := true
          break
        try
          done ← attempt
        catch cause =>
          IO.eprintln s!"hydra-postgres-promote: watch pass deferred: {cause}"
        if done then break
        if (← Selectable.tryOne stop).isSome then
          stopped := true
          break
        let delay ← Selector.sleep (.ofNat interval)
        stopped ← Selectable.one (stop.push (.case delay fun () => pure false))
      return if done then 0 else 1
      : Async UInt32).block
  finally
    terminate.stop
    interrupt.stop

private def execute (cli : CliArgs) : IO UInt32 := do
  let config : Config ← Hydra.Cli.readJsonFile cli.configPath "invalid PostgreSQL promotion plan"
  let fenceEvidence? := cli.fenceEvidence <|> config.fenceEvidence
  if cli.mode == .promoteFenced then
    let some ev := fenceEvidence?
      | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
    unless validFenceEvidence ev do
      throw (IO.userError "invalid or non-termination fence evidence for --promote-fenced")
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
  match cli.mode with
  | .provision =>
    if cli.watch then
      throw (IO.userError "--watch is only supported with promote or --promote-fenced")
    if (← store.observe request.scope) = .unknown then
      unless ← provision plan do
        throw (IO.userError "could not initialize the original PostgreSQL gate")
    match ← store.provision request.scope request.expected request.watermark with
    | .created | .existing => return 0
    | other => throw (IO.userError s!"route provision failed: {repr other}")
  | .promote | .promoteFenced =>
    if cli.watch then
      let interval := cli.intervalMs.getD (config.intervalMs.getD 1000)
      watchPromotion interval do
        let view ← store.observe request.scope
        unless isPromotableView view do
          IO.eprintln s!"hydra-postgres-promote: waiting (route view={repr view})"
          return false
        runPromotionOnce store plan cli.mode fenceEvidence?
    else
      if ← runPromotionOnce store plan cli.mode fenceEvidence? then
        return 0
      else
        Hydra.Cli.exitError "PostgreSQL promotion unobserved"

public def main : List String → IO UInt32 :=
  Hydra.Cli.run (Hydra.Cli.parseWrappedHelp fullUsage usage parseArgs) fun cli =>
    try execute cli
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool
