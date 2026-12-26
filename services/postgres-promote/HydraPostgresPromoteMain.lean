module

import HydraCompletionPostgres.Promotion
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionRouting.Provider
import HydraCompletionSql.RouteObservation
import HydraFoundation.Cli
import HydraSqlSQLite.Client

open Lean (FromJson Json fromJson? toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion
  (Plan backend fencedBackend lsn? provision release validFenceEvidence walTailComplete)
open Hydra.Completion.PromotionRoute.Postgres (isPromotableView)
open Hydra.Agent.RecoveryPostgres.Routing (Provider ExternalConfig discoverPromotionRequest?)

private structure Config where
  request : Request
  old : String
  candidate : String
  systemId : Nat
  sourceTimeline : Nat
  routeAuthority : Option ExternalConfig := none
  fenceEvidence : Option String := none
  fenceCommand : Option String := none
  intervalMs : Option Nat := none
  deriving FromJson

private inductive PromoteMode where
  | provision
  | promote
  | promoteFenced
  deriving DecidableEq

private structure FlagState where
  fenceEvidence : Option String := none
  fenceCommand : Option String := none
  autoPromote : Bool := false
  watch : Bool := false
  intervalMs : Option Nat := none

private structure CliArgs where
  psql : String
  sqlite : String
  mode : PromoteMode
  database : Option String
  configPath : String
  flags : FlagState

private def arguments :=
  "(provision | promote | --promote-fenced) [--fence-evidence EVID] [--fence-command CMD] [--auto-promote] [--watch] [--interval MS] [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments
private def fullUsage := "usage: hydra-postgres-promote PSQL SQLITE " ++ arguments

private def parseInterval (text : String) : Except String Nat :=
  match text.toNat? with
  | some n =>
    if 0 < n && n < UInt32.size then .ok n
    else .error "expected a positive uint32 --interval value in milliseconds"
  | none => .error "invalid --interval value"

private partial def parseFlagsAndPos (psql sqlite : String) (mode : PromoteMode)
    (flags : FlagState) (positionals : List String) : List String → Except String CliArgs
  | "--fence-evidence" :: ev :: rest =>
    if flags.fenceEvidence.isSome then .error "duplicate --fence-evidence"
    else parseFlagsAndPos psql sqlite mode { flags with fenceEvidence := some ev } positionals rest
  | "--fence-command" :: cmd :: rest =>
    if flags.fenceCommand.isSome then .error "duplicate --fence-command"
    else parseFlagsAndPos psql sqlite mode { flags with fenceCommand := some cmd } positionals rest
  | "--auto-promote" :: rest =>
    parseFlagsAndPos psql sqlite mode { flags with autoPromote := true } positionals rest
  | "--watch" :: rest =>
    parseFlagsAndPos psql sqlite mode { flags with watch := true } positionals rest
  | "--interval" :: msStr :: rest => do
    if flags.intervalMs.isSome then .error "duplicate --interval"
    else
      let ms ← parseInterval msStr
      parseFlagsAndPos psql sqlite mode { flags with intervalMs := some ms } positionals rest
  | tok :: rest =>
    if tok.startsWith "--" then Hydra.Cli.failUsage usage
    else parseFlagsAndPos psql sqlite mode flags (positionals ++ [tok]) rest
  | [] =>
    match positionals with
    | [configPath] => .ok ⟨psql, sqlite, mode, none, configPath, flags⟩
    | [database, configPath] => .ok ⟨psql, sqlite, mode, some database, configPath, flags⟩
    | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String CliArgs
  | psql :: sqlite :: "provision" :: rest =>
    parseFlagsAndPos psql sqlite .provision {} [] rest
  | psql :: sqlite :: "promote" :: rest =>
    parseFlagsAndPos psql sqlite .promote {} [] rest
  | psql :: sqlite :: "--promote-fenced" :: rest =>
    parseFlagsAndPos psql sqlite .promoteFenced {} [] rest
  | _ => Hydra.Cli.failUsage usage

private structure WalTailStatus where
  systemId : String
  inRecovery : Bool
  paused : Bool
  replay : Option String
  receive : Option String
  deriving FromJson

private def observeWalTail (plan : Plan) : IO WalTailStatus := do
  let sql :=
    "SELECT json_build_object(" ++
    "'systemId', (SELECT system_identifier::text FROM pg_catalog.pg_control_system()), " ++
    "'inRecovery', pg_catalog.pg_is_in_recovery(), " ++
    "'paused', CASE WHEN pg_catalog.pg_is_in_recovery() THEN pg_catalog.pg_is_wal_replay_paused() ELSE false END, " ++
    "'replay', pg_catalog.pg_last_wal_replay_lsn()::text, " ++
    "'receive', pg_catalog.pg_last_wal_receive_lsn()::text)"
  let result ← plan.candidate.batch #[sql]
  match Json.parse result >>= fromJson? with
  | .ok status => return status
  | .error _ => throw (IO.userError "invalid PostgreSQL WAL tail observation")

private def requireCaughtUpStandby (plan : Plan) (allowPromoted : Bool) : IO Bool := do
  let status ← observeWalTail plan
  unless status.systemId == toString plan.systemId do
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion due to system identifier mismatch ({status.systemId} != {plan.systemId})"
    return false
  if !status.inRecovery then
    if allowPromoted then return true
    IO.eprintln "hydra-postgres-promote: refusing auto-promotion because candidate is not in recovery"
    return false
  let replayOpt := status.replay >>= lsn?
  let receiveOpt := status.receive >>= lsn?
  unless walTailComplete status.inRecovery status.paused replayOpt receiveOpt do
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion (paused={status.paused}, replay={status.replay.getD "null"}, receive={status.receive.getD "null"})"
    return false
  return true

private def runFenceCommand (cmd : String) : IO String := do
  let trimmed := cmd.trimAscii.toString
  if trimmed.isEmpty || trimmed.contains '\x00' then
    throw (IO.userError "invalid empty or malformed --fence-command")
  let output ← IO.Process.output { cmd := "/bin/sh", args := #["-c", trimmed] }
  if output.exitCode != 0 then
    let detail := output.stderr.trimAscii.toString
    throw (IO.userError (s!"fence command failed with exit code {output.exitCode}" ++
      (if detail.isEmpty then "" else s!": {detail}")))
  let evidence := output.stdout.trimAscii.toString
  unless validFenceEvidence evidence do
    throw (IO.userError "fence command returned invalid or non-termination fence evidence")
  return evidence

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

private def runAutoPromotionOnce (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (fenceCmd : String) : IO Bool := do
  let view ← store.observe plan.request.scope
  let some dynamicReq := discoverPromotionRequest? plan.request.scope plan.request.candidate.writer view
    | do
      IO.eprintln s!"hydra-postgres-promote: waiting (route view={repr view})"
      return false
  let isPending := match view with | .pending _ => true | _ => false
  if isPending && dynamicReq.candidate.writer != plan.request.candidate.writer then
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion for pending route targeting {dynamicReq.candidate.writer} (configured {plan.request.candidate.writer})"
    return false
  let effectivePlan := { plan with request := dynamicReq }
  unless ← requireCaughtUpStandby effectivePlan isPending do
    return false
  let ev ← runFenceCommand fenceCmd
  runPromotionOnce store effectivePlan .promoteFenced (some ev)

private def watchPromotion (interval : Nat) (attempt : IO Bool) : IO UInt32 := do
  let done ← Hydra.Cli.pollWithSignals interval attempt
    (fun cause => IO.eprintln s!"hydra-postgres-promote: watch pass deferred: {cause}")
    "expected a positive uint32 watch interval"
  return if done then 0 else 1

private def execute (cli : CliArgs) : IO UInt32 := do
  let config : Config ← Hydra.Cli.readJsonFile cli.configPath "invalid PostgreSQL promotion plan"
  let fenceEvidence? := cli.flags.fenceEvidence <|> config.fenceEvidence
  let fenceCommand? := cli.flags.fenceCommand <|> config.fenceCommand
  if cli.flags.autoPromote then
    if cli.mode == .provision then
      throw (IO.userError "--auto-promote is only supported with promote or --promote-fenced")
    if cli.flags.fenceEvidence.isSome then
      throw (IO.userError "--auto-promote cannot be combined with --fence-evidence")
    let some cmd := fenceCommand?
      | throw (IO.userError "--auto-promote requires --fence-command or config.fenceCommand")
    if cmd.trimAscii.toString.isEmpty then
      throw (IO.userError "--auto-promote requires a non-empty --fence-command")
  else if cli.mode == .promoteFenced then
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
    if cli.flags.watch then
      throw (IO.userError "--watch is only supported with promote or --promote-fenced")
    if (← store.observe request.scope) = .unknown then
      unless ← provision plan do
        throw (IO.userError "could not initialize the original PostgreSQL gate")
    match ← store.provision request.scope request.expected request.watermark with
    | .created | .existing => return 0
    | other => throw (IO.userError s!"route provision failed: {repr other}")
  | .promote | .promoteFenced =>
    let attempt : IO Bool :=
      if cli.flags.autoPromote then
        match fenceCommand? with
        | some cmd => runAutoPromotionOnce store plan cmd
        | none => throw (IO.userError "--auto-promote requires --fence-command")
      else
        runPromotionOnce store plan cli.mode fenceEvidence?
    if cli.flags.watch then
      let interval := cli.flags.intervalMs.getD (config.intervalMs.getD 1000)
      watchPromotion interval do
        if cli.flags.autoPromote then
          attempt
        else
          let view ← store.observe request.scope
          unless isPromotableView view do
            IO.eprintln s!"hydra-postgres-promote: waiting (route view={repr view})"
            return false
          attempt
    else
      if ← attempt then
        return 0
      else
        Hydra.Cli.exitError "PostgreSQL promotion unobserved"

public def main : List String → IO UInt32 :=
  Hydra.Cli.run (Hydra.Cli.parseWrappedHelp fullUsage usage parseArgs) fun cli =>
    try execute cli
    finally
      try Hydra.Sql.Postgres.closePool
      finally Hydra.Sql.SQLite.closePool
