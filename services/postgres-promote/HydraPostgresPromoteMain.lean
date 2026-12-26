module

import HydraCompletionPostgres.Promotion
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionRouting.Provider
import HydraCompletionSql.RouteObservation
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraSqlSQLite.Client

open Lean (FromJson toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion
  (FenceAttestation Plan backend fencedBackend preflightFencedStandby provision release)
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
  "(provision | promote | --promote-fenced) [--fence-evidence ATTESTATION_JSON] [--fence-command PROG] [--auto-promote] [--watch] [--interval MS] [ROUTE_DB] CONFIG_JSON"
private def usage := "usage: hydra-postgres-promote " ++ arguments
private def fullUsage := "usage: hydra-postgres-promote PSQL SQLITE " ++ arguments

private def parseInterval (text : String) : Except String Nat :=
  match Cli.ParseableType.parse? (τ := UInt32) text with
  | some n =>
    if 0 < n then .ok n.toNat
    else .error "expected a positive uint32 --interval value in milliseconds"
  | none =>
    match Hydra.ServiceCli.parseCanonicalNat? text with
    | some _ => .error "expected a positive uint32 --interval value in milliseconds"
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
    if flags.autoPromote then .error "duplicate --auto-promote"
    else parseFlagsAndPos psql sqlite mode { flags with autoPromote := true } positionals rest
  | "--watch" :: rest =>
    if flags.watch then .error "duplicate --watch"
    else parseFlagsAndPos psql sqlite mode { flags with watch := true } positionals rest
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

private def validateFenceProgram (prog : String) : IO String := do
  let trimmed := prog.trimAscii.toString
  if trimmed.isEmpty || prog.contains '\x00' then
    throw (IO.userError "invalid empty or malformed --fence-command executable path")
  return trimmed

private def runFenceProgram (prog : String) (plan : Plan) : IO (FenceAttestation plan) := do
  let output ← IO.Process.output {
    cmd := prog
    args := #[]
    env := #[
      ("HYDRA_FENCE_SYSTEM_ID", some (toString plan.systemId)),
      ("HYDRA_FENCE_SCOPE", some plan.request.scope),
      ("HYDRA_FENCE_OPERATION", some plan.request.operation),
      ("HYDRA_FENCE_EXPECTED_WRITER", some plan.request.expected.writer),
      ("HYDRA_FENCE_EXPECTED_EPOCH", some (toString plan.request.expected.epoch)),
      ("HYDRA_FENCE_CANDIDATE_WRITER", some plan.request.candidate.writer),
      ("HYDRA_FENCE_CANDIDATE_EPOCH", some (toString plan.request.candidate.epoch))
    ]
  }
  if output.exitCode != 0 then
    let detail := output.stderr.trimAscii.toString
    throw (IO.userError (s!"fence command failed with exit code {output.exitCode}" ++
      (if detail.isEmpty then "" else s!": {detail}")))
  match FenceAttestation.parse plan output.stdout with
  | .ok attestation => return attestation
  | .error err => throw (IO.userError s!"fence command returned invalid attestation: {err}")

private def executePromotion (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (promBackend : Hydra.Completion.Promotion.Backend) : IO Bool := do
  match ← run store.routes promBackend plan.request with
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

private def runPromotionOnce (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (mode : PromoteMode) (fenceEvidence? : Option String) : IO Bool := do
  let promBackend ← match mode with
    | .promote => pure (backend plan)
    | .promoteFenced =>
      let some ev := fenceEvidence?
        | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
      let attestation ← IO.ofExcept (FenceAttestation.parse plan ev)
      pure (fencedBackend plan attestation)
    | .provision => throw (IO.userError "unexpected provision mode")
  executePromotion store plan promBackend

private def runAutoPromotionOnce (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (fenceProg : String) : IO Bool := do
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
  -- Verify standby lineage, gate, timeline, WAL tail, and watermark BEFORE fencing.
  match ← preflightFencedStandby effectivePlan isPending with
  | .error err =>
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion ({err})"
    return false
  | .ok () => pure ()
  let attestation ← runFenceProgram fenceProg effectivePlan
  executePromotion store effectivePlan (fencedBackend effectivePlan attestation)

private def watchPromotion (interval : Nat) (attempt : IO Bool) : IO UInt32 := do
  let done ← Hydra.Cli.pollWithSignals interval attempt
    (fun cause => IO.eprintln s!"hydra-postgres-promote: watch pass deferred: {cause}")
    "expected a positive uint32 watch interval"
  return if done then 0 else 1

private def execute (cli : CliArgs) : IO UInt32 := do
  let config : Config ← Hydra.Cli.readJsonFile cli.configPath "invalid PostgreSQL promotion plan"
  let fenceEvidence? := cli.flags.fenceEvidence <|> config.fenceEvidence
  let plan : Plan := {
    request := config.request
    old := ⟨cli.psql, config.old⟩
    candidate := ⟨cli.psql, config.candidate⟩
    systemId := config.systemId
    sourceTimeline := config.sourceTimeline
  }
  let fenceProg? ←
    if cli.flags.autoPromote then
      if cli.mode == .provision then
        throw (IO.userError "--auto-promote is only supported with promote or --promote-fenced")
      if fenceEvidence?.isSome then
        throw (IO.userError "--auto-promote cannot be combined with --fence-evidence or config.fenceEvidence")
      let some prog := cli.flags.fenceCommand
        | throw (IO.userError "--auto-promote requires --fence-command PROG")
      some <$> validateFenceProgram prog
    else if cli.mode == .promoteFenced then
      let some ev := fenceEvidence?
        | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
      discard <| IO.ofExcept (FenceAttestation.parse plan ev)
      pure none
    else
      pure none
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
      match fenceProg? with
      | some prog => runAutoPromotionOnce store plan prog
      | none => runPromotionOnce store plan cli.mode fenceEvidence?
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
