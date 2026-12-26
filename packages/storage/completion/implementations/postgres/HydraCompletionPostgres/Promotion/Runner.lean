module

public import HydraCompletionPostgres.Promotion
public import HydraCompletionPostgres.PromotionRoute
public import HydraCompletionSql.RouteObservation
public import HydraFoundation.Cli

/-! Promotion execution, fence-command invocation, auto-promotion preflight,
and watch-loop helpers for `hydra-postgres-promote`. -/

@[expose] public section

namespace Hydra.Completion.Postgres.Promotion.Runner

open Lean (FromJson toJson)
open Hydra.Completion.Promotion (Request run)
open Hydra.Completion.Postgres.Promotion
  (FenceAttestation Plan backend fencedBackend preflightFencedStandby provision release)
open Hydra.Completion.PromotionRoute.Postgres (isPromotableView)

inductive PromoteMode where
  | provision
  | promote
  | promoteFenced
  deriving DecidableEq

structure FlagState where
  fenceEvidence : Option String := none
  fenceCommand : Option String := none
  autoPromote : Bool := false
  watch : Bool := false
  intervalMs : Option Nat := none

def validateFenceProgram (prog : String) : IO String := do
  let trimmed := prog.trimAscii.toString
  if trimmed.isEmpty || prog.contains '\x00' then
    throw (IO.userError "invalid empty or malformed --fence-command executable path")
  return trimmed

def runFenceProgram (prog : String) (plan : Plan) : IO (FenceAttestation plan) := do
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

def executePromotion (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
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

def runPromotionOnce (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (mode : PromoteMode) (fenceEvidence? : Option String) : IO Bool := do
  let promBackend ← match mode with
    | .promote => pure (backend plan)
    | .promoteFenced =>
      let some ev := fenceEvidence?
        | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
      pure (fencedBackend plan (← IO.ofExcept (FenceAttestation.parse plan ev)))
    | .provision => throw (IO.userError "unexpected provision mode")
  executePromotion store plan promBackend

def runAutoPromotionOnce
    (discover : String → String → Hydra.Completion.PromotionRoute.View → Option Request)
    (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan) (fenceProg : String) : IO Bool := do
  let view ← store.observe plan.request.scope
  let some dynamicReq := discover plan.request.scope plan.request.candidate.writer view
    | do
      IO.eprintln s!"hydra-postgres-promote: waiting (route view={repr view})"
      return false
  let isPending := match view with | .pending _ => true | _ => false
  if isPending && dynamicReq.candidate.writer != plan.request.candidate.writer then
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion for pending route targeting {dynamicReq.candidate.writer} (configured {plan.request.candidate.writer})"
    return false
  let effectivePlan := { plan with request := dynamicReq }
  match ← preflightFencedStandby effectivePlan isPending with
  | .error err =>
    IO.eprintln s!"hydra-postgres-promote: refusing auto-promotion ({err})"
    return false
  | .ok () => pure ()
  executePromotion store effectivePlan (fencedBackend effectivePlan (← runFenceProgram fenceProg effectivePlan))

def watchPromotion (interval : Nat) (attempt : IO Bool) : IO UInt32 := do
  let done ← Hydra.Cli.pollWithSignals interval attempt
    (fun cause => IO.eprintln s!"hydra-postgres-promote: watch pass deferred: {cause}")
    "expected a positive uint32 watch interval"
  return if done then 0 else 1

def runPlan
    (discover : String → String → Hydra.Completion.PromotionRoute.View → Option Request)
    (store : Hydra.Completion.PromotionRoute.Store) (plan : Plan)
    (mode : PromoteMode) (flags : FlagState) (configIntervalMs : Option Nat)
    (rawFenceEvidence : Option String) : IO UInt32 := do
  let fenceEvidence? := flags.fenceEvidence <|> rawFenceEvidence
  let fenceProg? ←
    if flags.autoPromote then
      if mode == .provision then
        throw (IO.userError "--auto-promote is only supported with promote or --promote-fenced")
      if fenceEvidence?.isSome then
        throw (IO.userError "--auto-promote cannot be combined with --fence-evidence or config.fenceEvidence")
      let some prog := flags.fenceCommand
        | throw (IO.userError "--auto-promote requires --fence-command PROG")
      some <$> validateFenceProgram prog
    else if mode == .promoteFenced then
      let some ev := fenceEvidence?
        | throw (IO.userError "fenced promotion requires explicit --fence-evidence or config.fenceEvidence")
      discard <| IO.ofExcept (FenceAttestation.parse plan ev)
      pure none
    else pure none
  let request := plan.request
  match mode with
  | .provision =>
    if flags.watch then
      throw (IO.userError "--watch is only supported with promote or --promote-fenced")
    if (← store.observe request.scope) = .unknown then
      unless ← provision plan do
        throw (IO.userError "could not initialize the original PostgreSQL gate")
    match ← store.provision request.scope request.expected request.watermark with
    | .created | .existing => return 0
    | other => throw (IO.userError s!"route provision failed: {repr other}")
  | .promote | .promoteFenced =>
    let attempt : IO Bool := match fenceProg? with
      | some prog => runAutoPromotionOnce discover store plan prog
      | none => runPromotionOnce store plan mode fenceEvidence?
    if flags.watch then
      let interval := flags.intervalMs.getD (configIntervalMs.getD 1000)
      watchPromotion interval do
        if flags.autoPromote then attempt
        else
          let view ← store.observe request.scope
          unless isPromotableView view do
            IO.eprintln s!"hydra-postgres-promote: waiting (route view={repr view})"
            return false
          attempt
    else
      if ← attempt then return 0
      else Hydra.Cli.exitError "PostgreSQL promotion unobserved"

end Hydra.Completion.Postgres.Promotion.Runner
