module

import HydraElasticitySchedulerPostgres.GroupFleet.Command
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli

/-! Thin CLI entrypoint for `hydra-scheduler-postgres`. -/

open Hydra.Controller.SchedulerPostgresHost.GroupFleet

private def usage :=
  "usage: hydra-scheduler-postgres (reconcile | execute-realizations | visit-managed-warm) CONFIG --once | " ++
  "schedule-managed-warm-group CONFIG [--once] | schedule-managed-warm-shared-group CONFIG [--once] | " ++
  "inspect-assignment-managed-warm-group CONFIG TRIGGER_ID [--single-selection] | " ++
  "replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] [--require-replacement] | " ++
  "replan-quiesced-managed-warm-group CONFIG TRIGGER_ID CLAIMANT FALLBACK_CLAIMANT | " ++
  "replan-lost-managed-warm-group CONFIG TRIGGER_ID CLAIMANT VANISHED_ACTOR [FALLBACK_CLAIMANT] [--host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW] | " ++
  "schedule-managed-warm CONFIG [--once] | refresh-managed-warm CONFIG REVISION INSTANCE | " ++
  "advertise-managed-warm CONFIG [--once] | advertise-managed-warm-group CONFIG [--once] | " ++
  "(install-managed-host | inspect-managed-host | inspect-managed-host-group) CONFIG | " ++
  "reconcile-managed-host-group CONFIG --once | register-managed-host-group CONFIG CLAIMANT INVOCATION [--no-advertise] [--once] | " ++
  "activate-managed-host-group CONFIG (--binding BINDING_FILE | CLAIMANT INVOCATION HOST PORT GENERATION DIRECTORY_REVISION ACTIVATION_TOKEN) [--once] | " ++
  "drain-managed-host-group CONFIG CLAIMANT [--once] | " ++
  "recover-prejoin-managed-host CONFIG CLAIMANT (--host-termination PROVIDER INSTANCE PROOF | --never-admitted) [FALLBACK_CLAIMANT] | " ++
  "reconcile-managed-host CONFIG VERSION --once | (transfer-managed-host | confirm-managed-host) CONFIG VERSION NEXT_HOLDER"

private def parseClaimant (label text : String) : Except String UInt64 :=
  (Cli.ParseableType.parse? (τ := UInt64) text).elim (.error s!"invalid {label} claimant") Except.ok

private def parseStrictNat (label text : String) : Except String Nat :=
  (Hydra.ServiceCli.parseCanonicalNat? text).elim (.error s!"invalid {label}") Except.ok

private def parseLostTail : List String → Except String (Option Hydra.Agent.TerminationEvidence.Spec × Option UInt64)
  | [] => .ok (none, none)
  | ["--host-termination", p, i, pr] => .ok (some (.host p i pr), none)
  | ["--host-termination", p, i, pr, fb] | [fb, "--host-termination", p, i, pr] =>
    (some (.host p i pr), ·) <$> (some <$> parseClaimant "fallback" fb)
  | ["--termination-evidence", raw] => .ok (some (.raw raw), none)
  | ["--termination-evidence", raw, fb] | [fb, "--termination-evidence", raw] =>
    (some (.raw raw), ·) <$> (some <$> parseClaimant "fallback" fb)
  | [fb] => (none, ·) <$> (some <$> parseClaimant "fallback" fb)
  | _ => Hydra.Cli.failUsage usage

private def parseFallback : List String → Except String (Option UInt64)
  | [] => .ok none
  | [fb] => some <$> parseClaimant "fallback" fb
  | _ => Hydra.Cli.failUsage usage

open Hydra.Controller.SchedulerPostgresHost

private def parseArgs : List String → Except String (IO Unit)
  | psql :: nix :: nixStore :: cmd :: file :: args =>
    let optOnce := Hydra.Cli.parseOptionalFlag usage "--once"
    match cmd, args with
    | "install-managed-host", [] => .ok (installHost file)
    | "inspect-managed-host", [] => .ok (inspectHost file)
    | "inspect-managed-host-group", [] => .ok (reportHostGroup file (Group.inspectGroup psql))
    | "reconcile-managed-host-group", ["--once"] => .ok (reportHostGroup file (Group.runGroupElection psql))
    | "register-managed-host-group", claimant :: actor :: tail => do
      let (advertise, tail) := match tail with
        | "--no-advertise" :: rest => (false, rest)
        | rest => (true, rest)
      discard <| optOnce tail
      return registerHostGroup psql file (← parseClaimant "member" claimant) actor advertise
    | "activate-managed-host-group", "--binding" :: bindingFile :: tail => do
      discard <| optOnce tail
      return activateHostGroupFile psql file bindingFile
    | "activate-managed-host-group", claimant :: actor :: host :: port :: gen :: rev :: tok :: tail => do
      discard <| optOnce tail
      return activateHostGroupInline psql file (← parseClaimant "member" claimant) actor host
        (← parseStrictNat "port" port) (← parseStrictNat "generation" gen)
        (← parseStrictNat "directoryRevision" rev) tok
    | "drain-managed-host-group", claimant :: tail => do
      discard <| optOnce tail
      let c ← parseClaimant "member" claimant
      return reportHostGroup file (Group.drainGroupMember psql · c)
    | "recover-prejoin-managed-host", claimant :: "--never-admitted" :: tail => do
      let c ← parseClaimant "member" claimant
      let fb ← parseFallback tail
      return reportHostGroup file (Group.recoverPrejoinHost psql · c "never-admitted" "never-admitted" true fb)
    | "recover-prejoin-managed-host", claimant :: "--host-termination" :: p :: i :: pr :: tail => do
      let c ← parseClaimant "member" claimant
      let fb ← parseFallback tail
      unless Hydra.Agent.validProvider p && Hydra.Agent.validInstanceId i && Hydra.Agent.validProof pr do
        throw "invalid or non-termination host termination evidence"
      let evidence := s!"host-terminated:{p}:{i}:claimant-{c}:{pr}"
      return reportHostGroup file (Group.recoverPrejoinHost psql · c "host-termination" evidence false fb)
    | "transfer-managed-host", [expected, holder] => .ok (handoffFile psql file expected holder false)
    | "confirm-managed-host", [expected, holder] => .ok (handoffFile psql file expected holder true)
    | "reconcile-managed-host", [expected, "--once"] => .ok (reconcileHost psql nixStore file expected)
    | "advertise-managed-warm", tail => advertiseWarm psql file <$> optOnce tail
    | "refresh-managed-warm", [revision, actor] => .ok (refreshWarmFile psql file revision actor)
    | "reconcile", ["--once"] => .ok (reconcileFile psql file)
    | "visit-managed-warm", ["--once"] => .ok (visitWarm psql nixStore file)
    | "advertise-managed-warm-group", tail => advertiseGroup psql file <$> optOnce tail
    | "schedule-managed-warm-group", tail => scheduleGroup psql nixStore file <$> optOnce tail
    | "schedule-managed-warm-shared-group", tail => scheduleSharedGroup psql nixStore file <$> optOnce tail
    | "schedule-managed-warm", tail => scheduleWarm psql nix nixStore file <$> optOnce tail
    | "execute-realizations", ["--once"] => .ok (executeRealizations psql nix nixStore file)
    | "inspect-assignment-managed-warm-group", t :: tail => do
      let single ← Hydra.Cli.parseOptionalFlag usage "--single-selection" tail
      return withGroup psql file (inspectAssignmentGroupM t single)
    | "replan-unused-managed-warm-group", t :: c :: tail => do
      let target ← parseClaimant "target" c
      let replan := replanUnusedGroupConditionalM t target
      match tail with
      | [] => return withGroup psql file (replan none false)
      | fb :: flags =>
        let required ← Hydra.Cli.parseOptionalFlag usage "--require-replacement" flags
        if fb.startsWith "--" then Hydra.Cli.failUsage usage
        return withGroup psql file (replan (some (← parseClaimant "fallback" fb)) required)
    | "replan-quiesced-managed-warm-group", [t, c, fb] => do
      let target ← parseClaimant "target" c
      return withGroup psql file (replanQuiescedGroupM t target (← parseClaimant "fallback" fb))
    | "replan-lost-managed-warm-group", t :: c :: a :: tail => do
      let (spec, fb) ← parseLostTail tail
      return withGroup psql file (replanLostGroupM t (← parseClaimant "target" c) a spec fb)
    | _, _ => Hydra.Cli.failUsage usage
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatchWrappedAt 3 usage parseArgs runCommand
