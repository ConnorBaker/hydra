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

private def parseArgs : List String → Except String SchedulerPostgresCommand
  | psql :: nix :: nixStore :: cmd :: rest =>
    let optOnce := Hydra.Cli.parseOptionalFlag usage "--once"
    match cmd, rest with
    | "install-managed-host", [file] => .ok (.installHost file)
    | "inspect-managed-host", [file] => .ok (.inspectHost file)
    | "inspect-managed-host-group", [file] => .ok (.inspectHostGroup psql file)
    | "reconcile-managed-host-group", [file, "--once"] => .ok (.reconcileHostGroup psql file)
    | "register-managed-host-group", file :: claimant :: actor :: "--no-advertise" :: tail => do
      discard <| optOnce tail
      (.registerHostGroup psql file · actor false) <$> parseClaimant "member" claimant
    | "register-managed-host-group", file :: claimant :: actor :: tail => do
      discard <| optOnce tail
      (.registerHostGroup psql file · actor true) <$> parseClaimant "member" claimant
    | "activate-managed-host-group", file :: "--binding" :: bindingFile :: tail => do
      discard <| optOnce tail; return .activateHostGroupFile psql file bindingFile
    | "activate-managed-host-group", file :: claimant :: actor :: host :: port :: gen :: rev :: tok :: tail => do
      discard <| optOnce tail
      return .activateHostGroupInline psql file (← parseClaimant "member" claimant) actor host
        (← parseStrictNat "port" port) (← parseStrictNat "generation" gen)
        (← parseStrictNat "directoryRevision" rev) tok
    | "drain-managed-host-group", file :: claimant :: tail => do
      discard <| optOnce tail; (.drainHostGroup psql file ·) <$> parseClaimant "member" claimant
    | "recover-prejoin-managed-host", file :: claimant :: "--never-admitted" :: tail => do
      let c ← parseClaimant "member" claimant
      match tail with
      | [] => return .recoverPrejoinHost psql file c "never-admitted" "never-admitted" true none
      | [fb] => return .recoverPrejoinHost psql file c "never-admitted" "never-admitted" true (some (← parseClaimant "fallback" fb))
      | _ => Hydra.Cli.failUsage usage
    | "recover-prejoin-managed-host", file :: claimant :: "--host-termination" :: p :: i :: pr :: tail => do
      let c ← parseClaimant "member" claimant
      let fb ← match tail with | [] => pure none | [f] => some <$> parseClaimant "fallback" f | _ => Hydra.Cli.failUsage usage
      unless Hydra.Agent.validProvider p && Hydra.Agent.validInstanceId i && Hydra.Agent.validProof pr do
        throw "invalid or non-termination host termination evidence"
      return .recoverPrejoinHost psql file c "host-termination" s!"host-terminated:{p}:{i}:claimant-{c}:{pr}" false fb
    | "transfer-managed-host", [file, expected, holder] => .ok (.transferHost psql file expected holder false)
    | "confirm-managed-host", [file, expected, holder] => .ok (.transferHost psql file expected holder true)
    | "reconcile-managed-host", [file, expected, "--once"] => .ok (.reconcileHost psql nixStore file expected)
    | "advertise-managed-warm", file :: tail => (.advertiseWarm psql file ·) <$> optOnce tail
    | "refresh-managed-warm", [file, revision, actor] => .ok (.refreshWarm psql file revision actor)
    | "reconcile", [file, "--once"] => .ok (.reconcile psql file)
    | "visit-managed-warm", [file, "--once"] => .ok (.visitWarm psql nixStore file)
    | "advertise-managed-warm-group", file :: tail => (.advertiseGroup psql file ·) <$> optOnce tail
    | "schedule-managed-warm-group", file :: tail => (.scheduleGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm-shared-group", file :: tail => (.scheduleSharedGroup psql nixStore file ·) <$> optOnce tail
    | "schedule-managed-warm", file :: tail => (.scheduleWarm psql nix nixStore file ·) <$> optOnce tail
    | "execute-realizations", [file, "--once"] => .ok (.executeRealizations psql nix nixStore file)
    | "inspect-assignment-managed-warm-group", [file, t] => .ok (.inspectAssignment psql file t)
    | "inspect-assignment-managed-warm-group", [file, t, "--single-selection"] => .ok (.inspectSingleAssignment psql file t)
    | "replan-unused-managed-warm-group", file :: t :: c :: tail => do
      let target ← parseClaimant "target" c
      match tail with
      | [] => return .replanUnused psql file t target none false
      | [fb] => if fb.startsWith "--" then Hydra.Cli.failUsage usage else return .replanUnused psql file t target (some (← parseClaimant "fallback" fb)) false
      | [fb, "--require-replacement"] => if fb.startsWith "--" then Hydra.Cli.failUsage usage else return .replanUnused psql file t target (some (← parseClaimant "fallback" fb)) true
      | _ => Hydra.Cli.failUsage usage
    | "replan-quiesced-managed-warm-group", [file, t, c, fb] =>
      .replanQuiesced psql file t <$> parseClaimant "target" c <*> parseClaimant "fallback" fb
    | "replan-lost-managed-warm-group", file :: t :: c :: a :: tail => do
      let (spec, fb) ← parseLostTail tail
      return .replanLost psql file t (← parseClaimant "target" c) a spec fb
    | _, _ => Hydra.Cli.failUsage usage
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO UInt32 :=
  runMainWith usage parseArgs args
