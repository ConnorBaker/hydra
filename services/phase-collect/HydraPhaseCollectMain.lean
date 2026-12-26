module

import HydraElasticityRpc.Planning.Baseline.Grpc
import HydraElasticityRpc.Planning.Baseline.Relay
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraNixExecution.RealizationTelemetry
import HydraPlanningSystemd.Collect
import HydraWorkerFilesystem.ExecutionBoundary

/-! Thin CLI entrypoint for `hydra-phase-collect`. -/

open Hydra.Controller.Planning
open Lean Hydra.Agent.ExecutionBoundary Hydra.Agent.RealizationTelemetry

private structure Config where
  boundary : System.FilePath
  systemctl : Option System.FilePath
  cgroupRoot : Option System.FilePath
  request : UInt64
  generation : UInt64
  assignment : Nat
  operation : UInt64
  claimant : UInt64
  descriptor : String
  worker : String
  workKey : String
  intervals : Nat
  intervalMs : Nat
  deriving FromJson

private def serveBaseline (file address : String) : IO UInt32 := do
  if address.startsWith "[" then throw (IO.userError "expected IPv4:PORT")
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) address
    | throw (IO.userError "expected numeric IPv4 address and port in 1 through 65535")
  unless (Std.Net.IPv4Addr.ofString ep.host).isSome do
    throw (IO.userError "expected numeric IPv4 address and port in 1 through 65535")
  let sample ← SystemdCollect.openSampler file
  Baseline.Producer.withLatest sample 1000 (Baseline.Grpc.serve ep.host ep.port.val)
  return 0

private def runCollect (file : String) (recording : Bool) : IO UInt32 := do
  let (config, pin) ← Hydra.Cli.readJsonWith file fun raw =>
    Hydra.Config.decodeObj raw fun fields =>
      (·, ·) <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Config) raw) <*>
        if fields.contains "pin" && !recording then .fail "a realization pin requires --recording"
        else SystemdCollect.decodePin (α := Pin) fields #["stat", "invocation", "scope", "launchUsec"] "realization"
  unless config.intervalMs > 0 && config.intervalMs < UInt32.size && config.intervals > 0 do
    throw (IO.userError "configure positive telemetry intervals and a 32-bit intervalMs")
  let systemctl ← SystemdCollect.manager config.systemctl
  let target ← Target.openAdmitted (← Boundary.reopen config.boundary)
    ⟨⟨config.request, config.generation⟩, ⟨config.operation, config.claimant, config.assignment, config.descriptor⟩⟩
    config.worker config.workKey
  let (mount, wait) := (config.cgroupRoot.getD "/sys/fs/cgroup", IO.sleep config.intervalMs.toUInt32)
  if recording then
    let sample := match pin with
      | some expected => expected.collect systemctl mount target config.intervals wait
      | none => collectRecording systemctl mount target config.intervals wait
    let some observed ← sample | throw (IO.userError "no complete interval with a verified managed service launch")
    IO.println ((toJson observed).setObjVal! "unit" (toJson target.unit)).compress
    return 0
  let some reader ← openSystemd systemctl mount target | throw (IO.userError "managed build cgroup is unavailable")
  let captured ← collect reader config.intervals wait
  IO.eprintln (match captured.stopped with
    | .sampleLimit => "Reached the configured measurement limit."
    | .sourceUnavailable => "The original managed cgroup became unavailable."
    | .clockStalled => "The measurement clock did not advance.")
  IO.println (toJson captured.profile.toList.toArray).compress
  return 0

private def usage :=
  "usage: hydra-phase-collect [--recording] CONFIG | --baseline CONFIG [--allow-memory-only] | --serve-baseline CONFIG IPv4:PORT | --relay-baseline CONFIG [--once]"

private def parseArgs : List String → Except String (IO UInt32)
  | ["--recording", file] => .ok (runCollect file true)
  | "--baseline" :: file :: rest => (SystemdCollect.runBaseline file ·) <$> Hydra.Cli.parseOptionalFlag usage "--allow-memory-only" rest
  | ["--serve-baseline", file, address] => .ok (serveBaseline file address)
  | "--relay-baseline" :: file :: rest => (Baseline.Relay.runFile file ·) <$> Hydra.Cli.parseOptionalFlag usage "--once" rest
  | ["--recording"] | ["--baseline"] | ["--serve-baseline"] | ["--relay-baseline"] => Hydra.Cli.failUsage usage
  | [file] => .ok (runCollect file false)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatch usage parseArgs id
