module

import HydraWorkerFilesystem.ExecutionBoundary
import HydraNixExecution.RealizationTelemetry
import HydraPlanningSystemd.SystemdBaseline
import HydraPlanning.Planning.Baseline.Producer
import HydraElasticityRpc.Planning.Baseline.Grpc
import HydraElasticityRpc.Planning.Baseline.Relay
import HydraFoundation.Cli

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

private def manager (path : Option System.FilePath) : IO System.FilePath := do
  let configured := path.or ((← IO.getEnv "HYDRA_TELEMETRY_SYSTEMCTL").map System.FilePath.mk)
  let some systemctl := configured | throw (IO.userError "configure systemctl or run the Nix app")
  return systemctl

private structure Population where
  worker : String
  unit : String
  intervalMs : Nat
  systemctl : Option System.FilePath
  deriving FromJson

private def openSampler (file : String) (allowMemoryOnly : Bool := false) : IO (IO Baseline.Pair) := do
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept raw.getObj?
  for (key, _) in fields do
    unless ["worker", "unit", "intervalMs", "systemctl", "pin"].contains key do
      throw (IO.userError s!"unexpected population field {key}")
  let config : Population ← IO.ofExcept (fromJson? raw)
  unless config.intervalMs > 0 && config.intervalMs < UInt32.size do
    throw (IO.userError "configure a positive 32-bit intervalMs")
  let systemctl ← manager config.systemctl
  unless systemctl.isAbsolute && !systemctl.toString.contains '\x00' &&
      !config.worker.trimAscii.isEmpty && !config.unit.trimAscii.isEmpty &&
      !config.unit.any (fun c => ['\x00', '/', '*', '?', '['].contains c) do
    throw (IO.userError "configure a worker, one exact systemd unit and an absolute manager path")
  let interval := config.intervalMs.toUInt32
  if let some value := fields.get? "pin" then
    for (key, _) in ← IO.ofExcept value.getObj? do
      unless ["stat", "expected"].contains key do
        throw (IO.userError s!"unexpected population pin field {key}")
    let pin : SystemdBaseline.Pin ← IO.ofExcept (fromJson? value)
    unless pin.stat.isAbsolute && !pin.stat.toString.contains '\x00' &&
        pin.expected.worker == config.worker do
      throw (IO.userError "configure an absolute stat and a matching worker for the pinned meter")
    return pin.collect systemctl "/sys/fs/cgroup" config.unit config.worker
      (Baseline.Producer.pause interval) allowMemoryOnly
  return do
    let some source ← Hydra.Usage.SystemdTelemetry.attach systemctl "/sys/fs/cgroup" config.unit
      | throw (IO.userError "dedicated systemd population is unavailable")
    SystemdBaseline.collect source config.worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
      (Baseline.Producer.pause interval) allowMemoryOnly

private def baseline (file : String) (allowMemoryOnly : Bool := false) : IO UInt32 := do
  let sample ← openSampler file allowMemoryOnly
  IO.println (SystemdBaseline.encode (← sample)).compress
  return 0

private def serveBaseline (file address : String) : IO UInt32 := do
  let [host, port] := address.splitOn ":" | throw (IO.userError "expected IPv4:PORT")
  let some number := port.toNat? | throw (IO.userError "expected a decimal port")
  unless (Std.Net.IPv4Addr.ofString host).isSome && 0 < number && number < 65536 do
    throw (IO.userError "expected numeric IPv4 address and port in 1 through 65535")
  let sample ← openSampler file
  Baseline.Producer.withLatest sample 1000 (Baseline.Grpc.serve host number.toUInt16)
  return 0

private def run (file : String) (recording : Bool) : IO UInt32 := do
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let config : Config ← IO.ofExcept (fromJson? raw)
  let rawFields ← IO.ofExcept raw.getObj?
  let pin ← if let some value := rawFields.get? "pin" then do
    unless recording do throw (IO.userError "a realization pin requires --recording")
    for (key, _) in ← IO.ofExcept value.getObj? do
      unless ["stat", "invocation", "scope", "launchUsec"].contains key do
        throw (IO.userError s!"unexpected realization pin field {key}")
    pure (some (← IO.ofExcept (fromJson? (α := Pin) value)))
  else pure none
  unless config.intervalMs > 0 && config.intervalMs < UInt32.size && config.intervals > 0 do
    throw (IO.userError "configure positive telemetry intervals and a 32-bit intervalMs")
  let systemctl ← manager config.systemctl
  let binding : Binding := ⟨⟨config.request, config.generation⟩,
    ⟨config.operation, config.claimant, config.assignment, config.descriptor⟩⟩
  let boundary ← Boundary.reopen config.boundary
  let target ← Target.openAdmitted boundary binding config.worker config.workKey
  let mount := config.cgroupRoot.getD "/sys/fs/cgroup"
  let wait := IO.sleep config.intervalMs.toUInt32
  if recording then
    let sample := match pin with
      | some expected => expected.collect systemctl mount target config.intervals wait
      | none => collectRecording systemctl mount target config.intervals wait
    let some observed ← sample
      | throw (IO.userError "no complete interval with a verified managed service launch")
    IO.println ((toJson observed).setObjVal! "unit" (toJson target.unit)).compress
    return 0
  let some reader ← openSystemd systemctl mount target
    | throw (IO.userError "managed build cgroup is unavailable")
  let captured ← collect reader config.intervals wait
  IO.eprintln (match captured.stopped with
    | .sampleLimit => "Reached the configured measurement limit."
    | .sourceUnavailable => "The original managed cgroup became unavailable."
    | .clockStalled => "The measurement clock did not advance.")
  IO.println (toJson captured.profile.toList.toArray).compress
  return 0

private def usage :=
  "usage: hydra-phase-collect [--recording] CONFIG | --baseline CONFIG [--allow-memory-only] | --serve-baseline CONFIG IPv4:PORT | --relay-baseline CONFIG [--once]"

private inductive CollectCommand where
  | run (file : String) (recording : Bool)
  | baseline (file : String) (allowMemoryOnly : Bool)
  | serveBaseline (file address : String)
  | relayBaseline (file : String) (once : Bool)

private def parseArgs : List String → Except String CollectCommand
  | ["--recording", file] => .ok (.run file true)
  | "--baseline" :: file :: rest =>
    .baseline file <$> Hydra.Cli.parseOptionalFlag usage "--allow-memory-only" rest
  | ["--serve-baseline", file, address] => .ok (.serveBaseline file address)
  | "--relay-baseline" :: file :: rest =>
    .relayBaseline file <$> Hydra.Cli.parseOptionalFlag usage "--once" rest
  | ["--recording"] | ["--baseline"] | ["--serve-baseline"] | ["--relay-baseline"] =>
    Hydra.Cli.failUsage usage
  | [file] => .ok (.run file false)
  | _ => Hydra.Cli.failUsage usage

private def execute : CollectCommand → IO UInt32
  | .run file recording => run file recording
  | .baseline file allowMemoryOnly => baseline file allowMemoryOnly
  | .serveBaseline file address => serveBaseline file address
  | .relayBaseline file once => Baseline.Relay.runFile file once

public def main : List String → IO UInt32 :=
  Hydra.Cli.dispatch usage parseArgs execute
