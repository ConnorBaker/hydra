module

import HydraWorkerFilesystem.ExecutionBoundary
import HydraNixExecution.RealizationTelemetry
import HydraPlanningSystemd.SystemdBaseline
import HydraPlanning.Planning.Baseline.Producer
import HydraElasticityRpc.Planning.Baseline.Grpc
import HydraElasticityRpc.Planning.Baseline.Relay
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli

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

private def decodePin {α : Type} [FromJson α] (fields : Hydra.Config.JsonObj)
    (allowed : Array String) (label : String) : Hydra.Config.Validate String (Option α) :=
  match fields.get? "pin" with
  | none => .ok none
  | some value =>
    some <$> (Hydra.Config.onlyFieldsJson value allowed (fun key => s!"unexpected {label} pin field {key}") *>
      Hydra.Config.Validate.ofExcept (fromJson? value))

private def openSampler (file : String) (allowMemoryOnly : Bool := false) : IO (IO Baseline.Pair) := do
  let (config, pin?) ← Hydra.Cli.readJsonWith file fun raw =>
    Hydra.Config.decodeStrictObj raw #["worker", "unit", "intervalMs", "systemctl", "pin"]
      (formatKey := fun key => s!"unexpected population field {key}") fun fields =>
        (·, ·) <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Population) raw) <*>
          decodePin (α := SystemdBaseline.Pin) fields #["stat", "expected"] "population"
  unless config.intervalMs > 0 && config.intervalMs < UInt32.size do
    throw (IO.userError "configure a positive 32-bit intervalMs")
  let systemctl ← manager config.systemctl
  unless Hydra.Config.isSafeAbsolutePath systemctl &&
      !config.worker.trimAscii.isEmpty && !config.unit.trimAscii.isEmpty &&
      !config.unit.any (fun c => ['\x00', '/', '*', '?', '['].contains c) do
    throw (IO.userError "configure a worker, one exact systemd unit and an absolute manager path")
  let interval := config.intervalMs.toUInt32
  if let some pin := pin? then
    unless Hydra.Config.isSafeAbsolutePath pin.stat &&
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
  if address.startsWith "[" then throw (IO.userError "expected IPv4:PORT")
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) address
    | throw (IO.userError "expected numeric IPv4 address and port in 1 through 65535")
  let (host, port) := (ep.host, ep.port.val)
  unless (Std.Net.IPv4Addr.ofString host).isSome do
    throw (IO.userError "expected numeric IPv4 address and port in 1 through 65535")
  let sample ← openSampler file
  Baseline.Producer.withLatest sample 1000 (Baseline.Grpc.serve host port)
  return 0

private def run (file : String) (recording : Bool) : IO UInt32 := do
  let (config, pin) ← Hydra.Cli.readJsonWith file fun raw =>
    Hydra.Config.decodeObj raw fun fields =>
      (·, ·) <$> Hydra.Config.Validate.ofExcept (fromJson? (α := Config) raw) <*>
        if fields.contains "pin" && !recording then .fail "a realization pin requires --recording"
        else decodePin (α := Pin) fields #["stat", "invocation", "scope", "launchUsec"] "realization"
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
