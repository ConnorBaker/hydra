module

public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraPlanning.Planning.Baseline.Producer
public import HydraPlanningSystemd.SystemdBaseline

/-! Population sampler configuration and telemetry opening for `hydra-phase-collect`. -/

@[expose] public section

namespace Hydra.Controller.Planning.SystemdCollect

open Lean

structure Population where
  worker : String
  unit : String
  intervalMs : Nat
  systemctl : Option System.FilePath
  deriving FromJson

def manager (path : Option System.FilePath) : IO System.FilePath := do
  let configured := path.or ((← IO.getEnv "HYDRA_TELEMETRY_SYSTEMCTL").map System.FilePath.mk)
  let some systemctl := configured | throw (IO.userError "configure systemctl or run the Nix app")
  return systemctl

def decodePin {α : Type} [FromJson α] (fields : Hydra.Config.JsonObj)
    (allowed : Array String) (label : String) : Hydra.Config.Validate String (Option α) :=
  match fields.get? "pin" with
  | none => .ok none
  | some value =>
    some <$> (Hydra.Config.onlyFieldsJson value allowed (fun key => s!"unexpected {label} pin field {key}") *>
      Hydra.Config.Validate.ofExcept (fromJson? value))

def openSampler (file : String) (allowMemoryOnly : Bool := false) : IO (IO Baseline.Pair) := do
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
    unless Hydra.Config.isSafeAbsolutePath pin.stat && pin.expected.worker == config.worker do
      throw (IO.userError "configure an absolute stat and a matching worker for the pinned meter")
    return pin.collect systemctl "/sys/fs/cgroup" config.unit config.worker
      (Baseline.Producer.pause interval) allowMemoryOnly
  return do
    let some source ← Hydra.Usage.SystemdTelemetry.attach systemctl "/sys/fs/cgroup" config.unit
      | throw (IO.userError "dedicated systemd population is unavailable")
    SystemdBaseline.collect source config.worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
      (Baseline.Producer.pause interval) allowMemoryOnly

def runBaseline (file : String) (allowMemoryOnly : Bool := false) : IO UInt32 := do
  let sample ← openSampler file allowMemoryOnly
  IO.println (SystemdBaseline.encode (← sample)).compress
  return 0

end Hydra.Controller.Planning.SystemdCollect
