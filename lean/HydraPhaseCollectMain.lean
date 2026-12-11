import Hydra.Agent.RealizationTelemetry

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

private def run (file : String) : IO UInt32 := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  unless config.intervalMs > 0 && config.intervalMs < UInt32.size && config.intervals > 0 do
    throw (IO.userError "configure positive telemetry intervals and a 32-bit intervalMs")
  let systemctl := config.systemctl.or ((← IO.getEnv "HYDRA_TELEMETRY_SYSTEMCTL").map System.FilePath.mk)
  let some systemctl := systemctl | throw (IO.userError "configure systemctl or run the Nix app")
  let binding : Binding := ⟨⟨config.request, config.generation⟩,
    ⟨config.operation, config.claimant, config.assignment, config.descriptor⟩⟩
  let boundary ← Boundary.reopen config.boundary
  let target ← Target.openAdmitted boundary binding config.worker config.workKey
  let some reader ← openSystemd systemctl (config.cgroupRoot.getD "/sys/fs/cgroup") target
    | throw (IO.userError "managed build cgroup is unavailable")
  let captured ← collect reader config.intervals (IO.sleep config.intervalMs.toUInt32)
  IO.eprintln (match captured.stopped with
    | .sampleLimit => "Reached the configured measurement limit."
    | .sourceUnavailable => "The original managed cgroup became unavailable."
    | .clockStalled => "The measurement clock did not advance.")
  IO.println (toJson captured.profile.toList.toArray).compress
  return 0

private def usage := "usage: hydra-phase-collect CONFIG"

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => IO.println usage *> pure 0
  | [file] => run file
  | _ => throw (IO.userError usage)
