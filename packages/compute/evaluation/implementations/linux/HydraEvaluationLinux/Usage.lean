module

public import HydraEvaluation.Usage
import HydraMeteringLinux.CgroupV2

/-! A resource observation belongs to one physical execution of an
evaluation attempt. The Linux cgroup v2 adapter reads cumulative CPU and peak
charged memory after the scope is empty. Discovery reports and these observations
are independent. -/

namespace Hydra.Evaluator.Usage

open Hydra.Usage.CgroupV2 (counter readCounter)

private def requireEmpty (directory : System.FilePath) : IO (Except String Unit) := ExceptT.run do
  match ← readCounter (directory / "cgroup.events") (counter "populated") with
  | 0 => return ()
  | 1 => throw "evaluation cgroup still has running processes"
  | _ => throw "invalid evaluation cgroup population"

/-- Read a finished execution in a dedicated Linux cgroup v2. The caller
provisions a fresh scope before launch, confines the process and its children,
keeps the directory allocated and stable throughout the read, and prevents
further process admission. The population checks reject visible live processes.
An empty group alone supplies neither execution identity nor attribution. -/
public def observeLinuxCgroup (execution : Execution) (directory : System.FilePath) :
    IO (Except String Observation) := ExceptT.run do
  ExceptT.mk (requireEmpty directory)
  let cpuMicros ← ExceptT.lift (readCounter (directory / "cpu.stat") (counter "usage_usec"))
  let peakMemoryBytes ← ExceptT.lift (readCounter (directory / "memory.peak") fun contents =>
    match contents.trimAscii.toNat? with
    | some bytes => .ok bytes
    | none => .error "invalid memory.peak value")
  ExceptT.mk (requireEmpty directory)
  return ⟨execution, cpuMicros, peakMemoryBytes⟩

end Hydra.Evaluator.Usage
