module

public import Hydra.Evaluator.Journal
import Hydra.Usage.CgroupV2

/-! A resource observation belongs to one physical execution of an
evaluation attempt. The Linux cgroup v2 adapter reads cumulative CPU and peak
charged memory after the scope is empty. Discovery reports and these observations
are independent. -/

namespace Hydra.Evaluator.Usage

open Hydra.Usage.CgroupV2 (counter readCounter)

/-- Names one physical execution under a journal authority. Replaying an
observation retains this identity. Starting another execution needs a fresh
identity, including when it serves the same logical invocation. -/
public structure Execution where
  /-- The evaluation authority that names the attempt. -/
  authority : String
  /-- The producer attempt whose execution was measured. -/
  attempt : Journal.Attempt
  /-- The distinct physical start within the authority. -/
  id : String
  deriving DecidableEq, Repr

/-- Usage of the operator-owned scope, including its descendants. A metric
can be unavailable independently of the others. A store daemon or remote IFD
builder outside the scope contributes no measurement here. -/
public structure Observation where
  execution : Execution
  /-- Cumulative user and system CPU time, in microseconds. -/
  cpuMicros : Except String Nat
  /-- Maximum charged memory in bytes, including charged cache and kernel
  memory. This is a peak for this scope. -/
  peakMemoryBytes : Except String Nat
  deriving Repr

private def requireEmpty (directory : System.FilePath) : IO (Except String Unit) := do
  match ← readCounter (directory / "cgroup.events") (counter "populated") with
  | .ok 0 => return .ok ()
  | .ok 1 => return .error "evaluation cgroup still has running processes"
  | .ok _ => return .error "invalid evaluation cgroup population"
  | .error reason => return .error reason

/-- Read a finished execution in a dedicated Linux cgroup v2. The caller
provisions a fresh scope before launch, confines the process and its children,
keeps the directory allocated and stable throughout the read, and prevents
further process admission. The population checks reject visible live processes.
An empty group alone supplies neither execution identity nor attribution. -/
public def observeLinuxCgroup (execution : Execution) (directory : System.FilePath) :
    IO (Except String Observation) := do
  if let .error reason ← requireEmpty directory then return .error reason
  let cpuMicros ← readCounter (directory / "cpu.stat") (counter "usage_usec")
  let peakMemoryBytes ← readCounter (directory / "memory.peak") fun contents =>
    match contents.trimAscii.toNat? with
    | some bytes => .ok bytes
    | none => .error "invalid memory.peak value"
  if let .error reason ← requireEmpty directory then return .error reason
  return .ok ⟨execution, cpuMicros, peakMemoryBytes⟩

end Hydra.Evaluator.Usage
