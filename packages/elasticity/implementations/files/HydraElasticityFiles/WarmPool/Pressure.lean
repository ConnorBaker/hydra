module

public import HydraElasticity.WarmPool.Pressure
public import HydraPlanning.Planning.Baseline.Json
import Std.Data.HashMap.Basic

/-! Sample files supply optional pressure evidence independently of the ledger backend. -/

namespace Hydra.Controller.WarmPool

open Lean

/-- The operator assigns a sample file to each standby independently of the lane layout. -/
public structure Pressure.FileRule where
  /-- Claimant whose held work and meter supply the pressure evidence. -/
  source : UInt64
  /-- Claimant to warm when the rule accepts that evidence. -/
  standby : UInt64
  /-- The expected meter, timing bounds and file selection for the rule. -/
  meter : Planning.Baseline.FilePolicy
  /-- Minimum duration of the measured interval in microseconds. -/
  minIntervalUsec : Nat
  /-- Minimum rounded-up CPU rate in milli-threads. -/
  cpuMilli : Nat
  deriving FromJson

/-- The operator publishes a complete pair by atomic replacement in a
protected directory. A meter outage must not interrupt hard demand. -/
public def Pressure.readFile (path : System.FilePath) : IO (Option Planning.Baseline.Pair) := do
  unless (← path.metadata).type == .file do return none
  IO.FS.withFile path .read fun file => do
    let bytes ← file.read 65536
    unless (← file.read 1).isEmpty do return none
    let some text := String.fromUTF8? bytes | return none
    return ((Json.parse text).bind fromJson?).toOption

/-- Bind a policy and its reader to the same standby. Two standbys may
measure the same source through different files. The command validates
standby uniqueness before creating the index. -/
public def Pressure.fileSources (rules : Array Pressure.FileRule) :
    UInt64 → Option (Pressure.Rule × IO (Option Planning.Baseline.Pair)) :=
  let sources := rules.foldl (fun index file =>
    let rule : Pressure.Rule := ⟨file.source, file.standby, file.meter.toPolicy, file.minIntervalUsec, file.cpuMilli⟩
    index.insert file.standby (rule, Pressure.readFile file.meter.sample))
    (∅ : Std.HashMap UInt64 (Pressure.Rule × IO (Option Planning.Baseline.Pair)))
  fun standby => sources[standby]?

end Hydra.Controller.WarmPool
