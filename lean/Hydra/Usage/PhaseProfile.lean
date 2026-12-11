module

public import Lean.Data.Json

/-! Portable observations of measured phases from one execution. The profile
retains its meter scope, clock, and provenance independently of forecasting. -/

namespace Hydra.Usage.PhaseProfile

open Lean

/-- Which time the measured intervals count. -/
public inductive Clock where
  | running
  | elapsed
  deriving DecidableEq, FromJson, ToJson

/-- The execution population measured by this source. -/
public inductive Domain where
  | process
  | ownedProcesses
  | resourceGroup
  deriving DecidableEq, FromJson, ToJson

/-- The meaning of the bytes supplied by a memory meter. -/
public inductive MemoryBasis where
  | charged
  | physicalFootprint
  deriving DecidableEq, FromJson, ToJson

/-- The population and meter identity declared by the observing provider. -/
public structure Scope where
  /-- Stable identifier of the provider's observation contract. -/
  provider : String
  /-- Identity of the source's measured scope within that provider. -/
  identity : String
  /-- The measured population at each observation. -/
  domain : Domain
  /-- The memory accounting basis, when the provider supplies one. -/
  memoryBasis : Option MemoryBasis
  deriving DecidableEq, FromJson, ToJson

/-- The observed values for one interval of the recording clock. -/
public structure Point where
  /-- Interval length in the recording's declared clock basis. -/
  runningUsec : Nat
  /-- CPU time charged over the interval, in microseconds. -/
  cpuUsec : Option Nat
  /-- Sampled runnable demand in milli-threads. -/
  runnableMilli : Option Nat
  /-- Sampled bytes in the profile's declared memory basis. -/
  memoryBytes : Option Nat
  deriving FromJson, ToJson

/-- Select one exact retained recording in a configured telemetry history. -/
public structure Citation where
  build : String
  worker : String
  key : String
  recordedAtMs : Nat
  deriving DecidableEq, FromJson, ToJson

/-- The source-owned exact execution identity carried by a native recording. -/
public structure Execution where
  authority : String
  attempt : String
  occurrence : String
  deriving DecidableEq, FromJson, ToJson

/-- An attributed recording of an execution's observed phase prefix. -/
public structure RetainedProfile where
  /-- The retained recording and its worker, work key, and recording time. -/
  citation : Citation
  /-- The exact physical occurrence as attributed by its producer. -/
  execution : Execution
  /-- Consecutive measured intervals in the producer's clock. -/
  points : Array Point
  /-- Clock basis. Older native files without a basis use their running clock. -/
  clock : Option Clock := none
  /-- Provider and measurement scope. Older records may omit this description. -/
  scope : Option Scope := none
  deriving FromJson, ToJson

end Hydra.Usage.PhaseProfile
