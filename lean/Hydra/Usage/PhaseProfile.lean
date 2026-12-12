module

public import Lean.Data.Json

/-! Portable observations of measured phases from one execution. The profile
retains its meter scope, clock, and provenance independently of forecasting. -/

namespace Hydra.Usage.PhaseProfile

open Lean

/-- The work whose execution was metered. The same worker can host both kinds. -/
public inductive Kind where
  /-- Producing selected outputs of a derivation. -/
  | realization
  /-- Discovering work by evaluating inputs. -/
  | evaluation
  deriving DecidableEq, BEq, Repr, ToJson

public instance : FromJson Kind where
  fromJson?
    | .str "realization" => .ok .realization
    | .str "evaluation" => .ok .evaluation
    | _ => .error "expected work kind realization or evaluation"

/-- Earlier profiles and offers described realizations only. A present but
invalid kind, including an explicit null, fails decoding. -/
public def Kind.fromObject (json : Json) : Except String Kind := do
  let some value := (← json.getObj?).get? "kind" | return .realization
  fromJson? value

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
  deriving DecidableEq, Hashable, FromJson, ToJson

/-- The meaning of the bytes supplied by a memory meter. -/
public inductive MemoryBasis where
  | charged
  | physicalFootprint
  deriving DecidableEq, Hashable, FromJson, ToJson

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
  /-- The recording's clock basis, if it was recorded. -/
  clock : Option Clock := none
  /-- Provider and measurement scope. Older records may omit this description. -/
  scope : Option Scope := none
  /-- Attributed by the source before sampling, independent of the intended offer. -/
  kind : Kind := .realization
  deriving ToJson

public instance : FromJson RetainedProfile where
  fromJson? json := do
    return {
      citation := ← json.getObjValAs? Citation "citation"
      execution := ← json.getObjValAs? Execution "execution"
      points := ← json.getObjValAs? (Array Point) "points"
      clock := ← fromJson? (json.getObjValD "clock")
      scope := ← fromJson? (json.getObjValD "scope")
      kind := ← Kind.fromObject json
    }

/-- Check the names required to attribute a native measurement. An omitted
legacy scope remains unavailable for the caller's compatibility check. -/
public def validateAttribution (binding : Execution) (incarnation worker workKey : String)
    (scope : Option Scope) : Except String Unit := do
  if [binding.authority, binding.attempt, binding.occurrence].any (·.trimAscii.isEmpty) then
    throw "native profile lacks an exact execution binding"
  if [incarnation, worker, workKey].any (·.trimAscii.isEmpty) then
    throw "native profile lacks an incarnation, worker or work key"
  if let some scope := scope then
    if scope.provider.trimAscii.isEmpty || scope.identity.trimAscii.isEmpty then
      throw "native profile lacks a measurement provider or scope identity"

/-- Apply the same attribution check to a recording read from history. -/
public def RetainedProfile.validate (profile : RetainedProfile) : Except String Unit :=
  validateAttribution profile.execution profile.citation.build profile.citation.worker
    profile.citation.key profile.scope

end Hydra.Usage.PhaseProfile
