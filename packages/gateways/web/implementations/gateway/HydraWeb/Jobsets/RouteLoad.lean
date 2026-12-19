module

public import HydraJobsetApi.Service
public import HydraPlanning.Planning.Baseline.Json
public import HydraElasticity.WarmPool.Pressure
public import HydraElasticityFiles.WarmPool.Pressure
public import HydraQueue.NamedRealizationConsumer.Route
public import Std.Time

/-! Independent, read-only observations of configured worker populations. -/

@[expose] public section

namespace Hydra.Web.Jobsets.RouteLoad

open Lean Hydra.Jobset Hydra.Controller Hydra.Controller.Planning Hydra.Controller.WarmPool

/-- Private mapping supplied independently of the collector and its samples. -/
structure Source where
  route : NamedRealizationConsumer.Route
  population : String
  meter : Baseline.FilePolicy
  deriving FromJson

/-- The roster and the meter assignments belong to one activated worker ledger. -/
structure Manifest where
  history : String
  scope : String
  sources : Array Source
  deriving FromJson

def address (route : NamedRealizationConsumer.Route) :=
  (route.claimant, route.host, route.port)

def Manifest.validate (manifest : Manifest) (routes : Array NamedRealizationConsumer.Route)
    (history scope : String) : Except String Unit := do
  unless manifest.history == history && manifest.scope == scope &&
      manifest.sources.map (address ·.route) == routes.map address do
    throw "route loads require the pinned history, scope and ordered scheduler endpoints"
  for source in manifest.sources do
    let file := source.meter
    unless !source.population.trimAscii.isEmpty && file.sample.isAbsolute &&
        !file.sample.toString.contains '\x00' && Pressure.identified file.expected &&
        file.maxAgeUsec > 0 && file.persistUsec > 0 do
      throw "route loads require a public population, absolute path, identified meter and time budgets"

def memory (pair : Baseline.Pair) : Option LoadMemory := do
  let bytes ← pair.last.memoryBytes
  match ← pair.meter.scope.memoryBasis with
  | .charged => return .charged bytes
  | .physicalFootprint => return .physicalFootprint bytes

/-- CPU is mandatory for this display. A missing gauge remains absent. -/
def classify (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair) : LoadSample :=
  let elapsed := pair.last.clockUsec - pair.first.clockUsec
  let delay := (cut - pair.lastAtMs) * 1000
  if pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut then
    match pair.first.cpuUsec, pair.last.cpuUsec, Pressure.rate pair with
    | some a, some b, some rate =>
      if a ≤ b then
        if elapsed + delay ≤ policy.maxAgeUsec ∧ delay ≤ policy.persistUsec then
          .recent pair.lastAtMs elapsed (b - a) rate (memory pair)
        else .stale pair.lastAtMs
      else .rejected
    | _, _, _ => .rejected
  else .rejected

def row (source : Source) (pair : Option Baseline.Pair) (cut : Option Nat) : RouteLoad :=
  let policy := source.meter.toPolicy
  let domain : LoadDomain := match policy.expected.scope.domain with
    | .process => .process
    | .ownedProcesses => .ownedProcesses
    | .resourceGroup => .resourceGroup
  let sample := match pair, cut with
    | some p, some t => classify t policy p
    | _, _ => .unavailable
  ⟨source.route.claimant, source.population, domain, cut, sample⟩

def project (sources : Array Source) (samples : Array (Option Baseline.Pair)) (cut : Option Nat) :=
  sources.mapIdx fun i source => row source (samples[i]?.join) cut

def utcMs : IO (Option Nat) := do
  let .ok stamp ← Std.Time.Timestamp.now.toBaseIO | return none
  let .ofNat ms := stamp.toMillisecondsSinceUnixEpoch.val | return none
  return some ms

abbrev Reader := Source → IO (Option Baseline.Pair)

/-- Keep individual read failures local, including missing files. -/
def sample (read : Reader) (source : Source) : IO (Option Baseline.Pair) := do
  try read source catch _ => return none

/-- Verify the worker activation after reading the independent samples.
On lost activation or missing time, publish no measurements for this read. -/
def observe (sources : Array Source) (read : Reader) (verify : IO Unit)
    (clock : IO (Option Nat)) : IO (Array RouteLoad) := do
  let samples ← sources.mapM (sample read)
  let cut ← try verify; clock catch _ => pure none
  return project sources samples cut

end Hydra.Web.Jobsets.RouteLoad
