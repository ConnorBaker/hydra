import HydraJobsetApi.Service
import HydraPlanning.Planning.Baseline.Json
import HydraElasticity.WarmPool.Pressure
import HydraElasticityFiles.WarmPool.Pressure
import HydraQueue.NamedRealizationConsumer.Route
import HydraFoundation.EST
import Std.Time

/-! Independent, read-only observations of configured worker populations. -/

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

/-- Successful validation fixes the activation and ordered endpoints. -/
theorem Manifest.bound {manifest : Manifest} {routes : Array NamedRealizationConsumer.Route}
    {history scope : String} (valid : manifest.validate routes history scope = .ok ()) :
    manifest.history = history ∧ manifest.scope = scope ∧
    manifest.sources.map (address ·.route) = routes.map address := by
  unfold validate at valid
  split at valid
  · rename_i h
    simpa [and_assoc] using h
  · cases valid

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

/-- Both the age of the start and the lag of the end consume the configured
window. A later observation cut must satisfy the same tests afresh. -/
theorem recent_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair)
    (last elapsed cpu rate : Nat) (gauge : Option LoadMemory) :
    classify cut policy pair = .recent last elapsed cpu rate gauge ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧
      (∃ b, Baseline.bindAt cut policy pair = some b ∧
        b.cutUsec ≤ pair.first.clockUsec + b.maxAgeUsec ∧
        b.cutUsec + 0 ≤ pair.last.clockUsec + b.persistUsec) ∧
      Pressure.rate pair = some rate ∧ pair.lastAtMs = last ∧
      pair.last.clockUsec - pair.first.clockUsec = elapsed ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b ∧ b - a = cpu) ∧
      memory pair = gauge := by
  by_cases ordered : pair.first.clockUsec < pair.last.clockUsec
  · rw [Baseline.bindAt_window_iff cut 0 policy pair ordered]
    cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
      simp [classify, h, k, r, ordered] <;> grind only
  · simp [classify, ordered]

/-- An expired sample still identifies a valid nonfuture interval. -/
theorem stale_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair) (last : Nat) :
    classify cut policy pair = .stale last ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧ pair.lastAtMs = last ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b) ∧
      Pressure.rate pair ≠ none ∧
      (policy.maxAgeUsec < pair.last.clockUsec - pair.first.clockUsec + (cut - pair.lastAtMs) * 1000 ∨
       policy.persistUsec < (cut - pair.lastAtMs) * 1000) := by
  cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
    simp [classify, h, k, r] <;> grind only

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

theorem project_claimants (sources : Array Source) (samples : Array (Option Baseline.Pair))
    (cut : Option Nat) :
    (project sources samples cut).map (·.claimant) = sources.map (·.route.claimant) := by
  ext i <;> simp [project, row]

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

/-- The table retains every route. A reported cut follows both the
source reads and a successful check of the protected assignment. -/
theorem observe_exact {sources : Array Source} {read : Reader} {verify : IO Unit}
    {clock : IO (Option Nat)} {s t : ST.Internal.Void IO.RealWorld} {rows : Array RouteLoad}
    (ok : observe sources read verify clock s = .ok rows t) :
    rows.map (·.claimant) = sources.map (·.route.claimant) ∧
    ∃ samples a cut, sources.mapM (sample read) s = .ok samples a ∧
      rows = project sources samples cut ∧
      (∀ ms, cut = some ms → ∃ b, verify a = .ok () b ∧ clock b = .ok (some ms) t) := by
  unfold observe at ok
  obtain ⟨samples, a, readings, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨cut, _, stamp, ok⟩ := EST.bind_ok.mp ok
  cases ok
  refine ⟨project_claimants .., samples, a, cut, readings, rfl, ?_⟩
  rintro ms rfl
  let action : IO (Option Nat) := do verify; clock
  change EST.tryCatch action (fun _ => pure none) a = .ok (some ms) t at stamp
  unfold EST.tryCatch at stamp
  cases result : action a <;> rw [result] at stamp <;> cases stamp
  obtain ⟨⟨⟩, b, valid, time⟩ := EST.bind_ok.mp result
  exact ⟨b, valid, time⟩

end Hydra.Web.Jobsets.RouteLoad
