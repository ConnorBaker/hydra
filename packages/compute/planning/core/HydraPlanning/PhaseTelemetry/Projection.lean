module

public import HydraPlanning.ForecastGuard
public import HydraPlanning.PhaseTelemetry.Metric
public import HydraPlacementApi.Snapshot.Basic
import HydraMetering.PhaseAlignment
import Std.Data.HashSet.Basic

/-! Project observed evaluation and realization profiles onto a caller-supplied planning grid.
The projection is placement advice. Current held load and equipment limits
come from the caller. Offered runs align at the planning origin. -/

namespace Hydra.Scheduler.PhaseTelemetry

open Lean
open Hydra.Usage.PhaseProfile
export Hydra.Usage.PhaseProfile (Clock Point Citation Execution RetainedProfile)

/-- Shared provenance metadata carried by both acquired `Profile` records and
projected `Observed` summaries. -/
public structure Provenance where
  resultRow : Option Nat
  execution : Option Execution
  acquiredAtMs : Nat
  kind : Kind
  clock : Option Clock
  scope : Option Scope
  deriving ToJson

/-- An acquired history record. The Tribuchet archive supplies a result row
identity. A native profile supplies its physical execution binding. -/
public structure Profile extends Provenance where
  citation : Citation
  points : Array Point

/-- Carry a native producer's attribution unchanged through acquisition. -/
@[expose] public def Profile.native (p : RetainedProfile) (acquiredAtMs : Nat) : Profile :=
  ⟨⟨none, some p.execution, acquiredAtMs, p.kind, p.clock, p.scope⟩, p.citation, p.points⟩

/-- A worker and metric series. Each held value comes from the caller's
planning observation. A missing value disables the legacy forecast.
An aligned recording comparison omits the affected metric and slot
across destinations if the missing value belongs to an offered worker. -/
public structure Series where
  worker : String
  metric : Metric
  limit : Nat
  held : Array (Option Nat)
  /-- The common basis of this series's held values, limit, and projected readings. -/
  measurement : Option Measurement := none
  deriving FromJson, ToJson

/-- All slot offsets are relative to the planning origin given by the caller. -/
public structure Grid where
  originMs : Nat
  slotUsec : Nat
  slots : Nat
  series : Array Series
  /-- One time axis for all series. An omitted axis leaves projection unavailable. -/
  clock : Option Clock := none
  deriving FromJson

/-- The explicit mapping from a planning offer to one historical control run. -/
public structure Offer where
  /-- The request in the current planning window. -/
  request : String
  /-- The candidate placement of that request. -/
  alternative : String
  /-- An optional advisory assumption that the future run ends at the end of
  the archived tracked span. Without it, cells beyond that span are missing. -/
  assumeFinished : Bool
  /-- The retained observation used to estimate this placement's demand. -/
  profile : Citation
  /-- A caller's interpretation of a legacy archive record whose measured scope
  was not stored. Native records keep their producer-supplied scope. -/
  archiveMeasurement : Option Measurement := none
  /-- Evaluation requires an explicit match with the recorded work kind. -/
  kind : Kind := .realization
  deriving ToJson

public instance : FromJson Offer where
  fromJson? json := do
    return {
      request := ← json.getObjValAs? String "request"
      alternative := ← json.getObjValAs? String "alternative"
      assumeFinished := ← json.getObjValAs? Bool "assumeFinished"
      profile := ← json.getObjValAs? Citation "profile"
      archiveMeasurement := ← fromJson? (json.getObjValD "archiveMeasurement")
      kind := ← Kind.fromObject json
    }

/-- Shared forecast resource identity for a worker, metric and grid slot. -/
public def name (worker : String) (metric : Metric) (slot : Nat) : String :=
  "phase:" ++ (toJson (worker, metric, slot)).compress

/-- One omitted quantity, with its exact offer and dimension when applicable. -/
public structure Issue where
  request : Option String
  alternative : Option String
  dimension : Option String
  reason : String
  deriving ToJson

/-- One complete forecast vector. Partial vectors are reported separately. -/
public structure Charges where
  request : String
  alternative : String
  machine : String
  kind : Kind
  charges : Array Nat
  deriving ToJson

/-- Retain correlation even if some projected cells could not be supplied. -/
public structure Observed extends Provenance where
  offer : Offer
  trackedUsec : Nat
  deriving ToJson

/-- Summarize the measured portion without changing its provenance. -/
public def Profile.observe (p : Profile) (offer : Offer) : Observed :=
  ⟨p.toProvenance, offer, p.points.foldl (fun n point => n + point.runningUsec) 0⟩

/-- The `resources` and `offers` fields match the durable queue forecast file.
A report retains the input series, including missing held values. Only
the exported resources and their matching charges enter the comparison.
The queue checks any snapshotId separately from the optional validity
interval beginning at the grid origin emitted as originMs. PhaseAdvice.prepare
validates the projected snapshot. -/
public structure Report where
  history : String
  originMs : Nat
  slotUsec : Nat
  slots : Nat
  clock : Option Clock
  series : Array Series
  resources : Array Snapshot.Resource
  offers : Array Charges
  observed : Array Observed
  issues : Array Issue
  /-- The optional exact observation required for use. -/
  snapshotId : Option String := none
  /-- Without this declaration, originMs describes alignment alone. -/
  validUntilMs : Option Nat := none

/-- Recover the declarations emitted with this report. -/
public def Report.forecastGuard (report : Report) : ForecastGuard :=
  ⟨report.snapshotId, some report.originMs, report.validUntilMs⟩

public instance : ToJson Report where
  toJson report := Json.mkObj <| report.forecastGuard.fields ++ [
    ("history", toJson report.history), ("originMs", toJson report.originMs),
    ("slotUsec", toJson report.slotUsec), ("slots", toJson report.slots),
    ("clock", toJson report.clock), ("series", toJson report.series),
    ("resources", toJson (report.resources.map fun resource => Json.mkObj [
      ("name", toJson resource.name), ("limit", toJson resource.limit), ("held", toJson resource.held)])),
    ("offers", toJson report.offers), ("observed", toJson report.observed), ("issues", toJson report.issues)]

public def Offer.issue (offer : Offer) (dimension : Option String) (reason : String) : Issue :=
  ⟨some offer.request, some offer.alternative, dimension, reason⟩

/-- Check a profile against the proposed clock, measurement domain and memory basis. -/
public def checkMeasurement (clock : Option Clock) (series : Series) (offer : Offer)
    (profile : Profile) : Except String Unit := do
  let some expectedClock := clock | throw "grid clock is unavailable"
  let some profileClock := profile.clock | throw "profile clock is unavailable"
  unless profileClock == expectedClock do throw "profile clock is incompatible with the grid"
  let some expected := series.measurement | throw "grid measurement domain is unavailable"
  let actual := match profile.scope with
    | some scope => some ({ domain := scope.domain, memoryBasis := scope.memoryBasis } : Measurement)
    | none => if profile.resultRow.isSome then offer.archiveMeasurement else none
  let some actual := actual | throw "profile measurement domain is unavailable"
  unless actual.domain == expected.domain do throw "profile measurement domain is incompatible with the grid"
  if series.metric == .memoryBytes then
    let some expectedMemory := expected.memoryBasis | throw "grid memory basis is unavailable"
    let some actualMemory := actual.memoryBasis | throw "profile memory basis is unavailable"
    unless actualMemory == expectedMemory do throw "profile memory basis is incompatible with the grid"

private def checkAttribution (offer : Offer) (profile : Profile) : Except String Unit := do
  unless profile.citation == offer.profile do throw "mismatched profile citation"
  unless profile.kind == offer.kind do throw "profile work kind differs from the offer"
  if profile.resultRow.isSome then
    unless profile.kind == .realization && profile.execution.isNone do
      throw "archived build profiles require realization provenance"
  else
    let some binding := profile.execution | throw "native profile lacks an exact execution binding"
    RetainedProfile.validate
      ⟨profile.citation, binding, profile.points, profile.clock, profile.scope, profile.kind⟩

/-- Validate the history name, grid shape and unique worker metrics before
projection. Each slot needs a held entry, which may be unknown. Projection
checks measurement compatibility and decides which dimensions to export. -/
public def Grid.validate (grid : Grid) (history : String) : Except String Unit := do
  unless !history.trimAscii.isEmpty && grid.slotUsec > 0 && grid.slots > 0 && !grid.series.isEmpty do
    throw "expected a history, positive grid dimensions, and at least one worker metric"
  let mut metrics : Std.HashSet (String × Metric) := {}
  for series in grid.series do
    unless !series.worker.trimAscii.isEmpty && series.held.size == grid.slots do
      throw "each worker metric needs one held reading per slot"
    let (duplicate, next) := metrics.containsThenInsert (series.worker, series.metric)
    if duplicate then throw "duplicate worker metric"
    metrics := next

public def Grid.destinations (grid : Grid) : Std.HashSet String :=
  Std.HashSet.ofArray (grid.series.map (·.worker))

/-- Both projectors require a nonblank, distinct placement within each request. -/
public def checkOffers {α} (offers : Array α) (key : α → String × String) : Except String Unit := do
  let mut keys : Std.HashSet (String × String) := {}
  for offer in offers do
    let id := key offer
    if id.1.trimAscii.isEmpty || id.2.trimAscii.isEmpty then throw "blank plan offer identifier"
    let (duplicate, next) := keys.containsThenInsert id
    if duplicate then throw "duplicate plan offer"
    keys := next

/-- Build the finite placement feed. Worker dimensions outside an offer's
destination contribute zero. Destination readings use the grid clock and
series measurement basis, with omissions reported per affected dimension.
This projection is unguarded. The history reader applies configured restrictions. -/
public def project (history : String) (grid : Grid)
    (offers : Array (Offer × Except String Profile)) : Except String Report := do
  grid.validate history
  checkOffers offers fun (o, _) => (o.request, o.alternative)
  let workers := grid.destinations
  let mut resources := #[]
  let mut issues := #[]
  for series in grid.series do
    for (held, index) in series.held.zipIdx do
      let resource := name series.worker series.metric index
      match held with
      | some value => resources := resources.push (⟨resource, series.limit, value⟩ : Snapshot.Resource)
      | none => issues := issues.push ⟨none, none, some resource, "held load is unavailable"⟩
  let baselineComplete := issues.isEmpty
  let mut complete : Array Charges := #[]
  let mut observed : Array Observed := #[]
  for (offer, archived) in offers do
    let profile ← match archived with
      | .ok profile => pure profile
      | .error reason =>
        issues := issues.push (offer.issue none reason)
        continue
    if let .error reason := checkAttribution offer profile then
      issues := issues.push (offer.issue none reason)
      continue
    if profile.citation.recordedAtMs > grid.originMs then
      issues := issues.push (offer.issue none "profile was recorded after the planning origin")
      continue
    if !workers.contains offer.profile.worker then
      issues := issues.push (offer.issue none "no destination worker metrics")
      continue
    let summary := profile.observe offer
    if summary.trackedUsec == 0 then
      issues := issues.push (offer.issue none "profile has no measured time span")
      continue
    observed := observed.push summary
    let mut charges := #[]
    for series in grid.series do
      if series.worker != offer.profile.worker then
        charges := charges ++ Array.replicate grid.slots 0
      else if let .error reason := checkMeasurement grid.clock series offer profile then
        for index in Array.range grid.slots do
          issues := issues.push (offer.issue (some (name series.worker series.metric index)) reason)
      else
        let cells := Hydra.Usage.PhaseAlignment.sweepSeries profile.points
          (fun point => pointValue point series.metric)
          grid.slotUsec grid.slots offer.assumeFinished
        for (estimated, index) in cells.zipIdx do
          match estimated with
          | .ok value => charges := charges.push value
          | .error reason => issues := issues.push (offer.issue (some (name series.worker series.metric index)) reason)
    if baselineComplete && charges.size == resources.size then
      complete := complete.push {
        request := offer.request
        alternative := offer.alternative
        machine := offer.profile.worker
        kind := profile.kind
        charges
      }
  return ⟨history, grid.originMs, grid.slotUsec, grid.slots, grid.clock, grid.series,
    if baselineComplete then resources else #[], complete, observed, issues, none, none⟩

end Hydra.Scheduler.PhaseTelemetry
