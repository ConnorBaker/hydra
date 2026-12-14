module

public import HydraForecast.PhaseTelemetry.Projection
public import HydraMetering.PhaseRecording
import HydraPlacement.CommonDimensions
import HydraMetering.PhaseAlignment
import Std.Time

/-! Replay a named history of explicitly aligned recordings. The planning
cut bounds recording age. Reading the files today cannot establish that
they were available at that cut. -/

namespace Hydra.Scheduler.RecordingForecast

open Lean Hydra.Usage PhaseRecording
open PhaseTelemetry (Grid Series Issue Charges Observed)

/-- A proposed placement and its selected recording. -/
public structure Offer where
  /-- Target request. -/
  request : String
  /-- Placement within the request. -/
  alternative : String
  /-- Microseconds from grid origin to the proposed reference event. -/
  offsetUsec : Nat
  /-- Independent target and chosen historical occurrence. -/
  selection : Selection

public instance : FromJson Offer where
  fromJson? json := do
    let fields ← json.getObj?
    if fields.contains "assumeFinished" || fields.contains "archiveMeasurement" then
      throw "recording offers cannot assume completion or override measurement scope"
    return ⟨← json.getObjValAs? String "request", ← json.getObjValAs? String "alternative",
      ← json.getObjValAs? Nat "offsetUsec", ← fromJson? json⟩

/-- Replay named observations on a proposed future grid. -/
public structure Config where
  /-- Operator's name for this history. -/
  history : String
  /-- Worker-local baselines and limits. -/
  grid : Grid
  /-- One producer envelope per file. -/
  recordings : Array System.FilePath
  /-- Time to assess recording age, in Unix milliseconds. -/
  cutMs : Nat
  /-- All alternatives participate in one comparison. -/
  offers : Array Offer
  /-- Optional restriction to a hard snapshot. -/
  snapshotId : Option String := none
  /-- Exclusive end of validity, starting at the grid origin. -/
  validUntilMs : Option Nat := none

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    if fields.contains "baseline" then throw "a metered baseline requires the queue decision clock"
    if ["profiles", "database", "sqlite", "assumeFinished"].any fields.contains then
      throw "recordings require a separate configuration from legacy profiles and archives"
    let grid ← json.getObjValAs? Grid "grid"
    let declared ← ForecastGuard.parse json (some grid.originMs)
    return {
      history := ← json.getObjValAs? String "history"
      grid
      recordings := ← json.getObjValAs? (Array System.FilePath) "recordings"
      cutMs := ← json.getObjValAs? Nat "cutMs"
      offers := ← json.getObjValAs? (Array Offer) "offers"
      snapshotId := declared.snapshotId
      validUntilMs := declared.validUntilMs
    }

/-- Inspect the reference event and measured span on the proposed grid. -/
public structure Alignment where
  /-- Request identity shared with the observation. -/
  request : String
  /-- Placement identity shared with the observation. -/
  alternative : String
  /-- Independent destination. -/
  worker : String
  /-- Expected workload class. -/
  workKey : String
  /-- Allowed age at the planning cut. -/
  maxAgeMs : Nat
  /-- Common event on the measured and proposed timelines. -/
  reference : Reference
  /-- Microseconds to the proposed event from the grid origin. -/
  offsetUsec : Nat
  /-- Recorded delay from event to initial reading. -/
  lagUsec : Nat
  /-- Microseconds from grid origin to first aligned reading. -/
  alignedUsec : Nat
  /-- Exclusive end of the observed prefix on the proposed grid, in microseconds. -/
  observedEndUsec : Nat
  /-- Why observation ended, independent of work completion. -/
  stopped : PhaseSampler.Stop
  deriving ToJson

/-- The queue-compatible report plus replay assumptions. -/
public structure Report where
  /-- Feed, provenance, diagnostics and any restrictions. -/
  report : PhaseTelemetry.Report
  /-- Caller-specified cut for recording age. -/
  cutMs : Nat
  /-- One alignment per matched observation. -/
  alignment : Array Alignment

public instance : ToJson Report where
  toJson r := ((toJson r.report).setObjValAs! "cutMs" r.cutMs).setObjValAs! "alignment" r.alignment

private structure Column where
  series : Series
  slot : Nat
  held : Option Nat

private def Column.name (c : Column) : String :=
  PhaseTelemetry.name c.series.worker c.series.metric c.slot

-- One series per worker and metric. Domain applies to every metric, but
-- charged and footprint bytes only distinguish memory observations.
private abbrev Key := PhaseTelemetry.Metric × Nat × Option PhaseProfile.Domain × Option PhaseProfile.MemoryBasis

private def Column.dimension (c : Column) : CommonDimensions.Dimension Key :=
  let domain := c.series.measurement.map (·.domain)
  let memory := if c.series.metric == .memoryBytes then
    c.series.measurement.bind (·.memoryBasis) else none
  (c.series.worker, (c.series.metric, c.slot, domain, memory), c.held)

private def Offer.observation (offer : Offer) : PhaseTelemetry.Offer :=
  ⟨offer.request, offer.alternative, false, offer.selection.profile, none, offer.selection.kind⟩

private def seriesCharges (grid : Grid) (offer : Offer) (profile : PhaseTelemetry.Profile)
    (aligned : Nat) (series : Series) : Array (Except String Nat) :=
  -- Worker-local dimensions assume no contribution on another destination.
  if series.worker != offer.selection.worker then Array.replicate series.held.size (.ok 0)
  else match PhaseTelemetry.checkMeasurement grid.clock series offer.observation profile with
  | .error reason => Array.replicate series.held.size (.error reason)
  | .ok () =>
    let cells := PhaseAlignment.sweep profile.points (fun p => PhaseTelemetry.pointValue p series.metric)
      aligned grid.slotUsec series.held.size
    cells.map fun
      | some n => .ok n
      | none => .error "slot lacks full recorded coverage or a required reading"

/-- Project a series from an already selected recording. The selection
check is separate. The proposed event and the first reading both contribute
to the offset. Missing local readings remain unavailable. -/
public def Offer.recordedCharges (offer : Offer) (grid : Grid) (recording : Recording)
    (acquiredAtMs : Nat) (series : Series) : Array (Except String Nat) :=
  let source := recording.profile
  let profile : PhaseTelemetry.Profile :=
    ⟨source.citation, none, some source.execution, acquiredAtMs, source.points,
      source.clock, source.scope, source.kind⟩
  seriesCharges grid offer profile (offer.offsetUsec + recording.offsetUsec) series

private def Offer.issue (offer : Offer) (reason : String) (dimension : Option String := none) : Issue :=
  ⟨some offer.request, some offer.alternative, dimension, reason⟩

private def Config.check (config : Config) : Except String Unit := do
  config.grid.validate config.history
  ForecastGuard.validate ⟨config.snapshotId, some config.grid.originMs, config.validUntilMs⟩
  if config.cutMs > config.grid.originMs then throw "planning cut follows grid origin"
  let mut keys : Std.HashSet (String × String) := {}
  for offer in config.offers do
    if offer.request.trimAscii.isEmpty || offer.alternative.trimAscii.isEmpty then
      throw "blank plan offer identifier"
    let key := (offer.request, offer.alternative)
    if keys.contains key then throw "duplicate plan offer"
    keys := keys.insert key

/-- Project an explicit replay, retaining only fully observed metric slots
with comparable measurement bases across every configured destination.
Every alternative needs a matching recording. A missing reading removes
that metric slot everywhere. Held load must cover the other work on the
same basis. The caller supplies the worker-local resource interpretation. -/
public def project (config : Config) (history : Array Recording) (acquiredAtMs : Nat) :
    Except String Report := do
  config.check
  let grid := config.grid
  let columns : Array Column := grid.series.flatMap fun series =>
    series.held.mapIdx fun index held => ⟨series, index, held⟩
  let workers := config.offers.map (·.selection.worker)
  let mut rows := #[]
  let mut observed : Array Observed := #[]
  let mut alignment : Array Alignment := #[]
  let mut issues : Array Issue := #[]
  for offer in config.offers do
    let selected := offer.selection
    let recording ← match selected.select history config.cutMs with
      | .ok chosen => pure chosen
      | .error reason =>
        issues := issues.push (offer.issue reason)
        rows := rows.push (Array.replicate columns.size none)
        continue
    let aligned := offer.offsetUsec + recording.offsetUsec
    let source := recording.profile
    let span := source.points.foldl (fun n p => n + p.runningUsec) 0
    observed := observed.push ⟨offer.observation, none, some source.execution, acquiredAtMs, span,
      source.kind, source.clock, source.scope⟩
    alignment := alignment.push ⟨offer.request, offer.alternative, selected.worker, selected.workKey,
      selected.maxAgeMs, recording.reference, offer.offsetUsec, recording.offsetUsec, aligned,
      aligned + span, recording.stopped⟩
    if !grid.series.any (·.worker == selected.worker) then
      issues := issues.push (offer.issue "no destination worker metrics")
    let mut row := #[]
    -- Each series emits one charge per held slot, in column order.
    let values := grid.series.flatMap (offer.recordedCharges grid recording acquiredAtMs)
    for column in columns, value in values do
      if let .error reason := value then
        issues := issues.push (offer.issue reason (some column.name))
      row := row.push value.toOption
    rows := rows.push row
  let indices := CommonDimensions.keep workers (columns.map Column.dimension) rows
  let retained := Std.HashSet.ofList indices.toList
  let mut resources : Array Snapshot.Resource := #[]
  for (column, i) in columns.zipIdx do
    if retained.contains i then
      let some held := column.held | throw "missing retained baseline"
      resources := resources.push ⟨column.name, column.series.limit, held⟩
    else
      let reason := if !workers.contains column.series.worker then "worker has no configured offers"
        else if column.held.isNone then "held load is unavailable"
        else "dimension lacks common support across offered destinations"
      issues := issues.push ⟨none, none, some column.name, reason⟩
  let mut complete : Array Charges := #[]
  unless indices.isEmpty do
    for offer in config.offers, row in rows do
      let some charges := CommonDimensions.project? indices row | throw "missing retained charge"
      complete := complete.push ⟨offer.request, offer.alternative, offer.selection.worker,
        offer.selection.kind, charges⟩
  return ⟨⟨config.history, grid.originMs, grid.slotUsec, grid.slots, grid.clock, grid.series,
    resources, complete, observed, issues, config.snapshotId, config.validUntilMs⟩, config.cutMs, alignment⟩

/-- Load the original recording files without changing their reference events. -/
public def readHistory (files : Array System.FilePath) : IO (Array Recording) :=
  files.mapM fun path => do IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)

/-- Read every configured envelope before selecting a unique citation.
Acquisition records today's read independently of the replay cut. -/
public def generate (config : Config) : IO Report := do
  IO.ofExcept config.check
  let history ← readHistory config.recordings
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  IO.ofExcept (project config history acquiredAtMs)

end Hydra.Scheduler.RecordingForecast
