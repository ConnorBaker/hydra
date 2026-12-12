module

public import Hydra.Scheduler.ForecastGuard
public import Hydra.Scheduler.PhaseAdvice
public import Hydra.Usage.PhaseProfile
public import Lean.Data.Json
import Hydra.Completion.Sql
import Std.Data.HashSet.Basic
import Std.Time

/-! Project observed evaluation and realization profiles onto a caller-supplied planning grid.
The projection is placement advice. Current held load and equipment limits
come from the caller. Offered runs align at the planning origin. -/

namespace Hydra.Scheduler.PhaseTelemetry

open Lean
open Hydra.Usage.PhaseProfile
export Hydra.Usage.PhaseProfile (Clock Point Citation Execution RetainedProfile)

/-- Keep consumed CPU distinct from observed runnable demand. -/
public inductive Metric where
  | cpuMilli
  | runnableMilli
  | memoryBytes
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, FromJson, ToJson

/-- A measurement basis shared by independently identified providers. -/
public structure Measurement where
  /-- The population over which the requested series is measured. -/
  domain : Domain
  /-- The memory basis for a byte series. Other series need only the domain. -/
  memoryBasis : Option MemoryBasis
  deriving FromJson, ToJson

/-- An acquired history record. The Tribuchet archive supplies a result row
identity. A native profile supplies its physical execution binding. -/
public structure Profile where
  citation : Citation
  resultRow : Option Nat
  execution : Option Execution
  acquiredAtMs : Nat
  points : Array Point
  clock : Option Clock
  scope : Option Scope
  kind : Kind

private structure ArchiveRow where
  resultRow : Nat
  exitCode : Int
  worker : Option String
  workKey : Option String
  running : String
  cpu : String
  runnable : String
  memory : String
  deriving FromJson

private def readArray (json : String) : Except String (Array Nat) := Json.parse json >>= fromJson?

private def ArchiveRow.profile (row : ArchiveRow) (citation : Citation) (acquiredAtMs : Nat) :
    Except String Profile := do
  unless row.worker == some citation.worker && row.workKey == some citation.key do
    throw "archived result has a different worker or work key"
  unless row.exitCode == 0 do throw "historical build was unsuccessful"
  let running ← readArray row.running
  let cpu ← readArray row.cpu
  let runnable ← readArray row.runnable
  let memory ← readArray row.memory
  unless !running.isEmpty && running.size == cpu.size && cpu.size == runnable.size &&
      runnable.size == memory.size do
    throw "profile arrays are empty or have unequal lengths"
  let sampled (value : Nat) := if value == 0 then none else some value
  let points : Array Point := running.mapIdx fun index usec =>
    ⟨usec, some cpu[index]!, sampled runnable[index]!, sampled memory[index]!⟩
  return ⟨citation, some row.resultRow, none, acquiredAtMs, points, some .running, none, .realization⟩

private def literal (value : String) : String :=
  s!"CAST(X'{Hydra.Completion.Sql.encodeBlob value.toUTF8}' AS TEXT)"

/-- Read a committed Tribuchet integration-branch profile by exact archive
binder. The join rejects ambiguous records and requires the observed worker and
key. The upstream archive does not store the original physical `RunId`. -/
public def readTribuchet (sqlite database : System.FilePath) (citation : Citation) : IO Profile := do
  let sql := s!"
    SELECT r.id AS resultRow, r.exit_code AS exitCode, r.worker AS worker,
      r.key AS workKey, p.running_usec AS running,
      p.cpu_usec AS cpu, p.runnable AS runnable, p.memory AS memory
    FROM result r JOIN profile p ON p.at_ms = r.at_ms AND p.id = r.build
    WHERE r.at_ms = {citation.recordedAtMs} AND r.build = {literal citation.build}
    LIMIT 2;"
  let output ← Hydra.Completion.Sql.run sqlite
    #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "-readonly", "-json",
      "--", database.toString, sql] (rejectStderr := true)
  if output.isEmpty then throw (IO.userError "no matching archived profile")
  let rows : Array ArchiveRow ← IO.ofExcept (Json.parse output >>= fromJson?)
  let #[row] := rows | throw (IO.userError "expected one exact archived profile")
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  IO.ofExcept (row.profile citation acquiredAtMs)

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

/-- Read a native profile file or optionally import from one SQLite archive. -/
public structure Config where
  sqlite : Option System.FilePath
  database : Option System.FilePath
  profiles : Option System.FilePath
  history : String
  grid : Grid
  offers : Array Offer
  /-- Restrict the forecast to this exact planning observation. -/
  snapshotId : Option String := none
  /-- Exclusive end of the optional validity interval starting at grid.originMs. -/
  validUntilMs : Option Nat := none

public instance : FromJson Config where
  fromJson? json := do
    if (← json.getObj?).contains "recordings" then throw "use the aligned recording configuration"
    let grid ← json.getObjValAs? Grid "grid"
    let declared ← ForecastGuard.parse json (some grid.originMs)
    return {
      sqlite := ← fromJson? (json.getObjValD "sqlite")
      database := ← fromJson? (json.getObjValD "database")
      profiles := ← fromJson? (json.getObjValD "profiles")
      history := ← json.getObjValAs? String "history"
      grid
      offers := ← json.getObjValAs? (Array Offer) "offers"
      snapshotId := declared.snapshotId
      validUntilMs := declared.validUntilMs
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
public structure Observed where
  offer : Offer
  resultRow : Option Nat
  execution : Option Execution
  acquiredAtMs : Nat
  trackedUsec : Nat
  kind : Kind
  clock : Option Clock
  scope : Option Scope
  deriving ToJson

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

/-- Round interval CPU averages up to milli-threads and keep sampled gauges in their original units. -/
public def pointValue (point : Point) : Metric → Option Nat
  | .cpuMilli => do
    guard (point.runningUsec != 0)
    let cpuUsec ← point.cpuUsec
    return (cpuUsec * 1000 + point.runningUsec - 1) / point.runningUsec
  | .runnableMilli => point.runnableMilli
  | .memoryBytes => point.memoryBytes

private structure Window where
  start : Nat
  stop : Nat
  point : Point

private def windows (profile : Profile) : Array Window × Nat :=
  profile.points.foldl (fun (windows, start) point =>
    let stop := start + point.runningUsec
    (windows.push ⟨start, stop, point⟩, stop)) (#[], 0)

private def estimate (offer : Offer) (metric : Metric) (beginUsec endUsec profileEnd : Nat)
    (history : Array Window) : Except String Nat := do
  unless endUsec ≤ profileEnd || offer.assumeFinished do throw "slot extends past the tracked profile"
  let mut maximum := 0
  for window in history do
    let intersects := if window.start == window.stop then
      beginUsec ≤ window.start && window.start < endUsec
      else window.start < endUsec && beginUsec < window.stop
    if intersects then
      let some value := pointValue window.point metric | throw "profile point has no usable reading"
      maximum := max maximum value
  return maximum

private def issue (offer : Offer) (dimension : Option String) (reason : String) : Issue :=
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
    if metrics.contains (series.worker, series.metric) then throw "duplicate worker metric"
    metrics := metrics.insert (series.worker, series.metric)

/-- Build the finite placement feed. Worker dimensions outside an offer's
destination contribute zero. Destination readings use the grid clock and
series measurement basis, with omissions reported per affected dimension.
This projection is unguarded. Use generate for configured restrictions. -/
public def project (history : String) (grid : Grid)
    (offers : Array (Offer × Except String Profile)) : Except String Report := do
  grid.validate history
  let mut resources := #[]
  let mut issues := #[]
  for series in grid.series do
    for (held, index) in series.held.zipIdx do
      let resource := name series.worker series.metric index
      match held with
      | some value => resources := resources.push (⟨resource, series.limit, value⟩ : Snapshot.Resource)
      | none => issues := issues.push ⟨none, none, some resource, "held load is unavailable"⟩
  let baselineComplete := issues.isEmpty
  let mut keys : Std.HashSet (String × String) := {}
  let mut complete : Array Charges := #[]
  let mut observed : Array Observed := #[]
  for (offer, archived) in offers do
    let key := (offer.request, offer.alternative)
    unless !offer.request.trimAscii.isEmpty && !offer.alternative.trimAscii.isEmpty do
      throw "blank plan offer identifier"
    if keys.contains key then throw "duplicate plan offer"
    keys := keys.insert key
    let profile ← match archived with
      | .ok profile => pure profile
      | .error reason =>
        issues := issues.push (issue offer none reason)
        continue
    if let .error reason := checkAttribution offer profile then
      issues := issues.push (issue offer none reason)
      continue
    if profile.citation.recordedAtMs > grid.originMs then
      issues := issues.push (issue offer none "profile was recorded after the planning origin")
      continue
    if !grid.series.any (·.worker == offer.profile.worker) then
      issues := issues.push (issue offer none "no destination worker metrics")
      continue
    let (span, profileEnd) := windows profile
    if profileEnd == 0 then
      issues := issues.push (issue offer none "profile has no measured time span")
      continue
    observed := observed.push
      ⟨offer, profile.resultRow, profile.execution, profile.acquiredAtMs, profileEnd, profile.kind,
        profile.clock, profile.scope⟩
    let mut charges := #[]
    for series in grid.series do
      let compatibility := checkMeasurement grid.clock series offer profile
      for index in Array.range grid.slots do
        let start := grid.slotUsec * index
        let estimated := if series.worker != offer.profile.worker then .ok 0
          else compatibility *> estimate offer series.metric start (start + grid.slotUsec) profileEnd span
        match estimated with
        | .ok value => charges := charges.push value
        | .error reason => issues := issues.push (issue offer (some (name series.worker series.metric index)) reason)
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

private def readProfiles (file : System.FilePath) (offers : Array Offer) :
    IO (Array (Offer × Except String Profile)) := do
  let rows : Array RetainedProfile ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  return offers.map fun offer => (offer, do
    let cited := rows.filter (·.citation == offer.profile)
    let matching := cited.filter (·.kind == offer.kind)
    if matching.isEmpty && !cited.isEmpty then throw "profile work kind differs from the offer"
    let #[row] := matching | throw "expected one exact native profile"
    return ⟨row.citation, none, some row.execution, acquiredAtMs, row.points, row.clock, row.scope, row.kind⟩)

/-- Read one history observation, report missing profiles, and emit aligned
advice compatible with the headless queue. The native file needs only Lean's
JSON reader. SQLite is used for the optional existing archive import.
Check declarations independently of the current time so historical reports
can be regenerated even after their validity interval has ended. -/
public def generate (sqlite : Option System.FilePath) (config : Config) : IO Report := do
  let declared : ForecastGuard := ⟨config.snapshotId, some config.grid.originMs, config.validUntilMs⟩
  IO.ofExcept declared.validate
  let offers ← match config.database, config.profiles with
    | none, some file => readProfiles file config.offers
    | some database, none => do
      let some sqlite := sqlite | throw (IO.userError "configure SQLite for archive import")
      config.offers.mapM fun offer => do
        let result ← (readTribuchet sqlite database offer.profile).toBaseIO
        return (offer, result.mapError IO.Error.toString)
    | _, _ => throw (IO.userError "configure either a native profiles file or an archive database")
  let report ← IO.ofExcept (project config.history config.grid offers)
  return { report with snapshotId := declared.snapshotId, validUntilMs := declared.validUntilMs }

/-- Check the declaration for this observation at conversion time. A declared
expiry requires the caller's current Unix time in milliseconds. Missing time
or a failed check makes comparison unavailable. The pure forecast carries no
clock, so convert again for each use. -/
public def Report.forecast (report : Report) (snapshotId : String)
    (nowMs : Option Nat := none) : PhaseAdvice.Forecast :=
  if !report.forecastGuard.acceptsAt? snapshotId nowMs then
    ⟨snapshotId, #[], fun _ _ => none⟩
  else ⟨snapshotId, report.resources, fun request alternative => do
    let kind : Kind := match request.kind with
      | .evaluation => .evaluation
      | .realization => .realization
    let offer ← report.offers.find? fun offer => offer.request == request.id &&
      offer.alternative == alternative.id && offer.machine == alternative.machine && offer.kind == kind
    return offer.charges⟩

/-- A rejected report cannot change a checked plan for this snapshot,
even if a planner supplies a reply without a comparison snapshot. -/
public theorem Report.prepare_rejected (report : Report) (snapshot : Snapshot)
    (incumbent : Snapshot.Plan) (nowMs : Option Nat)
    (valid : snapshot.validate incumbent = .ok ())
    (rejected : report.forecastGuard.acceptsAt? snapshot.id nowMs = false) :
    ∃ comparison,
      PhaseAdvice.prepare snapshot incumbent (report.forecast snapshot.id nowMs) = .ok comparison ∧
      comparison.projection = none ∧
      ∀ reply, PhaseAdvice.finishObserved comparison reply = (incumbent, .unavailable) := by
  apply PhaseAdvice.prepare_empty_dimensions snapshot incumbent _ valid
  simp [forecast, rejected]

end Hydra.Scheduler.PhaseTelemetry
