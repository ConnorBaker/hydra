module

public import HydraPlanning.PhaseTelemetry.Projection
public import HydraFoundation.Config
public import HydraFoundationAlgebras.NonEmpty
import HydraFoundation.Hex
import HydraSql.Batch
import Std.Time

/-! Acquire historical profiles from native files or a Tribuchet archive
and project them onto the configured planning grid. -/

namespace Hydra.Scheduler.PhaseTelemetry

open Lean
open Hydra.Usage.PhaseProfile

/-- Source of historical profiles for `generate`. Replaces two parallel
optional file paths so invalid combinations are unrepresentable. -/
public inductive Source where
  /-- Native JSON profile file. -/
  | native (file : System.FilePath)
  /-- Existing Tribuchet SQLite archive database. -/
  | tribuchet (database : System.FilePath)
  deriving DecidableEq, Repr

/-- Length-indexed aligned profile vectors guaranteeing nonemptiness and
equal length across all four columns before constructing `Point`s. -/
private structure ProfileColumns where
  count : Nat
  nonEmpty : 0 < count
  running : Vector Nat count
  cpu : Vector Nat count
  runnable : Vector Nat count
  memory : Vector Nat count

private def ProfileColumns.toNonEmpty (cols : ProfileColumns) :
    Hydra.NonEmpty Point :=
  let sampled (value : Nat) : Option Nat := if value == 0 then none else some value
  let pointAt (i : Fin cols.count) : Point :=
    ⟨cols.running[i], some cols.cpu[i], sampled cols.runnable[i], sampled cols.memory[i]⟩
  let head := pointAt ⟨0, cols.nonEmpty⟩
  let tail := (List.finRange cols.count).tail.map pointAt
  ⟨head, tail⟩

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

private def decodeColumns (row : ArchiveRow) : Except String ProfileColumns := do
  let running ← readArray row.running
  let cpu ← readArray row.cpu
  let runnable ← readArray row.runnable
  let memory ← readArray row.memory
  if hpos : 0 < running.size then
    if hcpu : cpu.size = running.size then
      if hrun : runnable.size = running.size then
        if hmem : memory.size = running.size then
          return ⟨running.size, hpos,
            ⟨running, rfl⟩, ⟨cpu, hcpu⟩, ⟨runnable, hrun⟩, ⟨memory, hmem⟩⟩
        else throw "profile arrays are empty or have unequal lengths"
      else throw "profile arrays are empty or have unequal lengths"
    else throw "profile arrays are empty or have unequal lengths"
  else throw "profile arrays are empty or have unequal lengths"

private def ArchiveRow.profile (row : ArchiveRow) (citation : Citation) (acquiredAtMs : Nat) :
    Except String Profile := do
  unless row.worker == some citation.worker && row.workKey == some citation.key do
    throw "archived result has a different worker or work key"
  unless row.exitCode == 0 do throw "historical build was unsuccessful"
  let cols ← decodeColumns row
  let points := cols.toNonEmpty.toArray
  return ⟨⟨some row.resultRow, none, acquiredAtMs, .realization, some .running, none⟩, citation, points⟩

private def literal (value : String) : String :=
  s!"CAST(X'{Hydra.Hex.encode value.toUTF8}' AS TEXT)"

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
  let output ← Hydra.Sql.run sqlite
    #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "-readonly", "-json",
      "--", database.toString, sql] (rejectStderr := true)
  if output.isEmpty then throw (IO.userError "no matching archived profile")
  let rows : Array ArchiveRow ← IO.ofExcept (Json.parse output >>= fromJson?)
  let #[row] := rows | throw (IO.userError "expected one exact archived profile")
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  IO.ofExcept (row.profile citation acquiredAtMs)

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

/-- Resolve the mutually exclusive profile source declared in `config`. -/
public def Config.source (config : Config) : Except String Source :=
  match config.database, config.profiles with
  | none, some file => .ok (.native file)
  | some database, none => .ok (.tribuchet database)
  | _, _ => .error "configure either a native profiles file or an archive database"

public instance : FromJson Config where
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    let noRecordings := Hydra.Config.Validate.guard (!obj.contains "recordings")
      "use the aligned recording configuration"
    let gridAndGuard := (Hydra.Config.field (α := Grid) obj "grid").andThen fun grid =>
      (Hydra.Config.Validate.ofExcept (ForecastGuard.parse json (some grid.originMs))).map
        fun declared => (grid, declared)
    (fun () sqlite database profiles history (grid, declared) offers => {
      sqlite, database, profiles, history, grid, offers
      snapshotId := declared.snapshotId
      validUntilMs := declared.validUntilMs
    }) <$>
      noRecordings <*>
      Hydra.Config.optField obj "sqlite" <*>
      Hydra.Config.optField obj "database" <*>
      Hydra.Config.optField obj "profiles" <*>
      Hydra.Config.field obj "history" <*>
      gridAndGuard <*>
      Hydra.Config.field obj "offers"

private def readProfiles (file : System.FilePath) (offers : Array Offer) :
    IO (Array (Offer × Except String Profile)) := do
  let rows : Array RetainedProfile ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let acquiredAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  -- Unlike aligned recordings, a native profile must be unique within its work kind.
  let cited := Std.HashSet.ofArray (rows.map (·.citation))
  let profiles := rows.toList.groupByKey fun row => (row.citation, row.kind)
  return offers.map fun offer => (offer, do
    let matching := profiles[(offer.profile, offer.kind)]?.getD []
    if matching.isEmpty && cited.contains offer.profile then throw "profile work kind differs from the offer"
    let [row] := matching | throw "expected one exact native profile"
    return .native row acquiredAtMs)

/-- Read one history observation, report missing profiles, and emit aligned
advice compatible with the headless queue. The native file needs only Lean's
JSON reader. SQLite is used for the optional existing archive import.
Check declarations independently of the current time so historical reports
can be regenerated even after their validity interval has ended. -/
public def generate (sqlite : Option System.FilePath) (config : Config) : IO Report := do
  let declared : ForecastGuard := ⟨config.snapshotId, some config.grid.originMs, config.validUntilMs⟩
  IO.ofExcept declared.validate
  let offers ← match ← IO.ofExcept config.source with
    | .native file => readProfiles file config.offers
    | .tribuchet database => do
      let some sqlite := sqlite | throw (IO.userError "configure SQLite for archive import")
      config.offers.mapM fun offer => do
        let result ← (readTribuchet sqlite database offer.profile).toBaseIO
        return (offer, result.mapError IO.Error.toString)
  let report ← IO.ofExcept (project config.history config.grid offers)
  return { report with snapshotId := declared.snapshotId, validUntilMs := declared.validUntilMs }

end Hydra.Scheduler.PhaseTelemetry
