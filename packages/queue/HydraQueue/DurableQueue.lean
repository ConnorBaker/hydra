module

public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.RealizationEligibility
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.Capacity
public import HydraQueue.NamedRealizationConsumer.SQLite
public import HydraQueue.DurableQueue.SQLiteCursor
public import HydraQueue.Planning.WorkerLocality.Grouped
public import HydraForecast.ForecastGuard
public import HydraForecast.PhaseAdvice
public import HydraPlacementRpcConfig.RemotePlanner
import HydraPlanning.Planning.RecordingFile
import HydraPlanning.Planning.LocalityFile
import HydraAdmission.SweepWake
import HydraMetering.PhaseProfile
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletion.ReservedSQLite
import HydraCompletion.ResourceReservedSQLite
import HydraSql.SQLiteHistory
import HydraAdmission.AdmissionReport
import HydraQueue.DurableQueue.SQLiteIdentity
import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RetiringAdmission
import HydraAdmission.SQLiteGrantProposalJournal
import HydraRegistry.SQLiteJobsetRunRegistry
import HydraRegistry.SQLiteRealizationRegistration
import Lean.Data.Json
import Std.Time

/-! A finite admission queue recovered from append-only, configured evaluation
and realization registrations. Its execution policies can supply aligned
forecasts. The queue commits original grants through the common admission
loop and leaves dispatch and settlement to their own authorities. -/

namespace Hydra.Controller.DurableQueue

open Hydra.Scheduler (ForecastGuard Snapshot)
open Hydra.GrantProposal (Call)
open Lean (FromJson Json ToJson fromJson? toJson)

private abbrev Placement := LiveAdmission.Placement UInt64 UInt64 String
private abbrev Inventory := LiveAdmission.Inventory UInt64 UInt64 String
private abbrev QueuedCall := Call UInt64 UInt64 String

private def parsePlacement (mode : Capacity.Mode) (json : Json) : Except String Placement :=
  return ⟨← json.getObjValAs? String "id", ← json.getObjValAs? String "worker",
    ← json.getObjValAs? UInt64 "operation", ← json.getObjValAs? UInt64 "claimant", ← mode.descriptor json⟩

/-- The first realization identity in this queue's assigned namespace.
SQLite evaluation invocations occupy the positive signed 64-bit range. -/
public def firstRealization : UInt64 := 9223372036854775808

/-- The last realization identity in this queue's assigned namespace. -/
public def lastRealization : UInt64 := 18446744073709551615

/-- A trusted request to withdraw one exact first-grant proposal. -/
public structure Withdrawal where
  /-- The request generation, operation identity, and original grant inputs. -/
  call : Call UInt64 UInt64 String

public instance : FromJson Withdrawal where
  fromJson? json := do
    let identityField (field : String) : Except String UInt64 := do
      let encoded ← json.getObjValAs? String field
      let value ← fromJson? (α := UInt64) (toJson encoded)
      unless toString value == encoded do
        throw s!"expected a canonical decimal string for withdrawal {field}"
      return value
    let request ← identityField "request"
    let generation ← identityField "generation"
    let operation ← identityField "operation"
    let claimant ← identityField "claimant"
    let descriptor ← json.getObjValAs? String "descriptor"
    unless (← json.getObj?).size == 5 do
      throw "unexpected fields in first-grant withdrawal"
    return ⟨⟨⟨request, generation⟩, operation, ⟨claimant, none, descriptor⟩⟩⟩

/-- An external placement service speaking Hydra's native scheduler protocol. -/
public abbrev RemotePlanner := Hydra.Scheduler.RemotePlanner

/-- Which missing-input estimate must support a proposed move. -/
public inductive Accounting where
  /-- Sum the observations for the selected offers. -/
  | perOffer
  /-- Additionally require a strict improvement counting shared inputs once per receiving store. -/
  | perStore

/-- Worker comparison limits and the queue's choice of accounting. -/
public structure WorkerComparison extends Planning.WorkerLocality.Config where
  /-- Existing configurations use the additive comparison. -/
  accounting : Accounting := .perOffer

public instance : FromJson WorkerComparison where
  fromJson? json := do
    let limits ← fromJson? (α := Planning.WorkerLocality.Config) json
    let fields ← json.getObj?
    let accounting ← match fields.get? "accounting" with
      | none | some (.str "perOffer") => pure Accounting.perOffer
      | some (.str "perStore") => pure Accounting.perStore
      | _ => throw "workerLocality.accounting must be perOffer or perStore"
    unless fields.size == (if fields.contains "accounting" then 3 else 2) do
      throw "unexpected fields in workerLocality"
    return ⟨limits, accounting⟩

/-- Source and admission authority configuration for one dedicated queue. -/
public structure Config where
  /-- An explicitly configured SQLite executable. The Nix app supplies a default. -/
  sqlite : Option System.FilePath := none
  /-- The shared durable trigger and intent registration file. -/
  registrations : System.FilePath
  /-- The reserved grant and caller journal file shared by all queue replicas. -/
  ledger : System.FilePath
  /-- The retained resource name used by the scoped authority. -/
  pool : String
  /-- The immutable unit pool limit, when named resource limits are absent. -/
  slots : Nat := 0
  /-- Immutable named capacity bounds, in place of `slots`. -/
  resourceLimits : Option (Array Hydra.Completion.ResourceReservation.Limit) := none
  /-- Optional system check at proposal and submission for named realizations. -/
  realizationEligibility : Option RealizationEligibility.Policy := none
  /-- UTF-8 encodings of the evaluation registration scopes served here. -/
  evaluationScopes : Array String
  /-- Optional maximum registrations per fresh sweep from one cyclic source. -/
  registrationPageSize : Option Nat := none
  /-- Optional file supplying fresh placement estimates on each planning pass. -/
  forecast : Option System.FilePath := none
  /-- Protected recording forecast manifest with local grant bindings.
  Its reader has the same file access as the queue. -/
  recordingForecast : Option System.FilePath := none
  /-- Protected transfer estimates for one cheaper placement attempt. -/
  localityForecast : Option System.FilePath := none
  /-- Observe missing derivation data on the eligible workers before comparison. -/
  workerLocality : Option WorkerComparison := none
  /-- Optional remote placement service in place of the inline planner. -/
  remotePlanner : Option RemotePlanner := none
  /-- Optional protobuf window size for the remote queue, within the client request limit. -/
  plannerWindowBytes : Option Nat := none
  /-- Delay in milliseconds between observations, defaulting to one second. -/
  interval : Option Nat := none
  /-- Skip at most one delay on a changed registration file timestamp.
  Suitable for fast local metadata reads. Normal polling remains required. -/
  wakeOnRegistrationChange : Bool := false
  /-- Enable or resume durable retirement, with permission for these exact calls. -/
  withdrawals : Option (Array Withdrawal) := none
  /-- Emit structured diagnostics to stdout under this logical authority label. -/
  reportAuthority : Option String := none
  /-- Fail closed when a configured directory has no adapter. -/
  requiresDirectory : Bool := false

public instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    let slots ← json.getObjValAs? (Option Nat) "slots"
    let resourceLimits ← json.getObjValAs?
      (Option (Array Hydra.Completion.ResourceReservation.Limit)) "resourceLimits"
    unless slots.isSome != resourceLimits.isSome do
      throw "configure exactly one of slots and resourceLimits"
    return {
      sqlite := ← json.getObjValAs? (Option System.FilePath) "sqlite"
      registrations := ← json.getObjValAs? System.FilePath "registrations"
      ledger := ← json.getObjValAs? System.FilePath "ledger"
      pool := ← json.getObjValAs? String "pool"
      slots := slots.getD 0
      resourceLimits
      realizationEligibility := ← RealizationEligibility.read json
      evaluationScopes := ← json.getObjValAs? (Array String) "evaluationScopes"
      registrationPageSize := ← json.getObjValAs? (Option Nat) "registrationPageSize"
      forecast := ← json.getObjValAs? (Option System.FilePath) "forecast"
      recordingForecast := ← json.getObjValAs? (Option System.FilePath) "recordingForecast"
      localityForecast := ← json.getObjValAs? (Option System.FilePath) "localityForecast"
      workerLocality := ← (fields.get? "workerLocality").mapM fromJson?
      remotePlanner := ← json.getObjValAs? (Option RemotePlanner) "remotePlanner"
      plannerWindowBytes := ← json.getObjValAs? (Option Nat) "plannerWindowBytes"
      interval := ← json.getObjValAs? (Option Nat) "interval"
      wakeOnRegistrationChange := (← json.getObjValAs? (Option Bool) "wakeOnRegistrationChange").getD false
      withdrawals := ← (fields.get? "withdrawals").mapM fromJson?
      requiresDirectory := fields.contains "executorDirectory"
      reportAuthority := ← json.getObjValAs? (Option String) "reportAuthority" }

private structure ForecastResource where
  name : String
  limit : Nat
  held : Nat
  deriving FromJson

private structure ForecastCharge where
  request : String
  alternative : String
  machine : Option String
  kind : Hydra.Usage.PhaseProfile.Kind
  charges : Array Nat

private instance : FromJson ForecastCharge where
  fromJson? json := do
    return ⟨← json.getObjValAs? String "request", ← json.getObjValAs? String "alternative",
      ← json.getObjValAs? (Option String) "machine", ← Hydra.Usage.PhaseProfile.Kind.fromObject json,
      ← json.getObjValAs? (Array Nat) "charges"⟩

private structure ForecastInput where
  resources : Array ForecastResource
  offers : Array ForecastCharge
  deriving FromJson

private def readJson [FromJson α] (file : System.FilePath) : IO α := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

private def readForecast (file : System.FilePath) (snapshot : Snapshot) :
    IO (Option (ForecastGuard × Hydra.Scheduler.PhaseAdvice.Forecast)) := do
  let .ok json ← (readJson (α := Json) file).toBaseIO | return none
  -- A raw feed has no trusted requested grid against which to check coverage.
  if (json.getObjVal? "coverage").isOk then
    discard <| (IO.eprintln "hydra-scheduler: coverage requires a recording configuration").toBaseIO
    return none
  let .ok applicability := ForecastGuard.parse json | return none
  let .ok forecast := fromJson? (α := ForecastInput) json | return none
  let mut charges : Std.HashMap (String × String) ForecastCharge := {}
  for offer in forecast.offers do
    let key := (offer.request, offer.alternative)
    if charges.contains key then return none
    charges := charges.insert key offer
  return some (applicability, {
    snapshotId := applicability.snapshotId.getD snapshot.id
    dimensions := forecast.resources.map fun resource => ⟨resource.name, resource.limit, resource.held⟩
    charge := fun request offer => do
      let supplied ← charges[(request.id, offer.id)]?
      let kind : Hydra.Usage.PhaseProfile.Kind := match request.kind with
        | .evaluation => .evaluation
        | .realization => .realization
      guard (!supplied.machine.any (· != offer.machine) && supplied.kind == kind)
      return supplied.charges })

/-- A placement advisory backend, checked against the offered snapshot before any grant. -/
public abbrev Planner := Snapshot → IO (Except String Snapshot.Plan)

/-- A library-supplied comparison receives the opened authority's lineage,
the reservation pool and this sweep's planner. It must verify the lineage
and obtain evidence for this offer capture before using measurements.
Missing evidence should return unavailable advice. -/
public abbrev LiveComparison :=
  Option Hydra.Completion.LedgerLineage → String → Planner →
    Planning.OfferedRefinement UInt64 UInt64 String

private def applicable (g : ForecastGuard) (snapshot : Snapshot) (clock : IO Nat) : IO Bool := do
  let now ← if g.validUntilMs.isSome then do
      pure (← clock.toBaseIO).toOption
    else pure none
  return g.acceptsAt? snapshot.id now

/-- Check the file against the hard parent snapshot. For an expiring
forecast, sample UTC epoch milliseconds immediately before the comparison
call and again after it returns. Either missing or out-of-window reading
makes the comparison unavailable. Read the file afresh for every batch. -/
public def refineForecastAt (clock : IO Nat) (path : Option System.FilePath) (planner : Planner) :
    Planning.Refinement :=
  fun snapshot incumbent => do
    let some file := path | return .disabled
    if incumbent.selected.isEmpty then return .disabled
    let some (applicability, forecast) ← readForecast file snapshot | return .unavailable
    match prepared : Hydra.Scheduler.PhaseAdvice.prepare snapshot incumbent forecast with
    | .error _ => return .unavailable
    | .ok comparison =>
      let some projected := comparison.projection | return .unavailable
      unless ← applicable applicability snapshot clock do return .unavailable
      let reply ← (planner projected).toBaseIO
      unless ← applicable applicability snapshot clock do return .unavailable
      return .compared comparison ⟨forecast, prepared⟩ (reply.toOption.bind Except.toOption)

private def clockMs : IO Nat := do
  let .ofNat ms := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
    | throw (IO.userError "clock precedes the Unix epoch")
  return ms

/-- Compare placements for a checked, nonempty incumbent. Only explicit
expiry requires a wall clock. An origin alone retains offline semantics. -/
public def refineForecast (path : Option System.FilePath) (planner : Planner) : Planning.Refinement :=
  refineForecastAt clockMs path planner

/-- Run the chosen planner on hard capacity first. Optional phase estimates
can change the placement of that same ordered work. A failed comparison
leaves the checked first answer available, including for a remote planner. -/
public def withForecast (path : Option System.FilePath) (planner : Planner) : Planner := fun snapshot => do
  let original ← planner snapshot
  let .ok incumbent := original | return original
  if let .error reason := snapshot.validate incumbent then return .error reason
  return .ok (← refineForecast path planner snapshot incumbent).result.1

private def inlinePlanner : Planner := fun snapshot => pure snapshot.plan

/-- The inline planner uses the same optional comparison as remote planners. -/
public def planLocal (path : Option System.FilePath) : Planner :=
  withForecast path inlinePlanner

/-- Open a planner at the first fresh planning batch of each sweep. All
policy-deferral retries in that sweep use the opened planner. -/
public abbrev PlannerSweep := IO Planner

/-- Validate and configure the deployment's remote planner, then attach its
ledger-backed cursor observer at queue startup. -/
public abbrev OpenRemotePlanner := RemotePlanner → Nat → IO (IO WindowCursor → PlannerSweep)

private def selectRemote (config : Config) (openRemote : Option OpenRemotePlanner) :
    IO (Option (IO WindowCursor → PlannerSweep)) := do
  let some remote := config.remotePlanner | do
    if config.plannerWindowBytes.isSome then
      throw (IO.userError "plannerWindowBytes requires remotePlanner")
    return none
  let some openPlanner := openRemote | throw (IO.userError "no remote planner adapter supplied")
  let defaultWindow := min remote.limits.requestBytes Hydra.Scheduler.Envelope.defaultBytes
  let windowBytes := config.plannerWindowBytes.getD defaultWindow
  unless 0 < windowBytes && windowBytes ≤ remote.limits.requestBytes do
    throw (IO.userError "plannerWindowBytes must be positive and within the client request limit")
  some <$> openPlanner remote windowBytes

private def placements (mode : Capacity.Mode) (binding : ByteArray)
    (evaluation : Option Hydra.Evaluator.Journal.Attempt := none)
    (intent : Option RegistrationSql.SelectedIntent := none) : IO (Array Placement) := do
  let decoded : Except String (Array Placement) := do
    let some text := String.fromUTF8? binding | throw "expected UTF-8 enrollment"
    let json ← Json.parse text
    let json ← evaluation.elim (.ok json) (EvaluationEnrollment.expand json)
    let rows ← (← json.getObjValAs? (Array Json) "placements").mapM (parsePlacement mode)
    unless rows.all (fun row => !row.id.trimAscii.isEmpty && !row.worker.trimAscii.isEmpty) do
      throw "expected named worker alternatives"
    unless (rows.toList.map (·.id)).eraseDups.length == rows.size &&
        (rows.toList.map (·.operation)).eraseDups.length == rows.size do
      throw "alternative and operation identities must be distinct within one registration"
    match mode, intent with
    | .named _, some selection =>
      return RealizationEnrollment.filter selection (← RealizationEnrollment.citation json) rows
    | _, _ => return rows
  match decoded with
  | .ok decoded => return decoded
  | .error reason =>
    let kind := if evaluation.isSome then "evaluation" else "realization"
    IO.eprintln s!"hydra-scheduler: ignored {kind} enrollment: {reason}"
    return #[]

-- Inventory, paged scans and pending grant recovery use the same selection.
private def realizationPlacements (mode : Capacity.Mode) (intent : RegistrationSql.SelectedIntent) :
    IO (Array Placement) :=
  placements mode intent.evidence (intent := some intent)

private def bound (inventory : Inventory) (call : QueuedCall) : Bool :=
  inventory.work.any fun work => work.key == call.key && hasExactOffer work.placements call

private abbrev Work := LiveAdmission.Work UInt64 UInt64 String

private structure PagePosition where
  nextSource : Nat
  after : Array UInt64
  -- Legacy cursors retain every anchor but have no cuts yet. Zero means
  -- that a source has not started a round or had no rows at its last turn.
  through : Option (Array UInt64)
  deriving FromJson, ToJson

private structure RegistrationSource where
  latest : IO (Option UInt64)
  readPage : (after through : UInt64) → IO (Array Work)

private structure RegistrationPage where
  cursor : WindowCursor
  position : PagePosition
  work : Array Work

private def registrationPage (observe : IO WindowCursor)
    (sources : Array RegistrationSource) : IO RegistrationPage := do
  let cursor ← observe
  let position ← match cursor.after with
    | none => pure (⟨0, Array.replicate sources.size 0, none⟩ : PagePosition)
    | some encoded => IO.ofExcept (Json.parse encoded >>= fromJson?)
  let cuts := position.through.getD (Array.replicate sources.size 0)
  let i := position.nextSource
  unless position.after.size == sources.size && cuts.size == sources.size && i < sources.size do
    throw (IO.userError "invalid retained registration scan position")
  let some source := sources[i]? | throw (IO.userError "missing registration source")
  let previous := position.after[i]!
  -- Anchor the round once, then let only consideration advance the cursor.
  -- On upgrade, finish any suffix above the old anchor before wrapping.
  let retained := cuts[i]!
  let cut ← if retained == 0 || previous == retained then
      pure ((← source.latest).getD 0)
    else pure retained
  if previous > cut then throw (IO.userError "registration history behind retained cursor")
  let after := if previous == retained || previous == cut then 0 else previous
  let work ← if cut == 0 then pure #[] else source.readPage after cut
  if work.isEmpty && after < cut then throw (IO.userError "missing retained registration suffix")
  return ⟨cursor, { position with through := some (cuts.set! i cut) }, work⟩

private def advancePage (page : RegistrationPage) (snapshot : Snapshot) (remote : Bool)
    (reportedEnd : Option String) : IO Unit := do
  let ready := snapshot.requests.map (·.id)
  let count ← if !remote || ready.isEmpty then pure ready.size else do
    let some i := reportedEnd.bind (fun last => ready.findIdx? (· == last))
      | throw (IO.userError "remote planner did not report the considered registration prefix")
    pure (i + 1)
  let unconsidered := Std.HashSet.ofList (ready.extract count).toList
  let mut after := (0 : UInt64)
  for row in page.work do
    if unconsidered.contains (Planning.requestId row.key) then break
    after := row.key.request
  let source := page.position.nextSource
  let marker := { page.position with
    nextSource := (source + 1) % page.position.after.size
    after := page.position.after.set! source after }
  discard <| page.cursor.advance (toJson marker).compress

private def boundByKey (sqlite database : System.FilePath) (scopes : Array String) (mode : Capacity.Mode)
    (call : QueuedCall) : IO Bool := do
  if call.key.request < firstRealization then
    let some (scope, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite database call.key.request
      | return false
    unless scopes.any (·.toUTF8 == scope) && run.attempt.number == call.key.generation do return false
    return hasExactOffer (← placements mode run.binding (some run.attempt)) call
  let some intent ← SQLiteRealizationRegistration.byKey sqlite database call.key | return false
  return hasExactOffer (← realizationPlacements mode intent) call

private abbrev Address := UInt64 × UInt64 × UInt64

private def address (call : QueuedCall) : Address :=
  (call.key.request, call.key.generation, call.operation)

private def withdrawalIndex (rows : Array Withdrawal) : IO (Std.HashMap Address QueuedCall) := do
  let mut index : Std.HashMap Address QueuedCall := {}
  for row in rows do
    let key := address row.call
    unless row.call.request.expected.isNone && row.call.request.descriptor.utf8ByteSize ≤ 16384 do
      throw (IO.userError "expected a first-grant withdrawal with a supported dispatch descriptor")
    if index.contains key then
      throw (IO.userError s!"multiple withdrawals for operation {row.call.operation} of request {row.call.key.request}/{row.call.key.generation}")
    index := index.insert key row.call
  return index

private def withdraws (index : Std.HashMap Address QueuedCall) (call : QueuedCall) : IO Bool := do
  let some configured := index[address call]? | return false
  unless configured = call do
    throw (IO.userError s!"withdrawal for operation {call.operation} of request {call.key.request}/{call.key.generation} differs from the exact proposal")
  return true

private abbrev Observation := AdmissionLoop.Observation UInt64 UInt64 String

private def unavailable : Observation → Option IO.Error
  | .pendingReadFailed cause | .candidateReadFailed cause | .authorizationFailed _ cause
  | .recovered _ (.journalReadFailed cause) | .recovered _ (.lookedUp (.error cause) _)
  | .recovered _ (.lookedUp _ (some (.error cause)))
  | .submission _ (.preparationUncertain cause) | .submission _ (.submitted _ (some (.error cause))) =>
    some cause
  | .submission _ (.submitted attempt _) =>
    match attempt.result with
    | .error cause => some cause
    | .ok _ => none
  | _ => none

private def log (observations : Array Observation) (compact : Bool) : IO Bool := do
  let mut failed := false
  for observation in observations do
    if let some cause := unavailable observation then
      failed := true
      IO.eprintln s!"hydra-scheduler: {cause}"
    if compact then
      if let .submission call (.submitted attempt _) := observation then
        if let .ok (.grant (.recorded (.granted assignment))) := attempt.result then
          IO.println (Json.mkObj [
            ("request", toJson (toString call.key.request)),
            ("generation", toJson (toString call.key.generation)),
            ("operation", toJson (toString call.operation)),
            ("assignment", toJson (toString assignment))]).compress
  return failed

private def logRetiring (sweep : RetiringAdmission.Sweep) (compact : Bool) : IO Bool := do
  let mut failed ← log sweep.admission compact
  for event in sweep.retirement do
    match event with
    | .observed _ (.error cause) | .policyFailed _ cause | .withdrawal _ (.error cause) =>
      failed := true
      IO.eprintln s!"hydra-scheduler: {cause}"
    | _ => pure ()
  return failed

private def requireOrdinary (sqlite ledger : System.FilePath) : IO Unit := do
  let enabled ← Hydra.Completion.SQLiteHistory.query sqlite ledger
    "SELECT EXISTS(SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'hydra_reserved_retirements');"
  unless enabled == "0" do
    throw (IO.userError "this ledger requires retirement-aware admission; configure withdrawals (possibly [])")

/-- Bind a route reader to the exact named ledger and activation observed
when the directory was opened. -/
public structure PinnedRoutes where
  identity : NamedRealizationConsumer.Identity
  read : IO (LiveAdmission.Routes UInt64 UInt64 String)

/-- Observe registrations on startup and after periodic wakes. A run's
binding and a realization intent's evidence carry the trusted immutable
placement enrollment. This scope uses distinct request-ID ranges for the
two registration authorities. Authorization rechecks binding membership before
submitting a pending or newly selected proposal. Explicit withdrawals use the
retirement-aware adapter to fence exact retained preparations.

A live comparison replaces the manual forecast. It runs only for checked
nonempty plans. A failed comparison retains the first proposal. The optional
route reader filters both work kinds and runs again before authorization.
Its default leaves all registered routes available for the other checks. -/
public def run (config : Config) (once : Bool)
    (openRemote : Option OpenRemotePlanner := none)
    (live : Option LiveComparison := none)
    (observeWorker : Option Planning.WorkerLocality.Observe := none)
    (observeGroup : Option Planning.WorkerLocality.ObserveGroup := none)
    (routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := pure fun _ => true)
    (directory : Option PinnedRoutes := none) : IO AdmissionLoop.Exit := do
  if config.requiresDirectory && directory.isNone then
    throw (IO.userError "executorDirectory requires a directory adapter")
  if directory.isSome && config.resourceLimits.isNone then
    throw (IO.userError "executorDirectory requires a named queue")
  if live.isSome && config.recordingForecast.isSome then
    throw (IO.userError "configure either a recording forecast or a live comparison")
  let live := live <|> config.recordingForecast.map (Planning.RecordingFile.refine clockMs)
  if live.isSome && config.localityForecast.isSome then
    throw (IO.userError "configure localityForecast without a recording forecast or live comparison")
  let live := live <|> config.localityForecast.map (Planning.LocalityFile.refine clockMs)
  let live ← match config.workerLocality with
    | none => pure live
    | some comparison => do
      if live.isSome || config.forecast.isSome then
        throw (IO.userError "configure workerLocality without other placement comparisons")
      let some policy := config.realizationEligibility
        | throw (IO.userError "workerLocality requires realizationEligibility")
      let some observe := observeWorker
        | throw (IO.userError "workerLocality requires a worker observation adapter")
      let limits := comparison.toConfig
      IO.ofExcept (limits.validate policy)
      match comparison.accounting with
      | .perOffer =>
        pure (some (Planning.WorkerLocality.refine IO.monoMsNow limits policy observe))
      | .perStore =>
        IO.ofExcept (Planning.WorkerLocality.Grouped.validate policy)
        let some group := observeGroup
          | throw (IO.userError "workerLocality perStore requires a group observation adapter")
        pure (some (Planning.WorkerLocality.Grouped.refine IO.monoMsNow limits policy observe group))
  if live.isSome && config.forecast.isSome then
    throw (IO.userError "configure only one forecast or live comparison")
  let some sqlite ← (match config.sqlite with
    | some file => pure (some file)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "set HYDRA_SCHEDULER_SQLITE or configure an absolute SQLite executable")
  unless sqlite.isAbsolute && config.registrations.isAbsolute && config.ledger.isAbsolute do
    throw (IO.userError "configure absolute SQLite executable, registration, and authority paths")
  let interval := config.interval.getD 1000
  unless interval > 0 && interval < UInt32.size do
    throw (IO.userError "configure a positive uint32 polling interval")
  if config.resourceLimits.isSome && (config.slots != 0 || config.withdrawals.isSome) then
    throw (IO.userError "named capacity requires a queue without unit slots or retirement policy")
  if config.realizationEligibility.isSome && config.resourceLimits.isNone then
    throw (IO.userError "realizationEligibility requires a named capacity queue")
  let eligible := config.realizationEligibility.map (·.forOffers firstRealization)
  let mode := config.resourceLimits.elim (.unit config.slots) Capacity.Mode.named
  IO.ofExcept (mode.validate config.pool)
  unless (config.evaluationScopes.toList.eraseDups.length == config.evaluationScopes.size) do
    throw (IO.userError "configure each evaluation registration scope once")
  if config.registrationPageSize.any (fun limit => limit == 0 || limit > 256) then
    throw (IO.userError "registrationPageSize must be in 1 through 256")
  if config.reportAuthority.any (·.trimAscii.isEmpty) then
    throw (IO.userError "reportAuthority requires a nonempty logical authority label")
  let remote ← selectRemote config openRemote
  let withdrawals ← config.withdrawals.mapM withdrawalIndex
  let evaluator ← SQLiteJobsetRunRegistry.openReader sqlite config.registrations
  let realizations ← SQLiteRealizationRegistration.openRegistration sqlite config.registrations
    firstRealization lastRealization
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite config.ledger config.pool
  mode.bind sqlite config.ledger
  let vector ← config.resourceLimits.mapM (Hydra.Completion.ResourceReservedSQLite.openStore
    sqlite config.ledger config.pool)
  let authority ← match vector with
    | none => Hydra.Completion.ReservedSQLite.openStore sqlite config.ledger config.pool config.slots.toUInt64
    | some store => pure store.authority
  SQLiteIdentity.bind sqlite config.registrations config.ledger vector.isSome
  let ledgerIdentity ← vector.mapM fun _ => do
    Hydra.Agent.Recovery.prepareNamedSQLite sqlite config.ledger
    Hydra.Agent.ReservationScope.readNamedSQLite sqlite config.ledger
  let routes ← match directory with
    | none => pure routes
    | some guard => do
      let id := guard.identity
      unless NamedRealizationConsumer.origin authority.lineage = some (id.domain, id.history) ∧
          ledgerIdentity = some id.scope do
        throw (IO.userError "executor directory differs from the opened reservation history or activation")
      pure (do
        let allowed ← routes
        let active ← guard.read
        NamedRealizationConsumer.verifySQLite id sqlite config.ledger
        return fun call => allowed call && active call)
  let paged ← config.registrationPageSize.mapM fun limit => do
    let cursor ← SQLiteCursor.openRegistrationPages sqlite config.ledger config.evaluationScopes
    let sources : Array RegistrationSource :=
      (config.evaluationScopes.qsort (· < ·)).map fun scope => {
        latest := SQLiteJobsetRunRegistry.latestInvocation sqlite config.registrations scope.toUTF8
        readPage := fun after through => do
          let rows ← evaluator.page scope.toUTF8 after limit
          (rows.takeWhile (·.2.attempt.invocation ≤ through)).mapM fun (_, run) => do
            return ⟨⟨run.attempt.invocation, run.attempt.number⟩, .evaluation,
              ← placements mode run.binding (some run.attempt)⟩ }
    let realizationSource : RegistrationSource := {
      latest := SQLiteRealizationRegistration.lastRequest sqlite config.registrations
      readPage := fun after through => do
        let rows ← SQLiteRealizationRegistration.page sqlite config.registrations
          (if after == 0 then none else some after) limit
        (rows.takeWhile (·.2.request ≤ through)).mapM fun (intent, key) => do
          return ⟨key, .realization, ← realizationPlacements mode intent⟩ }
    pure (registrationPage cursor (sources.push realizationSource))
  let page ← IO.mkRef (none : Option RegistrationPage)
  let pageAdvanced ← IO.mkRef false
  let reportedEnd ← IO.mkRef (none : Option String)
  let openSweep ← match remote with
    | none => pure <| pure inlinePlanner
    | some remote => do
      let observe ← if paged.isSome then
        pure (pure {
          after := none
          advance := fun last => reportedEnd.set (some last) *> pure true
          orderedPage := true })
        else SQLiteCursor.openScope sqlite config.ledger config.evaluationScopes
      pure (remote observe)
  let tick ← IO.mkRef (0 : Nat)
  let report ← match config.reportAuthority with
    | none => pure none
    | some authorityLabel => do
      let mode : AdmissionReport.PlannerMode :=
        if config.remotePlanner.isSome then .remote
        else if config.forecast.isSome || live.isSome then .forecastConfigured else .inline
      match ← (AdmissionReport.Session.open authorityLabel config.pool mode).toBaseIO with
      | .ok session => pure (some session)
      | .error _ =>
        discard <| (IO.eprintln "hydra-scheduler: could not initialize diagnostics").toBaseIO
        pure none
  let observePlanning := report.map (·.observePlanning tick.get)
  let failed ← IO.mkRef false
  let observed ← IO.mkRef (none : Option Inventory)
  let sweepPlanner ← IO.mkRef (none : Option Planner)
  let planner : Planner := fun snapshot => do
    let current ← match ← sweepPlanner.get with
      | some current => pure current
      | none => do
        let current ← openSweep
        sweepPlanner.set (some current)
        pure current
    current snapshot
  -- Reuse the opened sweep for both calls. Planning checked the incumbent
  -- before entering this callback. Advice.result_refines preserves that
  -- validation, so the same page advances once even on comparison failure.
  let refine (lineage : Option Hydra.Completion.LedgerLineage) :
      Planning.OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
    let advice ← match live with
      | none => refineForecast config.forecast planner offers.snapshot incumbent
      | some compare =>
        if incumbent.selected.isEmpty then pure .disabled else do
          let result ← (compare lineage config.pool planner offers incumbent).toBaseIO
          pure (result.toOption.getD .unavailable)
    if let some page ← page.get then
      unless ← pageAdvanced.get do
        advancePage page offers.snapshot remote.isSome (← reportedEnd.get)
        pageAdvanced.set true
    return advice
  let wake ← if config.wakeOnRegistrationChange && !once && config.registrations != config.ledger then
      SweepWake.file config.registrations
    else pure SweepWake.disabled
  let inventory : IO Inventory := do
    if let some frame ← observed.get then return frame
    wake.arm
    if let some observe := paged then
      let current ← observe
      let frame := ⟨toString (← tick.get), current.work⟩
      page.set (some current)
      observed.set (some frame)
      return frame
    let mut evaluations := #[]
    for scope in config.evaluationScopes do
      let rows ← LiveAdmission.evaluations evaluator scope.toUTF8
        (fun _ run => ⟨run.attempt.invocation, run.attempt.number⟩)
        (fun _ run => placements mode run.binding (some run.attempt))
      evaluations := evaluations ++ rows
    let realizations ← LiveAdmission.realizations realizations (realizationPlacements mode)
    let iteration ← tick.get
    let (first, second) := if iteration % 2 == 0 then (evaluations, realizations) else (realizations, evaluations)
    let work := (first.toList.zipWithAll (fun left right => left.toList ++ right.toList) second.toList).flatten
    let frame := ⟨toString iteration, work.toArray⟩
    observed.set (some frame)
    return frame
  let enrolled := fun call =>
    if paged.isSome then boundByKey sqlite config.registrations config.evaluationScopes mode call
    else return bound (← inventory) call
  let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun call submit => do
    if ← withdraws (withdrawals.getD {}) call then return none
    unless ← enrolled call do return none
    if let some policy := config.realizationEligibility then
      unless ← policy.allows firstRealization call do return none
    if ledgerIdentity.isSome then SQLiteIdentity.checkLedger sqlite config.registrations ledgerIdentity
    some <$> submit
  let waitNext : IO AdmissionLoop.Next := do
    if once then return .stop
    observed.set none
    sweepPlanner.set none
    page.set none
    pageAdvanced.set false
    reportedEnd.set none
    tick.modify (· + 1)
    wake.wait (IO.sleep interval.toUInt32)
    return .reconcile
  let exit ← match withdrawals with
    | none => do
      let observe := fun observations => do
        if let some session := report then session.finish (← tick.get) observations
        failed.set (← log observations config.reportAuthority.isNone)
      match vector with
      | some store =>
        LiveAdmission.runUsing journal authority (Capacity.observeNamed store) inventory planner
          authorize waitNext observe observePlanning (some (refine authority.lineage)) eligible routes
      | none =>
        requireOrdinary sqlite config.ledger
        LiveAdmission.run journal authority config.pool config.slots inventory planner
          authorize waitNext observe observePlanning (some (refine authority.lineage)) routes
    | some index => do
      let retirement ← Hydra.Completion.ReservedSQLite.Retirement.openStore sqlite config.ledger
        config.pool config.slots.toUInt64
      RetiringAdmission.run journal retirement config.pool config.slots inventory planner
        (fun call => do
          if ← withdraws index call then return .withdraw
          if ← enrolled call then return .retry
          return .wait)
        authorize waitNext (fun sweep => do
          if let some session := report then session.finish (← tick.get) sweep.admission sweep.retirement
          failed.set (← logRetiring sweep config.reportAuthority.isNone))
        observePlanning (some (refine retirement.pool.lineage)) routes
  if once && (← failed.get) then throw (IO.userError "the admission pass had unavailable observations")
  return exit

/-- Read a queue configuration and run the configured admission scope. -/
public def runFile (file : System.FilePath) (once : Bool)
    (openRemote : Option OpenRemotePlanner := none)
    (live : Option LiveComparison := none)
    (observeWorker : Option Planning.WorkerLocality.Observe := none)
    (observeGroup : Option Planning.WorkerLocality.ObserveGroup := none)
    (openDirectory : Option (Json → Config → IO PinnedRoutes) := none) : IO AdmissionLoop.Exit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let config : Config ← IO.ofExcept (fromJson? json)
  let directory ← if config.requiresDirectory then
    openDirectory.mapM (fun acquire => acquire json config)
  else pure none
  run config once openRemote live observeWorker observeGroup (directory := directory)

end Hydra.Controller.DurableQueue
