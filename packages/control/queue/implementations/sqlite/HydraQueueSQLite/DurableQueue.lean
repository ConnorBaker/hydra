module

public import HydraAdmission.LiveAdmission
public import HydraQueueSQLite.DurableQueue.Config
public import HydraQueue.DurableQueue.PinnedRoutes
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueueSQLite.DurableQueue.Capacity
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueueSQLite.DurableQueue.Cursor
public import HydraQueueNix.Planning.WorkerLocality.Grouped
public import HydraPlanning.ForecastGuard
public import HydraPlanning.PhaseAdvice
public import HydraPlanningFiles.Planning.LocalityFile
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.InputQuote
import HydraFoundation.Config
import HydraFoundation.Distinct
import HydraPlanningFiles.Planning.RecordingFile
import HydraAdmission.SweepWake
import HydraMetering.PhaseProfile
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraSqlSQLite.Client
import HydraAdmission.AdmissionReport
import HydraQueueSQLite.DurableQueue.ProposalFile
import HydraQueueSQLite.DurableQueue.Identity
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraAdmission.RetiringAdmission
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import Lean.Data.Json
import Std.Data.ExtTreeMap
import Std.Time

/-! A finite admission queue recovered from append-only, configured evaluation
and realization registrations. Its execution policies can supply aligned
forecasts. The queue commits original grants through the common admission
loop and leaves dispatch and settlement to their own authorities. -/

namespace Hydra.Controller.DurableQueue

open Hydra.Scheduler (ForecastGuard Snapshot)
open Hydra.GrantProposal (Call)
open Lean (FromJson Json fromJson? toJson)

private abbrev Placement := LiveAdmission.Placement UInt64 UInt64 String
private abbrev Inventory := LiveAdmission.Inventory UInt64 UInt64 String
private abbrev QueuedCall := Call UInt64 UInt64 String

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
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    ForecastCharge.mk <$> Hydra.Config.field obj "request" <*> Hydra.Config.field obj "alternative" <*>
      Hydra.Config.optField obj "machine" <*>
      Hydra.Config.Validate.ofExcept (Hydra.Usage.PhaseProfile.Kind.fromObject json) <*>
      Hydra.Config.field obj "charges"

private structure ForecastInput where
  resources : Array ForecastResource
  offers : Array ForecastCharge
  deriving FromJson

private def readForecast (file : System.FilePath) (snapshot : Snapshot)
    (logSink : String → IO Unit := IO.eprintln) :
    IO (Option (ForecastGuard × Hydra.Scheduler.PhaseAdvice.Forecast)) := OptionT.run do
  let json ← OptionT.mk ((readJsonFile (α := Json) file).toBaseIO.map Except.toOption)
  -- A raw feed has no trusted requested grid against which to check coverage.
  let obj ← OptionT.mk (pure json.getObj?.toOption)
  if obj.contains "coverage" then
    discard <| (logSink "hydra-scheduler: coverage requires a recording configuration").toBaseIO
    failure
  let applicability ← OptionT.mk (pure (ForecastGuard.parse json).toOption)
  let forecast ← OptionT.mk (pure (fromJson? (α := ForecastInput) json).toOption)
  let mut charges : Std.ExtTreeMap (String × String) ForecastCharge lexOrd.compare := {}
  for offer in forecast.offers do
    let key := (offer.request, offer.alternative)
    guard (!charges.contains key); charges := charges.insert key offer
  return (applicability, {
    snapshotId := applicability.snapshotId.getD snapshot.id
    dimensions := forecast.resources.map fun r => ⟨r.name, r.limit, r.held⟩
    charge := fun request offer => do
      let supplied ← charges[(request.id, offer.id)]?
      guard (!supplied.machine.any (· != offer.machine) && supplied.kind == request.kind)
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

private def compareForecast (clock : IO Nat) (file : System.FilePath) (planner : Planner)
    (snapshot : Snapshot) (incumbent : Snapshot.Plan) :
    OptionT IO (Hydra.Scheduler.PhaseAdvice.Advice snapshot incumbent) := do
  let (applicability, forecast) ← OptionT.mk (readForecast file snapshot)
  match prepared : Hydra.Scheduler.PhaseAdvice.prepare snapshot incumbent forecast with
  | .error _ => failure
  | .ok comparison =>
    let projected ← OptionT.mk (pure comparison.projection)
    let sample : IO (Option Nat) :=
      if applicability.validUntilMs.isNone then pure none else Except.toOption <$> clock.toBaseIO
    let before ← OptionT.lift sample
    guard (applicability.acceptsAt? snapshot.id before)
    let reply ← OptionT.lift (planner projected).toBaseIO
    let after ← OptionT.lift sample
    guard (applicability.acceptsAt? snapshot.id after)
    if let some start := before then guard (after.any (start ≤ ·))
    return .compared comparison ⟨forecast, prepared⟩ (reply.toOption.bind Except.toOption)

/-- Check the file against the hard parent snapshot. For an expiring
forecast, require nondecreasing UTC milliseconds inside the validity
interval on both sides of the comparison. Read the file afresh for
every batch. Forecasts without expiry need no wall clock. -/
public def refineForecastAt (clock : IO Nat) (path : Option System.FilePath) (planner : Planner) :
    Planning.Refinement := fun snapshot incumbent => do
  let some file := path | return .disabled
  if incumbent.selected.isEmpty then return .disabled
  return (← (compareForecast clock file planner snapshot incumbent).run).getD .unavailable

private def clockMs : IO Nat := do
  let .ofNat ms := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
    | throw (IO.userError "clock precedes the Unix epoch")
  return ms

/-- Match a protected input quote to the journal and launch bytes in a
canonical named evaluation grant. The manifest binds the machine and call. -/
public abbrev evaluationInputCost : Planning.LocalityFile.InputReader :=
  RemoteEvaluationWork.NamedCapacity.inputCost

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
  let some remote := config.remotePlanner | do ensure config.plannerWindowBytes.isNone "plannerWindowBytes requires remotePlanner"; return none
  let some openPlanner := openRemote | throw (IO.userError "no remote planner adapter supplied")
  let windowBytes := config.plannerWindowBytes.getD remote.limits.plannerWindowBytes
  ensure (0 < windowBytes && windowBytes ≤ remote.limits.requestBytes) "plannerWindowBytes must be positive and within the client request limit"
  some <$> openPlanner remote windowBytes

-- Inventory, paged scans and pending grant recovery use the same selection.
private def realizationPlacements (mode : Capacity.Mode) (intent : RealizationHandoff.SelectedIntent) :
    IO (Array Placement) :=
  placements mode intent.evidence (intent := some intent)

private def boundByKey (sqlite database : System.FilePath) (scopes : Array String) (mode : Capacity.Mode)
    (call : QueuedCall) : IO Bool := do
  if isEvaluationRequest call.key.request then
    let some (scope, run) ← SQLiteJobsetRunRegistry.byInvocation sqlite database call.key.request
      | return false
    unless scopes.any (·.toUTF8 == scope) && run.attempt.number == call.key.generation do return false
    return hasExactOffer (← placements mode run.binding (some run.attempt)) call
  let some intent ← SQLiteRealizationRegistration.byKey sqlite database call.key | return false
  return hasExactOffer (← realizationPlacements mode intent) call

private abbrev Address := UInt64 × UInt64 × UInt64

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private def address (call : QueuedCall) : Address := (call.key.request, call.key.generation, call.operation)

private abbrev Withdrawals := Std.ExtTreeMap Address QueuedCall compare

private def withdrawalIndex (rows : Array Withdrawal) : IO Withdrawals := do
  let mut index : Withdrawals := {}
  for row in rows do
    let key := address row.call
    ensure (row.call.request.expected.isNone && row.call.request.descriptor.utf8ByteSize ≤ 16384) "expected a first-grant withdrawal with a supported dispatch descriptor"
    ensure (!index.contains key) s!"multiple withdrawals for operation {row.call.operation} of request {row.call.key.request}/{row.call.key.generation}"
    index := index.insert key row.call
  return index

private def withdraws (index : Withdrawals) (call : QueuedCall) : IO Bool := do
  let some configured := index[address call]? | return false
  ensure (configured = call) s!"withdrawal for operation {call.operation} of request {call.key.request}/{call.key.generation} differs from the exact proposal"
  return true

/-- Check every requested binding before installing any permanent fences.
A matching settlement can race the operator; it never authorizes release. -/
public def checkPrepared (journal : GrantProposalJournal.Journal UInt64 UInt64 String)
    (enrolled : Call UInt64 UInt64 String → IO Bool) (calls : Array Withdrawal) : IO Unit := do
  for ⟨call⟩ in calls do
    let seen ← journal.lookup call.key call.operation
    ensure (seen.prepared == some call) "withdrawal requires the exact original named preparation"
    ensure (← enrolled call) "withdrawal requires the exact original named enrollment"

-- Check the two named pins *before* opening writers, then check them against
-- the opened handles. Carry the installer with the checked policy rather
-- than selecting the accounting mode a second time from independent flags.
private abbrev InstallRetirement := Hydra.Completion.LedgerLineage → RegistrationBinding →
  GrantProposalJournal.Journal UInt64 UInt64 String → IO Hydra.ProposalRetirement.Ledger

private def reviewWithdrawals (sqlite registrations ledger : System.FilePath) (pool : String)
    (scopes : Array String) (mode : Capacity.Mode) : mode.Withdrawals → IO (Withdrawals × InstallRetirement) :=
  match mode with
  | .unit slots => fun calls => do
    return (← withdrawalIndex calls, fun _ _ _ =>
      Hydra.Completion.ReservedSQLite.Retirement.openStore sqlite ledger pool slots.toUInt64)
  | .resources limits index exact => fun policy => do
    let pin ← Pins.readAt sqlite registrations ledger pool limits
    ensure (pin.history == policy.history && pin.scope == policy.scope)
      "withdrawals require the original named history and worker scope"
    let byKey := boundByKey sqlite registrations scopes (.resources limits index exact)
    return (← withdrawalIndex policy.calls, fun lineage binding journal => do
      ensure (lineage.identity == pin.history && binding.expected.activation == some pin.scope)
        "named queue changed after withdrawal review"
      checkPrepared journal byKey policy.calls
      binding.verify
      Hydra.Completion.ResourceReservedSQLite.openRetirement sqlite ledger pool limits lineage)

private def authorizeSubmission (binding : RegistrationBinding)
    (withdrawals : Withdrawals) (enrolled : QueuedCall → IO Bool)
    (eligibility : Option RealizationEligibility.Policy) :
    AdmissionLoop.Authorize UInt64 UInt64 String := fun call submit => do
  if ← withdraws withdrawals call then return none
  unless ← enrolled call do return none
  if let some policy := eligibility then
    unless ← policy.allows firstRealization call do return none
  -- A named ledger can pin an empty source after this scheduler opens.
  -- Once the enrollment exists, no new pin can be installed.
  binding.verify
  some <$> submit

private abbrev Observation := AdmissionLoop.Observation UInt64 UInt64 String

private def log (observations : Array Observation) (compact : Bool)
    (logSink : String → IO Unit := IO.eprintln) : IO Bool := do
  let mut failed := false
  for observation in observations do
    if let some cause := observation.unavailable then failed := true; logSink s!"hydra-scheduler: {cause}"
    if compact then
      if let .submission call (.submitted attempt _) := observation then
        if let .ok (.grant (.recorded (.granted assignment))) := attempt.result then
          IO.println (Json.mkObj [("request", toJson (toString call.key.request)), ("generation", toJson (toString call.key.generation)),
            ("operation", toJson (toString call.operation)), ("assignment", toJson (toString assignment))]).compress
  return failed

private def logRetiring (sweep : RetiringAdmission.Sweep) (compact : Bool)
    (logSink : String → IO Unit := IO.eprintln) : IO Bool := do
  let mut failed ← log sweep.admission compact logSink
  for event in sweep.retirement do
    match event with
    | .observed _ (.error cause) | .policyFailed _ cause | .withdrawal _ (.error cause) => failed := true; logSink s!"hydra-scheduler: {cause}"
    | _ => pure ()
  return failed

private def selectLiveComparison (config : Config) (live : Option LiveComparison)
    (observeWorker : Option Planning.WorkerLocality.Observe) (observeGroup : Option Planning.WorkerLocality.ObserveGroup) : IO (Option LiveComparison) := do
  ensure (!(live.isSome && config.recordingForecast.isSome)) "configure either a recording forecast or a live comparison"
  let live := live <|> config.recordingForecast.map (Planning.RecordingFile.refine clockMs)
  ensure (!(live.isSome && config.localityForecast.isSome)) "configure localityForecast without a recording forecast or live comparison"
  let live := live <|> config.localityForecast.map (Planning.LocalityFile.refineWithInput (config.resourceLimits.map fun _ => evaluationInputCost) clockMs)
  let live ← match config.workerLocality with
    | none => pure live
    | some comparison =>
      ensure (!live.isSome && config.forecast.isNone) "configure workerLocality without other placement comparisons"
      let some policy := config.realizationEligibility | throw (IO.userError "workerLocality requires realizationEligibility")
      let some observe := observeWorker | throw (IO.userError "workerLocality requires a worker observation adapter")
      let limits := comparison.toConfig; IO.ofExcept (limits.validate policy)
      match comparison.accounting with
      | .perOffer => pure (some (Planning.WorkerLocality.refine IO.monoMsNow limits policy observe))
      | .perStore =>
        IO.ofExcept (Planning.WorkerLocality.Grouped.validate policy)
        let some group := observeGroup | throw (IO.userError "workerLocality perStore requires a group observation adapter")
        pure (some (Planning.WorkerLocality.Grouped.refine IO.monoMsNow limits policy observe group))
  ensure (!(live.isSome && config.forecast.isSome)) "configure only one forecast or live comparison"
  return live

/-- Observe registrations on startup and after periodic wakes. A run's
binding and a realization intent's evidence carry the trusted immutable
placement enrollment. This scope uses distinct request-ID ranges for the
two registration authorities. Only a fresh selection from a full sweep
carries its own enrollment. Pages require a point check even for a fresh
selection; retries always check membership. Explicit withdrawals use the
retirement-aware adapter to fence exact retained preparations.

A live comparison replaces the manual forecast. It runs only for checked
nonempty plans. A failed comparison retains the first proposal. The optional
route reader filters both work kinds and runs again before authorization.
Its default leaves all registered routes available for the other checks. -/
public def run (config : Config) (once : Bool)
    (openRemote : Option OpenRemotePlanner := none) (live : Option LiveComparison := none)
    (observeWorker : Option Planning.WorkerLocality.Observe := none)
    (observeGroup : Option Planning.WorkerLocality.ObserveGroup := none)
    (routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := pure fun _ => true)
    (directory : Option PinnedRoutes := none)
    (logSink : String → IO Unit := IO.eprintln) : IO AdmissionLoop.Exit := do
  ensure (!(config.requiresDirectory && directory.isNone)) "executorDirectory requires a directory adapter"
  ensure (!(directory.isSome && config.resourceLimits.isNone)) "executorDirectory requires a named queue"
  let live ← selectLiveComparison config live observeWorker observeGroup
  let sqlite ← resolveSQLite config.sqlite "set HYDRA_SCHEDULER_SQLITE or configure an absolute SQLite executable"
  checkAbsPaths #[sqlite, config.registrations, config.ledger] "configure absolute SQLite executable, registration, and authority paths"
  let interval := config.interval.getD 1000
  ensure (interval > 0 && interval < UInt32.size) "configure a positive uint32 polling interval"
  ensure (!(config.realizationEligibility.isSome && config.resourceLimits.isNone)) "realizationEligibility requires a named capacity queue"
  let eligible := config.realizationEligibility.map (·.forOffers firstRealization)
  let mode := config.mode
  IO.ofExcept (mode.validate config.pool)
  ensure config.evaluationScopes.allDistinct "configure each evaluation registration scope once"
  ensure (!config.registrationPageSize.any (fun l => l == 0 || l > 256)) "registrationPageSize must be in 1 through 256"
  ensure (!config.reportAuthority.any (·.trimAscii.isEmpty)) "reportAuthority requires a nonempty logical authority label"
  let remote ← selectRemote config openRemote
  let withdrawals ← config.withdrawals.mapM
    (reviewWithdrawals sqlite config.registrations config.ledger config.pool config.evaluationScopes mode)
  let evaluator ← SQLiteJobsetRunRegistry.openReader sqlite config.registrations
  let realizations ← SQLiteRealizationRegistration.openRegistration sqlite config.registrations firstRealization lastRealization
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite config.ledger config.pool
  mode.bind sqlite config.ledger
  let (authority, capacity) ← match mode with
    | .unit slots =>
      let store ← Hydra.Completion.ReservedSQLite.openStore sqlite config.ledger config.pool slots.toUInt64
      pure (store, LiveAdmission.unitCapacity store config.pool slots)
    | .resources limits .. =>
      let store ← Hydra.Completion.ResourceReservedSQLite.openStore sqlite config.ledger config.pool limits
      pure (store.authority, Capacity.observeNamed store)
  let some lineage := authority.lineage | throw (IO.userError "missing scheduler ledger lineage")
  let binding ← SQLiteIdentity.openBinding sqlite config.registrations config.ledger config.resourceLimits.isSome lineage
  if config.resourceLimits.isSome then Hydra.Agent.Recovery.prepareNamedSQLite sqlite config.ledger
  let ledgerIdentity := binding.expected.activation
  let routes ← match directory with
    | none => pure routes
    | some guard =>
      let id := guard.identity
      ensure (NamedRealizationConsumer.origin authority.lineage == some (id.domain, id.history) && ledgerIdentity == some id.scope)
        "executor directory differs from the opened reservation history or activation"
      pure do
        let (allowed, active) := (← routes, ← guard.read)
        NamedRealizationConsumer.verifySQLite id sqlite config.ledger
        return fun call => allowed call && active call
  let paged ← config.registrationPageSize.mapM fun limit => do
    let cursor ← SQLiteCursor.openRegistrationPages sqlite config.ledger config.evaluationScopes
    let reader : RegistrationReader := {
      latestInvocation := SQLiteJobsetRunRegistry.latestInvocation sqlite config.registrations
      evaluationPage := fun scope after _ limit => evaluator.page scope after limit
      lastRequest := SQLiteRealizationRegistration.lastRequest sqlite config.registrations
      realizationPage := fun after _ limit => SQLiteRealizationRegistration.page sqlite config.registrations (if after == 0 then none else some after) limit }
    return registrationPage cursor (reader.sources mode config.evaluationScopes limit)
  let page ← IO.mkRef (none : Option RegistrationPage); let pageAdvanced ← IO.mkRef false
  let reportedEnd ← IO.mkRef (none : Option String); let tick ← IO.mkRef (0 : Nat)
  let openSweep ← match remote with
    | none => pure <| pure inlinePlanner
    | some remote =>
      let observe ← if paged.isSome then
        pure (pure { after := none, advance := fun last => reportedEnd.set (some last) *> pure true, orderedPage := true })
        else SQLiteCursor.openScope sqlite config.ledger config.evaluationScopes
      pure (remote observe)
  let report := (← config.reportAuthority.mapM fun label => do
    let pMode : AdmissionReport.PlannerMode := if config.remotePlanner.isSome then .remote else if config.forecast.isSome || live.isSome then .forecastConfigured else .inline
    match ← (AdmissionReport.Session.open label config.pool pMode).toBaseIO with
    | .ok session => return some session
    | .error _ => discard <| (logSink "hydra-scheduler: could not initialize diagnostics").toBaseIO; return none).join
  let recorder ← config.proposalDirectory.mapM fun dir => do
    let some activation := ledgerIdentity | throw (IO.userError "proposalDirectory requires named reservations")
    ensure dir.isAbsolute "expected a named queue and absolute proposal directory"
    return (← IO.mkRef (#[] : Array ProposalBatch.Row), ProposalFile.writer dir ⟨lineage.identity, activation, config.pool⟩)
  let diagnostics := report.map (·.observePlanning tick.get)
  let observePlanning := recorder.elim diagnostics fun (pending, _) => some fun obs => do
    if let some observe := diagnostics then observe obs
    ProposalBatch.capture pending obs
  let failed ← IO.mkRef false; let observed ← IO.mkRef none; let sweepPlanner ← IO.mkRef (none : Option Planner)
  let planner : Planner := fun snapshot => do
    let current ← match ← sweepPlanner.get with | some c => pure c | none => let c ← openSweep; sweepPlanner.set (some c); pure c
    current snapshot
  -- Reuse the opened sweep for both calls. Planning checked the incumbent
  -- before entering this callback. Advice.result_refines preserves that
  -- validation, so the same page advances once even on comparison failure.
  let refine (lineage : Option Hydra.Completion.LedgerLineage) : Planning.OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
    let advice ← match live with
      | none => refineForecast config.forecast planner offers.snapshot incumbent
      | some compare => if incumbent.selected.isEmpty then pure .disabled else pure ((← (compare lineage config.pool planner offers incumbent).toBaseIO).toOption.getD .unavailable)
    if let some p ← page.get then
      unless ← pageAdvanced.get do advancePage p offers.snapshot remote.isSome (← reportedEnd.get); pageAdvanced.set true
    return advice
  let wake ← if config.wakeOnRegistrationChange && !once && config.registrations != config.ledger then SweepWake.file config.registrations else pure SweepWake.disabled
  let byKey := boundByKey sqlite config.registrations config.evaluationScopes mode
  let capture : IO (Inventory × (QueuedCall → IO Bool)) := do
    if let some frame ← observed.get then return frame
    wake.arm
    if let some observe := paged then
      let current ← observe; let frame := (⟨toString (← tick.get), current.work⟩, byKey)
      page.set (some current); observed.set (some frame); return frame
    let mut evaluations := #[]
    for scope in config.evaluationScopes do
      evaluations := evaluations ++ (← LiveAdmission.evaluations evaluator scope.toUTF8
        (fun _ run => ⟨run.attempt.invocation, run.attempt.number⟩) (fun _ run => placements mode run.binding (some run.attempt)))
    let realizations ← LiveAdmission.realizations realizations (realizationPlacements mode)
    let iteration ← tick.get
    let (first, second) := if iteration % 2 == 0 then (evaluations, realizations) else (realizations, evaluations)
    let work := (first.toList.zipWithAll (·.toList ++ ·.toList) second.toList).flatten.toArray
    let calls := LiveAdmission.firstCalls work
    let frame := (⟨toString iteration, work⟩, fun call => pure (LiveAdmission.offeredFirst calls call))
    observed.set (some frame); return frame
  let inventory := Prod.fst <$> capture
  -- A pending call need not be on this page, or wait for a page capture.
  let enrolled := if paged.isSome then byKey else fun call => do (← capture).2 call
  let check := fun lookup =>
    authorizeSubmission binding ((withdrawals.map Prod.fst).getD {}) lookup config.realizationEligibility
  let authorize := check enrolled
  let selected := if paged.isSome then authorize else check (fun _ => pure true)
  let waitNext : IO AdmissionLoop.Next := do
    if once then return .stop
    observed.set none; sweepPlanner.set none; page.set none; pageAdvanced.set false; reportedEnd.set none
    tick.modify (· + 1); wake.wait (IO.sleep interval.toUInt32); return .reconcile
  let observe := fun (sweep : RetiringAdmission.Sweep) => do
    if let some (pending, write) := recorder then ProposalBatch.flush pending write
    if let some session := report then session.finish (← tick.get) sweep.admission sweep.retirement
    failed.set (← logRetiring sweep config.reportAuthority.isNone logSink)
  let advice := some (refine authority.lineage)
  let exit ← match withdrawals with
    | none =>
      ensure ((← Hydra.Sql.SQLite.query sqlite config.ledger s!"SELECT EXISTS(SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = '{lineage.domain}_retirements');") == "0")
        "this ledger requires retirement-aware admission; configure withdrawals for its capacity mode"
      LiveAdmission.runUsing journal authority capacity inventory planner authorize waitNext
        (fun events => observe ⟨#[], events⟩) observePlanning advice eligible routes (authorizeSelected := selected)
    | some (index, install) =>
      let retirement ← install lineage binding journal
      RetiringAdmission.run journal retirement capacity inventory planner
        (fun call => do
          if ← withdraws index call then
            binding.verify
            return .withdraw
          return if ← enrolled call then .retry else .wait)
        authorize waitNext observe observePlanning advice eligible routes (authorizeSelected := selected)
  ensure (!(once && (← failed.get))) "the admission pass had unavailable observations"
  return exit

/-- Read a queue configuration and run the configured admission scope. -/
public def runFile (file : System.FilePath) (once : Bool)
    (openRemote : Option OpenRemotePlanner := none) (live : Option LiveComparison := none)
    (observeWorker : Option Planning.WorkerLocality.Observe := none)
    (observeGroup : Option Planning.WorkerLocality.ObserveGroup := none)
    (openDirectory : Option (Json → Config → IO PinnedRoutes) := none) : IO AdmissionLoop.Exit := do
  let json ← readJsonFile (α := Json) file
  let config : Config ← IO.ofExcept (fromJson? json)
  let directory ← if config.requiresDirectory then openDirectory.mapM (· json config) else pure none
  run config once openRemote live observeWorker observeGroup (directory := directory)

end Hydra.Controller.DurableQueue
