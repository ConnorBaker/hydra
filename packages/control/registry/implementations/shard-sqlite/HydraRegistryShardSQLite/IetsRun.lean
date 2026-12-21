module

public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraEvaluation.ShardAuthority.Replacement
public import HydraRegistryShardSQLite.Sealing
public import HydraRegistryShardSQLite.IetsCoverage
import Batteries.Data.List.Basic
import HydraEvaluation.IetsInventoryJournal.Partition
import HydraEvaluation.IetsInventoryJournal.Reader
import Std.Data.HashMap
import Std.Data.HashSet.Basic

/-! Recover an Iets shard controller from its guarded parent and assignments.
The deployment resolves retained journal authorities to trusted endpoints.
Selection, scope, and coverage policies belong to the accepted parent. -/

namespace Hydra.Controller.ShardAuthority.IetsRun

open Hydra.Controller
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Evaluator.ShardPlanner (Geometry)
open Lean

/-- An evaluator offer. A claim persists the compiled journal identity and
its artifact origin before this endpoint may be used by the controller. -/
public structure Worker where
  authority : String
  attempt : Attempt
  originStore : String
  profile : String

/-- The same configuration must accompany a parent after a restart. Its
context identifies the accepted policies and effective evaluator environment.
The connection port associates each retained journal authority with its
trusted service independently of the network address. -/
public structure Config (StartFailure : Type) where
  parentAttempt : Attempt
  input : ParallelEvaluation.Input
  root : SQLite.Obligation
  geometry : Geometry
  chunkFor : SQLite.Obligation → Option (Fin geometry.count)
  connect : JournalBinding.Identity → IO (Option (ParallelEvaluation.Calls StartFailure))
  select : Materialize.Select
  settle : SQLite.CheckSettlement
  complete : SQLite.Parent → SQLite.Obligation →
    Array (Iets.Report × String) → IetsJournal.TerminalOutcome → Bool
  certify : Sealing.Observation → IO (Option String)
  /-- Explain an unmet finite request after complete journal replay. An
  unavailable explanation leaves the request uncertified. -/
  failedSelection : Sealing.Observation → Option String := fun _ => none
  parallelism : Nat
  pageReports : Nat
  /-- Maximum physical rows per child processed by one seal verification pass. -/
  replayReports : Nat
  /-- Use bounded durable replay for this manifest under ordinary capture. -/
  incrementalManifest : Option IetsCoverage.Manifest := none
  /-- Require these retained names in their owning mixed journals before success.
  This leaves the independent terminal failure policy available after replay. -/
  mixedManifest : Option IetsCoverage.Manifest := none
  /-- Start with one exact obligation per static chunk. With no static
  partition, the first outstanding obligation is the logical root. -/
  initialScopes : Option (Array SQLite.Obligation) := none

public def Config.parent (config : Config StartFailure) : SQLite.Parent :=
  Materialize.parentFor config.parentAttempt config.input config.root

private def Config.validPartition (config : Config StartFailure) (scopes : Array SQLite.Obligation) : Bool := Id.run do
  if scopes.size != config.geometry.count then return false
  let mut seen : Std.HashSet Nat := {}
  for scope in scopes do
    let some chunk := config.chunkFor scope | return false
    let (duplicate, next) := seen.containsThenInsert chunk.val
    if duplicate then return false
    seen := next
  return true

private def Worker.attribution (worker : Worker) (input : ParallelEvaluation.Input)
    {geometry : Geometry} (chunk : Fin geometry.count) : ParallelEvaluation.Attribution :=
  ParallelEvaluation.attributionFor input chunk worker.attempt worker.profile worker.authority worker.originStore

private structure Route (geometry : Geometry) where
  chunk : Fin geometry.count
  worker : Worker
  identity : JournalBinding.Identity
  origin : ParallelEvaluation.Attribution

private def Config.route (config : Config StartFailure) (scope : SQLite.Obligation)
    (assignment : SQLite.Assignment) : Except String (Route config.geometry) := do
  let some chunk := config.chunkFor scope | throw "scope has no configured Iets chunk"
  let identity ← JournalBinding.Identity.parse assignment.worker
  let some binding := identity.source.bind config.input.profileBindingFrom
    | throw "Iets journal binding differs from the retained operation"
  let some text := String.fromUTF8? binding | throw "Iets journal binding is not UTF-8"
  let profile ← (← Json.parse text).getObjValAs? String "profile"
  let worker : Worker := ⟨identity.authority, identity.producerAttempt, identity.originStore, profile⟩
  let origin := worker.attribution config.input chunk
  unless Materialize.workerIdentity origin == assignment.worker do
    throw "resolved Iets profile differs from the persisted assignment"
  return ⟨chunk, worker, identity, origin⟩

-- Preserve the prior producer's own profile, authority, attempt and store
-- while checking the shared evaluation settings and partition.
private def Config.checkClaim (config : Config StartFailure) : SQLite.CheckClaim :=
    fun parent scope candidate assigned => do
  unless parent == config.parent && (config.route scope candidate).isOk do return false
  return assigned.all fun (prior, assignment) => (config.route prior assignment).isOk

private def Config.readerM (parent : SQLite.Parent) (scope : SQLite.Obligation)
    (assignment : SQLite.Assignment) : OptionT (ReaderT (Config StartFailure) IO) Materialize.ReportReader := do
  let config ← read
  guard (parent = config.parent)
  let .ok route := config.route scope assignment | failure
  let calls ← liftM (m := IO) <| do
    let some calls ← config.connect route.identity
      | throw (IO.userError "assigned Iets journal is unavailable")
    return calls
  return ⟨config.input, route.origin,
    fun obligation name => obligation == scope && config.geometry.owner name == route.chunk,
    ParallelEvaluation.readerFor config.input route.chunk route.origin calls.reader⟩

private def Config.reader (config : Config StartFailure) (parent : SQLite.Parent) (scope : SQLite.Obligation)
    (assignment : SQLite.Assignment) : IO (Option Materialize.ReportReader) :=
  (Config.readerM parent scope assignment).run.run config

/-- Project the retained segmented selections to one worker. Membership
edges are unavailable here, so only explicitly selected targets are checked. -/
public def selectedJobs (geometry : Geometry) (chunk : Fin geometry.count)
    (manifest : IetsCoverage.Manifest) : List IetsInventoryJournal.JobRequirement :=
  (manifest.required.toList.filter fun expected => geometry.owner expected.name == chunk).map
    fun expected => ⟨expected.name, []⟩

private def rowBytes (rows : Array ParallelEvaluation.Row) : Array ByteArray :=
  rows.map fun
    | .report _ line => line.toUTF8
    | .inventory raw => raw

private def checkedInventories {geometry : Geometry} (route : Route geometry)
    (rows : Array ParallelEvaluation.Row) (outcome : IetsJournal.TerminalOutcome)
    (manifest : Option IetsCoverage.Manifest) : Option (Array (IetsInventory.Frame geometry) × Bool) :=
  let origin := route.origin
  let invocation : IetsInventoryJournal.Invocation geometry :=
    ⟨⟨origin.authority, origin.attempt, origin.binding⟩, route.chunk⟩
  let requirements := manifest.toList.flatMap (selectedJobs geometry route.chunk)
  IetsInventoryJournal.inspectCompleted invocation (rowBytes rows) outcome requirements

-- The compact parent input names a deployment context. Retained worker
-- bindings also pin the concrete invocation and partition. Recompile each
-- historical worker under its original scope, without contacting its endpoint.
private def Config.compatibleHistory (config : Config StartFailure)
    (view : Sealing.Observation) : Bool := Id.run do
  let mut scopes : Std.HashMap String SQLite.Obligation := {}
  for entry in view.frontier.entries do
    scopes := scopes.insert entry.obligation.id entry.obligation
  let mut seen : Std.HashSet (String × String) := {}
  for reports in #[view.canonical, view.physical] do
    for report in reports do
      let (known, next) := seen.containsThenInsert (report.shard, report.assignment.worker)
      if known then continue
      seen := next
      let some scope := scopes[report.shard]? | return false
      unless (config.route scope report.assignment).isOk do return false
  return true

private def Config.replayCheckedM (observation : Sealing.Observation)
    (checkpoints : Option (ReplayCheckpoint.Store × IetsCoverage.Manifest) := none) :
    ReaderT (Config StartFailure) (ExceptT Sealing.ReplayObstacle IO) (Array Sealing.ChildReplay × Bool) := do
  let config ← read
  let parent := observation.frontier.parent
  unless parent = config.parent && config.compatibleHistory observation do throw .uncertified
  let mut children := #[]
  let mut satisfied : Std.HashSet Nat := {}
  let mut inventories : Std.HashMap (List String) (Array (IetsInventory.Frame config.geometry)) := {}
  for entry in observation.frontier.entries do
    let some settlement := entry.terminal | throw .uncertified
    let .settle shard assignment .. := settlement | throw .uncertified
    let scope := entry.obligation
    unless shard == scope.id do throw .uncertified
    let .ok route := config.route scope assignment | throw .uncertified
    let some calls ← config.connect route.identity | throw .uncertified
    let limit := min config.pageReports (calls.maxPageReports.getD config.pageReports)
    let reader := ParallelEvaluation.readerFor config.input route.chunk route.origin calls.reader
    let resolve := fun identity => pure (if identity == route.identity then some reader else none)
    if let some (store, manifest) := checkpoints then
      let request : ReplayCheckpoint.Request :=
        ⟨parent, scope, assignment, settlement, "hydra.iets.ordinary-manifest-replay.v2"⟩
      let marker := fun outcome => if manifest.complete parent scope #[] outcome then some "completed" else none
      let inspect (row : ParallelEvaluation.Row) : Option (Option (List String × String)) := do
        let (report, _) ← row.report?
        guard (ParallelEvaluation.reportInScope config.geometry route.chunk report && manifest.allowsReport report)
        return Materialize.positiveProjection report
      match ← store.verify request resolve marker inspect limit config.replayReports with
      | .unavailable => throw .uncertified
      | .paused progress => throw (.progress shard progress)
      | .verified verified =>
        let some child := observation.checkpointReplay verified | throw .uncertified
        children := children.push child
      continue
    let complete (rows : Array ParallelEvaluation.Row) (outcome : IetsJournal.TerminalOutcome) :
        Option (Array (IetsInventory.Frame config.geometry) × Bool) := do
      let reports := rows.filterMap ParallelEvaluation.Row.report?
      guard (reports.all (fun (report, _) => ParallelEvaluation.reportInScope config.geometry route.chunk report) &&
        config.complete parent scope reports outcome)
      if config.input.inventoryRowLimit.isNone then return (#[], false)
      guard (config.mixedManifest.isNone || outcome == .completed)
      checkedInventories route rows outcome config.mixedManifest
    let (child, frames, present) ← ExceptT.mk (Sealing.replayWithin resolve parent scope assignment limit complete
      (fun row => row.report?.bind (Materialize.positiveProjection ∘ Prod.fst))
      (maxReports := some config.replayReports))
    if present then satisfied := satisfied.insert route.chunk.val
    for frame in frames do
      let path := frame.request.path
      let prior := inventories[path]?.getD #[]
      unless prior.all (·.agrees frame) do throw .uncertified
      inventories := inventories.insert path (prior.push frame)
    children := children.push child
  let selected := config.mixedManifest.all fun manifest =>
    manifest.required.all fun expected => satisfied.contains (config.geometry.owner expected.name).val
  if inventories.isEmpty then return (children, selected)
  let positivePaths := Std.HashSet.ofArray (observation.canonical.map (·.name))
  for (path, _) in inventories do
    for ancestorPath in path.inits do
      if positivePaths.contains ancestorPath || (inventories[ancestorPath]?.getD #[]).any (·.excludes path) then
        throw .uncertified
  for report in observation.canonical do
    for path in report.name.inits do
      unless (inventories[path]?.getD #[]).all (·.compatibleWithJob report.name) do throw .uncertified
  return (children, selected)

private def Config.replayChecked (config : Config StartFailure) (observation : Sealing.Observation)
    (checkpoints : Option (ReplayCheckpoint.Store × IetsCoverage.Manifest) := none) :
    IO (Except Sealing.ReplayObstacle (Array Sealing.ChildReplay × Bool)) :=
  ((Config.replayCheckedM observation checkpoints).run config).run

/-- Replay every settled journal under its retained assignment and the
configured child policy. Mixed inventories at a common path must agree where
their slices overlap, and no inventory can exclude another observed branch.
Inventories also have to agree with retained positive paths, including those
from superseded journals. These comparisons use the premise that provisioned
producers evaluate the same input and context. -/
public def Config.replayChildren (config : Config StartFailure) (observation : Sealing.Observation) :
    IO (Option (Array Sealing.ChildReplay)) :=
  (·.toOption.map Prod.fst) <$> config.replayChecked observation

private def Config.checkDecision (config : Config StartFailure)
    (checkpoints : Option (ReplayCheckpoint.Store × IetsCoverage.Manifest)) : Sealing.CheckDecision := fun observation => do
  match ← config.replayChecked observation checkpoints with
  | .error .uncertified => return .pending
  | .error (.budget detail) => return .replayBudgetExceeded detail
  | .error (.progress shard checked) => return .replayProgress shard checked
  | .ok (children, selected) =>
    if selected then
      if let some evidence ← config.certify observation then return .covered ⟨evidence, children⟩
    if let some reason := config.failedSelection observation then return .unsatisfied reason children
    return .pending

/-- A configured headless controller. A gateway can supply the same policies
and journal connector when reopening these ports. -/
public structure Service (StartFailure : Type) where
  private mk ::
  config : Config StartFailure
  authority : SQLite.Registry
  seals : Sealing.Store
  realizations : Materialize.RegistrationRegistry

/-- Initialize or reopen the accepted parent and its durable authority. -/
public def openSQLite (sqlite database : System.FilePath) (config : Config StartFailure)
    (realizations : Materialize.RegistrationRegistry) : IO (Service StartFailure) := do
  unless config.input.invocation == config.parent.id && config.parallelism > 0 && config.pageReports > 0 &&
      !config.input.operation.any (!Profiles.validOperation ·) &&
      (config.input.inventoryRowLimit.isNone || config.input.operation.isSome) &&
      config.mixedManifest.all (fun manifest => config.input.inventoryRowLimit.isSome &&
        config.incrementalManifest.isNone && config.root.scope == manifest.evidence) do
    throw (IO.userError "invalid Iets parent binding or read budget")
  let authority ← SQLite.openRegistry sqlite database config.settle
    (checkReport := some (Materialize.checkReport config.reader)) (checkClaim := some config.checkClaim)
  let registration ← match config.initialScopes with
    | none => authority.ensure config.parent
    | some scopes => do
      unless config.validPartition scopes do throw (IO.userError "Iets initialization needs one scope per chunk")
      authority.ensurePartition config.parent scopes
  if registration == .conflict then throw (IO.userError "Iets controller configuration conflicts with the retained parent")
  let checkpoints ← config.incrementalManifest.filter (fun _ => config.input.inventoryRowLimit.isNone) |>.mapM fun manifest =>
    return (← ReplayCheckpoint.openSQLite sqlite database, manifest)
  return ⟨config, authority, ← Sealing.openDecisionStore sqlite database (config.checkDecision checkpoints), realizations⟩

/-- Commit the compiled producer identity with the guarded assignment. Retrying
the same operation recovers its receipt without contacting the evaluator. -/
public def Service.claim (controller : Service StartFailure) (operation scopeId : String)
    (expectedEpoch : Nat) (worker : Worker) : IO SQLite.Result := do
  let config := controller.config
  let some view ← controller.authority.snapshot config.parent.id | return .unknownParent
  let some entry := view.entries.find? (·.obligation.id == scopeId) | throw (IO.userError "Iets claim names an unknown obligation")
  let some chunk := config.chunkFor entry.obligation | throw (IO.userError "Iets claim needs a configured chunk")
  unless Profiles.validKey worker.profile && !worker.authority.trimAscii.isEmpty && !worker.originStore.trimAscii.isEmpty do
    throw (IO.userError "invalid Iets worker offer")
  controller.authority.submit config.parent.id operation (.claim scopeId expectedEpoch
    (Materialize.workerIdentity (worker.attribution config.input chunk)))

private def Config.streamingShard (config : Config StartFailure) (route : Route config.geometry) :
    BaseIO (ParallelEvaluation.Shard config.geometry StartFailure) := do
  let opened ← IO.mkRef (none : Option (ParallelEvaluation.Calls StartFailure))
  return {
    chunk := route.chunk, attempt := route.worker.attempt, authority := route.worker.authority
    originStore := route.worker.originStore, profile := route.worker.profile
    calls := {
      openJournal := fun request binding => do
        let some calls ← config.connect route.identity | throw (IO.userError "assigned Iets service is unavailable")
        if calls.maxPageReports.any (· < config.pageReports) then
          throw (IO.userError "Iets page budget exceeds the assigned worker's limit")
        opened.set (some calls); calls.openJournal request binding
      reader := ⟨fun attempt offset limit => do
        let some calls ← opened.get | throw (IO.userError "Iets report reader has not been opened")
        calls.reader.readPage attempt offset limit⟩ } }

/-- Stream the assigned portion of the current frontier. Each worker opens its journal
and reads inside its own bounded reader task. A fresh positive must still win
the epoch check at acceptance. Replacement can leave an earlier producer
running, so admission and supervision remain caller responsibilities. -/
public def Service.stream (controller : Service StartFailure) (polling : Remote.Polling)
    (emit : SQLite.Obligation → SQLite.Assignment → ParallelEvaluation.Event → Materialize.Observation → IO Unit :=
      fun _ _ _ _ => pure ()) : IO (Except ParallelEvaluation.PlanError (ParallelEvaluation.Result StartFailure)) := do
  let config := controller.config
  let parent := config.parent
  let some view ← controller.authority.snapshot parent.id | throw (IO.userError "Iets parent is unavailable")
  unless view.parent = parent do throw (IO.userError "Iets parent binding changed")
  let mut shards := #[]; let mut scopes : Std.HashMap Nat (SQLite.Obligation × SQLite.Assignment) := {}
  for entry in view.entries do
    unless entry.terminal.isNone do continue
    let some worker := entry.worker | continue
    let assignment : SQLite.Assignment := ⟨entry.epoch, worker⟩
    let route ← IO.ofExcept (config.route entry.obligation assignment)
    scopes := scopes.insert route.chunk.val (entry.obligation, assignment)
    shards := shards.push (← config.streamingShard route)
  ParallelEvaluation.runAssigned config.input config.geometry shards config.parallelism config.pageReports polling
    fun event => do
      let some (scope, assignment) := scopes[event.origin.chunk]? | throw (IO.userError "unprovisioned Iets event")
      match ← Materialize.accept controller.authority controller.realizations config.select config.parentAttempt
          config.input config.root scope.id assignment event with
      | .error cause => throw (IO.userError s!"Iets report acceptance failed: {repr cause}")
      | .ok observation => emit scope assignment event observation

/-- Restore realization requests even when the old evaluator is unavailable. -/
public def Service.reconcile (controller : Service StartFailure) : IO (Option (Array Materialize.Materialized)) :=
  Materialize.reconcile controller.authority controller.realizations controller.config.select controller.config.parentAttempt

/-- Read the exact retained parent view and, when justified, store its first
terminal receipt. Reconciliation of realization registrations is independent. -/
public def Service.close (controller : Service StartFailure) : IO Sealing.Result :=
  controller.seals.«seal» controller.config.parent

/-! Recheck the named report tree of a settled static partition. This
observation never enlarges or replaces the finite request receipt. -/

open IetsInventoryJournal (Invocation Sealed)

/-- Counts from one fresh terminal replay. A diagnostic stops traversal.
The counts describe reports and do not resolve aggregate membership. -/
public structure Audit where
  chunks : Nat
  jobs : Nat
  diagnostics : Nat
  deriving DecidableEq, Lean.ToJson

-- Only expose counts. Reconstruct each mixed stream inside the successful
-- replay callback, after the cursor has checked the exact source and count.
private def auditRows (config : Config StartFailure) (manifest : IetsCoverage.Manifest)
    (scope : SQLite.Obligation) (invocation : Invocation config.geometry)
    (rows : Array ParallelEvaluation.Row) (outcome : IetsJournal.TerminalOutcome) :
    Option (Sealed config.geometry) := do
  guard (manifest.complete config.parent scope (rows.filterMap ParallelEvaluation.Row.report?) outcome)
  let bytes := rowBytes rows
  let journal ← (IetsInventoryJournal.decodeRows invocation ⟨bytes.size, outcome⟩ bytes).toOption
  guard (journal.requireJobs (selectedJobs config.geometry invocation.chunk manifest)).isSome
  return journal

private def audit (config : Config StartFailure) (observation : Sealing.Observation) :
    IO (Option Audit) := do
  let some limit := config.input.inventoryRowLimit | return none
  let some manifest := config.mixedManifest | return none
  let some scopes := config.initialScopes | return none
  let some initial := SQLite.initialPartition scopes | return none
  let some ⟨parent, .succeeded prior⟩ := observation.receipt | return none
  let frontier := observation.frontier
  unless parent == config.parent && frontier.matchesInitial parent initial &&
      frontier.entries.size == scopes.size && config.validPartition scopes &&
      config.input.operation.any Profiles.validOperation && manifest.certify observation == some prior.evidence &&
      config.compatibleHistory observation do return none
  let mut children := #[]; let mut slices := #[]
  let mut facts : Std.HashSet (List String × String) := {}
  for entry in frontier.entries do
    let scope := entry.obligation
    let some (.settle shard assignment covered evidence successors) := entry.terminal | return none
    unless shard == scope.id && covered == scope.scope && successors.isEmpty &&
        (← config.settle parent scope assignment covered evidence successors) do return none
    let .ok route := config.route scope assignment | return none
    let some calls ← config.connect route.identity | return none
    let origin := route.origin
    let invocation : Invocation config.geometry := ⟨⟨origin.authority, origin.attempt, origin.binding⟩, route.chunk⟩
    let reader := ParallelEvaluation.readerFor config.input route.chunk origin calls.reader
    let page := min config.pageReports (calls.maxPageReports.getD config.pageReports)
    if page == 0 then return none
    let .ok (child, journal) ← Sealing.replayWithin (fun id => pure (if id == route.identity then some reader else none))
        parent scope assignment page (auditRows config manifest scope invocation)
        (fun row => row.report?.bind (Materialize.positiveProjection ∘ Prod.fst))
        (maxReports := some (min limit config.replayReports)) | return none
    children := children.push child; slices := slices.push (invocation, journal)
    for positive in child.positives do facts := facts.insert (positive.name, positive.fact)
  -- A superseded citation can survive finite selection. Require it to agree
  -- with the current replay even when the current row is at another ordinal.
  unless observation.certify ⟨prior.evidence, children⟩ == some prior &&
      observation.canonical.all (fun report => facts.contains (report.name, report.fact)) do return none
  let ordered := (slices.mergeSort fun a b => a.1.chunk.val ≤ b.1.chunk.val).toList
  let some views := IetsInventoryJournal.partitionTree
      (ordered.map (·.1.producer)) (ordered.map Prod.snd) | return none
  let (jobs, diagnostics) := views.foldl (init := (0, 0)) fun acc view =>
    view.replay.rows.foldl (init := acc) fun (j, d) row => match row.event with
      | .report r => match r.result with | .ok _ => (j + 1, d) | .error _ => (j, d + 1)
      | _ => (j, d)
  return some ⟨views.length, jobs, diagnostics⟩

/-- Audit the existing parent without opening a controller or provisioning
a database. The configured resolver and settlement check must be read-only.
A missing witness supplies no conclusion about report absence. -/
public def Config.auditExisting (config : Config StartFailure) (sqlite database : System.FilePath) :
    IO (Option Audit) := do
  let some observation ← Sealing.observeExisting sqlite database config.parent.id | return none
  audit config observation

/-- Recheck the observed parent without starting a child, registering a
realization or attempting another seal. The serving histories must remain
faithful across the separate parent and journal reads. -/
public def Service.auditPartition (controller : Service StartFailure) : IO (Option Audit) := do
  let some observation ← controller.seals.observe controller.config.parent.id | return none
  audit controller.config observation

end Hydra.Controller.ShardAuthority.IetsRun

/-! Compile a fixed Iets partition's initial claims and replacements to the
same durable authority commands. Each chunk and assignment epoch has a
distinct journal attempt in the parent's invocation namespace. The caller
establishes the worker's eligibility and execution capacity. A replacement
claim changes publication authority. Quiescence remains a worker observation. -/

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.ShardPlanner (Geometry)

/-- A worker may offer a profile and journal authority. The controller derives
the attempt number from the immutable partition and comparison epoch. -/
public structure Offer where
  /-- The namespace serving the newly assigned journal. -/
  authority : String
  /-- The store containing this producer's derivation reports. -/
  originStore : String
  /-- The exact configured evaluation profile to start. -/
  profile : String

private def numbered (geometry : Geometry) (chunkFor : SQLite.Obligation → Option (Fin geometry.count))
    (obligation : SQLite.Obligation) : Option (Fin geometry.count) := do
  let number ← obligation.id.toNat?
  if bound : number < geometry.count then
    let chunk : Fin geometry.count := ⟨number, bound⟩
    if obligation.id == toString number && chunkFor obligation == some chunk then some chunk else none
  else none

/-- Submit an initial claim or replace an assigned producer at one numbered
scope in the retained fixed partition. All cooperating writers allocate
their attempts through this numbering. Each journal authority the deployment
can assign must reserve the invocation for this parent. Exact retries use
the original operation and comparison epoch. They can recover the recorded
assignment after later replacements. A fresh write under a superseded epoch
is refused by the SQLite comparison. -/
public def claim (service : IetsRun.Service StartFailure) (operation scopeId : String)
    (expectedEpoch : Nat) (offer : Offer) : IO SQLite.Result := do
  let config := service.config
  let some scopes := config.initialScopes | throw (IO.userError "numbered Iets claims require a retained fixed partition")
  unless scopes.all (fun s => (numbered config.geometry config.chunkFor s).isSome) do
    throw (IO.userError "fixed partition scope IDs must be their canonical chunk numbers")
  let some scope := scopes.find? (·.id == scopeId) | throw (IO.userError "unknown fixed partition scope")
  let some chunk := numbered config.geometry config.chunkFor scope | throw (IO.userError "invalid fixed partition scope")
  let some producer := attempt config.parentAttempt chunk expectedEpoch | throw (IO.userError "numbered Iets attempt space is exhausted")
  service.claim operation scopeId expectedEpoch ⟨offer.authority, producer, offer.originStore, offer.profile⟩

end Hydra.Controller.ShardAuthority.Replacement
