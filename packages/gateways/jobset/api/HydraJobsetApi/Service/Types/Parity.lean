module

public import HydraJobsetApi.Service.Types.Core
public import HydraJobsetApi.Service.Types.Activity
public import HydraJobsetApi.Service.Types.Scheduled
public import HydraFoundation.Distinct
public import HydraFoundation.Hex

/-! Pure caller-facing types, comparison functions, and key-correlation
predicates for full web UI and jobset-service feature parity.

Covers all 10 parity domains without importing JSON or provider adapters:
1. Projects (zero-jobset projects, metadata, visibility, create/edit/delete)
2. Jobset configuration (inputs, source, evaluationArgs, selections, clone, delete)
3. Run diagnostics, structured pending reasons, publication evidence, and cross-run comparison
4. Evaluated jobs (beyond selected outputs), aggregate constituents, and job analytics
5. Live/remote worker step progress, optional attempt bindings, and cross-build step comparison
6. Global queue order across jobsets, continuous worker liveness, and actual machine load
7. Direct + transitive & dynamic build dependencies, runtime store references, and reverse links
8. Build controls (reproduction instructions, cancel, restart, reprioritize)
9. Results (product inventory, channels, `nix-cache-info`, and scoped `{hash}.narinfo`)
10. Administration (accounts/roles, pauseEvaluations gate, clearNonCurrentQueue) -/

namespace Hydra.Jobset

-- ============================================================================
-- 1. Projects
-- ============================================================================

/-- Operator-editable project metadata and visibility. A project may exist with zero jobsets. -/
public structure ProjectInfo where
  name : String
  displayName : String
  description : String := ""
  homepage : Option String := none
  owner : String := ""
  visible : Bool := true
  enabled : Bool := true
  jobsets : Array String := #[]
  deriving BEq, DecidableEq, Repr

/-- Request body to create or update a project. -/
public structure ProjectUpsert where
  name : String
  displayName : String
  description : String := ""
  homepage : Option String := none
  owner : String := ""
  visible : Bool := true
  enabled : Bool := true
  deriving BEq, DecidableEq, Repr

/-- A safe URL-segment identifier for projects and jobsets. -/
@[expose] public def validScopeSegment (s : String) : Bool :=
  !s.trimAscii.isEmpty && s != "." && s != ".." && !s.contains '/'

/-- Permit only `http://` or `https://` URLs without whitespace or HTML delimiters. -/
@[expose] public def validHttpUrl (u : String) : Bool :=
  (u.startsWith "http://" || u.startsWith "https://") &&
    !u.any (fun c => c.isWhitespace || c == '"' || c == '\'' || c == '<' || c == '>')

/-- Nix base-32 alphabet (excludes `e`, `o`, `u`, `t`). -/
@[expose] public def isNixBase32Char (c : Char) : Bool :=
  Hydra.Hex.isNixBase32Char c

/-- True iff `h` is a 32-character Nix base-32 store path hash. -/
@[expose] public def validNixStoreHash (h : String) : Bool :=
  h.length == 32 && h.toList.all isNixBase32Char

-- ============================================================================
-- 2. Jobset configuration
-- ============================================================================

/-- One configured input definition for a jobset. -/
public structure JobsetInput where
  name : String
  inputType : String
  value : String
  emailResponsible : Bool := false
  deriving BEq, DecidableEq, Repr

/-- Full editable jobset configuration. -/
public structure JobsetConfig where
  project : String
  name : String
  enabled : Bool := true
  description : String := ""
  source : String
  evaluationArgs : Array String := #[]
  selections : Array Selection
  inputs : Array JobsetInput := #[]
  schedulingShares : Nat := 1
  checkInterval : Nat := 0
  deriving BEq, DecidableEq, Repr

/-- Clone an existing jobset configuration under a new name within the same project. -/
public structure JobsetCloneRequest where
  project : String
  sourceName : String
  targetName : String
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 3. Run diagnostics, pending reasons, publication evidence, and comparison
-- ============================================================================

/-- Structured reason a run or build is currently waiting to progress. -/
public inductive PendingReason where
  | awaitingEvaluator
  | evaluationsPaused
  | awaitingCapacity (resource : String)
  | awaitingWorker (system : String)
  | awaitingDependency (derivationPath : String)
  | awaitingPublication (destination : String)
  | heldGrant (claimant : UInt64) (assignment : Nat)
  | custom (detail : String)
  deriving BEq, DecidableEq, Repr

/-- Per-run diagnostic breakdown including structured pending reasons and publication evidence. -/
public structure RunDiagnostics where
  project : String
  name : String
  epoch : String
  id : Nat
  status : Status
  evaluation : EvaluationStatus
  message : Option String := none
  pendingReasons : Array PendingReason := #[]
  publications : Array (Selection × Publication) := #[]
  deriving Repr

/-- Difference observed for one selection between a base and target run. -/
public inductive SelectionDiffKind where
  | added
  | removed
  | changed (baseStatus targetStatus : Status) (baseDrv targetDrv : String)
  deriving BEq, DecidableEq, Repr

/-- One differing selection entry in a cross-run comparison (including across distinct jobsets). -/
public structure SelectionDiff where
  selection : Selection
  kind : SelectionDiffKind
  deriving BEq, DecidableEq, Repr

/-- Input path difference for a shared selection between two runs. -/
public structure InputDiff where
  selection : Selection
  addedInputs : Array String
  removedInputs : Array String
  deriving BEq, DecidableEq, Repr

/-- Pure comparison between any two `RunDetail` observations, even across jobsets or projects. -/
public structure RunComparison where
  baseProject : String
  baseName : String
  baseEpoch : String
  baseId : Nat
  baseSource : String
  targetProject : String
  targetName : String
  targetEpoch : String
  targetId : Nat
  targetSource : String
  sameSource : Bool
  diffs : Array SelectionDiff
  configuredDiffs : Array SelectionDiff := #[]
  inputDiffs : Array InputDiff := #[]
  deriving BEq, DecidableEq, Repr

@[expose] public def findBuildBySelection (builds : Array Build) (sel : Selection) : Option Build :=
  builds.find? (·.selection == sel)

@[expose] public def declaredInputPaths (di : DeclaredInputs) : Array String :=
  di.sources ++ di.derivations.map (·.path)

/-- Compute the deterministic symmetric difference of selections, configured selections,
build statuses/derivations, and retained declared inputs between `base` and `target`.
Works across distinct jobsets and projects. -/
@[expose] public def compareRunDetails (base target : RunDetail) : RunComparison :=
  let baseRemovedOrChanged : Array SelectionDiff := base.run.builds.filterMap fun b =>
    match findBuildBySelection target.run.builds b.selection with
    | none => some ⟨b.selection, .removed⟩
    | some t =>
      if b.status == t.status && b.derivationPath == t.derivationPath then none
      else some ⟨b.selection, .changed b.status t.status b.derivationPath t.derivationPath⟩
  let targetAdded : Array SelectionDiff := target.run.builds.filterMap fun t =>
    match findBuildBySelection base.run.builds t.selection with
    | none => some ⟨t.selection, .added⟩
    | some _ => none
  let cfgRemoved : Array SelectionDiff := base.selections.filterMap fun s =>
    if target.selections.contains s then none else some ⟨s, .removed⟩
  let cfgAdded : Array SelectionDiff := target.selections.filterMap fun s =>
    if base.selections.contains s then none else some ⟨s, .added⟩
  let inputDiffs : Array InputDiff := base.run.builds.filterMap fun b =>
    match findBuildBySelection target.run.builds b.selection, b.declaredInputs with
    | some t, some bdi =>
      match t.declaredInputs with
      | none => none
      | some tdi =>
        let bPaths := declaredInputPaths bdi
        let tPaths := declaredInputPaths tdi
        let added := tPaths.filter (fun p => !bPaths.contains p)
        let removed := bPaths.filter (fun p => !tPaths.contains p)
        if added.isEmpty && removed.isEmpty then none
        else some ⟨b.selection, added, removed⟩
    | _, _ => none
  {
    baseProject := base.project
    baseName := base.name
    baseEpoch := base.epoch
    baseId := base.run.id
    baseSource := base.run.source
    targetProject := target.project
    targetName := target.name
    targetEpoch := target.epoch
    targetId := target.run.id
    targetSource := target.run.source
    sameSource := base.run.source == target.run.source
    diffs := baseRemovedOrChanged ++ targetAdded
    configuredDiffs := cfgRemoved ++ cfgAdded
    inputDiffs
  }

-- ============================================================================
-- 4. Evaluated jobs, aggregate constituents, and job analytics
-- ============================================================================

/-- One job reported by evaluation, whether or not it is currently selected for building. -/
public structure EvaluatedJobRow where
  name : List String
  outputs : Array String
  selected : Bool
  latestStatus : Option Status := none
  deriving BEq, DecidableEq, Repr

/-- Constituents of an aggregate job in a specific run. -/
public structure AggregateConstituents where
  project : String
  name : String
  aggregate : List String
  constituents : Array (Selection × Option Status)
  deriving BEq, DecidableEq, Repr

/-- One data point in a job's historical status and duration series. -/
public structure JobSeriesPoint where
  epoch : String
  runId : Nat
  status : Status
  elapsedMs : Option Nat := none
  deriving BEq, DecidableEq, Repr

/-- Status and duration analytics for one job. -/
public structure JobAnalytics where
  project : String
  name : String
  job : List String
  points : Array JobSeriesPoint
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 5. Live/remote step progress, attempt bindings, and cross-build step comparison
-- ============================================================================

/-- Live or retained step progress for one build, with optional attempt binding metadata. -/
public structure StepProgress where
  project : String
  name : String
  epoch : String
  id : Nat
  selection : Selection
  live : Bool
  activities : Array Hydra.Store.Realization.Activity
  attemptBindings : Array LogAttempt := #[]
  deriving DecidableEq, Repr

/-- Difference at a single activity ordinal between two builds. -/
public structure StepDelta where
  ordinal : Nat
  base : Option Hydra.Store.Realization.Activity
  target : Option Hydra.Store.Realization.Activity
  equal : Bool
  deriving DecidableEq, Repr

/-- Side-by-side step comparison between two builds across runs or jobsets. -/
public structure StepComparison where
  deltas : Array StepDelta
  deriving DecidableEq, Repr

/-- Compare two activity traces positionally up to `max base.size target.size`. -/
@[expose] public def compareBuildSteps
    (base target : Array Hydra.Store.Realization.Activity) : StepComparison :=
  let n := max base.size target.size
  ⟨(Array.range n).map fun i =>
    let b := base[i]?
    let t := target[i]?
    ⟨i, b, t, decide (b = t)⟩⟩

/-- Positional step comparison has exactly `max base.size target.size` rows. -/
public theorem compareBuildSteps_size
    (base target : Array Hydra.Store.Realization.Activity) :
    (compareBuildSteps base target).deltas.size = max base.size target.size := by
  simp [compareBuildSteps]

/-- Row `i` of `compareBuildSteps base target` holds the exact optional activities
at ordinal `i` and records equality iff they agree. -/
public theorem compareBuildSteps_getElem?
    (base target : Array Hydra.Store.Realization.Activity) (i : Nat)
    (hi : i < max base.size target.size) :
    (compareBuildSteps base target).deltas[i]? =
      some ⟨i, base[i]?, target[i]?, decide (base[i]? = target[i]?)⟩ := by
  simp [compareBuildSteps, hi]

-- ============================================================================
-- 6. Global queue order, worker liveness, and actual machine load
-- ============================================================================

/-- One entry in the global priority-ordered queue across all configured jobsets. -/
public structure GlobalQueueEntry where
  position : Nat
  project : String
  name : String
  epoch : String
  runId : Nat
  selection : Selection
  status : Status
  priority : Int
  worker : Option String := none
  pendingReason : Option PendingReason := none
  deriving BEq, DecidableEq, Repr

/-- Continuous liveness and actual load reading for one worker or machine. -/
public structure WorkerHealth where
  name : String
  role : MachineRole
  alive : Bool
  activeBuilds : Nat
  slots : Nat
  cpuLoadMilli : Option Nat := none
  memoryBytes : Option Nat := none
  lastHeartbeatMs : Option Int := none
  deriving BEq, DecidableEq, Repr

/-- Combined global queue ordering and worker health snapshot. -/
public structure GlobalQueueStatus where
  paused : Bool
  entries : Array GlobalQueueEntry
  workers : Array WorkerHealth
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 7. Dependencies (direct, transitive, dynamic, runtime references, reverse)
-- ============================================================================

/-- Kind of edge in a derivation or store-path dependency graph. -/
public inductive DependencyKind where
  | directBuild
  | transitiveBuild
  | dynamicBuild
  | runtimeReference
  deriving BEq, DecidableEq, Repr

/-- A directed dependency edge between two store paths. -/
public structure DependencyEdge where
  fromPath : String
  toPath : String
  kind : DependencyKind
  outputs : Array String := #[]
  deriving BEq, DecidableEq, Repr

/-- Direct, transitive, dynamic, runtime, and reverse dependency links for one build. -/
public structure DependencyGraph where
  project : String
  name : String
  epoch : String
  runId : Nat
  selection : Selection
  derivationPath : String
  outputPath : Option String := none
  direct : Array DependencyEdge := #[]
  transitive : Array DependencyEdge := #[]
  dynamic : Array DependencyEdge := #[]
  runtimeReferences : Array String := #[]
  reverseLinks : Array String := #[]
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 8. Build controls and reproduction instructions
-- ============================================================================

/-- Reproduction instructions for one build derived from its retained declaration. -/
public structure BuildReproduction where
  project : String
  name : String
  epoch : String
  runId : Nat
  selection : Selection
  derivationPath : String
  command : String
  inputs : Array String := #[]
  substituters : Array String := #[]
  deriving BEq, DecidableEq, Repr

/-- Control action applied to one retained build. -/
public inductive BuildControlAction where
  | cancel
  | restart
  | reprioritize (priority : Int)
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 9. Results: product inventory, channels, nix-cache-info, scoped narinfo
-- ============================================================================

/-- One downloadable build product associated with a realized build output. -/
public structure BuildProduct where
  project : String
  name : String
  epoch : String
  runId : Nat
  selection : Selection
  productType : String
  subtype : String := ""
  nameLabel : String
  storePath : String
  sizeBytes : Option Nat := none
  deriving BEq, DecidableEq, Repr

/-- Channel pointer exposed for a project or jobset's latest succeeded output. -/
public structure ChannelEntry where
  project : String
  jobset : Option String := none
  channelName : String
  epoch : String
  runId : Nat
  selection : Selection
  storePath : String
  deriving BEq, DecidableEq, Repr

/-- `nix-cache-info` response metadata for the gateway's realized output cache. -/
public structure NixCacheInfo where
  storeDir : String
  wantMassQuery : Bool := true
  priority : Nat := 30
  deriving BEq, DecidableEq, Repr

/-- Scoped `{hash}.narinfo` observation. Always tied to a service-realized store path. -/
public structure NarInfoObservation where
  storeHash : String
  storePath : String
  narHash : String
  narSize : Nat
  compression : String := "none"
  references : Array String := #[]
  deriver : Option String := none
  deriving BEq, DecidableEq, Repr

-- ============================================================================
-- 10. Administration: accounts, pauseEvaluations, clearNonCurrentQueue
-- ============================================================================

/-- An operator account managed through the gateway administration surface. -/
public structure AdminAccount where
  username : String
  fullName : String := ""
  email : String := ""
  roles : Array String := #[]
  enabled : Bool := true
  deriving BEq, DecidableEq, Repr

/-- Administrative status of the gateway control plane. -/
public structure AdminStatus where
  evaluationsPaused : Bool
  accounts : Array AdminAccount
  clearedQueueCount : Nat := 0
  deriving BEq, DecidableEq, Repr

/-- Demand-reason state for a build subscriber. Orthogonal to inbox delivery acknowledgement. -/
public inductive SubscriberState where
  | active
  | withdrawn
  deriving BEq, DecidableEq, Repr

/-- One subscriber attached to a build. `state` tracks live demand while
`acknowledgedReceipt` independently tracks confirmed inbox delivery. -/
public structure SubscriberEntry where
  subscriberId : String
  owner : String
  occurrence : String
  state : SubscriberState := .active
  acknowledgedReceipt : Option String := none
  deriving BEq, DecidableEq, Repr

/-- Complete subscriber view for one build selection in one run. -/
public structure BuildSubscribers where
  project : String
  name : String
  epoch : String
  runId : Nat
  selection : Selection
  activeCount : Nat
  subscribers : Array SubscriberEntry
  deriving BEq, DecidableEq, Repr

/-- Construct a `BuildSubscribers` snapshot with `activeCount` derived from `subscribers`. -/
public def BuildSubscribers.mkCanonical (project name epoch : String) (runId : Nat)
    (selection : Selection) (subscribers : Array SubscriberEntry) : BuildSubscribers :=
  { project, name, epoch, runId, selection
    activeCount := (subscribers.filter (·.state == .active)).size
    subscribers }

private def lpEncode (s : String) : String :=
  s!"{s.utf8ByteSize}:{s}"

/-- Canonical, collision-free, JSON-free key identifying one build selection
within a run across in-memory and durable subscriber stores. -/
public def subscriberBuildKey (p n e : String) (id : Nat) (sel : Selection) : String :=
  String.intercalate "|" (lpEncode p :: lpEncode n :: lpEncode e :: toString id ::
    toString sel.name.length :: lpEncode sel.output :: sel.name.map lpEncode)

/-- Nonblank printable identifier (`≤ 256` UTF-8 bytes) without ASCII or C1 control characters. -/
@[expose] public def validSubscriberToken (text : String) : Bool :=
  !text.trimAscii.isEmpty && text.utf8ByteSize ≤ 256 &&
    !text.toList.any (fun c => c.toNat < 32 || c.toNat == 127 || (0x80 ≤ c.toNat && c.toNat ≤ 0x9F))

-- ============================================================================
-- Command-indexed ParityQuery / ParityControl and correlation checks
-- ============================================================================

/-- Read-only parity query covering all 11 feature domains. -/
public inductive ParityQuery where
  | projects
  | project (name : String)
  | jobsetConfig (project name : String)
  | runDiagnostics (project name epoch : String) (runId : Nat)
  | compareRuns (baseProject baseName baseEpoch : String) (baseId : Nat)
      (targetProject targetName targetEpoch : String) (targetId : Nat)
  | evaluatedJobs (project name : String)
  | aggregateConstituents (project name : String) (job : List String)
  | jobAnalytics (project name : String) (job : List String)
  | stepProgress (project name epoch : String) (runId : Nat) (selection : Selection)
  | compareSteps (baseProject baseName baseEpoch : String) (baseId : Nat) (baseSel : Selection)
      (targetProject targetName targetEpoch : String) (targetId : Nat) (targetSel : Selection)
  | globalQueue
  | dependencies (project name epoch : String) (runId : Nat) (selection : Selection)
  | reproduction (project name epoch : String) (runId : Nat) (selection : Selection)
  | products (project name epoch : String) (runId : Nat) (selection : Selection)
  | channels (project : String) (jobset : Option String)
  | cacheInfo
  | narInfo (storeHash : String)
  | adminStatus
  | readSubscribers (project name epoch : String) (runId : Nat) (selection : Selection)
  deriving BEq, DecidableEq, Repr

/-- Mutating parity control covering project/jobset CRUD, build controls, subscribers, and admin operations. -/
public inductive ParityControl where
  | upsertProject (project : ProjectUpsert)
  | deleteProject (name : String)
  | updateJobset (config : JobsetConfig)
  | cloneJobset (request : JobsetCloneRequest)
  | deleteJobset (project name : String)
  | buildControl (project name epoch : String) (runId : Nat) (selection : Selection)
      (action : BuildControlAction)
  | registerSubscriber (project name epoch : String) (runId : Nat) (selection : Selection)
      (subscriberId owner occurrence : String)
  | withdrawSubscriberReason (project name epoch : String) (runId : Nat) (selection : Selection)
      (subscriberId owner : String)
  | acknowledgeSubscriberDelivery (project name epoch : String) (runId : Nat) (selection : Selection)
      (subscriberId occurrence receipt : String)
  | upsertAccount (account : AdminAccount)
  | deleteAccount (username : String)
  | setEvaluationsPaused (paused : Bool)
  | clearNonCurrentQueue
  deriving BEq, DecidableEq, Repr

/-- Response payload returned by `Service.parityQuery`. -/
public inductive ParityResponse where
  | unsupported
  | notFound
  | projects (items : Array ProjectInfo)
  | project (item : ProjectInfo)
  | jobsetConfig (item : JobsetConfig)
  | runDiagnostics (item : RunDiagnostics)
  | runComparison (item : RunComparison)
  | evaluatedJobs (items : Array EvaluatedJobRow)
  | aggregateConstituents (item : AggregateConstituents)
  | jobAnalytics (item : JobAnalytics)
  | stepProgress (item : StepProgress)
  | stepComparison (item : StepComparison)
  | globalQueue (item : GlobalQueueStatus)
  | dependencies (item : DependencyGraph)
  | reproduction (item : BuildReproduction)
  | products (items : Array BuildProduct)
  | channels (items : Array ChannelEntry)
  | cacheInfo (item : NixCacheInfo)
  | narInfo (item : NarInfoObservation)
  | adminStatus (item : AdminStatus)
  | subscribers (item : BuildSubscribers)
  deriving Repr

/-- Outcome returned by `Service.parityControl`. -/
public inductive ParityControlResult where
  | unsupported
  | notFound
  | invalid (reason : String)
  | conflict (reason : String)
  | ok (message : String) (affected : Nat := 0)
  deriving BEq, DecidableEq, Repr

/-- Validate that a `ParityResponse` matches both the requested `ParityQuery` variant
and its key fields (preventing cross-project, cross-run, or wrong-hash confusion). -/
@[expose] public def ParityQuery.matchesResponse : ParityQuery → ParityResponse → Bool
  | _, .unsupported | _, .notFound => true
  | .projects, .projects _ => true
  | .project name, .project p => p.name == name
  | .jobsetConfig proj name, .jobsetConfig c => c.project == proj && c.name == name
  | .runDiagnostics p n e id, .runDiagnostics d =>
    d.project == p && d.name == n && d.epoch == e && d.id == id
  | .compareRuns bp bn be bi tp tn te ti, .runComparison c =>
    c.baseProject == bp && c.baseName == bn && c.baseEpoch == be && c.baseId == bi &&
    c.targetProject == tp && c.targetName == tn && c.targetEpoch == te && c.targetId == ti
  | .evaluatedJobs _ _, .evaluatedJobs _ => true
  | .aggregateConstituents p n job, .aggregateConstituents a =>
    a.project == p && a.name == n && a.aggregate == job
  | .jobAnalytics p n job, .jobAnalytics a =>
    a.project == p && a.name == n && a.job == job
  | .stepProgress p n e id sel, .stepProgress sp =>
    sp.project == p && sp.name == n && sp.epoch == e && sp.id == id && sp.selection == sel
  | .compareSteps .., .stepComparison _ => true
  | .globalQueue, .globalQueue _ => true
  | .dependencies p n e id sel, .dependencies g =>
    g.project == p && g.name == n && g.epoch == e && g.runId == id && g.selection == sel
  | .reproduction p n e id sel, .reproduction r =>
    r.project == p && r.name == n && r.epoch == e && r.runId == id && r.selection == sel
  | .products p n e id sel, .products items =>
    items.all fun pr =>
      pr.project == p && pr.name == n && pr.epoch == e && pr.runId == id && pr.selection == sel
  | .channels p js, .channels items =>
    items.all fun c => c.project == p && c.jobset == js
  | .cacheInfo, .cacheInfo _ => true
  | .narInfo hash, .narInfo info =>
    validNixStoreHash hash && info.storeHash == hash &&
      !info.storePath.trimAscii.isEmpty && info.storePath.startsWith "/"
  | .adminStatus, .adminStatus _ => true
  | .readSubscribers p n e id sel, .subscribers b =>
    b.project == p && b.name == n && b.epoch == e && b.runId == id && b.selection == sel &&
      b.activeCount == (b.subscribers.filter (·.state == .active)).size
  | _, _ => false

/-- Adding a selection in `target` not present in `base` appears as `.added` in `compareRunDetails`. -/
public theorem compareRunDetails_added_iff (base target : RunDetail) (sel : Selection) :
    ⟨sel, .added⟩ ∈ (compareRunDetails base target).diffs ↔
      (∃ t ∈ target.run.builds, t.selection = sel ∧ findBuildBySelection base.run.builds sel = none) := by
  simp only [compareRunDetails, Array.mem_append, Array.mem_filterMap]
  constructor
  · rintro (⟨b, _, hb⟩ | ⟨t, ht, h⟩)
    · split at hb
      · simp at hb
      · split at hb <;> simp at hb
    · cases hf : findBuildBySelection base.run.builds t.selection with
      | none =>
        simp [hf] at h
        refine ⟨t, ht, h, ?_⟩
        simpa [h] using hf
      | some _ => simp [hf] at h
  · rintro ⟨t, ht, hsel, hf⟩
    right
    refine ⟨t, ht, ?_⟩
    simp [hsel, hf]

/-- A checked `narInfo` response always matches a valid Nix base-32 store hash
and names an absolute store path. -/
public theorem ParityQuery.narInfo_matches_iff (hash : String) (info : NarInfoObservation) :
    (ParityQuery.narInfo hash).matchesResponse (.narInfo info) = true ↔
      validNixStoreHash hash = true ∧ info.storeHash = hash ∧
        ¬ info.storePath.trimAscii.isEmpty = true ∧
        info.storePath.startsWith "/" = true := by
  simp [ParityQuery.matchesResponse, Bool.and_eq_true, and_assoc]

/-- Validate a `ParityControl` request before invoking a service handler. -/
@[expose] public def ParityControl.valid : ParityControl → Bool
  | .upsertProject p =>
    validScopeSegment p.name && !p.displayName.trimAscii.isEmpty && p.homepage.all validHttpUrl
  | .deleteProject name => validScopeSegment name
  | .updateJobset c =>
    validScopeSegment c.project && validScopeSegment c.name &&
      !c.source.trimAscii.isEmpty && !c.source.trimAscii.toString.startsWith "-" &&
      !c.selections.isEmpty &&
      c.selections.all (fun s => validJob s.name && validOutput s.output) &&
      (c.selections.map fun s => (s.name, s.output)).allDistinct
  | .cloneJobset r =>
    validScopeSegment r.project && validScopeSegment r.sourceName &&
      validScopeSegment r.targetName && r.sourceName != r.targetName
  | .deleteJobset p n => validScopeSegment p && validScopeSegment n
  | .buildControl p n e _ sel _ =>
    validScopeSegment p && validScopeSegment n && !e.trimAscii.isEmpty &&
      validJob sel.name && validOutput sel.output
  | .registerSubscriber p n e _ sel sub owner occ =>
    validScopeSegment p && validScopeSegment n && !e.trimAscii.isEmpty &&
      validJob sel.name && validOutput sel.output &&
      validSubscriberToken sub && validSubscriberToken owner && validSubscriberToken occ
  | .withdrawSubscriberReason p n e _ sel sub owner =>
    validScopeSegment p && validScopeSegment n && !e.trimAscii.isEmpty &&
      validJob sel.name && validOutput sel.output &&
      validSubscriberToken sub && validSubscriberToken owner
  | .acknowledgeSubscriberDelivery p n e _ sel sub occ receipt =>
    validScopeSegment p && validScopeSegment n && !e.trimAscii.isEmpty &&
      validJob sel.name && validOutput sel.output &&
      validSubscriberToken sub && validSubscriberToken occ && validSubscriberToken receipt
  | .upsertAccount a => validScopeSegment a.username
  | .deleteAccount u => validScopeSegment u
  | .setEvaluationsPaused _ => true
  | .clearNonCurrentQueue => true

end Hydra.Jobset
