module

public import HydraAdmissionRpc.Shard.Calls
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLite.IetsRun.Audit
public import HydraRegistryShardSQLite.Replacement
public import HydraEvaluationRpc.Grpc.Start.Client
import HydraFoundation.Distinct

/-! Run a fixed partition from a retained web trigger. The named positives
of that trigger determine which work can enter realization. -/

public section

namespace Hydra.Web.Jobsets.Sharded

open Lean Hydra.Controller Hydra.Evaluator Hydra.Jobset
open Hydra.Completion (Key)
open Hydra.Controller.ShardAuthority
open Hydra.Evaluator.Journal (Attempt)

abbrev IntentSink := Materialize.SelectedIntent → Key → IO Unit

private def inputFor (run : DurableReceipt) (plan : ShardConfig.Plan) : ParallelEvaluation.Input :=
  { invocation := Materialize.parentId run.attempt
    snapshot := plan.snapshot.toUTF8
    context := plan.context.toUTF8
    source := run.binding.source
    executable := plan.iets
    args := run.binding.arguments.pop
    operation := run.binding.producer.operation
    inventoryRowLimit := plan.inventoryRowLimit }

private def scope (geometry : ShardPlanner.Geometry) (chunk : Fin geometry.count) : SQLite.Obligation :=
  ⟨toString chunk.val, (toJson ((geometry.count, geometry.depth.toNat), chunk.val)).compress⟩

private def chunkFor (geometry : ShardPlanner.Geometry) (obligation : SQLite.Obligation) :
    Option (Fin geometry.count) := do
  let index ← obligation.id.toNat?
  if bound : index < geometry.count then
    let chunk : Fin geometry.count := ⟨index, bound⟩
    if scope geometry chunk == obligation then some chunk else none
  else none

/-- Child numbers begin at one, leaving zero for the registered parent.
The checked Iets geometry fits the journal key without any further bound. -/
def producerAttempt (run : DurableReceipt) (geometry : ShardPlanner.Geometry)
    (chunk : Fin geometry.count) : Attempt :=
  let fits : chunk.val + 1 < UInt64.size :=
    lt_trans (lt_of_le_of_lt chunk.isLt geometry.fitsUInt32) (by decide : UInt32.size < UInt64.size)
  ⟨run.attempt.invocation, UInt64.ofNatLT (chunk.val + 1) fits⟩

/-- Select a listener only for the exact retained producer and source. -/
def resolve (live : Option ShardConfig.Plan) (worker : ShardConfig.Worker)
    (identity : JournalBinding.Identity) (attempt : Attempt) (source : ByteArray) :
    Option ShardConfig.Worker :=
  if identity == JournalBinding.Identity.ofAttempt worker.authority attempt worker.originStore source then
    live.bind (·.resolve worker)
  else none

/-- Probe a relocated journal using only its reader. A known but empty open
page suffices. The probe neither consumes reports nor proves continuity. -/
def reattach (reader : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Attempt) (source : ByteArray) : IO (Except Remote.Error Profiles.Opening) := do
  return (← Remote.pollFresh reader attempt source 0 none 1).map fun _ => .observed

/-- Check the caller's exact retained request before using either address.
After a move, check the original grant when reserved and only probe the journal.
The original opening action may issue Start and is confined to the old address. -/
def openJournal (moved : Bool) (request : Profiles.Request) (expected source : ByteArray)
    (reader : Journal.Reader ByteArray ByteArray ByteArray) (checkOpen : IO Unit)
    (original : IO (Except Grpc.Start.Error Profiles.Opening))
    (supplied : Profiles.Request) (binding : ByteArray) :
    IO (Except Grpc.Start.Error Profiles.Opening) := ExceptT.run do
  unless supplied == request && binding == expected do
    throw (.invalidRequest "the shard opening differs from its retained attempt")
  if !moved then return ← ExceptT.mk original
  checkOpen
  ExceptT.mk (do
    return (← reattach reader request.attempt source).mapError fun cause =>
      .invalidReply s!"Relocated evaluator did not serve the original journal ({repr cause})")

/-- Evidence observed by the one-row probe can only grow. Preserve the
first physical row when rereading zero and any exact terminal marker on
every page. An empty open probe fixes only the attempt and source. -/
def preservesOpening (probe page : Journal.Page ByteArray ByteArray ByteArray) : Bool :=
  decide (page.attempt = probe.attempt) && page.source == probe.source &&
    probe.terminal.all (fun marker => decide (page.terminal = some marker)) &&
    (page.start != 0 || probe.reports[0]?.all fun first =>
      page.reports[0]?.any fun row => row.ordinal == first.ordinal && row.report == first.report)

-- Each connection has one sequential task. Only a moved opening arms this
-- check. Ordinary verification reads on separate connections stay independent.
private def watchOpening :
    IO ((Journal.Page ByteArray ByteArray ByteArray → IO Unit) ×
      (Journal.Page ByteArray ByteArray ByteArray → IO Unit)) := do
  let retained ← IO.mkRef (none : Option (Journal.Page ByteArray ByteArray ByteArray))
  let observe := fun (page : Journal.Page ByteArray ByteArray ByteArray) => do
    if let some prior ← retained.get then
      unless preservesOpening prior page do
        throw (IO.userError "Relocated evaluator contradicted its earlier page")
    -- Retain at most the first report. A seal can appear on a later page.
    if page.start == 0 && (!page.reports.isEmpty || page.terminal.isSome) then
      retained.set (some { page with reports := page.reports.extract 0 1 })
    else if page.terminal.isSome then
      retained.modify (·.map fun prior => { prior with terminal := page.terminal })
  let active ← IO.mkRef false
  return (fun page => do observe page; active.set true,
    fun page => do if ← active.get then observe page)

-- Each selected request identifies one comparison at one scope. Check the
-- entire resulting placement, including unmodified peers, before any claim.
private def validateReplacements (run : DurableReceipt) (live : Option ShardConfig.Plan)
    (pool : Option EvaluationAdmission.Pool) (requests : Array ShardConfig.Reassignment) :
    Except String Unit := do
  if requests.isEmpty then return
  let some plan := run.binding.producer.shards | throw "missing retained shard plan"
  let some current := live | throw "missing live replacement plan"
  current.validate
  unless pool.isNone && plan.inventoryRowLimit.isNone && current.inventoryRowLimit.isNone &&
      current.snapshot == plan.snapshot && current.context == plan.context && current.iets == plan.iets &&
      current.depth == plan.depth && current.workers.size == plan.workers.size do
    throw "replacement requires the same ordinary unreserved Iets partition"
  let mut workers := plan.workers
  let mut seen : Std.HashSet Nat := {}
  for request in requests do
    let some retained := plan.workers[request.chunk]? | throw "unknown replacement chunk"
    unless !seen.contains request.chunk && request.expectedEpoch > 0 &&
        request.previous != request.target.authority && JournalAuthority.valid request.target.authority &&
        retained.profile == request.target.profile && retained.originStore == request.target.originStore do
      throw "invalid shard replacement authority, profile, origin or epoch"
    workers := workers.setIfInBounds request.chunk request.target
    seen := seen.insert request.chunk
  { plan with workers }.validate
  unless workers.all (fun worker => (current.resolve worker).isSome) do
    throw "live shard placements do not serve the selected producers"

private def connect (run : DurableReceipt) (plan : ShardConfig.Plan) (live : Option ShardConfig.Plan)
    (geometry : ShardPlanner.Geometry) (operation : ByteArray) (pool : Option EvaluationAdmission.Pool)
    (reconstructionBytes : Nat) (requests : Array ShardConfig.Reassignment) (identity : JournalBinding.Identity) :
    IO (Option (ParallelEvaluation.Calls Grpc.Start.Error)) := OptionT.run do
  let input := inputFor run plan
  let (index, worker, attempt) ← OptionT.mk (pure (geometry.chunks.findSome? (fun chunk => do
    let original ← plan.workers[chunk.val]?
    let request := requests.find? (·.chunk == chunk.val)
    let attempt ← Replacement.attempt run.attempt chunk ((request.map (·.expectedEpoch)).getD 0)
    guard (attempt == identity.producerAttempt)
    return (chunk, (request.map (·.target)).getD original, attempt))))
  let origin := ParallelEvaluation.attributionFor input index attempt worker.profile worker.authority worker.originStore
  let current ← OptionT.mk (pure (resolve live worker identity attempt origin.binding))
  let moved := current.host != worker.host || current.port != worker.port
  let endpoint : Grpc.Endpoint := ⟨current.host, current.port.toUInt16, 10000⟩
  let route ← EvaluationAdmission.endpointFor worker.authority endpoint reconstructionBytes
  let expected ← OptionT.mk (pure (input.profileBindingFrom origin.binding))
  let request : Profiles.Request := ⟨attempt, worker.profile⟩
  let calls := ParallelEvaluation.Calls.attributed route operation
  let (remember, check) ← watchOpening
  let probe := JournalAuthority.checkPages calls.reader remember
  let stream := if moved then JournalAuthority.checkPages calls.reader check else calls.reader
  let openAt := openJournal moved request expected origin.binding probe
  let some pool := pool | return { calls with
    reader := stream
    openJournal := openAt (pure ()) (calls.openJournal request expected) }
  let reserved ← pool.producer worker.authority endpoint request expected operation reconstructionBytes
  let reserved := if moved then reserved.checkPages check else reserved
  let awaitingTerminal ← IO.mkRef false
  return { calls with
    openJournal := fun supplied binding => do
      let result ← openAt reserved.checkOpen reserved.openJournal supplied binding
      if result.isOk then awaitingTerminal.set true
      return result
    reader := ⟨fun requested offset limit => do
      let result ← stream.readPage requested offset limit
      if let .page page := result then
        if (← awaitingTerminal.get) && page.terminal.isSome && page.attempt == attempt && page.source == origin.binding then
          unless ← reserved.observeTerminal do throw (IO.userError "The original shard terminal marker remains unconfirmed")
          awaitingTerminal.set false
      return result⟩ }

private def certificate (assignment : SQLite.Assignment) : String := assignment.worker

private def checkSettlement (geometry : ShardPlanner.Geometry) : SQLite.CheckSettlement :=
  fun _ obligation assignment covered evidence successors => pure <|
    (chunkFor geometry obligation).isSome && covered == obligation.scope &&
      evidence == certificate assignment && successors.isEmpty

private def manifestFor (run : DurableReceipt) : Except String IetsCoverage.Manifest :=
  IetsCoverage.Manifest.named (run.binding.selections.map (·.name)).distinct

private def configuration (run : DurableReceipt) (pool : Option EvaluationAdmission.Pool := none)
    (replayBudget : Option Nat := none) (live : Option ShardConfig.Plan := none)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) (requests : Array ShardConfig.Reassignment := #[]) :
    IO (IetsRun.Config Grpc.Start.Error) := do
  let some plan := run.binding.producer.shards | throw (IO.userError "run has no retained shard plan")
  let some operation := run.binding.producer.operation
    | throw (IO.userError "run has no retained shard operation identity")
  IO.ofExcept plan.validate
  let geometry ← IO.ofExcept plan.geometry
  let manifest ← IO.ofExcept (manifestFor run)
  let replayReports := match plan.inventoryRowLimit with
    | none => replayBudget.getD 100000
    | some capture => min capture (replayBudget.getD capture)
  return {
    parentAttempt := run.attempt
    input := inputFor run plan
    root := manifest.root "required-jobs"
    geometry
    initialScopes := some (geometry.chunks.map (scope geometry))
    chunkFor := chunkFor geometry
    connect := connect run plan live geometry operation pool reconstructionBytes requests
    select := fun name job => run.selectedOutputs name (job.outputs.map Prod.fst)
    settle := checkSettlement geometry
    complete := manifest.complete
    certify := fun observation => pure (manifest.certify observation)
    failedSelection := fun observation => (manifest.unsatisfied observation).map fun name =>
      s!"Required job {(toJson name).compress} was not satisfied"
    parallelism := min geometry.count ((live.map (·.parallelism)).getD 1)
    pageReports := 32
    replayReports
    incrementalManifest := if plan.inventoryRowLimit.isNone && replayReports > 0 then some manifest else none
    mixedManifest := plan.inventoryRowLimit.map fun _ => manifest
  }

private def openRun (sqlite database : System.FilePath) (realizations : Materialize.RegistrationRegistry)
    (run : DurableReceipt) (pool : Option EvaluationAdmission.Pool := none)
    (replayBudget : Option Nat := none) (live : Option ShardConfig.Plan := none)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) (requests : Array ShardConfig.Reassignment := #[]) :
    IO (IetsRun.Service Grpc.Start.Error) := do
  let config ← configuration run pool replayBudget live reconstructionBytes requests
  IetsRun.openSQLite sqlite database config realizations

/-- Read the original protected static partition at its current listeners.
No registration, pool, controller initialization or journal opening is needed.
The retained operation and placement determine the expected child bindings. -/
def auditPartition (sqlite database : System.FilePath) (run : DurableReceipt)
    (live : ShardConfig.Plan) (budget : Option Nat) (reconstructionBytes : Nat) :
    IO (Option IetsRun.Audit) := OptionT.run do
  let some plan := run.binding.producer.shards | failure
  IO.ofExcept live.validate
  unless plan.inventoryRowLimit.isSome && plan.workers.all (JournalAuthority.valid ·.authority) &&
      plan.snapshot == live.snapshot && plan.context == live.context && plan.iets == live.iets &&
      plan.depth == live.depth && plan.inventoryRowLimit == live.inventoryRowLimit &&
      plan.workers.size == live.workers.size do failure
  let config ← configuration run none budget (some live) reconstructionBytes
  OptionT.mk (config.auditExisting sqlite database)

-- The commissioning address is part of the operation. A replay with a
-- different address cannot turn a relocation into permission to start there.
private def reassign (service : IetsRun.Service Grpc.Start.Error)
    (chunk : Fin service.config.geometry.count) (request : ShardConfig.Reassignment) :
    IO SQLite.Assignment := do
  let config := service.config
  let id := toString chunk.val
  let some snapshot ← service.authority.snapshot config.parent.id | throw (IO.userError "missing shard parent")
  let some entry := snapshot.entries.find? (·.obligation.id == id) | throw (IO.userError "missing shard")
  let target := request.target
  if entry.epoch == request.expectedEpoch then
    let some prior := Replacement.attempt config.parentAttempt chunk (request.expectedEpoch - 1)
      | throw (IO.userError "previous shard attempt exceeds the journal range")
    let origin := ParallelEvaluation.attributionFor config.input chunk prior target.profile request.previous target.originStore
    unless entry.worker == some (Materialize.workerIdentity origin) && entry.terminal.isNone do
      throw (IO.userError "replacement requires the named open producer")
  else if entry.epoch != request.expectedEpoch + 1 then
    throw (IO.userError "replacement does not match the current shard epoch")
  let operation := "web-shard.replace." ++ (toJson request).compress
  match ← Replacement.claim service operation id request.expectedEpoch ⟨target.authority, target.originStore, target.profile⟩ with
  | .recorded (.assigned assignment) | .replayed (.assigned assignment) => return assignment
  | _ => throw (IO.userError "the replacement shard assignment could not be confirmed")

private def provision (service : IetsRun.Service Grpc.Start.Error) (run : DurableReceipt)
    (requests : Array ShardConfig.Reassignment) :
    IO (Array SQLite.Assignment) := do
  let some plan := run.binding.producer.shards | throw (IO.userError "run has no retained shard plan")
  let geometry := service.config.geometry
  geometry.chunks.mapM fun chunk => do
    let obligation := scope geometry chunk
    let some worker := plan.workers[chunk.val]? | throw (IO.userError "retained shard placement is incomplete")
    let supplied : IetsRun.Worker := ⟨worker.authority, producerAttempt run geometry chunk, worker.originStore, worker.profile⟩
    let initial ← match ← service.claim ("web-shard.claim." ++ obligation.id) obligation.id 0 supplied with
    | .recorded (.assigned assignment) | .replayed (.assigned assignment) => pure assignment
    | _ => throw (IO.userError "the retained shard assignment could not be confirmed")
    let some request := requests.find? (·.chunk == chunk.val) | return initial
    reassign service chunk request

private def dispatch (deliver : IntentSink) (materialized : Materialize.Materialized) : IO Unit := do
  let registered ← IO.ofExcept materialized.registrations
  let mut registrationError := none
  for (intent, result) in registered do
    match result with
    | .ok (.registered key) => deliver intent key
    | .ok .conflict => registrationError := some (IO.userError "conflicting shard realization registration")
    | .ok .exhausted => registrationError := some (IO.userError "shard realization registration is exhausted")
    | .error cause => registrationError := some cause
  if let some cause := registrationError then throw cause

private def terminalEntry (service : IetsRun.Service Grpc.Start.Error) (assignments : Array SQLite.Assignment)
    (origin : ParallelEvaluation.Attribution) (failed : Bool) : IO Unit := do
  let config := service.config
  let occurrence := toString origin.chunk
  let some assignment := assignments[origin.chunk]? | throw (IO.userError "missing exact shard assignment")
  unless assignment.worker == Materialize.workerIdentity origin do
    throw (IO.userError "terminal shard publication belongs to another assignment")
  let some scopes := config.initialScopes | throw (IO.userError "missing fixed shard partition")
  let some obligation := scopes.find? (·.id == occurrence) | throw (IO.userError "invalid terminal shard")
  let command := if failed then SQLite.Command.abandon occurrence assignment
    else .settle occurrence assignment obligation.scope (certificate assignment) #[]
  let operation := "web-shard.terminal." ++ occurrence ++
    (if assignment.epoch == 1 then "" else "." ++ toString assignment.epoch)
  match ← service.authority.submit config.parent.id operation command with
  | .recorded .settled | .replayed .settled | .recorded .abandoned | .replayed .abandoned => pure ()
  | _ => throw (IO.userError "the retained shard terminal observation could not be recorded")

/-- Recover registered realizations and then consume the assigned journals.
The sink observes each receipt as it commits. A moved listener must already
serve the retained attempt before active processing can resume there.
An explicit replacement uses a distinct attempt under another authority.
The operator supplies execution capacity and fences physical Start routes.
Each claim commits independently of the other chunks. -/
def coordinate (sqlite database : System.FilePath) (realizations : Materialize.RegistrationRegistry)
    (run : DurableReceipt) (pool : Option EvaluationAdmission.Pool) (replayBudget : Option Nat)
    (live : Option ShardConfig.Plan) (onIntent : IntentSink)
    (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (replacements : Array ShardConfig.Reassignment := #[]) : IO Unit := do
  let requests := replacements.filter (·.invocation == run.attempt.invocation.toNat)
  let service ← openRun sqlite database realizations run pool replayBudget live reconstructionBytes requests
  let emitted ← Std.Mutex.new ({} : Std.HashSet (UInt64 × UInt64))
  let deliver : IntentSink := fun intent key => do
    let previous ← emitted.atomically (modifyGet fun seen => seen.containsThenInsert (key.request, key.generation))
    unless previous do onIntent intent key
  if let some prior ← service.reconcile then
    for result in prior do dispatch deliver result
  if (← service.seals.observe service.config.parent.id).any (·.receipt.isSome) then return
  IO.ofExcept (validateReplacements run live pool requests)
  let assignments ← provision service run requests
  let diagnosticShards ← Std.Mutex.new ({} : Std.HashSet Nat)
  let streamed ← service.stream { maxIdlePolls := 1200, wait := IO.sleep 250 } fun _ _ event observed => do
    match observed with
    | .accepted result => dispatch deliver result
    | .diagnostic cause =>
      if cause.fatal || run.binding.selections.any (fun selection => event.report.name.isPrefixOf selection.name) then
        diagnosticShards.atomically (modify (·.insert event.origin.chunk))
  let streamed ← IO.ofExcept (streamed.mapError (fun cause => reprStr cause))
  let fatal ← diagnosticShards.atomically get
  for shard in streamed.shards do
    match shard.outcome with
    | .error _ => pure ()
    | .ok terminal =>
      terminalEntry service assignments shard.origin (fatal.contains shard.origin.chunk || terminal != .completed)
  match ← service.close with
  | .sealed _ | .replayed _ => pure ()
  | .replayBudgetExceeded detail =>
    throw (IO.userError s!"Shard {detail.shard} replay needs {detail.minimumRows} or more rows. \
      The replay budget is {detail.limit}. Raise remote.shardReplayReports and restart the gateway to retry this run.")
  | .replayProgress shard checked =>
    throw (IO.userError s!"Shard {shard} verified {checked.next} of {checked.count} rows. \
      The next reconciliation will resume this journal.")
  | _ => throw (IO.userError "the shards have not certified the requested positives")

/-- Observe the original parent's retained terminal answer after gateway loss. -/
def evaluation (sqlite database : System.FilePath) (realizations : Materialize.RegistrationRegistry)
    (run : DurableReceipt) : IO EvaluationStatus := do
  let service ← openRun sqlite database realizations run
  let some observed ← service.seals.observe service.config.parent.id
    | return ⟨.pending, some "The retained shard parent is unavailable"⟩
  return match observed.receipt with
  | some ⟨_, .succeeded _⟩ => ⟨.succeeded, none⟩
  | some ⟨_, .partialFailure⟩ => ⟨.failed, some "A shard did not complete the requested discovery"⟩
  | some ⟨_, .unsatisfied reason _⟩ => ⟨.failed, some reason⟩
  | none => ⟨.pending, some "The shards have not certified the requested positives"⟩

end Hydra.Web.Jobsets.Sharded
