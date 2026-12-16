module

public import HydraEvaluation.IetsGeometry
public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.IetsInventoryJournal.Reader
import Init.Data.Array.QSort
import Std.Data.HashSet.Basic
import Std.Sync.Mutex

/-! Drive independently authorized Iets chunks over their retained Start and
report-page endpoints. Successful collection accounts for journal ordinals.
Coverage of names requires a separate evaluation correspondence argument. -/

namespace Hydra.Controller.ParallelEvaluation

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Evaluator.ShardPlanner (Geometry)
open Lean

/-- The accepted parent and common evaluator configuration. The caller and
workers attest that the snapshot has the same content at the logical store path,
and that the context identifies the same effective evaluation environment. A
matching descriptor expresses this premise and cannot establish it on its own.
Common options select flake or raw-file traversal, forcing recursion, worker
count, memory limit, or the local daemon store. The compiled profile selects
pure evaluation and disables import from derivation. -/
public structure Input where
  invocation : String
  snapshot : ByteArray
  context : ByteArray
  source : String
  executable : String
  args : Array String := #[]
  /-- Durable parent operation token for a reusable worker profile. -/
  operation : Option ByteArray := none
  /-- Opt into the mixed collector and bound its physical journal rows. -/
  inventoryRowLimit : Option Nat := none

/-- Opening and reading the bound journal of one trusted evaluator authority. -/
public structure Calls (StartFailure : Type) where
  openJournal : Profiles.Request → ByteArray → IO (Except StartFailure Profiles.Opening)
  reader : Reader ByteArray ByteArray ByteArray
  maxPageReports : Option Nat := none

/-- One authorized chunk placement. The journal authority is a retained
namespace. The origin store identifies the derivation closure's location. -/
public structure Shard (geometry : Geometry) (StartFailure : Type) where
  chunk : Fin geometry.count
  attempt : Attempt
  authority : String
  originStore : String
  profile : String
  calls : Calls StartFailure

/-- Configuration required on the worker to use its exact bound start. -/
public def profileFor (input : Input) (geometry : Geometry) (chunk : Fin geometry.count)
    (key authority originStore : String) : Profiles.Profile where
  key := key
  source := input.source
  evaluationArgs := input.args ++ #["--pure-eval", "--option", "allow-import-from-derivation", "false",
    "--max-jobs", "0"] ++ (if input.inventoryRowLimit.isSome then #[] else geometry.flags chunk)
  bindingDescriptor := some <| Json.mkObj <| [
    ("snapshot", toJson (input.snapshot.data.map UInt8.toNat)),
    ("context", toJson (input.context.data.map UInt8.toNat)),
    ("authority", toJson authority), ("originStore", toJson originStore),
    ("chunk", toJson chunk.val), ("count", toJson geometry.count), ("depth", toJson geometry.depth.toNat)
  ] ++ (if input.operation.isSome then [("version", toJson (2 : Nat))]
    else [("version", toJson (1 : Nat)), ("invocation", toJson input.invocation)])
    ++ (input.inventoryRowLimit.map fun limit =>
      ("branchInventory", Json.mkObj [("version", toJson (1 : Nat)), ("rowLimit", toJson limit)])).toList

/-- Recover the configured profile bytes from a journal using the parent's
retained operation. Equality checks the entire operation prefix. -/
public def Input.profileBindingFrom (input : Input) (source : ByteArray) : Option ByteArray :=
  let prefixSize := (Profiles.journalBinding ByteArray.empty input.operation).size
  let base := source.extract prefixSize source.size
  if Profiles.journalBinding base input.operation == source then some base else none

/-- Reconnecting under a configured operation recovers exactly the profile
whose attributed bytes the journal retains. -/
public theorem Input.profileBindingFrom_sound (input : Input) {source profile : ByteArray}
    (recovered : input.profileBindingFrom source = some profile) :
    source = Profiles.journalBinding profile input.operation := by
  dsimp only [profileBindingFrom] at recovered
  split at recovered
  · rename_i matched
    exact (beq_iff_eq.mp matched).symm.trans (congrArg (Profiles.journalBinding · input.operation)
      (Option.some.inj recovered))
  · contradiction

/-- The source and execution provenance attached to every committed row.
Ordinal identity is local to the exact journal authority and attempt. -/
public structure Attribution where
  invocation : String
  snapshot : ByteArray
  context : ByteArray
  chunk : Nat
  attempt : Attempt
  authority : String
  originStore : String
  binding : ByteArray

/-- Exact journal attribution shared by placement, recovery, and report consumption. -/
public def attributionFor (input : Input) {geometry : Geometry} (chunk : Fin geometry.count)
    (attempt : Attempt) (profile authority originStore : String) : Attribution :=
  let binding := (profileFor input geometry chunk profile authority originStore).binding input.executable
  ⟨input.invocation, input.snapshot, input.context, chunk.val, attempt, authority, originStore,
    Profiles.journalBinding binding input.operation⟩

/-- A validated record and its original producer ordinal and JSONL text. -/
public structure Event where
  origin : Attribution
  ordinal : Nat
  report : Iets.Report
  original : String

/-- A physical ordinal can carry a report or a checked branch inventory. -/
public inductive Row where
  | report (report : Iets.Report) (original : String)
  | inventory (raw : ByteArray)
  deriving DecidableEq

/-- The discovery callback consumes jobs and diagnostics. Inventory stays at
its original ordinal in the cursor and is available to exact replay. -/
public def Row.report? : Row → Option (Iets.Report × String)
  | .report observed original => some (observed, original)
  | .inventory _ => none

public abbrev Cursor := Remote.Cursor ByteArray Row IetsJournal.TerminalOutcome

/-- Interpret one shard's bytes under the original configured row mode. The
page reader retains every physical ordinal, including inventories. -/
public def readerFor (input : Input) {geometry : Geometry} (chunk : Fin geometry.count) (origin : Attribution)
    (raw : Reader ByteArray ByteArray ByteArray) : Reader ByteArray Row IetsJournal.TerminalOutcome :=
  if input.inventoryRowLimit.isSome then
    let invocation : IetsInventoryJournal.Invocation geometry :=
      ⟨⟨origin.authority, origin.attempt, origin.binding⟩, chunk⟩
    IetsJournal.readWith raw (fun bytes => do
      match ← IetsInventoryJournal.decode invocation bytes with
      | .inventory _ => return .inventory bytes
      | .report report =>
        let some original := String.fromUTF8? bytes | throw "Iets report is not UTF-8"
        return .report report original) (fun _ _ => IetsJournal.decodeTerminal) id
  else
    IetsJournal.readWith raw (fun bytes => do
      let (report, original) ← IetsJournal.decodeReport bytes
      return .report report original)
      (fun attempt source bytes => (·.outcome) <$> IetsJournal.decodeObservedTerminal attempt source bytes) id

/-- A failure to open an exact chunk journal or collect its pages. -/
public inductive Failure (StartFailure : Type) where
  | opening (cause : StartFailure)
  | openingIO (cause : IO.Error)
  | read (cause : Remote.Error)
  | readIO (cause : IO.Error)
  | misplacedReport (ordinal owner : Nat)
  | callback (ordinal : Nat) (cause : IO.Error)
  | waitIO (cause : IO.Error)

/-- Consumption of one shard. The cursor advances after the callbacks for a
validated page return. On retry the caller may receive the same event again. -/
public structure Observation (StartFailure : Type) where
  origin : Attribution
  opened : Option Profiles.Opening
  cursor : Cursor
  outcome : Except (Failure StartFailure) IetsJournal.TerminalOutcome

/-- Only a confirmed Start supplies an admission. A successful read-only
opening remains visible separately in `opened`. -/
public def Observation.started (observation : Observation StartFailure) : Option Profiles.Admission :=
  match observation.opened with
  | some (.admission answer) => some answer
  | _ => none

/-- The individual observations for the validated inventory. -/
public structure Result (StartFailure : Type) where
  private mk ::
  shards : Array (Observation StartFailure)

/-- All retained journals were read through a successful producer exit.
This status makes no claim about absence or completeness of evaluation names. -/
public def Result.allSuccessfulSeals (result : Result StartFailure) : Bool :=
  result.shards.all fun shard => match shard.outcome with
    | .ok .completed => true
    | _ => false

private def sourcePath (source : String) (flake : Bool) : Bool := Id.run do
  let path := if flake && source.startsWith "path:" then (source.drop 5).toString else source
  if path.contains '?' || (flake && path.contains '%') then return false
  let path ← match path.splitOn "#" with
    | [path] => pure path
    | [path, fragment] =>
      if flake && !fragment.isEmpty then pure path else return false
    | _ => return false
  let "" :: "nix" :: "store" :: root :: components := path.splitOn "/" | return false
  let hash := root.toList.take 32
  let canonical name := !name.isEmpty && name != "." && name != ".."
  return root.length > 33 && root.toList[32]? == some '-' &&
    hash.all ("0123456789abcdfghijklmnpqrsvwxyz".contains ·) && components.all canonical

private def supportedArgs : List String → Std.HashSet String → Bool
  | [], _ => true
  | flag :: rest, seen =>
    if seen.contains flag then false
    else
      let next := seen.insert flag
      match flag, rest with
      | "--flake", rest | "--force-recurse", rest => supportedArgs rest next
      | "--eval-store", "daemon" :: rest => supportedArgs rest next
      | "--workers", value :: rest | "--max-memory-size", value :: rest =>
        (value.toNat?.any fun n => toString n == value && n < UInt64.size &&
          (flag == "--max-memory-size" || n > 0)) && supportedArgs rest next
      | _, _ => false

/-- The bounded driver validates its retained inventory before contacting any
worker. Chunk indices are in range, and a complete set has one owner per chunk.
Two jobs cannot use the same attempt in the same journal namespace. -/
public inductive PlanError where
  | invalidConcurrency
  | invalidPageLimit
  | pageLimitForShard (chunk : Nat)
  | invalidInput
  | incompatibleArguments
  | incompleteInventory
  | invalidEndpoint (chunk : Nat)
  | duplicateChunk (chunk : Nat)
  | duplicateAttempt (chunk : Nat)
  | duplicateProfile (chunk : Nat)
  deriving DecidableEq, Repr

private def validate (input : Input) {geometry : Geometry} (shards : Array (Shard geometry StartFailure))
    (maxConcurrent limit : Nat) (requireComplete : Bool) : Except PlanError Unit := do
  if maxConcurrent == 0 then throw .invalidConcurrency
  if limit == 0 then throw .invalidPageLimit
  unless !input.invocation.trimAscii.isEmpty && !input.snapshot.isEmpty && !input.context.isEmpty &&
      sourcePath input.source (input.args.contains "--flake") &&
      (System.FilePath.mk input.executable).isAbsolute && !input.operation.any (!Profiles.validOperation ·) do
    throw .invalidInput
  if input.inventoryRowLimit.isSome && input.operation.isNone then throw .invalidInput
  unless supportedArgs input.args.toList {} do throw .incompatibleArguments
  if requireComplete && shards.size != geometry.count then throw .incompleteInventory
  let mut chunks : Std.HashSet Nat := {}
  let mut attempts : Std.HashSet (String × UInt64 × UInt64) := {}
  let mut profiles : Std.HashSet (String × String) := {}
  for shard in shards do
    let chunk := shard.chunk.val
    if shard.calls.maxPageReports.any (· < limit) then throw (.pageLimitForShard chunk)
    unless Profiles.validKey shard.profile && !shard.authority.trimAscii.isEmpty &&
        !shard.originStore.trimAscii.isEmpty do
      throw (.invalidEndpoint chunk)
    let (duplicateChunk, nextChunks) := chunks.containsThenInsert chunk
    if duplicateChunk then throw (.duplicateChunk chunk)
    chunks := nextChunks
    let (duplicateAttempt, nextAttempts) :=
      attempts.containsThenInsert (shard.authority, shard.attempt.invocation, shard.attempt.number)
    if duplicateAttempt then throw (.duplicateAttempt chunk)
    attempts := nextAttempts
    let (duplicateProfile, nextProfiles) := profiles.containsThenInsert (shard.authority, shard.profile)
    if duplicateProfile then throw (.duplicateProfile chunk)
    profiles := nextProfiles

/-- Live delivery and replay assign every named report to its chunk. Only
a diagnostic at the root may be repeated by any producer. Whether an
in-scope diagnostic prevents completion is a separate parent decision. -/
public def reportInScope (geometry : Geometry) (chunk : Fin geometry.count) (report : Iets.Report) : Bool :=
  (report.name.isEmpty && !report.result.isOk) || geometry.owner report.name == chunk

private def consume (input : Input) {geometry : Geometry} (shard : Shard geometry StartFailure) (origin : Attribution)
    (initial : Cursor) (limit : Nat) (polling : Remote.Polling) (emit : Event → IO Unit) :
    BaseIO (Cursor × Except (Failure StartFailure) IetsJournal.TerminalOutcome) := do
  let reader := readerFor input shard.chunk origin shard.calls.reader
  let mut cursor := initial
  let mut idle := 0
  repeat
    match ← polling.cancelled.toBaseIO with
    | .error cause => return (cursor, .error (.waitIO cause))
    | .ok true => return (cursor, .error (.read .cancelled))
    | .ok false => pure ()
    let page ← match ← (Remote.poll reader cursor limit).toBaseIO with
      | .error cause => return (cursor, .error (.readIO cause))
      | .ok (.error cause) => return (cursor, .error (.read cause))
      | .ok (.ok page) => pure page
    for row in page.reports do
      let some (report, _) := row.report.report? | continue
      unless reportInScope geometry shard.chunk report do
        return (cursor, .error (.misplacedReport row.ordinal (geometry.owner report.name).val))
    for row in page.reports do
      let some (report, original) := row.report.report? | continue
      if let .error cause ← (emit ⟨origin, row.ordinal, report, original⟩).toBaseIO then
        return (cursor, .error (.callback row.ordinal cause))
    cursor := page.cursor
    if let some terminal := cursor.outcome then return (cursor, .ok terminal)
    if page.reports.isEmpty then
      match ← polling.cancelled.toBaseIO with
      | .error cause => return (cursor, .error (.waitIO cause))
      | .ok true => return (cursor, .error (.read .cancelled))
      | .ok false => pure ()
      if idle == polling.maxIdlePolls then return (cursor, .error (.read .idleBudgetExhausted))
      idle := idle + 1
      if let .error cause ← polling.wait.toBaseIO then return (cursor, .error (.waitIO cause))
    else
      idle := 0
  return (cursor, .error (.read .cancelled))

private def observe (input : Input) {geometry : Geometry} (shard : Shard geometry StartFailure)
    (limit : Nat) (polling : Remote.Polling) (emit : Event → IO Unit) :
    BaseIO (Observation StartFailure) := do
  let origin := attributionFor input shard.chunk shard.attempt shard.profile shard.authority shard.originStore
  let binding := origin.binding
  let cursor : Cursor := Remote.Cursor.initial shard.attempt binding
  let cancelled ← match ← polling.cancelled.toBaseIO with
    | .error cause => return ⟨origin, none, cursor, .error (.waitIO cause)⟩
    | .ok cancelled => pure cancelled
  if cancelled then return ⟨origin, none, cursor, .error (.read .cancelled)⟩
  let profileBinding := (profileFor input geometry shard.chunk shard.profile shard.authority
    shard.originStore).binding input.executable
  let opened ← match ← (shard.calls.openJournal ⟨shard.attempt, shard.profile⟩ profileBinding).toBaseIO with
    | .error cause => return ⟨origin, none, cursor, .error (.openingIO cause)⟩
    | .ok (.error cause) => return ⟨origin, none, cursor, .error (.opening cause)⟩
    | .ok (.ok opened) => pure opened
  let (last, outcome) ← consume input shard origin cursor limit polling emit
  return ⟨origin, some opened, last, outcome⟩

/-- Observe a checked inventory of already-authorized chunks. At most
the configured number of shard readers run concurrently per call. This limit
governs driver tasks. External capacity and authorization remain the grant
authority's responsibility. Cancellation of this task signals each polling task.
The caller can also supply a shared cancellation flag. In-flight calls and waits
use their own deadlines. Polling cancellation leaves remote producers under
their original authority. Callbacks can run concurrently, with order preserved
within each shard. Failed shards leave other readers running and return individual
observations in inventory order. Reopen the same journals and replay the prefix
with the same event identities after a lost reply or consumer restart. -/
private def runInventory (input : Input) (geometry : Geometry) (shards : Array (Shard geometry StartFailure))
    (maxConcurrent limit : Nat) (polling : Remote.Polling) (emit : Event → IO Unit) (requireComplete : Bool) :
    BaseIO (Except PlanError (Result StartFailure)) := do
  if let .error cause := validate input shards maxConcurrent limit requireComplete then return .error cause
  let stopped ← IO.Promise.new (α := Unit)
  if ← IO.checkCanceled then stopped.resolve ()
  let polling := { polling with cancelled := do
    if ← stopped.isResolved then return true
    polling.cancelled }
  let next ← Std.Mutex.new 0
  let workers ← (List.range (min maxConcurrent shards.size)).mapM fun _ =>
    BaseIO.asTask (prio := .dedicated) do
      let mut results := #[]
      repeat
        let index ← next.atomically (modifyGet fun index => (index, index + 1))
        let some shard := shards[index]? | break
        let result ← observe input shard limit polling emit
        results := results.push (index, result)
      return results
  let mut results := #[]
  for worker in workers do
    -- IO.wait cannot observe cancellation of the task doing the waiting.
    while !(← IO.hasFinished worker) do
      if ← IO.checkCanceled then
        stopped.resolve ()
        break
      IO.sleep 10
    results := results ++ (← IO.wait worker)
  return .ok ⟨(results.qsort (fun left right => left.1 < right.1)).map Prod.snd⟩

/-- Observe every chunk in an authorized inventory with bounded parallelism.
Callbacks preserve each journal's report order and can run concurrently. -/
public def run (input : Input) (geometry : Geometry) (shards : Array (Shard geometry StartFailure))
    (maxConcurrent limit : Nat) (polling : Remote.Polling) (emit : Event → IO Unit) :
    BaseIO (Except PlanError (Result StartFailure)) :=
  runInventory input geometry shards maxConcurrent limit polling emit true

/-- Recover an authorized subset while other chunks are unassigned or have
retired. A successful collection accounts only for the requested journals. -/
public def runAssigned (input : Input) (geometry : Geometry) (shards : Array (Shard geometry StartFailure))
    (maxConcurrent limit : Nat) (polling : Remote.Polling) (emit : Event → IO Unit) :
    BaseIO (Except PlanError (Result StartFailure)) :=
  runInventory input geometry shards maxConcurrent limit polling emit false

end Hydra.Controller.ParallelEvaluation
