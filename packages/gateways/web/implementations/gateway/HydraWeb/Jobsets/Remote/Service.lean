module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Stores
public import HydraWeb.Jobsets.Recovery
public import HydraWeb.Jobsets.NamedPublication

/-! Remote service state, run observations, and report accounting cache. -/

public section

namespace Hydra.Web.Jobsets

open Hydra.Controller Hydra.Evaluator Hydra.Jobset

open Hydra.Evaluator.Journal (Attempt Terminal)

open Hydra.Completion (Key)

open Hydra.Controller.RealizationHandoff (SelectedIntent)

open DurableEvaluator (Accounting)

structure BuildObservation where
  active : Bool := false
  result : Option (Except String Realized) := none

@[expose] public def buildKey (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

structure RunObservation where
  attempt : Attempt
  builds : Std.HashMap (UInt64 × UInt64) BuildObservation := {}
  message : Option String := none
  reportConflict : Option String := none

structure AccountingSnapshot where
  grant : Option NamedQueue.EvaluationGrant
  receipt : DurableReceipt
  source : ByteArray
  marker : Terminal EvaluationOutcome
  retained : Array (SelectedIntent × Key)

def AccountingSnapshot.agrees (left right : AccountingSnapshot) : Bool :=
  left.grant == right.grant && left.receipt == right.receipt && left.source.data == right.source.data &&
    left.marker.reportCount == right.marker.reportCount && left.marker.outcome == right.marker.outcome &&
    decide (left.retained = right.retained)

inductive AccountingWork where
  | checking (task : Task Accounting)
  | checked (result : Accounting)

private def AccountingWork.busy : AccountingWork → BaseIO Bool
  | .checking task => return !(← IO.hasFinished task)
  | .checked _ => pure false

abbrev AccountingEntry := AccountingSnapshot × AccountingWork

-- Keep reconciliation separate from replay of the two historical handles
-- in a browser comparison. Each slot owns at most one task. An unfinished
-- task stays in its slot until its result can be read.

structure AccountingCache where
  private mk ::
  latest : AccountingEntry
  historical : List AccountingEntry := []

structure RemoteService where
  private mk ::
  targets : Array Jobset
  remote : RemoteConfig
  durable : DurableService
  evaluator : DurableEvaluator.Resolver ByteArray
  stores : Stores
  scheduled : Option NamedQueue.Gateway
  direct : Option (Runtime × String)
  observations : Std.Mutex (Std.HashMap Scope RunObservation)
  recovery : Recovery
  accounting : Std.Mutex (Std.HashMap Scope AccountingCache)
  shardDatabase : Option (System.FilePath × System.FilePath)
  namedPublication : Option NamedPublication.Observer := none

def RemoteService.create (targets : Array Jobset) (remote : RemoteConfig)
    (durable : DurableService) (evaluator : DurableEvaluator.Resolver ByteArray)
    (stores : Stores) (scheduled : Option NamedQueue.Gateway)
    (direct : Option (Runtime × String))
    (observations : Std.Mutex (Std.HashMap Scope RunObservation))
    (recovery : Recovery) (accounting : Std.Mutex (Std.HashMap Scope AccountingCache))
    (shardDatabase : Option (System.FilePath × System.FilePath))
    (namedPublication : Option NamedPublication.Observer := none) : RemoteService :=
  ⟨targets, remote, durable, evaluator, stores, scheduled, direct, observations, recovery,
    accounting, shardDatabase, namedPublication⟩

def RemoteService.withoutNamedPublication (service : RemoteService) : RemoteService :=
  { service with namedPublication := none }

def RemoteService.setAccounting (service : RemoteService) (run : DurableReceipt)
    (source : ByteArray) (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : BaseIO Unit :=
  service.accounting.atomically do
    let recorded ← get
    let cache : Option AccountingCache := recorded[run.scope]?
    if let some (snapshot, work) := cache.map (·.latest) then
      if snapshot.receipt.attempt.invocation > run.attempt.invocation then return
      if ← work.busy then return
    let ordered := retained.qsort (fun left right => left.2.request < right.2.request)
    let snapshot := ⟨none, run, source, marker, ordered⟩
    set (recorded.insert run.scope ⟨(snapshot, .checked .accounted), cache.elim [] AccountingCache.historical⟩)

private def checkReportAccounting (session : DurableEvaluator.Session ByteArray)
    (marker : Terminal EvaluationOutcome) (retained : Array (SelectedIntent × Key)) : IO Accounting := do
  -- Replay the same acceptance and selection policy against a read-only snapshot of the registry.
  let registry : IntentRegistry := {
    observe := pure retained
    ensure := fun intent => do
      let some (previous, key) := retained.find? (fun entry => decide (entry.1.origin = intent.origin))
        | throw (IO.userError "A selected report is awaiting its durable realization registration")
      if previous.ordinal == intent.ordinal && previous.evidence.data == intent.evidence.data then
        return .registered key
      return .conflict }
  session.account registry 32 marker retained.size

def readAccounting (accounts : Std.Mutex (Std.HashMap Scope AccountingCache))
    (recovery : Recovery) (receipt : DurableReceipt)
    (grant : Option NamedQueue.EvaluationGrant)
    (session : DurableEvaluator.Session ByteArray) (marker : Terminal EvaluationOutcome)
    (retained : Array (SelectedIntent × Key)) : BaseIO Accounting := accounts.atomically do
  let recorded ← get
  let expected : AccountingSnapshot := ⟨grant, receipt, session.source, marker, retained⟩
  let cache : Option AccountingCache := recorded[receipt.scope]?
  -- Invocation order selects a slot only. Reuse still requires the exact
  -- receipt, evaluator grant, journal binding, seal and retained work.
  let newer := cache.filter fun c => c.latest.1.receipt.attempt.invocation > receipt.attempt.invocation
  let history := cache.elim [] AccountingCache.historical
  let same := fun (entry : AccountingEntry) => entry.1.receipt.attempt == receipt.attempt
  let checking : Accounting := .pending (some "Checking the retained evaluator reports")
  let current := if newer.isSome then history.find? same else cache.map AccountingCache.latest
  -- Keep the other half of a comparison. On a miss prefer evicting the
  -- least recently used finished entry and leave live checks running.
  let mut keep := history.filter (!same ·)
  if newer.isSome then
    if let [recent, older] := keep then
      if ← older.2.busy then
        if ← recent.2.busy then return checking
        keep := [older]
      else keep := [recent]
  let save := fun (work : AccountingWork) => recorded.insert receipt.scope <|
    match newer with
    | some c => { c with historical := (expected, work) :: keep }
    | none => ⟨(expected, work), history⟩
  let mut pending := checking
  if let some (snapshot, work) := current then
    let result ← match work with
      | .checked result => pure result
      | .checking task =>
        if !(← IO.hasFinished task) then return checking
        IO.wait task
    if snapshot.agrees expected then
      match result with
      | .pending _ true => pending := result
      | _ =>
        set (save (.checked result))
        return result
  -- Recovery only records the latest attempt. An older run must be able
  -- to check its own read-only snapshot even during a recovery sweep.
  if newer.isNone then
    if ← recovery.isActive receipt.attempt then return pending
  let task ← BaseIO.asTask (prio := .dedicated) do
    let checked ← (checkReportAccounting session marker retained).toBaseIO
    match checked with
    | .ok result => return result
    | .error cause => return .pending (some s!"Cannot account for the evaluator reports: {cause}") true
  set (save (.checking task))
  return pending

@[expose] public def RemoteService.note (service : RemoteService) (run : DurableReceipt)
    (update : RunObservation → RunObservation) : BaseIO Unit := service.observations.atomically do
  let records ← get
  let current := records[run.scope]?
  if current.any (fun previous => previous.attempt.invocation > run.attempt.invocation) then return
  let observed := (current.filter fun previous => previous.attempt == run.attempt).getD { attempt := run.attempt }
  set (records.insert run.scope (update observed))

@[expose] public def RemoteService.noteBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (update : BuildObservation → BuildObservation) : BaseIO Unit :=
  service.note run fun observed =>
    let key := buildKey key
    let value := update (observed.builds[key]?.getD {})
    { observed with builds := observed.builds.insert key value }

@[expose] public def RemoteService.withBuildActivity (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO α) : IO α := do
  service.noteBuild run key ({ · with active := true, result := none })
  try action
  finally
    service.noteBuild run key ({ · with active := false })

@[expose] public def RemoteService.observeBuild (service : RemoteService) (run : DurableReceipt) (key : Key)
    (action : IO (Option (Except String Realized))) : IO Unit :=
  service.withBuildActivity run key do
    if let some result ← action then service.noteBuild run key ({ · with result := some result })

def RemoteService.unconfirmedPublication (service : RemoteService) (run : DurableReceipt)
    (key : Key) (message : String) : IO α := do
  service.noteBuild run key ({ · with result := some (.error message) })
  throw (IO.userError message)

def RemoteService.dispatcher (service : RemoteService) : IO (Runtime × String) := do
  let some direct := service.direct | throw (IO.userError "scheduled gateways cannot dispatch builds")
  return direct

end Hydra.Web.Jobsets
