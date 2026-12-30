module

public import HydraFoundation.Config
public import HydraQueuePostgres.Cursor
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.Reconciler.Config
public import HydraQueuePostgres.RegistrationAdmission
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraSqlPostgres.Service

/-! Runtime helpers for PostgreSQL evaluation reconciliation, roster visits,
joined retries, and managed successors. Transport endpoints, execution
decoders, and signal polling loops are injected by the service entrypoint. -/

@[expose] public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open NamedEvaluationConsumer NamedEvaluationConsumer.Postgres
open NamedEvaluationMaterialization.Postgres

def openLedger (psql : System.FilePath) (h : ScheduledConfig.History)
    (scopes : Array String) (mode : ResourceReservedPostgres.Mode) :
    IO ManagedWarm.Ledger := do
  let observed ← h.open psql scopes mode
  return ⟨(h.registry.connection psql).transaction, (h.ledger.connection psql).transaction, observed.config⟩

/-- Classify the checkpoint contention errors emitted when two reconcilers
race over the same report checkpoint or pending selection. -/
public def isCheckpointContention (cause : IO.Error) : Bool :=
  let text := cause.toString
  (text.splitOn "stale or unauthorized checkpoint").length > 1 ||
    (text.splitOn "changed pending selection").length > 1

/-- Read-only check whether a checkpoint contention failure occurred because a
peer reconciler already committed the verified child for `invocation`.
Returns `some key` only when `invocation > 0`, the exact trigger row exists,
and `Successor.Observation.inspectAnyGroup` verifies a committed child.
Returns `none` on any lookup error so classification never masks the original
checkpoint failure. -/
public def verifiedCommittedChild? (link : ManagedWarm.GroupLink)
    (render : NamedEvaluationMaterialization.Render) (scope : String)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (mkRender : Option (Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render) := none)
    (invocation : UInt64) : IO (Option Hydra.Completion.Key) := do
  unless invocation > 0 do return none
  let check : IO (Option Hydra.Completion.Key) := do
    let e := link.evaluator
    let [(token, run)] := (← PostgresJobsetRunRegistry.pageThroughUsing
        (DurableQueue.PostgresAdmission.Identity.read e.source e.config)
        scope.toUTF8 (invocation - 1) invocation 1 e.config.allocation).toList
      | return none
    unless run.attempt.invocation == invocation do return none
    let some (_, some (_, key)) ← Successor.Observation.inspectAnyGroup
        link render scope token placement id mkRender
      | return none
    return some key
  match ← check.toBaseIO with
  | .ok found => return found
  | .error _ => return none

def runVisit (json : Json) (action : Visit) (verify : IO Unit)
    (pollRoster : IO Unit → Nat → IO Unit → IO Unit)
    (runOnce : IO (Option Roster.Result)) (exact : ByteArray → IO Bool)
    (verifiedChild? : UInt64 → IO (Option Hydra.Completion.Key) := fun _ => pure none) : IO Unit := do
  let report := fun (done : Bool) => IO.println (if done then "transferred" else "pending")
  let runScan (classifyRace : Bool) : IO Unit := do
    let some result ← runOnce | IO.println "empty"
    let status := if result.advanced then "advanced" else "superseded"
    IO.println s!"invocation {result.invocation} {status}"
    match result.outcome with
    | .ok value => report value
    | .error cause =>
      if classifyRace && isCheckpointContention cause then
        if let .ok (some key) ← (verifiedChild? result.invocation).toBaseIO then
          throw (IO.userError
            s!"optimistic checkpoint contention ({status}; peer committed verified child {key.request}:{key.generation}): {cause}")
      throw (IO.userError s!"visit failed ({status}): {cause}")
  match action with
  | .scan => runScan false
  | .poll =>
    let interval ← IO.ofExcept <| Hydra.Config.decodeObj json (Hydra.Config.fieldD · "interval" 1000)
    pollRoster verify interval (runScan true)
  | .exact token => report (← exact token.toUTF8)

structure RetryEnv (ε : Type) where
  read : Hydra.Sql.Postgres.Transaction
  writer : Hydra.Sql.Postgres.Transaction
  ledgerConfig : DurableQueue.PostgresAdmission.Identity.Config
  routes : Array (Endpoint ε)
  joined : Seal → IO Bool
  instruction : RetryInstruction

def retainedM {ε : Type} (intent : JoinedRetry.Intent) :
    ReaderT (RetryEnv ε) IO (Retry.Provenance intent) := fun env => do
  let some saved ← Retry.recover env.read env.writer env.ledgerConfig intent
    | throw (IO.userError "missing exact evaluator turnover receipt")
  unless env.instruction.matches saved.failure.failure.val do
    throw (IO.userError "retry instruction does not match the retained joined failure")
  return saved

def runRetryAction {ε : Type} {id : JournalAuthority.Id}
    (action : RetryAction) (route : Protected ε id) (decode : ExecutionDecoder)
    (intent : JoinedRetry.Intent) : ReaderT (RetryEnv ε) IO Unit := fun env => do
  match action with
  | .retry =>
    match ← Retry.run env.read env.writer env.ledgerConfig route decode env.joined intent
        (fun _ => env.instruction.matches) with
    | .refused => throw (IO.userError "evaluator retry refused")
    | .recorded assignment =>
      discard <| (retainedM intent).run env
      IO.println s!"recorded {assignment}"
    | .transferred assignment => IO.println s!"transferred {assignment}"
  | .visit =>
    let saved ← (retainedM intent).run env
    let ok ← Retry.Successor.visit env.read env.writer env.ledgerConfig env.routes decode env.joined intent
      ⟨saved.successor, intent.assignment.succ⟩
    unless ok do throw (IO.userError "evaluator successor visit refused")
    IO.println "visited"
  | .cancel =>
    let saved ← (retainedM intent).run env
    let permit := fun call assignment => pure (call == saved.successor && assignment == intent.assignment.succ)
    match ← Retry.Successor.Retirement.cancel env.read env.writer env.ledgerConfig env.routes decode env.joined
        permit intent ⟨saved.successor, intent.assignment.succ⟩ with
    | .refused => throw (IO.userError "evaluator successor cancellation refused")
    | .denied decision => throw (IO.userError s!"evaluator successor cancellation denied: {repr decision}")
    | .retired _ _ released => IO.println (if released then "cancelled and released" else "cancelled")

structure SuccessorEnv (ε : Type) (grouped : Bool) (id : JournalAuthority.Id) where
  cfg : ReconcilerConfig
  destination : SuccessorDestination
  route : Protected ε id
  link : ManagedWarm.Transfer grouped
  scope : String
  placement : EvaluationEnrollment.Placement
  original : JournalAuthority.Id
  groupBudget : Option GroupEvaluationBudget.Policy := none
  groupService : Option Hydra.Sql.Postgres.Service := none

def readSuccessorRequests {ε : Type} {grouped : Bool} {id : JournalAuthority.Id}
    (file : System.FilePath) (name : String) :
    ReaderT (SuccessorEnv ε grouped id) IO (Array Successor.Request) :=
  fun env => do
    IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= validateSuccessorRequests env.cfg env.destination name)

def runReserveRequests {ε : Type} {grouped : Bool} {id : JournalAuthority.Id}
    (file : System.FilePath) (mkRender : Option (Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render)) :
    ReaderT (SuccessorEnv ε grouped id) IO Unit := fun env => do
  -- Each grant compares the captured caller inventory. Process this
  -- list in order so an earlier grant is visible to the next snapshot.
  let requests ← readSuccessorRequests file "reserve-managed-successors" env
  let mut failed := false
  for request in requests do
    let result ← (Successor.reserveScheduled env.link env.scope env.placement env.original env.route request
      (groupBudget := env.groupBudget) (groupService := env.groupService) (mkRender := mkRender)).toBaseIO
    let status := if result.isOk then "recorded" else "unconfirmed"
    failed := failed || !result.isOk
    IO.println s!"invocation {request.request} {status}"
  if failed then throw (IO.userError "one or more managed successor reservations unconfirmed")

def runVisitRequests {ε : Type} {grouped : Bool} {id : JournalAuthority.Id}
    (file : System.FilePath) (mkRender : Option (Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render)) :
    ReaderT (SuccessorEnv ε grouped id) IO Unit := fun env => do
  let requests ← readSuccessorRequests file "visit-managed-successors" env
  let visit req := Successor.visitScheduled env.link env.scope env.placement env.original env.route req mkRender
  let mut failed := false
  let width := env.destination.maxConcurrent
  unless 0 < width do
    throw (IO.userError "managedSuccessor.maxConcurrent must be positive")
  for index in [:(requests.size + width - 1) / width] do
    let offset := index * width
    let batch := requests.extract offset (offset + width)
    let tasks ← batch.mapM fun request => IO.asTask (prio := .dedicated) (visit request)
    for (request, task) in batch.zip tasks do
      let (status, ok) := match ← IO.wait task with
        | .ok (.matched _) => ("matched", true)
        | .ok .deferred => ("deferred", true)
        | .ok .skipped => ("skipped", false)
        | .ok (.rejected _) => ("rejected", false)
        | .error _ => ("unconfirmed", false)
      failed := failed || !ok
      IO.println s!"invocation {request.request} {status}"
  if failed then throw (IO.userError "one or more managed successor visits failed")

def runSuccessorAction {ε : Type} {grouped : Bool} {id : JournalAuthority.Id}
    (render : NamedEvaluationMaterialization.Render)
    (action : SuccessorAction) (env : SuccessorEnv ε grouped id)
    (mkRender : Option (Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render) := none) :
    IO Unit := do
  match action with
  | .installSelection =>
    Successor.Selection.install env.link
    IO.println "installed"
  | .delivery action token =>
    match grouped, env.link with
    | false, _ => throw (IO.userError "expected grouped recovery")
    | true, group =>
      let some d ← Successor.discover group env.scope env.placement env.original id token.toUTF8 mkRender
        | IO.println "missing"
      -- Check the selection tables before contacting a producer. A ticket
      -- hint alone cannot authorize delivery or stand in for acceptance.
      let selected ← Successor.ticket group true d.receipt
      match action with
      | .select =>
        let accepted ← Successor.selectGroup group render env.route d mkRender
        IO.println (if accepted then "accepted" else "pending")
      | .repair =>
        unless selected do
          unless d.active do throw (IO.userError "inactive grouped successor")
          IO.println "pending"
          return
        let (_, key) ← Successor.Selection.repairGroup group render d.intent id env.placement.claimant mkRender
        IO.println s!"repaired {key.request} {key.generation}"
  | .resumeGroup token =>
    match grouped, env.link with
    | false, _ => throw (IO.userError "expected grouped recovery")
    | true, group =>
      match ← Successor.resumeGroup group env.scope env.placement env.original env.route token.toUTF8 mkRender with
      | none => IO.println "missing"
      | some (.matched _) => IO.println "matched"
      | some .deferred => IO.println "deferred"
      | some .skipped => throw (IO.userError "inactive grouped successor")
      | some (.rejected _) => throw (IO.userError "grouped successor prefix rejected")
  | .install =>
    Successor.install env.link
    IO.println "installed"
  | .reserve file => (runReserveRequests file mkRender).run env
  | .visit file => (runVisitRequests file mkRender).run env
  | .autoRoute token =>
    match ← Successor.AutoRoute.reserveInFlight env.link env.scope env.placement env.original env.route token.toUTF8
        (groupBudget := env.groupBudget) (groupService := env.groupService) (mkRender := mkRender) with
    | .existing _ => IO.println "existing"
    | .ineligible => IO.println "ineligible"
    | .reserved r =>
      IO.println (Json.mkObj [
        ("status", "reserved"),
        ("request", toJson (toString r.successor.key.request)),
        ("generation", toJson (toString r.successor.key.generation)),
        ("operation", toJson (toString r.successor.operation)),
        ("frontier", toJson r.retained.reports.size)
      ]).compress
  | .settleGroup _ =>
    throw (IO.userError "grouped successor settlement requires the reconciler settlement entrypoint")
  | .retirePredecessor .. =>
    throw (IO.userError "grouped predecessor retirement requires the reconciler settlement entrypoint")
  | .installRetirement =>
    throw (IO.userError "predecessor retirement installation requires the reconciler settlement entrypoint")
  | .disposeAbandoned .. =>
    throw (IO.userError "abandoned evaluation disposal requires the reconciler settlement entrypoint")
  | .revokeLease .. | .upgradeDrained => throw (IO.userError "expected grouped budget recovery")
  | .takeoverGroup .. =>
    throw (IO.userError "grouped evaluation takeover requires the reconciler settlement entrypoint")

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler
