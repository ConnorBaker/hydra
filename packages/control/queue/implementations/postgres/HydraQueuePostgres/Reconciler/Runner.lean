module

public import HydraFoundation.Cli
public import HydraQueuePostgres.GroupEvaluationBudget
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraQueuePostgres.Reconciler.Config
public import HydraQueuePostgres.Reconciler.Runtime
public import HydraSqlPostgres.Service
public import HydraWorker.ReservationScope.Core
public import HydraWorkerRecovery.TerminationEvidence

/-! Runner orchestration for the PostgreSQL evaluation reconciler, joined retry
commands, group budget inspection, and managed successor settlement. Transport
and evaluator profile hooks are injected by `hydra-evaluation-reconciler-postgres`. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open NamedEvaluationConsumer NamedEvaluationConsumer.Postgres
open NamedEvaluationMaterialization.Postgres

structure RunnerHooks (ε : Type) where
  validHost : String → Bool
  defaultMaxBytes : Nat
  executionDecoder : ExecutionDecoder
  sealQuiescent : Seal → Bool → IO Bool
  makeProtected : (id : JournalAuthority.Id) → UInt64 → String → UInt16 → Nat → Nat → Protected ε id
  makeBoundEndpoint : (id : JournalAuthority.Id) → UInt64 → String → UInt16 → Nat → Nat → Endpoint ε
  retryQuiescence : System.FilePath → JournalAuthority.Id → Seal → IO Bool
  encodeOffer : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render

private def resolveRoute {ε : Type} (hooks : RunnerHooks ε) (r : Route) :
    IO (String × UInt16 × Nat × Nat) :=
  r.resolveEndpoint hooks.validHost hooks.defaultMaxBytes

private def resolveSuccessorEndpoint {ε : Type} (hooks : RunnerHooks ε)
    (json : Json) (original : JournalAuthority.Id) :
    IO (SuccessorDestination × JournalAuthority.Id × String × UInt16 × Nat × Nat) :=
  decodeSuccessorEndpoint hooks.validHost hooks.defaultMaxBytes json original

private def resolveSuccessorPolling {ε : Type} (hooks : RunnerHooks ε)
    (json : Json) (original : JournalAuthority.Id) :
    IO (Option (JournalAuthority.Id × Bool × String × UInt16 × Nat × Nat)) :=
  decodeSuccessorPolling hooks.validHost hooks.defaultMaxBytes json original

def runRetryCommand {ε : Type} (hooks : RunnerHooks ε)
    (psql file request : System.FilePath) (action : RetryAction) : IO Unit := do
  let config : RetryConfig ← readStrictRetry file #["evaluator", "scope", "authority", "claimant", "host",
    "port", "deadlineMs", "reportReconstructionBytes", "joinDirectory"]
  let instruction : RetryInstruction ← readStrictRetry request #["action", "ledgerHistory", "request", "generation",
    "operation", "claimant", "descriptor", "assignment", "nextAttempt", "nextOperation", "nextToken", "unit",
    "reportCount", "exitCode", "stderr"]
  let intent ← IO.ofExcept (instruction.intent config action)
  let id ← IO.ofExcept (JournalAuthority.parse config.authority)
  unless !config.scope.trimAscii.isEmpty && config.joinDirectory.isAbsolute do
    throw (IO.userError "invalid dedicated evaluator scope or join directory")
  let (host, port, deadline, budget) ← resolveRoute hooks config.toRoute
  let route := hooks.makeProtected id config.claimant host port deadline budget
  let routes := #[hooks.makeBoundEndpoint id config.claimant host port deadline budget]
  let read := (config.evaluator.registry.connection psql).transaction
  let writer := Retry.dedicated (config.evaluator.ledger.connection psql).transaction
  unless (← writer "SELECT 'dedicated'" true) == "dedicated" do
    throw (IO.userError "unconfirmed dedicated evaluator retry history")
  let ledger ← config.evaluator.open psql #[config.scope] .ordinary
  let env : RetryEnv ε :=
    ⟨read, writer, ledger.config, routes, hooks.retryQuiescence config.joinDirectory id, instruction⟩
  (runRetryAction action route hooks.executionDecoder intent).run env

private def pollRoster (verify : IO Unit) (interval : Nat) (scan : IO Unit) : IO Unit := do
  unless 0 < interval && interval < UInt32.size do
    throw (IO.userError "expected a positive uint32 roster interval")
  verify
  Hydra.Cli.pollUnitWithSignals interval scan
    (fun cause => IO.eprintln s!"hydra-evaluation-reconciler-postgres: roster visit: {cause}")
    "expected a positive uint32 roster interval"

private structure ReconcileEnv (ε : Type) where
  hooks : RunnerHooks ε
  json : Json
  cfg : ReconcilerConfig
  scope : String
  id : JournalAuthority.Id
  e : ManagedWarm.Ledger
  d : ManagedWarm.Ledger
  trust : Bool
  groupService : Hydra.Sql.Postgres.Service

private def ReconcileEnv.render {ε : Type} (env : ReconcileEnv ε) :=
  env.hooks.encodeOffer env.d.config.limits

private def ReconcileEnv.route {ε : Type} (env : ReconcileEnv ε) :
    IO (Protected ε env.id) := do
  let endpoint : Route ← IO.ofExcept (fromJson? env.json)
  let (host, port, deadline, budget) ← resolveRoute env.hooks endpoint
  return env.hooks.makeProtected env.id env.cfg.managedWarmQueue.evaluationPlacement.claimant host port deadline budget

private def runSuccessors {ε : Type} {grouped : Bool} (env : ReconcileEnv ε)
    (action : SuccessorAction) (link : ManagedWarm.Transfer grouped) : IO Unit := do
  let (destination, id, host, port, deadline, budget) ← resolveSuccessorEndpoint env.hooks env.json env.id
  let placement := env.cfg.managedWarmQueue.evaluationPlacement
  let route := env.hooks.makeProtected id placement.claimant host port deadline budget
  runSuccessorAction env.render action
    ⟨env.cfg, destination, route, link, env.scope, placement, env.id,
      env.cfg.managedWarmQueue.evaluationGroupBudget, some env.groupService⟩
    (if grouped then some env.hooks.encodeOffer else none)

private def parseEvidenceSpec {ε : Type} (env : ReconcileEnv ε)
    (spec : Option Hydra.Agent.TerminationEvidence.Spec) :
    IO (Option (Protected ε env.id) × Successor.Settlement.PredecessorEvidence) := do
  match spec with
  | none =>
    pure (some (← env.route), .journalQuiescent)
  | some s =>
    let suffix := ((env.id.val.drop 17).take 32).toString
    let actorId := if suffix.isEmpty then "eval-predecessor" else s!"eval-{suffix}"
    pure (none, .termination (← IO.ofExcept (s.resolveWithActor actorId)))

private def keyFields (key : Hydra.Completion.Key) : List (String × Json) :=
  [("request", toJson (toString key.request)), ("generation", toJson (toString key.generation))]

private def reconcileGrouped {ε : Type} (command : Command) (env : ReconcileEnv ε) : IO Unit := do
  let c := env.cfg.managedWarmQueue
  let link : ManagedWarm.GroupLink := ⟨env.e, env.d, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let roster : Roster.Group.Config :=
    { link, scope := env.scope, placement := c.evaluationPlacement, trustDirectSuccess := env.trust }
  GroupEvaluationBudget.Postgres.verifySetupLane (fun sql _ => env.d.writer sql true)
    c.wireHistory c.scope c.evaluationGroupBudget env.cfg.project env.cfg.jobset
    env.e.config.pin.identity env.e.config.origin.evaluation env.e.config.allocation
  let quiescent := (env.hooks.sealQuiescent · env.trust)
  let mkRender := some env.hooks.encodeOffer
  match command with
  | .successors .installRetirement =>
    Successor.Settlement.installRetirement link
    IO.println "installed"
    return
  | .successors (.revokeLease trigger operation token) =>
    unless c.evaluationGroupBudget.isSome do throw (IO.userError "missing evaluation group budget")
    Successor.Settlement.revokeSuccessorLease link env.scope c.evaluationPlacement env.id
      trigger.toUTF8 operation token env.groupService
    IO.println "reconciled"
    return
  | .successors .upgradeDrained =>
    let some policy := c.evaluationGroupBudget | throw (IO.userError "missing evaluation group budget")
    discard <| verifiedGroup link
    let count ← GroupEvaluationBudget.Postgres.upgradeDrained env.groupService.session
      env.e.writer policy env.e.config.pin.identity
    IO.println s!"upgraded {count}"
    return
  | .successors (.settleGroup token) =>
    let (_, target, host, port, deadline, limit) ← resolveSuccessorEndpoint env.hooks env.json env.id
    let replacement := env.hooks.makeProtected target c.evaluationPlacement.claimant host port deadline limit
    match ← Successor.Settlement.settleSuccessorGroup link env.render env.scope
        c.evaluationPlacement (original := env.id) (target := target) replacement
        env.hooks.executionDecoder quiescent token.toUTF8 mkRender c.evaluationGroupBudget (some env.groupService) with
    | .open => IO.println (Json.mkObj [("status", .str "open")]).compress
    | .awaitingQuiescence => IO.println (Json.mkObj [("status", .str "awaiting-quiescence")]).compress
    | .settled key op decision released =>
      IO.println (Json.mkObj <| [("status", .str "settled")] ++ keyFields key ++
        [("operation", toJson (toString op)), ("decision", toJson (reprStr decision)), ("released", toJson released)]).compress
    return
  | .successors (.retirePredecessor token spec) =>
    let (_, target, _, _, _, _) ← resolveSuccessorEndpoint env.hooks env.json env.id
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.retirePredecessorGroup link env.scope c.evaluationPlacement
      (original := env.id) (target := target) source? env.hooks.executionDecoder
      quiescent token.toUTF8 ev c.evaluationGroupBudget (some env.groupService)
    IO.println (Json.mkObj <| [("status", .str "retired")] ++ keyFields res.key ++
      [("operation", toJson (toString res.predecessor)), ("mode", toJson res.mode), ("released", toJson res.released)]).compress
    return
  | .successors (.disposeAbandoned token spec) =>
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.disposeAbandonedPredecessor link env.scope c.evaluationPlacement
      (original := env.id) source? env.hooks.executionDecoder
      quiescent token.toUTF8 ev c.evaluationGroupBudget (some env.groupService)
    IO.println (Json.mkObj <| [("status", .str "abandoned")] ++ keyFields res.key ++
      [("operation", toJson (toString res.operation)), ("mode", toJson res.mode), ("released", toJson res.released)]).compress
    return
  | .successors (.takeoverGroup token spec) =>
    let (_, target, host, port, deadline, limit) ← resolveSuccessorEndpoint env.hooks env.json env.id
    let replacement := env.hooks.makeProtected target c.evaluationPlacement.claimant host port deadline limit
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.fenceAndRouteSuccessor link env.scope c.evaluationPlacement
      (original := env.id) (target := target) source? replacement
      env.hooks.executionDecoder quiescent token.toUTF8 ev mkRender c.evaluationGroupBudget (some env.groupService)
    IO.println (Json.mkObj <| [("status", .str "taken-over")] ++ keyFields res.key ++
      [("predecessor", toJson (toString res.predecessor)), ("successor", toJson (toString res.successor)),
       ("frontier", toJson res.frontier), ("seededCursor", toJson res.seededCursor),
       ("reserved", toJson res.reserved), ("releasedPredecessor", toJson res.releasedPredecessor),
       ("mode", toJson res.mode)]).compress
    return
  | _ => pure ()
  if let some succPolicy ← IO.ofExcept (decodeSuccessorPolicy env.json) then
    let (_, target, host, port, deadline, limit) ← resolveSuccessorEndpoint env.hooks env.json env.id
    let policy : Successor.GroupPoll.Config := ⟨roster, target, succPolicy.autoSelect, succPolicy.autoSettle⟩
    match command with
    | .install => Successor.GroupPoll.install policy
    | .visit action =>
      let original ← env.route
      let replacement := env.hooks.makeProtected target c.evaluationPlacement.claimant host port deadline limit
      let scan := Successor.GroupPoll.runOnce policy env.render original replacement
        env.hooks.executionDecoder quiescent mkRender c.evaluationGroupBudget (some env.groupService)
      runVisit env.json action (Successor.GroupPoll.reopen policy) pollRoster scan
        (fun _ => throw (IO.userError "group successor selection requires the installed roster"))
        (verifiedCommittedChild? link env.render env.scope c.evaluationPlacement env.id mkRender)
    | _ => throw (IO.userError "unsupported grouped successor command")
  else
  match command with
  | .successors action => runSuccessors env action link
  | .recover token =>
    Reconcile.recoverGroupWith link env.render env.scope token.toUTF8 c.evaluationPlacement env.id mkRender
    IO.println "recovered"
  | .install => roster.traversal.install
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visitGroup link env.render env.scope bytes
      c.evaluationPlacement route env.hooks.executionDecoder quiescent mkRender c.evaluationGroupBudget (some env.groupService)
    let scan := roster.traversal
    runVisit env.json action scan.reopen pollRoster (scan.runOnce visit) visit
      (verifiedCommittedChild? link env.render env.scope c.evaluationPlacement env.id mkRender)

private def reconcileSingle {ε : Type} (command : Command) (env : ReconcileEnv ε) : IO Unit := do
  let c := env.cfg.managedWarmQueue
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let link : ManagedWarm.Link := ⟨env.e, env.d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let successor ← match command with
    | .install | .visit .scan | .visit .poll => resolveSuccessorPolling env.hooks env.json env.id
    | _ => pure none
  let policy := successor.map fun (target, repair, _, _, _, _) => (target, repair)
  let roster : Roster.Config := ⟨link, env.scope, c.evaluationPlacement, env.trust, policy⟩
  let quiescent := (env.hooks.sealQuiescent · env.trust)
  match command with
  | .successors .installRetirement =>
    Successor.Settlement.installRetirement link
    IO.println "installed"
  | .successors action => runSuccessors env action link
  | .recover token =>
    Reconcile.recoverSelection link env.render env.scope token.toUTF8 c.evaluationPlacement env.id
    IO.println "recovered"
  | .install => roster.traversal.install
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visit link env.render env.scope bytes
      c.evaluationPlacement route env.hooks.executionDecoder quiescent
    let turn := fun token => do
      let some (target, _, host, port, deadline, limit) := successor | visit token
      let replacement := env.hooks.makeProtected target c.evaluationPlacement.claimant host port deadline limit
      match ← Successor.poll roster env.render env.id replacement token with
      | .ordinary => visit token
      | .inactive => return false
      | .repaired => return true
      | .visited (.matched _) =>
        IO.println "successor prefix matched"
        return false
      | .visited .deferred | .visited .skipped => return false
      | .visited (.rejected _) => throw (IO.userError "successor prefix rejected")
    let scan := roster.traversal
    runVisit env.json action scan.reopen pollRoster (scan.runOnce turn) visit

def runReconcile {ε : Type} (hooks : RunnerHooks ε) (psql path : String) (command : Command)
    (validateOnly : Bool := false) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile path
  let cfg : ReconcilerConfig ← IO.ofExcept (fromJson? json)
  let c := cfg.managedWarmQueue
  unless !cfg.project.isEmpty && !cfg.jobset.isEmpty &&
      Agent.ReservationScope.valid c.scope &&
      Agent.ReservationScope.valid c.wireHistory && c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid scheduled evaluator or route")
  let grouped ← IO.ofExcept (groupedConfig command json c)
  unless grouped do
    if let .successors (.delivery ..) := command then throw (IO.userError "expected grouped recovery")
    if let .successors (.resumeGroup _) := command then throw (IO.userError "expected grouped recovery")
    unless c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let id ← IO.ofExcept (JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept ((hooks.encodeOffer c.destination.resourceLimits).validateRule c.rule)
  if validateOnly then
    unless grouped && (← IO.ofExcept (decodeSuccessorPolicy json)).isSome do
      throw (IO.userError "expected grouped managed successor policy")
    if let some budget := c.evaluationGroupBudget then
      discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
      unless c.evaluator.invocationRange.isSome do
        throw (IO.userError "shared evaluation group budget requires a disjoint invocationRange")
    for history in [c.evaluator, c.destination] do
      Hydra.Completion.Postgres.requireHexIdentity "invalid roster ledger history" history.ledgerHistory
      unless history.evaluationOrigin != history.realizationOrigin &&
          [history.evaluationOrigin, history.realizationOrigin].all (Hydra.Hex.isLowerHex 64) do
        throw (IO.userError "invalid roster registration origins")
      ResourceReservedPostgres.validateLimits history.pool history.resourceLimits
      discard <| IO.ofExcept (history.invocationRange.mapM ScheduledConfig.RangePin.assignment)
      history.registry.validate
      history.ledger.validate
    discard <| resolveRoute hooks (← IO.ofExcept (fromJson? json))
    discard <| resolveSuccessorEndpoint hooks json id
    return
  let scope := (toJson (cfg.project, cfg.jobset)).compress
  let e ← openLedger psql c.evaluator #[scope] .ordinary
  let d ← openLedger psql c.destination #[] .managedWarm
  let groupService := c.destination.ledger.connection psql
  let env : ReconcileEnv ε := ⟨hooks, json, cfg, scope, id, e, d, cfg.trustDirectSuccess.getD false, groupService⟩
  if grouped then reconcileGrouped command env
  else reconcileSingle command env

def inspectGroupBudget (psql path : String) (peerPaths : List String) : IO Unit := do
  let mut refKey? : Option (String × String × String × String × String × String × Array ResourceReservation.Limit) := none
  let mut seenHistories : Array String := #[]
  let mut primaryDro? : Option Hydra.Sql.Postgres.Transaction := none
  let mut laneReaders : Array (GroupEvaluationBudget.LaneSpec × Hydra.Sql.Postgres.Transaction ×
      Option Hydra.Sql.Postgres.Transaction) := #[]
  for cfgPath in path :: peerPaths do
    let cfg : ReconcilerConfig ← Hydra.Cli.readJsonFile cfgPath
    let c := cfg.managedWarmQueue
    let poolKey := (c.wireHistory, c.scope, c.destination.ledgerHistory,
      c.destination.evaluationOrigin, c.destination.realizationOrigin, c.destination.pool,
      c.destination.resourceLimits.qsort (fun a b => a.name < b.name))
    match refKey? with
    | none => refKey? := some poolKey
    | some expected =>
      unless poolKey == expected do
        throw (IO.userError s!"group evaluation budget config {cfgPath} has mismatched pool or destination identity")
    let scope := (toJson (cfg.project, cfg.jobset)).compress
    let e ← openLedger psql c.evaluator #[scope] .ordinary
    if seenHistories.contains e.config.pin.identity then
      throw (IO.userError s!"duplicate evaluator ledger history in --inspect-group-evaluation-budget: {e.config.pin.identity}")
    seenHistories := seenHistories.push e.config.pin.identity
    if primaryDro?.isNone then
      let d ← openLedger psql c.destination #[] .managedWarm
      primaryDro? := some (fun sql _ => d.writer sql true)
    let ero : Hydra.Sql.Postgres.Transaction := fun sql _ => e.writer sql true
    let sro : Hydra.Sql.Postgres.Transaction := fun sql _ => e.source sql true
    if let some alloc := e.config.allocation then
      if 0 < alloc.allocation.first && alloc.allocation.first ≤ alloc.allocation.last &&
          alloc.allocation.last < UInt64.size then
        laneReaders := laneReaders.push
          ⟨⟨cfg.project, cfg.jobset, e.config.pin.identity, e.config.origin.evaluation,
            alloc.allocation.first.toUInt64, alloc.allocation.last.toUInt64⟩, ero, some sro⟩
  let some dro := primaryDro?
    | throw (IO.userError "missing group evaluation budget configuration")
  IO.println (← GroupEvaluationBudget.Postgres.inspect dro laneReaders).compress

inductive ReconcilerCommand where
  | validateRoute (path : String)
  | validateRoster (psql path : String)
  | retry (psql config request : System.FilePath) (action : RetryAction)
  | inspectGroupBudget (psql path : String) (peerPaths : List String)
  | reconcile (psql path : String) (command : Command)

def runMainWith {ε : Type} (hooks : RunnerHooks ε) (usage : String)
    (parseArgs : List String → Except String ReconcilerCommand) (args : List String) : IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs (fun cmd =>
    try
      match cmd with
      | .retry psql config request action => runRetryCommand hooks psql config request action
      | .inspectGroupBudget psql path peerPaths => inspectGroupBudget psql path peerPaths
      | .validateRoute path => do
        let route : Route ← Hydra.Cli.readJsonFile path
        discard <| resolveRoute hooks route
      | .validateRoster psql path => runReconcile hooks psql path .install true
      | .reconcile psql path command => runReconcile hooks psql path command
    finally Hydra.Sql.Postgres.closePool) args

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler
