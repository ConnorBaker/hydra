module

import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.Profiles.LaunchBinding
import HydraEvaluationNixCache.ManagedIets.JoinReceipt
import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.Reconciler.Config
import HydraQueuePostgres.Reconciler.Runtime
import HydraQueuePostgres.GroupEvaluationBudget
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorker.ReservationScope.Core
import HydraWorkerRecovery.TerminationEvidence

/-! CLI entrypoint for the PostgreSQL evaluation reconciler, roster polling,
joined retry commands, and managed successor orchestration. -/

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator RemoteEvaluationWork
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler

private def routeEndpoint (r : Route) : IO (Hydra.Evaluator.Grpc.Endpoint × Nat) := do
  let (host, port, deadline, budget) ←
    r.resolveEndpoint Hydra.Transport.Grpc.validClientHost Hydra.Evaluator.Grpc.maxReportBytes
  return (⟨host, port, deadline⟩, budget)

private def successorEndpoint (json : Json) (original : JournalAuthority.Id) :
    IO (SuccessorDestination × JournalAuthority.Id × Hydra.Evaluator.Grpc.Endpoint × Nat) := do
  let (dest, id, host, port, deadline, budget) ←
    decodeSuccessorEndpoint Hydra.Transport.Grpc.validClientHost Hydra.Evaluator.Grpc.maxReportBytes
      json original
  return (dest, id, ⟨host, port, deadline⟩, budget)

private def successorPolling (json : Json) (original : JournalAuthority.Id) :
    IO (Option (JournalAuthority.Id × Bool × Hydra.Evaluator.Grpc.Endpoint × Nat)) := do
  let some (id, repair, host, port, deadline, budget) ←
    decodeSuccessorPolling Hydra.Transport.Grpc.validClientHost Hydra.Evaluator.Grpc.maxReportBytes
      json original
    | return none
  return some (id, repair, ⟨host, port, deadline⟩, budget)

namespace EvaluationRetry

open NamedEvaluationConsumer.Postgres

private def provider (work : Descriptor) : Except String ManagedIets.Provider := do
  let profileJson ← Json.parse work.profileBinding
  let (executable, key) ← Hydra.Config.decodeObj profileJson fun fields =>
    Prod.mk <$> Hydra.Config.field fields "executable" <*> Hydra.Config.field fields "profile"
  let profile : Profiles.Profile ← fromJson? (profileJson.setObjVal! "key" (toJson key))
  unless key == work.profile && profile.binding executable == work.profileBinding.toUTF8 do
    throw "managed evaluator archive requires the exact original profile"
  profile.managedProvider executable

private def quiescence (directory : System.FilePath) (id : JournalAuthority.Id) (evidence : Seal) : IO Bool := do
  let confirmed ← OptionT.run do
    guard (evidence.descriptor.authority == id.val)
    let joined ← OptionT.mk (pure evidence.joined)
    let code ← OptionT.mk <| pure <| match evidence.terminal.outcome with
      | .completed => some (0 : UInt32)
      | .commandFailed code _ => some code
      | .prelaunchRejected _ => none
    let producer ← OptionT.lift <| IO.ofExcept (provider evidence.descriptor)
    let claim : ManagedIets.JoinReceipt.Claim := ⟨id, evidence.descriptor.attempt, evidence.descriptor.source,
      producer, joined.unit, evidence.terminal.reportCount, code⟩
    OptionT.lift <| claim.confirmed directory
  return confirmed.getD false

def run (psql : System.FilePath) (file request : System.FilePath) (action : RetryAction) : IO Unit := do
  let config : RetryConfig ← readStrictRetry file #["evaluator", "scope", "authority", "claimant", "host",
    "port", "deadlineMs", "reportReconstructionBytes", "joinDirectory"]
  let instruction : RetryInstruction ← readStrictRetry request #["action", "ledgerHistory", "request", "generation",
    "operation", "claimant", "descriptor", "assignment", "nextAttempt", "nextOperation", "nextToken", "unit",
    "reportCount", "exitCode", "stderr"]
  let intent ← IO.ofExcept (instruction.intent config action)
  let id ← IO.ofExcept (JournalAuthority.parse config.authority)
  unless !config.scope.trimAscii.isEmpty && config.joinDirectory.isAbsolute do
    throw (IO.userError "invalid dedicated evaluator scope or join directory")
  let (address, budget) ← routeEndpoint config.toRoute
  let route := Protected.grpc id config.claimant address budget
  let routes := #[Endpoint.bound route]
  let read := (config.evaluator.registry.connection psql).transaction
  let writer := Retry.dedicated (config.evaluator.ledger.connection psql).transaction
  unless (← writer "SELECT 'dedicated'" true) == "dedicated" do
    throw (IO.userError "unconfirmed dedicated evaluator retry history")
  let ledger ← config.evaluator.open psql #[config.scope] .ordinary
  let env : RetryEnv Evaluator.Grpc.Start.Error :=
    ⟨read, writer, ledger.config, routes, quiescence config.joinDirectory id, instruction⟩
  (runRetryAction action route IetsInventoryProfile.executionDecoder intent).run env

end EvaluationRetry

-- One poller holds no private position. Each attempt reopens the installed
-- cursor and rechecks the immutable transfer before moving the shared marker.
private def pollRoster (verify : IO Unit) (interval : Nat) (scan : IO Unit) : IO Unit := do
  unless 0 < interval && interval < UInt32.size do
    throw (IO.userError "expected a positive uint32 roster interval")
  verify
  Hydra.Cli.pollUnitWithSignals interval scan
    (fun cause => IO.eprintln s!"hydra-evaluation-reconciler-postgres: roster visit: {cause}")
    "expected a positive uint32 roster interval"

private def usage := String.intercalate "\n" [
  "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --install-roster CONFIG | --visit-roster CONFIG",
  "       hydra-evaluation-reconciler-postgres --poll-roster CONFIG",
  "       hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID",
  "       hydra-evaluation-reconciler-postgres (--install-managed-successors | --install-managed-successor-selection | --install-predecessor-retirements) CONFIG",
  "       hydra-evaluation-reconciler-postgres --resume-grouped-successor CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--select-grouped-successor | --repair-grouped-successor) CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres (--reserve-managed-successors | --visit-managed-successors) CONFIG REQUESTS",
  "       hydra-evaluation-reconciler-postgres --auto-route-successor CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres --settle-grouped-successor CONFIG TRIGGER",
  "       hydra-evaluation-reconciler-postgres --retire-grouped-predecessor CONFIG TRIGGER (--predecessor-quiescent | --host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW)",
  "       hydra-evaluation-reconciler-postgres --dispose-abandoned-evaluation CONFIG TRIGGER (--journal-fenced | --host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW)",
  "       hydra-evaluation-reconciler-postgres --takeover-grouped-evaluation CONFIG TRIGGER (--journal-fenced | --host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW)",
  "       hydra-evaluation-reconciler-postgres --inspect-group-evaluation-budget CONFIG [PEER_CONFIG ...]",
  "       hydra-evaluation-reconciler-postgres (--retry-evaluation | --visit-retry-successor | --cancel-retry-successor) CONFIG REQUEST"]

private inductive ReconcilerCommand where
  | retry (psql config request : System.FilePath) (action : RetryAction)
  | inspectGroupBudget (psql path : String) (peerPaths : List String)
  | reconcile (psql path : String) (command : Reconciler.Command)

private def parseArgs (args : List String) : Except String ReconcilerCommand :=
  let withToken (psql path token : String) (mk : String → Reconciler.Command) : Except String ReconcilerCommand :=
    if token.isEmpty then .error "missing scheduled trigger" else .ok (.reconcile psql path (mk token))
  match args with
  | [psql, "--retry-evaluation", config, request] => .ok (.retry psql config request .retry)
  | [psql, "--visit-retry-successor", config, request] => .ok (.retry psql config request .visit)
  | [psql, "--cancel-retry-successor", config, request] => .ok (.retry psql config request .cancel)
  | [psql, "--install-managed-successor-selection", path] =>
    .ok (.reconcile psql path (.successors .installSelection))
  | [psql, "--install-managed-successors", path] =>
    .ok (.reconcile psql path (.successors .install))
  | [psql, "--install-predecessor-retirements", path] =>
    .ok (.reconcile psql path (.successors .installRetirement))
  | [psql, "--select-grouped-successor", path, token] =>
    withToken psql path token (.successors <| .delivery .select ·)
  | [psql, "--repair-grouped-successor", path, token] =>
    withToken psql path token (.successors <| .delivery .repair ·)
  | [psql, "--resume-grouped-successor", path, token] =>
    withToken psql path token (.successors <| .resumeGroup ·)
  | [psql, "--reserve-managed-successors", path, requests] =>
    .ok (.reconcile psql path (.successors (.reserve requests)))
  | [psql, "--visit-managed-successors", path, requests] =>
    .ok (.reconcile psql path (.successors (.visit requests)))
  | [psql, "--auto-route-successor", path, token] =>
    withToken psql path token (.successors <| .autoRoute ·)
  | [psql, "--settle-grouped-successor", path, token] =>
    withToken psql path token (.successors <| .settleGroup ·)
  | [psql, "--retire-grouped-predecessor", path, token, "--predecessor-quiescent"] =>
    withToken psql path token (.successors <| .retirePredecessor · .journalQuiescent)
  | [psql, "--retire-grouped-predecessor", path, token, "--host-termination", provider, inst, proof] =>
    withToken psql path token (.successors <| .retirePredecessor · (.host provider inst proof))
  | [psql, "--retire-grouped-predecessor", path, token, "--termination-evidence", raw] =>
    withToken psql path token (.successors <| .retirePredecessor · (.raw raw))
  | [psql, "--dispose-abandoned-evaluation", path, token, "--journal-fenced"] =>
    withToken psql path token (.successors <| .disposeAbandoned · .journalQuiescent)
  | [psql, "--dispose-abandoned-evaluation", path, token, "--host-termination", provider, inst, proof] =>
    withToken psql path token (.successors <| .disposeAbandoned · (.host provider inst proof))
  | [psql, "--dispose-abandoned-evaluation", path, token, "--termination-evidence", raw] =>
    withToken psql path token (.successors <| .disposeAbandoned · (.raw raw))
  | [psql, "--takeover-grouped-evaluation", path, token, "--journal-fenced"] =>
    withToken psql path token (.successors <| .takeoverGroup · .journalQuiescent)
  | [psql, "--takeover-grouped-evaluation", path, token, "--host-termination", provider, inst, proof] =>
    withToken psql path token (.successors <| .takeoverGroup · (.host provider inst proof))
  | [psql, "--takeover-grouped-evaluation", path, token, "--termination-evidence", raw] =>
    withToken psql path token (.successors <| .takeoverGroup · (.raw raw))
  | [psql, "--recover-selection", path, token] => withToken psql path token .recover
  | psql :: "--inspect-group-evaluation-budget" :: path :: peerPaths =>
    .ok (.inspectGroupBudget psql path peerPaths)
  | [psql, "--install-roster", path] => .ok (.reconcile psql path .install)
  | [psql, "--poll-roster", path] => .ok (.reconcile psql path (.visit .poll))
  | [psql, "--visit-roster", path] => .ok (.reconcile psql path (.visit .scan))
  | [psql, path, token] =>
    if ["--resume-grouped-successor", "--select-grouped-successor", "--repair-grouped-successor",
        "--reserve-managed-successors", "--visit-managed-successors", "--auto-route-successor",
        "--settle-grouped-successor", "--retire-grouped-predecessor",
        "--dispose-abandoned-evaluation", "--takeover-grouped-evaluation", "--recover-selection",
        "--inspect-group-evaluation-budget",
        "--retry-evaluation", "--visit-retry-successor", "--cancel-retry-successor"].contains path then
      Hydra.Cli.failUsage usage
    else withToken psql path token (.visit <| .exact ·)
  | _ => Hydra.Cli.failUsage usage

private structure ReconcileEnv where
  json : Json
  cfg : ReconcilerConfig
  scope : String
  id : JournalAuthority.Id
  e : ManagedWarm.Ledger
  d : ManagedWarm.Ledger
  trust : Bool

private def ReconcileEnv.render (env : ReconcileEnv) :=
  NamedPlacement.encodeOffer env.d.config.limits

private def ReconcileEnv.route (env : ReconcileEnv) : IO (Protected Evaluator.Grpc.Start.Error env.id) := do
  let endpoint : Route ← IO.ofExcept (fromJson? env.json)
  let (address, budget) ← routeEndpoint endpoint
  return Protected.grpc env.id env.cfg.managedWarmQueue.evaluationPlacement.claimant address budget

private def runSuccessors {grouped : Bool} (env : ReconcileEnv) (action : SuccessorAction)
    (link : ManagedWarm.Transfer grouped) : IO Unit := do
  let (destination, id, address, budget) ← successorEndpoint env.json env.id
  let placement := env.cfg.managedWarmQueue.evaluationPlacement
  let route := Protected.grpc id placement.claimant address budget
  runSuccessorAction env.render action
    ⟨env.cfg, destination, route, link, env.scope, placement, env.id,
      env.cfg.managedWarmQueue.evaluationGroupBudget⟩
    (if grouped then some NamedPlacement.encodeOffer else none)

private def parseEvidenceSpec (env : ReconcileEnv) (spec : PredecessorEvidenceSpec) :
    IO (Option (Protected Evaluator.Grpc.Start.Error env.id) × Successor.Settlement.PredecessorEvidence) := do
  match spec with
  | .journalQuiescent =>
    pure (some (← env.route), Successor.Settlement.PredecessorEvidence.journalQuiescent)
  | .host provider inst proof =>
    let suffix := ((env.id.val.drop 17).take 32).toString
    let actorId := if suffix.isEmpty then "eval-predecessor" else s!"eval-{suffix}"
    let parsed ← IO.ofExcept (Hydra.Agent.TerminationEvidence.parse
      s!"host-terminated:{provider}:{inst}:{actorId}:{proof}")
    pure (none, Successor.Settlement.PredecessorEvidence.termination parsed)
  | .raw rawEvidence =>
    let parsed ← IO.ofExcept (Hydra.Agent.TerminationEvidence.parse rawEvidence)
    pure (none, Successor.Settlement.PredecessorEvidence.termination parsed)

private def reconcileGrouped (command : Reconciler.Command) : ReaderT ReconcileEnv IO Unit := fun env => do
  let c := env.cfg.managedWarmQueue
  let link : ManagedWarm.GroupLink := ⟨env.e, env.d, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let roster : Roster.Group.Config :=
    { link, scope := env.scope, placement := c.evaluationPlacement, trustDirectSuccess := env.trust }
  GroupEvaluationBudget.Postgres.verifySetupLane (fun sql _ => env.d.writer sql true)
    c.wireHistory c.scope c.evaluationGroupBudget env.cfg.project env.cfg.jobset
    env.e.config.pin.identity env.e.config.origin.evaluation env.e.config.allocation
  -- Settlement, retirement installation, predecessor retirement, abandonment disposal,
  -- and fenced takeover work regardless of managedSuccessorPolicy.
  match command with
  | .successors .installRetirement =>
    Successor.Settlement.installRetirement link
    IO.println "installed"
    return
  | .successors (.settleGroup token) =>
    let (_, target, peer, limit) ← successorEndpoint env.json env.id
    let replacement := Protected.grpc target c.evaluationPlacement.claimant peer limit
    match ← Successor.Settlement.settleSuccessorGroup link env.render env.scope
        c.evaluationPlacement (original := env.id) (target := target) replacement
        IetsInventoryProfile.executionDecoder
        (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust) token.toUTF8
        (some NamedPlacement.encodeOffer) c.evaluationGroupBudget with
    | .open =>
      IO.println (Json.mkObj [("status", "open")]).compress
    | .awaitingQuiescence =>
      IO.println (Json.mkObj [("status", "awaiting-quiescence")]).compress
    | .settled key op decision released =>
      IO.println (Json.mkObj [
        ("status", "settled"),
        ("request", toJson (toString key.request)),
        ("generation", toJson (toString key.generation)),
        ("operation", toJson (toString op)),
        ("decision", toJson (reprStr decision)),
        ("released", toJson released)
      ]).compress
    return
  | .successors (.retirePredecessor token spec) =>
    let (_, target, _, _) ← successorEndpoint env.json env.id
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.retirePredecessorGroup link env.scope c.evaluationPlacement
      (original := env.id) (target := target) source? IetsInventoryProfile.executionDecoder
      (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust) token.toUTF8 ev
      c.evaluationGroupBudget
    IO.println (Json.mkObj [
      ("status", "retired"),
      ("request", toJson (toString res.key.request)),
      ("generation", toJson (toString res.key.generation)),
      ("operation", toJson (toString res.predecessor)),
      ("mode", toJson res.mode),
      ("released", toJson res.released)
    ]).compress
    return
  | .successors (.disposeAbandoned token spec) =>
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.disposeAbandonedPredecessor link env.scope c.evaluationPlacement
      (original := env.id) source? IetsInventoryProfile.executionDecoder
      (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust) token.toUTF8 ev
      c.evaluationGroupBudget
    IO.println (Json.mkObj [
      ("status", "abandoned"),
      ("request", toJson (toString res.key.request)),
      ("generation", toJson (toString res.key.generation)),
      ("operation", toJson (toString res.operation)),
      ("mode", toJson res.mode),
      ("released", toJson res.released)
    ]).compress
    return
  | .successors (.takeoverGroup token spec) =>
    let (_, target, peer, limit) ← successorEndpoint env.json env.id
    let replacement := Protected.grpc target c.evaluationPlacement.claimant peer limit
    let (source?, ev) ← parseEvidenceSpec env spec
    let res ← Successor.Settlement.fenceAndRouteSuccessor link env.scope c.evaluationPlacement
      (original := env.id) (target := target) source? replacement
      IetsInventoryProfile.executionDecoder
      (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust) token.toUTF8 ev
      (some NamedPlacement.encodeOffer) c.evaluationGroupBudget
    IO.println (Json.mkObj [
      ("status", "taken-over"),
      ("request", toJson (toString res.key.request)),
      ("generation", toJson (toString res.key.generation)),
      ("predecessor", toJson (toString res.predecessor)),
      ("successor", toJson (toString res.successor)),
      ("frontier", toJson res.frontier),
      ("seededCursor", toJson res.seededCursor),
      ("reserved", toJson res.reserved),
      ("releasedPredecessor", toJson res.releasedPredecessor),
      ("mode", toJson res.mode)
    ]).compress
    return
  | _ => pure ()
  if let some succPolicy ← IO.ofExcept (decodeSuccessorPolicy env.json) then
    let (_, target, peer, limit) ← successorEndpoint env.json env.id
    let policy : Successor.GroupPoll.Config := ⟨roster, target, succPolicy.autoSelect, succPolicy.autoSettle⟩
    match command with
    | .install => Successor.GroupPoll.install policy
    | .visit action =>
      let original ← env.route
      let replacement := Protected.grpc target c.evaluationPlacement.claimant peer limit
      let scan := Successor.GroupPoll.runOnce policy env.render original replacement
        IetsInventoryProfile.executionDecoder (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust)
        (some NamedPlacement.encodeOffer) c.evaluationGroupBudget
      runVisit env.json action (Successor.GroupPoll.reopen policy) pollRoster scan
        (fun _ => throw (IO.userError "group successor selection requires the installed roster"))
        (verifiedCommittedChild? link env.render env.scope c.evaluationPlacement env.id (some NamedPlacement.encodeOffer))
    | _ => throw (IO.userError "unsupported grouped successor command")
  else
  match command with
  | .successors action => runSuccessors env action link
  | .recover token =>
    Reconcile.recoverGroupWith link env.render env.scope token.toUTF8 c.evaluationPlacement env.id
      (some NamedPlacement.encodeOffer)
    IO.println "recovered"
  | .install => Roster.Group.install roster
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visitGroup link env.render env.scope bytes
      c.evaluationPlacement route IetsInventoryProfile.executionDecoder
      (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust) (some NamedPlacement.encodeOffer)
      c.evaluationGroupBudget
    let verify := do
      Roster.Group.verify roster
      discard <| DurableQueue.PostgresCursor.observe env.e.writer (Roster.Group.cursor roster)
    runVisit env.json action verify pollRoster (Roster.Group.runOnce roster visit) visit
      (verifiedCommittedChild? link env.render env.scope c.evaluationPlacement env.id (some NamedPlacement.encodeOffer))

private def reconcileSingle (command : Reconciler.Command) : ReaderT ReconcileEnv IO Unit := fun env => do
  let c := env.cfg.managedWarmQueue
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let link : ManagedWarm.Link := ⟨env.e, env.d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let successor ← match command with
    | .install | .visit .scan | .visit .poll => successorPolling env.json env.id
    | _ => pure none
  let policy := successor.map fun (target, repair, _, _) => (target, repair)
  let roster : Roster.Config := ⟨link, env.scope, c.evaluationPlacement, env.trust, policy⟩
  match command with
  | .successors .installRetirement =>
    Successor.Settlement.installRetirement link
    IO.println "installed"
  | .successors action => runSuccessors env action link
  | .recover token =>
    Reconcile.recoverSelection link env.render env.scope token.toUTF8 c.evaluationPlacement env.id
    IO.println "recovered"
  | .install => Roster.install roster
  | .visit action =>
    let route ← env.route
    let visit := fun bytes => Reconcile.visit link env.render env.scope bytes
      c.evaluationPlacement route IetsInventoryProfile.executionDecoder (fun s => RemoteEvaluationWork.Seal.quiescent s env.trust)
    let turn := fun token => do
      let some (target, _, endpoint, limit) := successor | visit token
      let replacement := Protected.grpc target c.evaluationPlacement.claimant endpoint limit
      match ← Successor.poll roster env.render env.id replacement token with
      | .ordinary => visit token
      | .inactive => return false
      | .repaired => return true
      | .visited (.matched _) =>
        IO.println "successor prefix matched"
        return false
      | .visited .deferred | .visited .skipped => return false
      | .visited (.rejected _) => throw (IO.userError "successor prefix rejected")
    let verify := do
      Roster.verify roster
      discard <| DurableQueue.PostgresCursor.observe env.e.writer (Roster.cursor roster)
    runVisit env.json action verify pollRoster (Roster.runOnce roster turn) visit

private def reconcile (psql path : String) (command : Reconciler.Command) : IO Unit := do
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
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (cfg.project, cfg.jobset)).compress
  let e ← openLedger psql c.evaluator #[scope] .ordinary
  let d ← openLedger psql c.destination #[] .managedWarm
  let env : ReconcileEnv := ⟨json, cfg, scope, id, e, d, cfg.trustDirectSuccess.getD false⟩
  if grouped then (reconcileGrouped command).run env
  else (reconcileSingle command).run env

private def inspectGroupBudget (psql path : String) (peerPaths : List String) : IO Unit := do
  let paths := path :: peerPaths
  let mut refKey? : Option (String × String × String × String × String × String × Array ResourceReservation.Limit) := none
  let mut seenHistories : Array String := #[]
  let mut primaryDro? : Option Hydra.Sql.Postgres.Transaction := none
  let mut laneReaders : Array (GroupEvaluationBudget.LaneSpec × Hydra.Sql.Postgres.Transaction ×
      Option Hydra.Sql.Postgres.Transaction) := #[]
  for cfgPath in paths do
    let json ← Hydra.Cli.parseJsonFile cfgPath
    let cfg : ReconcilerConfig ← IO.ofExcept (fromJson? json)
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
  let snap ← GroupEvaluationBudget.Postgres.inspect dro laneReaders
  IO.println snap.compress

private def execute : ReconcilerCommand → IO Unit
  | .retry psql config request action => EvaluationRetry.run psql config request action
  | .inspectGroupBudget psql path peerPaths => inspectGroupBudget psql path peerPaths
  | .reconcile psql path command => reconcile psql path command

public def main (args : List String) : IO Unit := do
  let (pfx, rest) := if args.length > 1 then Hydra.ServiceCli.normalizeLegacyToolPrefix 1 false args else (#[], args)
  let dispatched := if pfx.isEmpty then args else pfx.toList ++ rest
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs (fun cmd =>
    try execute cmd finally Hydra.Sql.Postgres.closePool) dispatched
