module

import HydraAdmission.EvaluationEnrollment
import HydraCompletionApi.ResourceReservation.Json
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraElasticityPostgres.Managed
import HydraFoundation.Cli
import HydraNixExecution.LaunchScope.Preparation
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.GroupEvaluationBudget
import HydraQueuePostgres.Issuer
import HydraSqlPostgres.Service
import HydraStore.DurablePublication
import HydraWorker.ReservationScope.Core

/-! Thin CLI entrypoint for `hydra-managed-warm-issuer-postgres`. -/

open Lean Hydra Hydra.Controller Hydra.Agent Hydra.Completion
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Controller.NamedEvaluationMaterialization.Postgres.Issuer
open Hydra.Agent.LaunchScope.Preparation

private structure Policy where
  worker : System.FilePath
  workerInstance : String
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  registry : System.FilePath
  destination : NamedDelivery.Issue.Target
  deriving FromJson

private def placementHooks : PlacementHooks := ⟨NamedPlacement.validate, NamedPlacement.encodeOffer⟩

private def receivingCache (json : Json) : Except String String := do
  let policy ← match Store.DurablePublication.CachePolicy.fromJsonFields json with
    | .ok p => pure p
    | .error "expected exactly one binary cache policy" => throw "expected exactly one receiver cache policy"
    | .error e => throw e
  policy.readSelector

private def cacheReceiver (nix nixStore : System.FilePath) (directory cache : String) :
    NamedDelivery.Call := fun request => do
  let claim ← IO.ofExcept request.check
  unless request.order.directory == directory &&
      (← IO.FS.realPath directory).toString == directory do
    throw (IO.userError "expected the provisioned receiving registry")
  let (registry, _) ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩
    directory claim.destination "/nix/store"
  (← Store.NamedReceipt.Receiver.openCall request.order registry ⟨nixStore, cache⟩) request

private def runShared (psql file : System.FilePath) (token : String) (action : Action) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (grouped, p) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    (·, ·) <$> Hydra.Config.fieldD fields "groupedManaged" false <*>
      Hydra.Config.Validate.ofExcept (fromJson? (α := SharedConfig) json)
  let c := p.managedWarmQueue
  unless validPublicationPolicy token p.project p.jobset p.receiver p.directory c do
    throw (IO.userError "invalid shared publication policy")
  if grouped then
    unless 0 < c.rule.placements.size && c.destination.registry == c.destination.ledger do
      throw (IO.userError "expected a grouped placement journal")
    let isRecover := match action with | .recover .. => true | _ => false
    IO.ofExcept (checkSharedSchema json c isRecover)
  let call ← match action with
    | .recover nix nixStore => cacheReceiver nix nixStore p.directory <$> IO.ofExcept (receivingCache json)
    | _ => do
      let ep : EndpointConfig ← IO.ofExcept (fromJson? json)
      unless !ep.host.isEmpty && !ep.host.contains '\x00' &&
          ep.port > 0 && ep.port < UInt16.size && ep.maxBytes > 0 &&
          ep.maxBytes < UInt32.size && ep.deadlineMs > 0 do
        throw (IO.userError "invalid shared publication endpoint")
      pure (NamedDelivery.Grpc.client ⟨ep.host, ep.port.toUInt16, ep.deadlineMs⟩ ep.maxBytes)
  let target : NamedDelivery.Issue.Target := ⟨p.receiver, p.directory⟩
  let historyEnv : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let selected ← match grouped with
    | true => do
      let (authority, _, _, link) ← (openReadOnlyGroupLinkM placementHooks "write during grouped publication observation").run historyEnv
      NamedDelivery.Postgres.Journal.scheduledFor true
        (link, NamedPlacement.encodeOffer c.destination.resourceLimits, authority, some NamedPlacement.encodeOffer)
        p.project p.jobset token c.evaluationPlacement target
    | false => do
      let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
      let reader ← (openReaderM placementHooks offer.claimant).run historyEnv
      NamedDelivery.Postgres.Journal.scheduledFor false reader
        p.project p.jobset token c.evaluationPlacement target
  let j : NamedDelivery.Postgres.Journal := ⟨(p.postgres.connection psql).transaction, p.identity⟩
  match action with
  | .reserve order => j.reserveFile selected order
  | .resume | .recover .. =>
    let stage : NamedDelivery.Publish := match action with
      | .recover .. => fun _ => pure ()
      | _ => fun _ => throw (IO.userError "publication requires original uploader")
    match ← j.retry selected call stage with
    | .confirmed => IO.println "confirmed"
    | .skipped => IO.println "skipped"
  | .observe =>
    let .observed root ← NamedDelivery.Publication.reader
        (j.lookup p.directory selected.artifact) call selected.query
      | throw (IO.userError "no current receiving observation")
    IO.println (Json.mkObj [("path", toJson root.path), ("narHash", toJson root.narHash),
      ("narSize", toJson root.narSize)]).compress

private def resolveWork (w : WorkerConfig) (client : Store.Nix.Client) (key : String) :
    IO (String → IO ExecutionAuthority.NixSelection) := do
  let #[profile] := w.launchScopes.filter (·.key == key)
    | throw (IO.userError "missing unique worker launch scope")
  unless !profile.systems.isEmpty && profile.systems.all (!·.trimAscii.isEmpty) do
    throw (IO.userError "invalid worker launch scope")
  let provisioned : ProvisionedScope := ⟨⟨profile.key, client, client, "/nix/store", profile.systems⟩, .none⟩
  let select := selectWork {} (Std.HashMap.emptyWithCapacity.insert profile.key provisioned)
    fun descriptor => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  return fun descriptor => do
    let some selection := select descriptor | throw (IO.userError "unexpected managed selection")
    pure selection

private def recoverPublished (psql nix nixStore file : System.FilePath) (token : String) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (grouped, p) ← IO.ofExcept <|
    recoverPublishedSchema.decode json (s!"unsupported grouped issuer field: {·}")
  let c := p.managedWarmQueue
  unless validPublicationPolicy token p.project p.jobset p.receiver p.directory c do
    throw (IO.userError "invalid published cache recovery policy")
  let cacheSel ← IO.ofExcept (receivingCache json)
  unless (← IO.FS.realPath p.directory).toString == p.directory do
    throw (IO.userError "expected canonical receiving registry directory")
  let (req, gen, assignment, ⟨_, evidence⟩) ←
    readPublishedFor placementHooks (fun h b => Agent.NativeResult.read h b .named)
      grouped ⟨psql, c, p.project, p.jobset⟩ c json (toJson (p.project, p.jobset)).compress token
  let (artifact, expectedSha256) := (evidence.result.artifact, evidence.closureSha256)
  let key := s!"published-{c.wireHistory}-{req}-{gen}-{assignment}"
  let localClient : Store.Nix.Client := ⟨nixStore, "local"⟩
  let verifyOpts ← Store.DurablePublication.verifyTrustOptions p.trustedPublicKey
  let (registry, _) ← Store.Retention.openLocal nix localClient p.directory p.receiver "/nix/store"
  let recoverFromCache := do
    let received ← Store.DurablePublication.recover nix ⟨nixStore, cacheSel⟩ localClient
      ⟨p.receiver, key, "/nix/store"⟩ artifact (some expectedSha256) p.trustedPublicKey
    return ("confirmed", ← registry.ensureWithVerifyOptions key received verifyOpts)
  let (status, retained) ← match ← registry.lookupReference key with
    | some ref =>
      match ← registry.observeReferenceWithVerifyOptions ref "published-recover" verifyOpts with
      | .retained current =>
        unless current.observation.roots == #[artifact] &&
            expectedSha256 == Store.PublicationEvidence.closureSha256 current.observation.table do
          throw (IO.userError "retained local closure does not match the recorded PostgreSQL receipt")
        pure ("skipped", current)
      | .pending => recoverFromCache
      | .missing | .released => throw (IO.userError "receiving retention binding is no longer active")
    | none => recoverFromCache
  let some reference := String.fromUTF8? retained.handle.reference
    | throw (IO.userError "invalid receiving retention reference")
  IO.println (Json.mkObj [("status", toJson status), ("path", toJson artifact.path),
    ("narHash", toJson artifact.narHash), ("narSize", toJson artifact.narSize),
    ("closureSha256", toJson (Store.PublicationEvidence.closureSha256 retained.observation.table)),
    ("reference", toJson reference)]).compress

private def issueOne (psql nix nixStore file token order : String) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let policy : Policy ← IO.ofExcept (fromJson? json)
  let c := policy.managedWarmQueue
  unless validPublicationPolicy token policy.project policy.jobset
      policy.destination.receiver policy.destination.directory c &&
      policy.worker.isAbsolute && policy.registry.isAbsolute && (System.FilePath.mk order).isAbsolute do
    throw (IO.userError "invalid managed issuance policy")
  let assigned ← IO.ofExcept (WorkerInstance.parse policy.workerInstance)
  let w : WorkerConfig ← Hydra.Cli.readJsonFile policy.worker
  unless w.history == c.destination.ledgerHistory && w.wireHistory == c.wireHistory &&
      w.scope == c.scope && w.pool == c.destination.pool && w.resourceLimits == c.destination.resourceLimits do
    throw (IO.userError "managed issuance belongs to another fleet or claimant")
  let client : Store.Nix.Client := ⟨nixStore, "local"⟩
  let historyEnv : HistoryEnv := ⟨psql, c, policy.project, policy.jobset⟩
  if ← IO.ofExcept (checkGroupedPolicy json c (toJson policy.destination)) then
    unless 0 < c.rule.placements.size && w.claimants == c.rule.placements.map (·.claimant) &&
        w.claimants.contains w.claimant && w.directory.isAbsolute &&
        c.destination.registry == c.destination.ledger && c.destination.admissionPolicy.isNone do
      throw (IO.userError "invalid grouped issuer roster")
    let (authority, e, d) ← (openHistoriesM placementHooks).run historyEnv
    let tx := (w.postgres.connection psql).transaction
    GroupEvaluationBudget.Postgres.verifySetupLane
      (Hydra.Sql.Postgres.readOnlyTx "write during grouped issuance budget check" (tx · true))
      c.wireHistory c.scope c.evaluationGroupBudget policy.project policy.jobset
      e.config.pin.identity e.config.origin.evaluation e.config.allocation
    let link : ManagedWarm.GroupLink :=
      ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩,
        ⟨tx, tx, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩
    let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
    NamedDelivery.Postgres.Managed.issueFor true
      (link, NamedPlacement.encodeOffer c.destination.resourceLimits, authority, w.claimants, w.claimant,
        (fun key desc => do (← resolveWork w client key) desc), some NamedPlacement.encodeOffer)
      c.evaluationPlacement policy.project policy.jobset token assigned w.directory worker policy.destination order
    return
  let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
  unless w.claimant == offer.claimant do throw (IO.userError "managed issuance belongs to another fleet or claimant")
  let reader ← (openReaderM placementHooks w.claimant).run historyEnv
  let fleet : WarmPool.Postgres.Config := ⟨w.history, w.wireHistory, w.pool, w.resourceLimits, w.scope, w.claimants⟩
  let pool ← WarmPool.Postgres.Managed.reopen (w.postgres.connection psql).transaction fleet w.claimant
  let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
  NamedDelivery.Postgres.Managed.issueFor false (reader, pool, ← resolveWork w client offer.profile)
    c.evaluationPlacement policy.project policy.jobset token assigned w.directory worker policy.destination order

private def usage :=
  "usage: hydra-managed-warm-issuer-postgres POLICY TRIGGER_ID ORDER\n" ++
  "       hydra-managed-warm-issuer-postgres --provision-publication SERVICE\n" ++
  "       hydra-managed-warm-issuer-postgres --reserve-publication PROFILE TRIGGER_ID ORDER\n" ++
  "       hydra-managed-warm-issuer-postgres --recover-publication-from-cache PROFILE TRIGGER_ID\n" ++
  "       hydra-managed-warm-issuer-postgres --recover-published-from-cache PROFILE TRIGGER_ID\n" ++
  "       hydra-managed-warm-issuer-postgres (--resume-publication | --observe-publication) PROFILE TRIGGER_ID"

private inductive IssuerCommand where
  | provisionPublication (psql file : String)
  | shared (psql file token : String) (action : Action)
  | recoverPublished (psql nix nixStore file token : String)
  | issue (psql nix nixStore file token order : String)

private def parseArgs : List String → Except String IssuerCommand
  | [psql, _, _, "--provision-publication", file] => .ok (.provisionPublication psql file)
  | [psql, _, _, "--reserve-publication", file, token, order] => .ok (.shared psql file token (.reserve order))
  | [psql, nix, nixStore, "--recover-publication-from-cache", file, token] => .ok (.shared psql file token (.recover nix nixStore))
  | [psql, nix, nixStore, "--recover-published-from-cache", file, token] => .ok (.recoverPublished psql nix nixStore file token)
  | [psql, _, _, "--resume-publication", file, token] => .ok (.shared psql file token .resume)
  | [psql, _, _, "--observe-publication", file, token] => .ok (.shared psql file token .observe)
  | [psql, nix, nixStore, file, token, order] => if file.startsWith "--" then Hydra.Cli.failUsage usage else .ok (.issue psql nix nixStore file token order)
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 3 usage parseArgs (fun cmd =>
    try
      match cmd with
      | .provisionPublication psql file =>
        let target : Hydra.Sql.Postgres.ServiceTarget ← Hydra.Cli.readJsonFile file
        IO.println (← NamedDelivery.Postgres.Journal.provision (target.connection psql).transaction)
      | .shared psql file token action => runShared psql file token action
      | .recoverPublished psql nix nixStore file token => recoverPublished psql nix nixStore file token
      | .issue psql nix nixStore file token order => issueOne psql nix nixStore file token order
    finally Hydra.Sql.Postgres.closePool) args
