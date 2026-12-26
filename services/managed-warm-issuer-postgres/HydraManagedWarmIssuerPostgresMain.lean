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
import HydraFoundationIo.ServiceCli
import HydraNixExecution.LaunchScope.Preparation
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.GroupEvaluationBudget
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraSqlPostgres.Service
import HydraStore.DurablePublication
import HydraWorker.ReservationScope.Core

/-! A local issuer on the original managed worker. The policy supplies the
worker configuration and receiver. Only the protected trigger registry
and the assigned worker's retained evidence determine the work. -/

open Lean Hydra Hydra.Controller Hydra.Agent Hydra.Completion
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Hydra.Agent.LaunchScope.Preparation

private structure Profile where
  key : String
  systems : Array String
  deriving FromJson

-- Read the fields required from the supervisor's provisioned configuration.
private structure Worker where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  claimants : Array UInt64
  claimant : UInt64
  directory : System.FilePath
  launchScopes : Array Profile
  deriving FromJson

private structure Policy where
  worker : System.FilePath
  workerInstance : String
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  registry : System.FilePath
  destination : NamedDelivery.Issue.Target
  deriving FromJson

-- A replacement sender needs only shared history and the independently
-- provisioned receiver. There is deliberately no publisher on this route.
private structure Shared where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  identity : String
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  receiver : String
  directory : String
  deriving FromJson

private structure Endpoint where
  host : String
  port : Nat
  maxBytes : Nat
  deadlineMs : Nat
  deriving FromJson

private def receivingCache (json : Json) : Except String String := do
  let policy ← match Store.DurablePublication.CachePolicy.fromJsonFields json with
    | .ok p => pure p
    | .error "expected exactly one binary cache policy" => throw "expected exactly one receiver cache policy"
    | .error e => throw e
  policy.readSelector

/-- Cold recovery policy for a closure already durably published by the
worker Pod before terminal PostgreSQL commit. Needs no worker Pod access. -/
private structure PublishedRecovery where
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  receiver : String
  directory : String
  trustedPublicKey : Option String := none
  deriving FromJson

private inductive Action where
  | reserve (order : System.FilePath)
  | resume
  | observe
  | recover (nix nixStore : System.FilePath)

private def issuerRefusalStyle : ScheduledConfig.RefusalStyle := {
  unsupportedKey := (s!"unsupported grouped issuer field: {·}")
  incompatibleKey := (s!"incompatible grouped issuer field: {·}")
  noncanonicalPlacement := "expected canonical grouped issuer placement"
  noncanonicalBudget := "expected canonical grouped evaluation budget"
}

private def checkGroupQueue (fields : Hydra.Config.JsonObj) (c : ScheduledConfig.Config) :
    Hydra.Config.Validate String Unit :=
  (Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
    (ScheduledConfig.Config.groupedSchema issuerRefusalStyle (expected? := some c) (allowNull := false))
    issuerRefusalStyle.unsupportedKey (allowNull := false)).run fields

private def grouped (json : Json) (policy : Policy) : Except String Bool :=
  Hydra.Config.decodeObj json fun fields =>
    match fields.get? "groupedManaged" with
    | none => .ok false
    | some value =>
      (Hydra.Config.Validate.ofExcept (fromJson? (α := Bool) value)).andThen fun isGrouped =>
        if !isGrouped then .ok false
        else
          let schema : Hydra.Config.SchemaObj Json :=
            Hydra.Config.SchemaObj.allow #["worker", "workerInstance", "project", "jobset",
              "registry", "groupedManaged", "host", "port"] *>
            ScheduledConfig.groupedModeFlagsSchema issuerRefusalStyle *>
            Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
              (ScheduledConfig.Config.groupedSchema issuerRefusalStyle
                (expected? := some policy.managedWarmQueue) (allowNull := false))
              issuerRefusalStyle.unsupportedKey (allowNull := false) *>
            Hydra.Config.SchemaObj.field (α := Json) "destination"
          (schema.checkObj fields issuerRefusalStyle.unsupportedKey (allowNull := false)).andThen fun d =>
            Hydra.Config.Validate.guard (d == toJson policy.destination)
              "expected canonical grouped issuer placement and receiver" *> .ok true

private structure HistoryEnv where
  psql : System.FilePath
  queue : ScheduledConfig.Config
  project : String
  jobset : String

private def openHistoriesM :
    ReaderT HistoryEnv IO (Evaluator.JournalAuthority.Id × ScheduledObservation.History ×
      ScheduledObservation.History) := fun env => do
  let c := env.queue
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (env.project, env.jobset)).compress
  let e ← c.evaluator.open env.psql #[scope] .ordinary
  let d ← c.destination.open env.psql #[] .managedWarm
  return (authority, e, d)

private def openReaderM (claimant : UInt64) : ReaderT HistoryEnv IO ScheduledObservation.Reader := fun env => do
  let c := env.queue
  let (authority, e, d) ← openHistoriesM.run env
  return ⟨e, d, authority, c.evaluationPlacement.claimant,
    ⟨c.wireHistory, c.scope, claimant⟩, c.rule, NamedPlacement.encodeOffer d.config.limits⟩

private def openReadOnlyGroupLinkM (message : String) :
    ReaderT HistoryEnv IO (Evaluator.JournalAuthority.Id × ScheduledObservation.History ×
      ScheduledObservation.History × ManagedWarm.GroupLink) := fun env => do
  let c := env.queue
  let (authority, e, d) ← openHistoriesM.run env
  let tx := Hydra.Sql.Postgres.readOnlyTx message
  GroupEvaluationBudget.Postgres.verifySetupLane (tx d.ledger) c.wireHistory c.scope
    c.evaluationGroupBudget env.project env.jobset e.config.pin.identity
    e.config.origin.evaluation e.config.allocation
  let link : ManagedWarm.GroupLink :=
    ⟨⟨tx e.source, tx e.ledger, e.config⟩, ⟨tx d.ledger, tx d.ledger, d.config⟩,
      ⟨c.wireHistory, c.scope⟩, c.rule⟩
  return (authority, e, d, link)

private def validPublicationPolicy (token project jobset receiver directory : String)
    (c : ScheduledConfig.Config) : Bool :=
  !token.isEmpty && !project.isEmpty && !jobset.isEmpty &&
    !receiver.trimAscii.isEmpty && directory.startsWith "/" &&
    ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
    c.evaluator.ledgerHistory != c.destination.ledgerHistory

-- The checked journal order determines both calls. Only this local
-- receiver may install without an uploader. A historical skip opens
-- neither the cache nor the receiving registry.
private def cacheReceiver (nix nixStore : System.FilePath) (directory cache : String) :
    NamedDelivery.Call := fun request => do
  let claim ← IO.ofExcept request.check
  unless request.order.directory == directory &&
      (← IO.FS.realPath directory).toString == directory do
    throw (IO.userError "expected the provisioned receiving registry")
  let (registry, _) ← Store.Retention.openLocal nix ⟨nixStore, "local"⟩
    directory claim.destination "/nix/store"
  let receive ← Store.NamedReceipt.Receiver.openCall request.order registry ⟨nixStore, cache⟩
  receive request

private def shared (psql file : System.FilePath) (token : String) (action : Action) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (grouped, p) ← IO.ofExcept <| Hydra.Config.decodeObj json fun fields =>
    (fun g p => (g, p)) <$>
      Hydra.Config.fieldD fields "groupedManaged" false <*>
      Hydra.Config.Validate.ofExcept (fromJson? (α := Shared) json)
  let c := p.managedWarmQueue
  unless validPublicationPolicy token p.project p.jobset p.receiver p.directory c do
    throw (IO.userError "invalid shared publication policy")
  if grouped then
    unless 0 < c.rule.placements.size && c.destination.registry == c.destination.ledger do
      throw (IO.userError "expected a grouped placement journal")
    let route := match action with
      | .recover .. => #["cache", "privateS3Cache"]
      | _ => #["host", "port", "maxBytes", "deadlineMs"]
    let sharedSchema : Hydra.Config.SchemaObj Unit :=
      (fun _ _ _ _ _ _ _ _ _ _ => ()) <$>
        Hydra.Config.SchemaObj.field (α := Bool) "groupedManaged" <*>
        Hydra.Config.SchemaObj.field (α := String) "identity" <*>
        Hydra.Config.SchemaObj.field (α := String) "project" <*>
        Hydra.Config.SchemaObj.field (α := String) "jobset" <*>
        Hydra.Config.SchemaObj.field (α := String) "receiver" <*>
        Hydra.Config.SchemaObj.field (α := String) "directory" <*>
        Hydra.Config.SchemaObj.allow route <*>
        ScheduledConfig.groupedModeFlagsSchema issuerRefusalStyle (allowControlledIntake := false) <*>
        Hydra.Config.SchemaObj.nestedObj "postgres" ScheduledConfig.serviceTargetSchema
          issuerRefusalStyle.unsupportedKey (allowNull := false) <*>
        Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
          (ScheduledConfig.Config.groupedSchema issuerRefusalStyle (expected? := some c) (allowNull := false))
          issuerRefusalStyle.unsupportedKey (allowNull := false)
    IO.ofExcept <| sharedSchema.decode json issuerRefusalStyle.unsupportedKey (allowNull := false)
  let call ← match action with
    | .recover nix nixStore => do
      let cache ← IO.ofExcept (receivingCache json)
      pure (cacheReceiver nix nixStore p.directory cache)
    | _ => do
      let endpoint : Endpoint ← IO.ofExcept (fromJson? json)
      unless !endpoint.host.isEmpty && !endpoint.host.contains '\x00' &&
          endpoint.port > 0 && endpoint.port < UInt16.size && endpoint.maxBytes > 0 &&
          endpoint.maxBytes < UInt32.size && endpoint.deadlineMs > 0 do
        throw (IO.userError "invalid shared publication endpoint")
      pure (NamedDelivery.Grpc.client ⟨endpoint.host, endpoint.port.toUInt16, endpoint.deadlineMs⟩ endpoint.maxBytes)
  let target : NamedDelivery.Issue.Target := ⟨p.receiver, p.directory⟩
  let historyEnv : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let selected ← match grouped with
    | true => do
      let (authority, _, _, link) ← (openReadOnlyGroupLinkM "write during grouped publication observation").run historyEnv
      NamedDelivery.Postgres.Journal.scheduledFor true
        (link, NamedPlacement.encodeOffer c.destination.resourceLimits, authority, some NamedPlacement.encodeOffer)
        p.project p.jobset token c.evaluationPlacement target
    | false => do
      let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
      let reader ← (openReaderM offer.claimant).run historyEnv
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

private def resolveWork (w : Worker) (client : Store.Nix.Client) (key : String) :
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

private def issueGroup (psql nix : System.FilePath) (client : Store.Nix.Client)
    (policy : Policy) (w : Worker) (assigned : WorkerInstance) (token order : String) : IO Unit := do
  let c := policy.managedWarmQueue
  unless 0 < c.rule.placements.size && w.claimants == c.rule.placements.map (·.claimant) &&
      w.claimants.contains w.claimant && w.directory.isAbsolute &&
      c.destination.registry == c.destination.ledger && c.destination.admissionPolicy.isNone do
    throw (IO.userError "invalid grouped issuer roster")
  let (authority, e, d) ← openHistoriesM.run ⟨psql, c, policy.project, policy.jobset⟩
  let tx := (w.postgres.connection psql).transaction
  GroupEvaluationBudget.Postgres.verifySetupLane
    (Hydra.Sql.Postgres.readOnlyTx "write during grouped issuance budget check" (tx · true))
    c.wireHistory c.scope c.evaluationGroupBudget policy.project policy.jobset
    e.config.pin.identity e.config.origin.evaluation e.config.allocation
  let link : ManagedWarm.GroupLink :=
    ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩,
      ⟨tx, tx, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let resolve := fun key descriptor => do (← resolveWork w client key) descriptor
  let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
  NamedDelivery.Postgres.Managed.issueFor true
    (link, NamedPlacement.encodeOffer c.destination.resourceLimits, authority, w.claimants, w.claimant,
      resolve, some NamedPlacement.encodeOffer)
    c.evaluationPlacement policy.project policy.jobset token assigned
    w.directory worker policy.destination order


private def readPublishedFor (grouped : Bool) (historyEnv : HistoryEnv) (c : ScheduledConfig.Config)
    (json : Json) (scopeStr token : String) :
    IO (UInt64 × UInt64 × Authorized.Assignment × Store.PublicationEvidence.Artifact × String) :=
  match grouped with
  | true => do
    unless 0 < c.rule.placements.size && c.destination.registry == c.destination.ledger do
      throw (IO.userError "expected a grouped placement configuration")
    IO.ofExcept (Hydra.Config.decodeObj json (checkGroupQueue · c))
    let (authority, e, d, link) ← (openReadOnlyGroupLinkM "write during published recovery observation").run historyEnv
    let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroup link
        (NamedPlacement.encodeOffer d.config.limits) scopeStr token.toUTF8 c.evaluationPlacement authority
        (some NamedPlacement.encodeOffer)
      | throw (IO.userError "missing grouped realization")
    let (effRule, _, _) ← NamedEvaluationMaterialization.Postgres.GroupExpansion.resolveRuleForItem
      e.ledger d.ledger (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link))
      c.rule d.config.limits item
    let ⟨_, some result⟩ ← NamedRealizationConsumer.Postgres.ManagedObservation.readPlacementResult
        (fun h b => Agent.NativeResult.read h b .named)
        (Hydra.Sql.Postgres.readOnlyTx "write during published recovery observation" d.ledger · true)
        d.config c.wireHistory c.scope effRule item key (some (c.rule.placements.map (·.claimant)))
      | throw (IO.userError "missing successful grouped realization receipt")
    let row := result.grant.row
    return (row.call.key.request, row.call.key.generation, row.assignment,
      result.evidence.result.artifact, result.evidence.closureSha256)
  | false => do
    let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
    let reader ← (openReaderM offer.claimant).run historyEnv
    reader.verifyPolicy
    let e := reader.evaluator
    let registry ← Scheduled.registry ⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩
    let some run ← registry.lookup scopeStr.toUTF8 token.toUTF8
      | throw (IO.userError "missing scheduled trigger")
    let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
    let registration ← IO.ofExcept (Json.parse text)
    let .single enrolled ← IO.ofExcept (EvaluationEnrollment.Schedule.decode registration)
      | throw (IO.userError "expected one scheduled evaluator")
    unless toJson enrolled == toJson c.evaluationPlacement do
      throw (IO.userError "changed evaluation placement")
    let trigger : Scheduled.Trigger := ⟨scopeStr, token.toUTF8, run⟩
    let some (_, some (item, call)) ← Successor.Observation.inspect reader trigger
      | throw (IO.userError "missing scheduled managed realization")
    let some receipt ← NamedRealizationConsumer.Postgres.ManagedObservation.readResult (fun h b => Agent.NativeResult.read h b .named)
        reader.results item call 0
      | throw (IO.userError "missing successful managed terminal receipt")
    return (call.key.request, call.key.generation, (0 : Authorized.Assignment),
      receipt.result.artifact, receipt.closureSha256)

private def recoverPublishedSchema : Hydra.Config.SchemaObj (Bool × PublishedRecovery) :=
  (fun grouped project jobset managedWarmQueue receiver directory trustedPublicKey _ =>
    (grouped, ⟨project, jobset, managedWarmQueue, receiver, directory, trustedPublicKey⟩)) <$>
    Hydra.Config.SchemaObj.fieldD "groupedManaged" false <*>
    Hydra.Config.SchemaObj.field "project" <*>
    Hydra.Config.SchemaObj.field "jobset" <*>
    Hydra.Config.SchemaObj.field "managedWarmQueue" <*>
    Hydra.Config.SchemaObj.field "receiver" <*>
    Hydra.Config.SchemaObj.field "directory" <*>
    Hydra.Config.SchemaObj.optField "trustedPublicKey" <*>
    Hydra.Config.SchemaObj.allow #["reserveWhileCold", "scalerElection", "workerActivationBarrier",
      "cache", "privateS3Cache"]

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
  let scopeStr := (toJson (p.project, p.jobset)).compress
  let historyEnv : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let (req, gen, assignment, artifact, expectedSha256) ←
    readPublishedFor grouped historyEnv c json scopeStr token
  let key := s!"published-{c.wireHistory}-{req}-{gen}-{assignment}"
  let localClient : Store.Nix.Client := ⟨nixStore, "local"⟩
  let verifyOpts ← Store.DurablePublication.verifyTrustOptions p.trustedPublicKey
  let (registry, _) ← Store.Retention.openLocal nix localClient p.directory p.receiver "/nix/store"
  let recoverFromCache : IO (String × _) := do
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
      | .missing | .released =>
        throw (IO.userError "receiving retention binding is no longer active")
    | none => recoverFromCache
  let some reference := String.fromUTF8? retained.handle.reference
    | throw (IO.userError "invalid receiving retention reference")
  let digest := Store.PublicationEvidence.closureSha256 retained.observation.table
  IO.println (Json.mkObj [
    ("status", toJson status),
    ("path", toJson artifact.path),
    ("narHash", toJson artifact.narHash),
    ("narSize", toJson artifact.narSize),
    ("closureSha256", toJson digest),
    ("reference", toJson reference)
  ]).compress

private def usage := "usage: hydra-managed-warm-issuer-postgres POLICY TRIGGER_ID ORDER\n" ++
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
  | [psql, _, _, "--reserve-publication", file, token, order] =>
    .ok (.shared psql file token (.reserve order))
  | [psql, nix, nixStore, "--recover-publication-from-cache", file, token] =>
    .ok (.shared psql file token (.recover nix nixStore))
  | [psql, nix, nixStore, "--recover-published-from-cache", file, token] =>
    .ok (.recoverPublished psql nix nixStore file token)
  | [psql, _, _, "--resume-publication", file, token] => .ok (.shared psql file token .resume)
  | [psql, _, _, "--observe-publication", file, token] => .ok (.shared psql file token .observe)
  | [psql, nix, nixStore, file, token, order] =>
    if file.startsWith "--" then Hydra.Cli.failUsage usage
    else .ok (.issue psql nix nixStore file token order)
  | _ => Hydra.Cli.failUsage usage

private def execute : IssuerCommand → IO Unit
  | .provisionPublication psql file => do
    let target : Hydra.Sql.Postgres.ServiceTarget ← Hydra.Cli.readJsonFile file
    IO.println (← NamedDelivery.Postgres.Journal.provision (target.connection psql).transaction)
  | .shared psql file token action => shared psql file token action
  | .recoverPublished psql nix nixStore file token =>
    recoverPublished psql nix nixStore file token
  | .issue psql nix nixStore file token order => do
    let json ← Hydra.Cli.parseJsonFile file
    let policy : Policy ← IO.ofExcept (fromJson? json)
    let c := policy.managedWarmQueue
    unless validPublicationPolicy token policy.project policy.jobset
        policy.destination.receiver policy.destination.directory c &&
        policy.worker.isAbsolute && policy.registry.isAbsolute && (System.FilePath.mk order).isAbsolute do
      throw (IO.userError "invalid managed issuance policy")
    let assigned ← IO.ofExcept (WorkerInstance.parse policy.workerInstance)
    let w : Worker ← Hydra.Cli.readJsonFile policy.worker
    unless w.history == c.destination.ledgerHistory &&
        w.wireHistory == c.wireHistory && w.scope == c.scope && w.pool == c.destination.pool &&
        w.resourceLimits == c.destination.resourceLimits do
      throw (IO.userError "managed issuance belongs to another fleet or claimant")
    let client : Store.Nix.Client := ⟨nixStore, "local"⟩
    if ← IO.ofExcept (grouped json policy) then
      issueGroup psql nix client policy w assigned token order
      return
    let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
    unless w.claimant == offer.claimant do throw (IO.userError "managed issuance belongs to another fleet or claimant")
    let resolve ← resolveWork w client offer.profile
    let reader ← (openReaderM w.claimant).run ⟨psql, c, policy.project, policy.jobset⟩
    let fleet : WarmPool.Postgres.Config :=
      ⟨w.history, w.wireHistory, w.pool, w.resourceLimits, w.scope, w.claimants⟩
    -- Fleet locking needs the guarded writer. The two scheduled histories
    -- above are read through their distinct read-only service targets.
    let pool ← WarmPool.Postgres.Managed.reopen (w.postgres.connection psql).transaction fleet w.claimant
    let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
    NamedDelivery.Postgres.Managed.issueFor false (reader, pool, resolve)
      c.evaluationPlacement policy.project policy.jobset token assigned
      w.directory worker policy.destination order

public def main (args : List String) : IO Unit := do
  let (pfx, rest) := if args.length > 3 then Hydra.ServiceCli.normalizeLegacyToolPrefix 3 false args else (#[], args)
  let dispatched := if pfx.isEmpty then args else pfx.toList ++ rest
  Hydra.Cli.dispatchWrappedUnitAt 3 usage parseArgs (fun cmd =>
    try execute cmd finally Hydra.Sql.Postgres.closePool) dispatched
