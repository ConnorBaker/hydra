import HydraAdmission.EvaluationEnrollment
import HydraCompletionApi.ResourceReservation.Json
import HydraDelivery.Store.NamedReceipt.Receiver
import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraElasticityPostgres.Managed
import HydraNixExecution.LaunchScope.Preparation
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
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

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in (← json.getObj?).toList do
    unless allowed.contains key do throw s!"unsupported grouped issuer field: {key}"

private def checkGroupQueue (json : Json) (c : ScheduledConfig.Config) : Except String Unit := do
  let queue ← json.getObjVal? "managedWarmQueue"
  onlyFields queue ["evaluator", "destination", "scope", "wireHistory", "evaluationPlacement", "rule"]
  for key in ["evaluator", "destination"] do
    let history ← queue.getObjVal? key
    let extraHist := if key == "evaluator" then ["invocationRange"] else []
    onlyFields history (extraHist ++ ["registry", "ledger", "evaluationOrigin", "realizationOrigin", "ledgerHistory",
      "pool", "resourceLimits"])
    for role in ["registry", "ledger"] do
      onlyFields (← history.getObjVal? role) ["service", "serviceFile"]
  unless (← queue.getObjVal? "rule") == toJson c.rule &&
      (← queue.getObjVal? "evaluationPlacement") == toJson c.evaluationPlacement do
    throw "expected canonical grouped issuer placement"

private def grouped (json : Json) (policy : Policy) : Except String Bool := do
  let fields ← json.getObj?
  let some value := fields.get? "groupedManaged" | return false
  unless ← fromJson? (α := Bool) value do return false
  for (key, v) in fields.toList do
    match key with
    | "worker" | "workerInstance" | "project" | "jobset" | "managedWarmQueue"
    | "registry" | "destination" | "groupedManaged" | "host" | "port" => pure ()
    | "reserveWhileCold" | "controlledIntake" | "scalerElection" =>
      if (← fromJson? (α := Bool) v) && key == "controlledIntake" then
        throw s!"incompatible grouped issuer field: {key}"
    | _ => throw s!"unsupported grouped issuer field: {key}"
  checkGroupQueue json policy.managedWarmQueue
  unless (← json.getObjVal? "destination") == toJson policy.destination do
    throw "expected canonical grouped issuer placement and receiver"
  return true

private def openHistories (psql : System.FilePath) (c : ScheduledConfig.Config)
    (project jobset : String) : IO (Evaluator.JournalAuthority.Id × ScheduledObservation.History ×
      ScheduledObservation.History) := do
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (project, jobset)).compress
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
  return (authority, e, d)

private def openReader (psql : System.FilePath) (c : ScheduledConfig.Config)
    (project jobset : String) (claimant : UInt64) : IO ScheduledObservation.Reader := do
  let (authority, e, d) ← openHistories psql c project jobset
  return ⟨e, d, authority, c.evaluationPlacement.claimant,
    ⟨c.wireHistory, c.scope, claimant⟩, c.rule, NamedPlacement.encodeOffer d.config.limits⟩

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
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept json.getObj?
  let grouped ← IO.ofExcept (fromJson? (α := Bool) (fields.getD "groupedManaged" (toJson false)))
  let p : Shared ← IO.ofExcept (fromJson? json)
  let c := p.managedWarmQueue
  unless !token.isEmpty && !p.project.isEmpty && !p.jobset.isEmpty &&
      !p.receiver.trimAscii.isEmpty && p.directory.startsWith "/" &&
      ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
      c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid shared publication policy")
  if grouped then
    unless c.rule.placements.size > 1 && toJson c.destination.registry == toJson c.destination.ledger do
      throw (IO.userError "expected a grouped placement journal")
    let route := match action with
      | .recover .. => ["cache", "privateS3Cache"]
      | _ => ["host", "port", "maxBytes", "deadlineMs"]
    IO.ofExcept do
      onlyFields json (["groupedManaged", "reserveWhileCold", "postgres", "identity", "project",
        "jobset", "managedWarmQueue", "receiver", "directory"] ++ route)
      onlyFields (← json.getObjVal? "postgres") ["service", "serviceFile"]
      checkGroupQueue json c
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
  let selected ← if grouped then do
    let (authority, e, d) ← openHistories psql c p.project p.jobset
    let readOnly := fun (read : String → IO String) (sql : String) (ro : Bool) => do
      unless ro do throw (IO.userError "write during grouped publication observation")
      read sql
    let link : ManagedWarm.GroupLink :=
      ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩, ⟨readOnly d.ledger, readOnly d.ledger, d.config⟩,
        ⟨c.wireHistory, c.scope⟩, c.rule⟩
    NamedDelivery.Postgres.Journal.scheduledGroup link (NamedPlacement.encodeOffer d.config.limits)
      p.project p.jobset token c.evaluationPlacement authority target
  else do
    let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
    let reader ← openReader psql c p.project p.jobset offer.claimant
    NamedDelivery.Postgres.Journal.scheduled reader p.project p.jobset token c.evaluationPlacement target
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
  unless c.rule.placements.size > 1 && w.claimants == c.rule.placements.map (·.claimant) &&
      w.claimants.contains w.claimant && w.directory.isAbsolute &&
      toJson c.destination.registry == toJson c.destination.ledger && c.destination.admissionPolicy.isNone do
    throw (IO.userError "invalid grouped issuer roster")
  let (authority, e, d) ← openHistories psql c policy.project policy.jobset
  let tx := (w.postgres.connection psql).transaction
  let link : ManagedWarm.GroupLink :=
    ⟨⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩,
      ⟨tx, tx, d.config⟩, ⟨c.wireHistory, c.scope⟩, c.rule⟩
  let resolve := fun key descriptor => do (← resolveWork w client key) descriptor
  let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
  NamedDelivery.Postgres.Managed.issueGroup link (NamedPlacement.encodeOffer d.config.limits)
    c.evaluationPlacement authority policy.project policy.jobset token w.claimants w.claimant assigned
    resolve w.directory worker policy.destination order


private def recoverPublished (psql nix nixStore file : System.FilePath) (token : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let fields ← IO.ofExcept json.getObj?
  let grouped ← IO.ofExcept (fromJson? (α := Bool) (fields.getD "groupedManaged" (toJson false)))
  IO.ofExcept do
    onlyFields json ["groupedManaged", "reserveWhileCold", "project", "jobset",
      "managedWarmQueue", "receiver", "directory", "trustedPublicKey", "cache", "privateS3Cache"]
  let p : PublishedRecovery ← IO.ofExcept (fromJson? json)
  let c := p.managedWarmQueue
  unless !token.isEmpty && !p.project.isEmpty && !p.jobset.isEmpty &&
      !p.receiver.trimAscii.isEmpty && p.directory.startsWith "/" &&
      ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
      c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid published cache recovery policy")
  let cacheSel ← IO.ofExcept (receivingCache json)
  unless (← IO.FS.realPath p.directory).toString == p.directory do
    throw (IO.userError "expected canonical receiving registry directory")
  let scopeStr := (toJson (p.project, p.jobset)).compress
  let (req, gen, assignment, artifact, expectedSha256) ← if grouped then do
    unless c.rule.placements.size > 1 && toJson c.destination.registry == toJson c.destination.ledger do
      throw (IO.userError "expected a grouped placement configuration")
    IO.ofExcept (checkGroupQueue json c)
    let (authority, e, d) ← openHistories psql c p.project p.jobset
    let readOnly := fun (read : String → IO String) (sql : String) (ro : Bool) => do
      unless ro do throw (IO.userError "write during published recovery observation")
      read sql
    let link : ManagedWarm.GroupLink :=
      ⟨⟨readOnly e.source, readOnly e.ledger, e.config⟩, ⟨readOnly d.ledger, readOnly d.ledger, d.config⟩,
        ⟨c.wireHistory, c.scope⟩, c.rule⟩
    let some (_, some (item, key)) ← ScheduledObservation.inspectGroup link
        (NamedPlacement.encodeOffer d.config.limits) scopeStr token.toUTF8 c.evaluationPlacement authority
      | throw (IO.userError "missing grouped realization")
    let ⟨_, some result⟩ ← NamedRealizationConsumer.Postgres.ManagedObservation.readPlacementResult
        (fun h b => Agent.NativeResult.read h b .named)
        (readOnly d.ledger · true)
        d.config c.wireHistory c.scope c.rule item key
      | throw (IO.userError "missing successful grouped realization receipt")
    let row := result.grant.row
    pure (row.call.key.request, row.call.key.generation, row.assignment,
      result.evidence.result.artifact, result.evidence.closureSha256?)
  else do
    let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
    let reader ← openReader psql c p.project p.jobset offer.claimant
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
    pure (call.key.request, call.key.generation, (0 : Authorized.Assignment),
      receipt.result.artifact, receipt.closureSha256?)
  let key := s!"published-{c.wireHistory}-{req}-{gen}-{assignment}"
  let localClient : Store.Nix.Client := ⟨nixStore, "local"⟩
  let (registry, _) ← Store.Retention.openLocal nix localClient p.directory p.receiver "/nix/store"
  let (status, retained) ← match ← registry.lookupReference key with
    | some ref =>
      match ← registry.observeReference ref "published-recover" with
      | .retained current =>
        unless current.observation.roots == #[artifact] &&
            expectedSha256.all (· == Store.PublicationEvidence.closureSha256 current.observation.table) do
          throw (IO.userError "retained local closure does not match the recorded PostgreSQL receipt")
        pure ("skipped", current)
      | .pending =>
        let received ← Store.DurablePublication.recover nix ⟨nixStore, cacheSel⟩ localClient
          ⟨p.receiver, key, "/nix/store"⟩ artifact expectedSha256 p.trustedPublicKey
        pure ("confirmed", ← registry.ensure key received)
      | .missing | .released =>
        throw (IO.userError "receiving retention binding is no longer active")
    | none =>
      let received ← Store.DurablePublication.recover nix ⟨nixStore, cacheSel⟩ localClient
        ⟨p.receiver, key, "/nix/store"⟩ artifact expectedSha256 p.trustedPublicKey
      pure ("confirmed", ← registry.ensure key received)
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

def main (args : List String) : IO Unit := do
  match args with
  | [psql, _, _, "--provision-publication", file] =>
    let target : Hydra.Sql.Postgres.ServiceTarget ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
    IO.println (← NamedDelivery.Postgres.Journal.provision (target.connection psql).transaction)
    return
  | [psql, _, _, "--reserve-publication", file, token, order] => return ← shared psql file token (.reserve order)
  | [psql, nix, nixStore, "--recover-publication-from-cache", file, token] =>
    return ← shared psql file token (.recover nix nixStore)
  | [psql, nix, nixStore, "--recover-published-from-cache", file, token] =>
    return ← recoverPublished psql nix nixStore file token
  | [psql, _, _, "--resume-publication", file, token] => return ← shared psql file token .resume
  | [psql, _, _, "--observe-publication", file, token] => return ← shared psql file token .observe
  | _ => pure ()
  let [psql, nix, nixStore, file, token, order] := args
    | throw (IO.userError usage)
  if file.startsWith "--" then throw (IO.userError usage)
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let policy : Policy ← IO.ofExcept (fromJson? json)
  let c := policy.managedWarmQueue
  unless !token.isEmpty && !policy.project.isEmpty && !policy.jobset.isEmpty &&
      policy.worker.isAbsolute && policy.registry.isAbsolute && (System.FilePath.mk order).isAbsolute &&
      !policy.destination.receiver.trimAscii.isEmpty && policy.destination.directory.startsWith "/" &&
      ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
      c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid managed issuance policy")
  let assigned ← IO.ofExcept (WorkerInstance.parse policy.workerInstance)
  let w : Worker ← IO.ofExcept (Json.parse (← IO.FS.readFile policy.worker) >>= fromJson?)
  unless w.history == c.destination.ledgerHistory &&
      w.wireHistory == c.wireHistory && w.scope == c.scope && w.pool == c.destination.pool &&
      toJson w.resourceLimits == toJson c.destination.resourceLimits do
    throw (IO.userError "managed issuance belongs to another fleet or claimant")
  let client : Store.Nix.Client := ⟨nixStore, "local"⟩
  if ← IO.ofExcept (grouped json policy) then return ← issueGroup psql nix client policy w assigned token order
  let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
  unless w.claimant == offer.claimant do throw (IO.userError "managed issuance belongs to another fleet or claimant")
  let resolve ← resolveWork w client offer.profile
  let reader ← openReader psql c policy.project policy.jobset w.claimant
  let fleet : WarmPool.Postgres.Config :=
    ⟨w.history, w.wireHistory, w.pool, w.resourceLimits, w.scope, w.claimants⟩
  -- Fleet locking needs the guarded writer. The two scheduled histories
  -- above are read through their distinct read-only service targets.
  let pool ← WarmPool.Postgres.Managed.reopen (w.postgres.connection psql).transaction fleet w.claimant
  let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
  NamedDelivery.Postgres.Managed.issue reader pool assigned resolve w.directory worker policy.destination
    policy.project policy.jobset token c.evaluationPlacement order
