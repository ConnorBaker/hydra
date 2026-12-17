import HydraAdmission.EvaluationEnrollment
import HydraCompletionApi.ResourceReservation.Json
import HydraDelivery.Store.NamedReceipt.Receiver
import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraDeliveryPostgres.NamedDelivery.Managed
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraElasticityPostgres.Managed
import HydraNixExecution.LaunchScope.Preparation
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraSqlPostgres.Service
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

private inductive Action where
  | reserve (order : System.FilePath)
  | resume
  | observe
  | recover (nix nixStore : System.FilePath)

private def openReader (psql : System.FilePath) (c : ScheduledConfig.Config)
    (project jobset : String) (claimant : UInt64) : IO ScheduledObservation.Reader := do
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (project, jobset)).compress
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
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
  let p : Shared ← IO.ofExcept (fromJson? json)
  let c := p.managedWarmQueue
  unless !token.isEmpty && !p.project.isEmpty && !p.jobset.isEmpty &&
      !p.receiver.trimAscii.isEmpty && p.directory.startsWith "/" &&
      ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
      c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid shared publication policy")
  let call ← match action with
    | .recover nix nixStore => do
      let cache ← IO.ofExcept (json.getObjValAs? String "cache")
      unless binaryCacheSelector cache do throw (IO.userError "expected a provisioned binary cache URL")
      pure (cacheReceiver nix nixStore p.directory cache)
    | _ => do
      let endpoint : Endpoint ← IO.ofExcept (fromJson? json)
      unless !endpoint.host.isEmpty && !endpoint.host.contains '\x00' &&
          endpoint.port > 0 && endpoint.port < UInt16.size && endpoint.maxBytes > 0 &&
          endpoint.maxBytes < UInt32.size && endpoint.deadlineMs > 0 do
        throw (IO.userError "invalid shared publication endpoint")
      pure (NamedDelivery.Grpc.client ⟨endpoint.host, endpoint.port.toUInt16, endpoint.deadlineMs⟩ endpoint.maxBytes)
  let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
  let reader ← openReader psql c p.project p.jobset offer.claimant
  let j : NamedDelivery.Postgres.Journal := ⟨(p.postgres.connection psql).transaction, p.identity⟩
  let selected ← NamedDelivery.Postgres.Journal.scheduled reader p.project p.jobset token
    c.evaluationPlacement ⟨p.receiver, p.directory⟩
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

private def usage := "usage: hydra-managed-warm-issuer-postgres POLICY TRIGGER_ID ORDER\n" ++
  "       hydra-managed-warm-issuer-postgres --provision-publication SERVICE\n" ++
  "       hydra-managed-warm-issuer-postgres --reserve-publication PROFILE TRIGGER_ID ORDER\n" ++
  "       hydra-managed-warm-issuer-postgres --recover-publication-from-cache PROFILE TRIGGER_ID\n" ++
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
  | [psql, _, _, "--resume-publication", file, token] => return ← shared psql file token .resume
  | [psql, _, _, "--observe-publication", file, token] => return ← shared psql file token .observe
  | _ => pure ()
  let [psql, nix, nixStore, file, token, order] := args
    | throw (IO.userError usage)
  if file.startsWith "--" then throw (IO.userError usage)
  let policy : Policy ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let c := policy.managedWarmQueue
  unless !token.isEmpty && !policy.project.isEmpty && !policy.jobset.isEmpty &&
      policy.worker.isAbsolute && policy.registry.isAbsolute && (System.FilePath.mk order).isAbsolute &&
      !policy.destination.receiver.trimAscii.isEmpty && policy.destination.directory.startsWith "/" &&
      ReservationScope.valid c.wireHistory && ReservationScope.valid c.scope &&
      c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid managed issuance policy")
  let assigned ← IO.ofExcept (WorkerInstance.parse policy.workerInstance)
  let w : Worker ← IO.ofExcept (Json.parse (← IO.FS.readFile policy.worker) >>= fromJson?)
  let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
  unless w.claimant == offer.claimant && w.history == c.destination.ledgerHistory &&
      w.wireHistory == c.wireHistory && w.scope == c.scope && w.pool == c.destination.pool &&
      toJson w.resourceLimits == toJson c.destination.resourceLimits do
    throw (IO.userError "managed issuance belongs to another fleet or claimant")
  let #[profile] := w.launchScopes.filter (·.key == offer.profile)
    | throw (IO.userError "missing unique worker launch scope")
  unless !profile.systems.isEmpty && profile.systems.all (!·.trimAscii.isEmpty) do
    throw (IO.userError "invalid worker launch scope")
  let reader ← openReader psql c policy.project policy.jobset w.claimant
  let fleet : WarmPool.Postgres.Config :=
    ⟨w.history, w.wireHistory, w.pool, w.resourceLimits, w.scope, w.claimants⟩
  -- Fleet locking needs the guarded writer. The two scheduled histories
  -- above are read through their distinct read-only service targets.
  let pool ← WarmPool.Postgres.Managed.reopen (w.postgres.connection psql).transaction fleet w.claimant
  let client : Store.Nix.Client := ⟨nixStore, "local"⟩
  let provisioned : ProvisionedScope := ⟨⟨profile.key, client, client, "/nix/store", profile.systems⟩, .none⟩
  let select := selectWork {} (Std.HashMap.emptyWithCapacity.insert profile.key provisioned)
    fun descriptor => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  let resolve := fun descriptor => do
    let some selection := select descriptor | throw (IO.userError "unexpected managed selection")
    pure selection
  let (worker, _) ← Store.Retention.openLocal nix client policy.registry "local" "/nix/store"
  NamedDelivery.Postgres.Managed.issue reader pool assigned resolve w.directory worker policy.destination
    policy.project policy.jobset token c.evaluationPlacement order
