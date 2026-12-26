module

public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraQueuePostgres.GroupEvaluationBudget
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraSqlPostgres.Service
public import HydraWorker.ReservationScope.Core

/-! Shared history, policy, and observation helpers for
`hydra-managed-warm-issuer-postgres`. Delivery, Nix store, and warm-pool
operations are injected by the service entrypoint. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Issuer

open Lean Hydra Hydra.Controller Hydra.Completion
open Hydra.Controller.NamedEvaluationMaterialization.Postgres

structure Profile where
  key : String
  systems : Array String
  deriving FromJson

structure WorkerConfig where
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

structure SharedConfig where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  identity : String
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  receiver : String
  directory : String
  deriving FromJson

structure EndpointConfig where
  host : String
  port : Nat
  maxBytes : Nat
  deadlineMs : Nat
  deriving FromJson

structure PublishedRecovery where
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  receiver : String
  directory : String
  trustedPublicKey : Option String := none
  deriving FromJson

inductive Action where
  | reserve (order : System.FilePath)
  | resume
  | observe
  | recover (nix nixStore : System.FilePath)

def refusalStyle : ScheduledConfig.RefusalStyle := {
  unsupportedKey := (s!"unsupported grouped issuer field: {·}")
  incompatibleKey := (s!"incompatible grouped issuer field: {·}")
  noncanonicalPlacement := "expected canonical grouped issuer placement"
  noncanonicalBudget := "expected canonical grouped evaluation budget"
}

def checkGroupQueue (fields : Hydra.Config.JsonObj) (c : ScheduledConfig.Config) :
    Hydra.Config.Validate String Unit :=
  (Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
    (ScheduledConfig.Config.groupedSchema refusalStyle (expected? := some c) (allowNull := false))
    refusalStyle.unsupportedKey (allowNull := false)).run fields

def checkGroupedPolicy (json : Json) (queue : ScheduledConfig.Config) (expectedDest : Json) :
    Except String Bool :=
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
            ScheduledConfig.groupedModeFlagsSchema refusalStyle *>
            Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
              (ScheduledConfig.Config.groupedSchema refusalStyle (expected? := some queue) (allowNull := false))
              refusalStyle.unsupportedKey (allowNull := false) *>
            Hydra.Config.SchemaObj.field (α := Json) "destination"
          (schema.checkObj fields refusalStyle.unsupportedKey (allowNull := false)).andThen fun d =>
            Hydra.Config.Validate.guard (d == expectedDest)
              "expected canonical grouped issuer placement and receiver" *> .ok true

def checkSharedSchema (json : Json) (c : ScheduledConfig.Config) (isRecover : Bool) :
    Except String Unit :=
  let route := if isRecover then #["cache", "privateS3Cache"] else #["host", "port", "maxBytes", "deadlineMs"]
  let schema : Hydra.Config.SchemaObj Unit :=
    (fun _ _ _ _ _ _ _ _ _ _ => ()) <$>
      Hydra.Config.SchemaObj.field (α := Bool) "groupedManaged" <*>
      Hydra.Config.SchemaObj.field (α := String) "identity" <*>
      Hydra.Config.SchemaObj.field (α := String) "project" <*>
      Hydra.Config.SchemaObj.field (α := String) "jobset" <*>
      Hydra.Config.SchemaObj.field (α := String) "receiver" <*>
      Hydra.Config.SchemaObj.field (α := String) "directory" <*>
      Hydra.Config.SchemaObj.allow route <*>
      ScheduledConfig.groupedModeFlagsSchema refusalStyle (allowControlledIntake := false) <*>
      Hydra.Config.SchemaObj.nestedObj "postgres" ScheduledConfig.serviceTargetSchema
        refusalStyle.unsupportedKey (allowNull := false) <*>
      Hydra.Config.SchemaObj.nestedObj "managedWarmQueue"
        (ScheduledConfig.Config.groupedSchema refusalStyle (expected? := some c) (allowNull := false))
        refusalStyle.unsupportedKey (allowNull := false)
  schema.decode json refusalStyle.unsupportedKey (allowNull := false)

def validPublicationPolicy (token project jobset receiver directory : String)
    (c : ScheduledConfig.Config) : Bool :=
  !token.isEmpty && !project.isEmpty && !jobset.isEmpty &&
    !receiver.trimAscii.isEmpty && directory.startsWith "/" &&
    Agent.ReservationScope.valid c.wireHistory && Agent.ReservationScope.valid c.scope &&
    c.evaluator.ledgerHistory != c.destination.ledgerHistory

def recoverPublishedSchema : Hydra.Config.SchemaObj (Bool × PublishedRecovery) :=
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

structure HistoryEnv where
  psql : System.FilePath
  queue : ScheduledConfig.Config
  project : String
  jobset : String

structure PlacementHooks where
  validatePlacements : Array ResourceReservation.Limit → String → String → String →
    Array NamedEvaluationMaterialization.Placement → Except String Unit
  encodeOffer : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render

def openHistoriesM (hooks : PlacementHooks) :
    ReaderT HistoryEnv IO (Evaluator.JournalAuthority.Id × ScheduledObservation.History ×
      ScheduledObservation.History) := fun env => do
  let c := env.queue
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (hooks.validatePlacements c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (env.project, env.jobset)).compress
  let e ← c.evaluator.open env.psql #[scope] .ordinary
  let d ← c.destination.open env.psql #[] .managedWarm
  return (authority, e, d)

def openReaderM (hooks : PlacementHooks) (claimant : UInt64) :
    ReaderT HistoryEnv IO ScheduledObservation.Reader := fun env => do
  let c := env.queue
  let (authority, e, d) ← (openHistoriesM hooks).run env
  return ⟨e, d, authority, c.evaluationPlacement.claimant,
    ⟨c.wireHistory, c.scope, claimant⟩, c.rule, hooks.encodeOffer d.config.limits⟩

def openReadOnlyGroupLinkM (hooks : PlacementHooks) (message : String) :
    ReaderT HistoryEnv IO (Evaluator.JournalAuthority.Id × ScheduledObservation.History ×
      ScheduledObservation.History × ManagedWarm.GroupLink) := fun env => do
  let c := env.queue
  let (authority, e, d) ← (openHistoriesM hooks).run env
  let tx := Hydra.Sql.Postgres.readOnlyTx message
  GroupEvaluationBudget.Postgres.verifySetupLane (tx d.ledger) c.wireHistory c.scope
    c.evaluationGroupBudget env.project env.jobset e.config.pin.identity
    e.config.origin.evaluation e.config.allocation
  let link : ManagedWarm.GroupLink :=
    ⟨⟨tx e.source, tx e.ledger, e.config⟩, ⟨tx d.ledger, tx d.ledger, d.config⟩,
      ⟨c.wireHistory, c.scope⟩, c.rule⟩
  return (authority, e, d, link)

def readPublishedFor {Result : Agent.Control.DispatchHandle → Type} (hooks : PlacementHooks)
    (readResult : (h : Agent.Control.DispatchHandle) → ByteArray → Option (Result h))
    (grouped : Bool) (historyEnv : HistoryEnv) (c : ScheduledConfig.Config)
    (json : Json) (scopeStr token : String) :
    IO (UInt64 × UInt64 × Hydra.Completion.Authorized.Assignment × (Σ h, Result h)) :=
  match grouped with
  | true => do
    unless 0 < c.rule.placements.size && c.destination.registry == c.destination.ledger do
      throw (IO.userError "expected a grouped placement configuration")
    IO.ofExcept (Hydra.Config.decodeObj json (checkGroupQueue · c))
    let (authority, e, d, link) ← (openReadOnlyGroupLinkM hooks "write during grouped publication observation").run historyEnv
    let some (_, some (item, key)) ← Successor.Observation.inspectAnyGroup link
        (hooks.encodeOffer d.config.limits) scopeStr token.toUTF8 c.evaluationPlacement authority
        (some hooks.encodeOffer)
      | throw (IO.userError "missing grouped realization")
    let (effRule, _, _) ← GroupExpansion.resolveRuleForItem
      e.ledger d.ledger (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link))
      c.rule d.config.limits item
    let ⟨_, some result⟩ ← NamedRealizationConsumer.Postgres.ManagedObservation.readPlacementResult
        readResult
        (Hydra.Sql.Postgres.readOnlyTx "write during grouped publication observation" d.ledger · true)
        d.config c.wireHistory c.scope effRule item key (some (c.rule.placements.map (·.claimant)))
      | throw (IO.userError "missing successful grouped realization receipt")
    let row := result.grant.row
    return (row.call.key.request, row.call.key.generation, row.assignment, ⟨_, result.evidence⟩)
  | false => do
    let #[offer] := c.rule.placements | throw (IO.userError "expected one managed offer")
    let reader ← (openReaderM hooks offer.claimant).run historyEnv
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
    let some receipt ← NamedRealizationConsumer.Postgres.ManagedObservation.readResult readResult
        reader.results item call 0
      | throw (IO.userError "missing successful managed terminal receipt")
    return (call.key.request, call.key.generation, (0 : Hydra.Completion.Authorized.Assignment), ⟨_, receipt⟩)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Issuer
