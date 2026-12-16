import HydraAdmission.EvaluationEnrollment
import HydraCompletionApi.ResourceReservation.Json
import HydraDeliveryPostgres.NamedDelivery.Managed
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

def main (args : List String) : IO Unit := do
  let [psql, nix, nixStore, file, token, order] := args
    | throw (IO.userError "usage: hydra-managed-warm-issuer-postgres POLICY TRIGGER_ID ORDER")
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
  let authority ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (policy.project, policy.jobset)).compress
  let e ← c.evaluator.open psql #[scope] .ordinary
  let d ← c.destination.open psql #[] .managedWarm
  let fleet : WarmPool.Postgres.Config :=
    ⟨w.history, w.wireHistory, w.pool, w.resourceLimits, w.scope, w.claimants⟩
  let route := fleet.route w.claimant
  let reader : ScheduledObservation.Reader := ⟨e, d, authority, c.evaluationPlacement.claimant,
    route, c.rule, NamedPlacement.encodeOffer d.config.limits⟩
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
