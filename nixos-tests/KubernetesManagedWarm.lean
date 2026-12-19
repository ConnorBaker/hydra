import HydraDirectoryPostgres.ExecutorDirectory
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraSqlPostgres.Service
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraQueuePostgres.NamedEvaluationConsumer
import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraElasticityPostgres.Managed
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraQueuePostgres.HeldRound.Cursor
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.RequestRange
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraAdmission.EvaluationEnrollment
import HydraQueuePostgresLaws.HeldRound
import HydraQueuePostgresLaws.HeldRound.Cursor
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgresLaws.RegistrationAdmission.Identity

/-! Install a dedicated scheduled evaluation and managed destination on fresh
fixture databases. A second invocation admits the checked systemd listener.
Neither operation enrolls a request, consumes a grant or drives execution. -/

open Hydra.Controller Hydra.Controller.DurableQueue Hydra.Completion
open PostgresAdmission.Identity RemoteEvaluationWork
open Lean (Json toJson)

private abbrev Tx := Hydra.Sql.Postgres.Transaction

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private def history (c : Config) : Json :=
  Json.mkObj [("evaluationOrigin", toJson c.origin.evaluation),
    ("realizationOrigin", toJson c.origin.realization), ("ledgerHistory", toJson c.pin.identity),
    ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]

private def installHistory (source writer : Tx) (c : Config)
    (mode : ResourceReservedPostgres.Mode) : IO Unit := do
  discard <| PostgresJobsetRunRegistry.openWith source
  discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
  provisionSource source c
  provisionLedger source writer c mode
  provisionCaller source writer c mode
  provisionEnrollment source writer c mode

private def install (source ledger managed : Tx) (authority host : String) : IO Unit := do
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse authority)
  let endpoint := Protected.grpc id 4 ⟨host, 20060, 10000⟩
  let evaluator ← ResourceReservedPostgres.openWith ledger "evaluation" limits
  let some pin := evaluator.authority.lineage | throw (IO.userError "missing evaluator pin")
  let e : Config := ⟨pin, ← freshOrigin, "evaluation", limits, #[(toJson ("demo", "scheduled")).compress], none, none⟩
  installHistory source ledger e .ordinary
  let fleet ← WarmPool.Postgres.Managed.provision managed
    ⟨"", Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), "warm", limits,
      Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), #[19]⟩
  let pool ← WarmPool.Postgres.Managed.reopen managed fleet 19
  let some destination := pool.store.lineage | throw (IO.userError "missing destination pin")
  let d : Config := ⟨destination, ← freshOrigin, "warm", limits, #[], none, none⟩
  installHistory managed managed d .managedWarm
  let rule : NamedEvaluationMaterialization.Rule :=
    { authority := id.val, profile := "consumer", name := ["ci", "job"], output := "out"
      originStore := "local", placements := #[{
        id := "early", worker := "builder", operation := 81, claimant := 19, profile := "ci",
        targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }
  NamedEvaluationMaterialization.Postgres.ManagedWarm.install
    ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, fleet.route 19, rule⟩
  NamedEvaluationConsumer.Postgres.provision source ledger e #[Endpoint.bound endpoint]
  HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool limits
    #[NamedRealizationConsumer.Postgres.ManagedWarm.role 19] .managedWarm
  ExecutorDirectory.Postgres.provision managed ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  IO.println (Json.mkObj [("evaluator", history e), ("destination", history d),
    ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("evaluationPlacement", toJson placement), ("rule", toJson rule)]).compress

private def admit (managed : Tx) (pin wire scope actor address : String) : IO Unit := do
  let fleet : WarmPool.Postgres.Config := ⟨pin, wire, "warm", limits, scope, #[19]⟩
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", wire, scope⟩
  discard <| WarmPool.Postgres.Managed.reopen managed fleet 19
  let provider ← ExecutorDirectory.Postgres.openWith managed id
  unless ← provider.update id (.realization 19) 0 (.register worker ⟨address, 20070⟩) do
    throw (IO.userError "expected an empty fixture directory")
  let scaler ← WarmPool.Postgres.Managed.openLedger managed fleet
  scaler.reopen 19 worker

-- One operator serializes these turns for the mixed Pod and systemd fleet.
-- The driver checks the exact listener and provider identity before opening.
-- Only the installed observer publishes a route. Never issue grants here.
private def gate (managed : Tx) (pin wire scope : String) (who : UInt64)
    (action actor : String) : IO Unit := do
  let fleet : WarmPool.Postgres.Config := ⟨pin, wire, "warm", limits, scope, #[19, 20]⟩
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
  let ledger ← WarmPool.Postgres.Managed.openLedger managed fleet
  let before ← ledger.observe who
  match action with
  | "open" =>
    unless before.admitted.isNone && !before.charged do throw (IO.userError "expected idle closed gate")
    ledger.reopen who worker
    unless (← ledger.observe who).admitted == some worker do throw (IO.userError "unconfirmed activation")
  | "close" =>
    unless before.admitted == some worker do throw (IO.userError "unexpected admitted actor")
    unless ← ledger.closeIdle who before.generation do throw (IO.userError "busy worker")
    unless (← ledger.observe who).admitted.isNone do throw (IO.userError "unconfirmed closure")
  | _ => throw (IO.userError "unknown gate command")

def main (args : List String) : IO Unit := do
  let psql :: file :: rest := args | throw (IO.userError "expected psql and service file")
  let tx := fun name => ((⟨name, file⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  match rest with
  | ["gate", pin, wire, scope, who, action, actor] =>
    unless who == "19" || who == "20" do throw (IO.userError "invalid claimant")
    gate (tx "managed") pin wire scope (if who == "19" then 19 else 20) action actor
  | ["install", authority, host] => install (tx "source") (tx "ledger") (tx "managed") authority host
  | ["admit", pin, wire, scope, actor, address] => admit (tx "managed") pin wire scope actor address
  | _ => throw (IO.userError "expected fixture installation or admission")
