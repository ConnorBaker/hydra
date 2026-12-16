import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraSqlPostgres.Service
import HydraTransport.Grpc
import HydraWorker.ReservationScope.Core

open Lean Hydra Hydra.Controller Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.NamedEvaluationMaterialization.Postgres

private structure Config where
  project : String
  jobset : String
  managedWarmQueue : ScheduledConfig.Config
  host : String
  port : Nat
  deadlineMs : Option Nat
  trustDirectSuccess : Option Bool
  deriving FromJson

private def ledger (psql : System.FilePath) (h : ScheduledConfig.History)
    (scopes : Array String) (mode : Completion.ResourceReservedPostgres.Mode) :
    IO ManagedWarm.Ledger := do
  let observed ← h.open psql scopes mode
  return ⟨(h.registry.connection psql).transaction, (h.ledger.connection psql).transaction, observed.config⟩

def main (args : List String) : IO Unit := do
  let [psql, path, token] := args
    | throw (IO.userError "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID")
  let cfg : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  let c := cfg.managedWarmQueue
  let deadline := cfg.deadlineMs.getD 10000
  unless !cfg.project.isEmpty && !cfg.jobset.isEmpty && !token.isEmpty &&
      (Transport.Grpc.ipv4Address? cfg.host).isSome && 0 < cfg.port && cfg.port < UInt16.size &&
      0 < deadline && Agent.ReservationScope.valid c.scope &&
      Agent.ReservationScope.valid c.wireHistory && c.evaluator.ledgerHistory != c.destination.ledgerHistory do
    throw (IO.userError "invalid scheduled evaluator or route")
  let #[worker] := c.rule.placements | throw (IO.userError "expected one managed placement")
  let id ← IO.ofExcept (Evaluator.JournalAuthority.parse c.rule.authority)
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate c.destination.resourceLimits c.rule.storeDir c.rule.originStore
    c.rule.output c.rule.placements)
  let scope := (toJson (cfg.project, cfg.jobset)).compress
  let e ← ledger psql c.evaluator #[scope] .ordinary
  let d ← ledger psql c.destination #[] .managedWarm
  let link : ManagedWarm.Link := ⟨e, d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩
  let route := Protected.grpc id c.evaluationPlacement.claimant ⟨cfg.host, cfg.port.toUInt16, deadline⟩
  let transferred ← Reconcile.runOnce link (NamedPlacement.encodeOffer d.config.limits) scope token.toUTF8
    c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder
    (·.quiescent (cfg.trustDirectSuccess.getD false))
  IO.println (if transferred then "transferred" else "pending")
