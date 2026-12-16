import HydraAdmission.EvaluationEnrollment
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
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
  trustDirectSuccess : Option Bool
  deriving FromJson

private structure Route where
  host : String
  port : Nat
  deadlineMs : Option Nat
  deriving FromJson

private def endpoint (json : Json) : IO Hydra.Evaluator.Grpc.Endpoint := do
  let r : Route ← IO.ofExcept (fromJson? json)
  let deadline := r.deadlineMs.getD 10000
  unless (Transport.Grpc.ipv4Address? r.host).isSome && 0 < r.port && r.port < UInt16.size &&
      0 < deadline do throw (IO.userError "invalid scheduled evaluator or route")
  return ⟨r.host, r.port.toUInt16, deadline⟩

private def ledger (psql : System.FilePath) (h : ScheduledConfig.History)
    (scopes : Array String) (mode : Completion.ResourceReservedPostgres.Mode) :
    IO ManagedWarm.Ledger := do
  let observed ← h.open psql scopes mode
  return ⟨(h.registry.connection psql).transaction, (h.ledger.connection psql).transaction, observed.config⟩

private inductive Visit where
  | scan
  | exact (token : String)

def main (args : List String) : IO Unit := do
  let (psql, path, command) ← match args with
    | [psql, "--install-roster", path] => pure (psql, path, none)
    | [psql, "--visit-roster", path] => pure (psql, path, some Visit.scan)
    | [psql, path, token] =>
      if token.isEmpty then throw (IO.userError "missing scheduled trigger")
      pure (psql, path, some (Visit.exact token))
    | _ => throw (IO.userError "usage: hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID | --install-roster CONFIG | --visit-roster CONFIG")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Config ← IO.ofExcept (fromJson? json)
  let visit? ← command.mapM fun action => do return (action, ← endpoint json)
  let c := cfg.managedWarmQueue
  unless !cfg.project.isEmpty && !cfg.jobset.isEmpty &&
      Agent.ReservationScope.valid c.scope &&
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
  let trust := cfg.trustDirectSuccess.getD false
  let roster : Roster.Config := ⟨link, scope, c.evaluationPlacement, trust⟩
  let some (action, address) := visit? | return ← Roster.install roster
  let route := Protected.grpc id c.evaluationPlacement.claimant address
  let render := NamedPlacement.encodeOffer d.config.limits
  let visit := fun bytes => Reconcile.runOnce link render scope bytes
    c.evaluationPlacement route Evaluator.IetsInventoryProfile.executionDecoder (·.quiescent trust)
  let report := fun (done : Bool) => IO.println (if done then "transferred" else "pending")
  match action with
  | .scan =>
    let some result ← Roster.runOnce roster visit | return ← IO.println "empty"
    let status := if result.advanced then "advanced" else "superseded"
    IO.println s!"invocation {result.invocation} {status}"
    match result.outcome with
    | .ok value => report value
    | .error cause => throw (IO.userError s!"visit failed ({status}): {cause}")
  | .exact token => report (← visit token.toUTF8)
