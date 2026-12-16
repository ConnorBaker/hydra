module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile

open Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint

private def history (l : ManagedWarm.Ledger) : ScheduledObservation.History :=
  ⟨(l.source · true), (l.writer · true), l.config⟩

/-- Enroll and transfer only the named trigger. Admission and held visits each
advance one bounded round for the whole dedicated evaluator roster. Return
true for a confirmed transfer, independently of seal or physical release. -/
public def runOnce (l : ManagedWarm.Link) (render : Render) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) : IO Bool := do
  let e := l.evaluator
  let reader : ScheduledObservation.Reader := ⟨history e, history l.destination, id, route.claimant,
    l.route, l.rule, render⟩
  reader.verifyPolicy
  let registry ← Scheduled.registry e
  let some run ← registry.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let .single enrolled ← IO.ofExcept (Lean.Json.parse text >>= EvaluationEnrollment.Schedule.decode)
    | throw (IO.userError "expected one scheduled evaluator")
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  let trigger : Scheduled.Trigger := ⟨scope, token, run⟩
  discard <| Scheduled.enroll l trigger route
  let .stopped ← PostgresAdmission.Identity.runOnce e.source e.writer e.config 8 "evaluation"
      (fun frame => pure frame.plan) (fun events => do
        for event in events do
          if let some cause := event.unavailable then throw cause)
    | throw (IO.userError "interrupted evaluator admission")
  NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config
    #[Endpoint.bound route] decode quiescent 8
  let some grant ← Scheduled.observe l trigger route | return false
  return (← ManagedWarm.deliverIfReady l render grant route).isSome

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile
