module

public import HydraSystemLaws.Execution.DeployedConformance

/-!
# Replicated jobset service refinement

Delegates directly to the unified `Hydra.Execution.DeployedConformance`
topology and execution theorems, removing the former disjoint multi-way
product wrappers for Blueprint claim `replicated-jobset-service`.
-/

namespace Hydra.Execution.ReplicatedJobsetService

open Hydra.Execution.DeployedConformance
open Hydra.Completion
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Persistence
open Hydra.Persistence.Failover (Transaction replay)

/-- End-to-end conformance for the replicated jobset service over one unified
`DeployedTopology` and `DeployedExecution`. -/
public theorem replicated_jobset_service
    (topo : DeployedTopology) (exec : DeployedExecution topo) :
    let fullLog := Transaction.calls topo.transfer.earlier ++ Transaction.calls topo.transfer.later
    topo.cut.request = topo.request ∧
    topo.fence = ⟨topo.request, topo.cut.watermark⟩ ∧
    topo.fence.watermark.Covers topo.request.watermark ∧
    topo.promotion.ready.request = topo.request ∧
    topo.promotion.ready.fence = topo.fence ∧
    topo.oldWriter.scope = topo.request.scope ∧
    topo.freshWriter.scope = topo.request.scope ∧
    topo.oldWriter.route = topo.request.expected ∧
    topo.freshWriter.route = topo.request.candidate ∧
    topo.oldWriter.incarnation ≠ topo.freshWriter.incarnation ∧
    topo.transfer.closed.position = topo.cut.watermark ∧
    topo.transfer.reopened.position = topo.protectedAt ∧
    topo.protectedAt.Covers topo.activated.applied ∧
    topo.transfer.closed.decode = topo.transfer.activated.decode ∧
    topo.transfer.reopened.decode = replay fullLog ∧
    InvocationHistory.Explains step History.empty (exec.calls ++ exec.more) fullLog ∧
    Retains (exec.calls ++ exec.more) ∧
    (∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step exec.before after ∧
      after.route = some topo.freshWriter.route.epoch ∧
      after.authority.protectedLog = fullLog ∧
      ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
        ¬ future.CanUse topo.oldWriter.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot → fullLog <+: snapshot) ∧
    (∀ {i : Invocation Hydra.Persistence.Call Hydra.Persistence.Reply}
        (_ : i ∈ exec.calls ++ exec.more) {time : Nat} {answer : Hydra.Persistence.Reply}
        (_ : i.reply = some (time, answer)) {k : Key} {d : Outcome},
        Exposes i.call answer k d →
        topo.transfer.reopened.decode.read k = .terminal d ∧
          topo.transfer.reopened.decode.read k ≠ .pending ∧
          ∀ proposed, Sql.basic .postgres topo.transfer.reopened.decode (.resolve k proposed) =
            (.resolved (if proposed = d then .alreadyCommitted else .conflict),
              topo.transfer.reopened.decode)) ∧
    (∀ {k : Key}, topo.transfer.reopened.decode.read k = .pending → ∀ (proposed : Outcome),
      Sql.basic .postgres topo.transfer.reopened.decode (.resolve k proposed) =
        (.resolved .committed, Function.update topo.transfer.reopened.decode k (.terminal proposed))) ∧
    (∀ ackLater, Relation.ReflTransGen Completion.Promotion.PartitionFence.Acknowledgements.Step
        topo.ackNext ackLater →
      ackLater.watermark = topo.cut.watermark ∧
      ∀ scope writer pos, ackLater.authorize scope writer pos = (false, ackLater)) ∧
    (∀ supLater, Relation.ReflTransGen Completion.Promotion.PartitionFence.Supervisor.Step
        topo.sup supLater →
      supLater.heldBy = some topo.request ∧ supLater.stopped = true) :=
  end_to_end_conformance topo exec

/-- Surviving service progress and old-writer fencing over one unified
`DeployedTopology` and `DeployedExecution`. -/
public theorem surviving_service_accepts_fresh_and_fences_old
    {Spec Label : Type*}
    (topo : DeployedTopology) (exec : DeployedExecution topo)
    {impl : Cslib.LTS (AuthorityHandoff.State Hydra.Persistence.Call) (Option Label)}
    {spec : Cslib.LTS Spec (Option Label)}
    {rel : AuthorityHandoff.State Hydra.Persistence.Call → Spec → Prop}
    {pending : Spec → Prop} {rank : Spec → Nat}
    {opportunity : AuthorityHandoff.State Hydra.Persistence.Call → Option Label →
      AuthorityHandoff.State Hydra.Persistence.Call → Prop}
    {answer : Label → Prop}
    {startS : Spec}
    (matchSim : Hydra.BackendSubstitution.Refinement.Match impl spec rel)
    (progress : Hydra.BackendSubstitution.Refinement.Response impl spec rel pending rank opportunity answer)
    (waiting : pending startS) :
    let fullLog := Transaction.calls topo.transfer.earlier ++ Transaction.calls topo.transfer.later
    Retains (exec.calls ++ exec.more) ∧
    ∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step exec.before after ∧
      after.route = some topo.freshWriter.route.epoch ∧
      after.authority.protectedLog = fullLog ∧
      (∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
        ¬ future.CanUse topo.oldWriter.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot → fullLog <+: snapshot) ∧
      ∀ (states : Cslib.ωSequence (AuthorityHandoff.State Hydra.Persistence.Call))
        (labels : Cslib.ωSequence (Option Label)),
        states 0 = after →
        rel after startS →
        impl.OmegaExecution states labels →
        ((∀ i, ¬ ∃ a, labels i = some a ∧ answer a) →
          ∀ n, ∃ i ≥ n, opportunity (states i) (labels i) (states (i + 1))) →
        (∃ t : Cslib.ωSequence Spec, t 0 = startS ∧ spec.OmegaExecution t labels ∧
          (∀ i, rel (states i) (t i))) ∧
        (∃ i a, labels i = some a ∧ answer a) :=
  surviving_service_fences_and_progresses topo exec matchSim progress waiting

end Hydra.Execution.ReplicatedJobsetService
