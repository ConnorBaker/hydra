module

public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthority.WorkerExecution

/-!
# Request policy refinement across adapters and evaluator turnover

Combines abstract request-resolution guards with the immutable registry
policy binding, quiescent joined retirement, PostgreSQL evaluator retry
policy retention, and execution-boundary Start fencing.
-/

namespace Hydra.RequestResolution.Refinement

open Completion

variable {Context Principal Intent Claimant Provenance Time Reference Failure OperationId Descriptor : Type*}
  [Preorder Time] [DecidableEq Claimant] [DecidableEq Reference]

/-- An adapter bound to an immutable `(Key ↦ (Request, Policy))` entry across
authority transitions commits a terminal decision through `Request.resolve` if
and only if the policy admits the report and observation (requiring positive
evidence for success or definitive failure classification for failure), the
observation yields `some decision`, and the claimant/assignment guard commits.
When the proposal is abstained or unconfirmed, the completion state is left
unchanged and any pending generation remains pending for recovery. -/
public theorem adapter_decision_iff
    (registry : Key → Option (Request Principal Intent Time ×
      Policy Principal Intent Claimant Provenance Time Reference Failure))
    (key : Key)
    (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (report : Attempt Claimant Provenance Time)
    (bound : registry key = some (request, policy))
    (state : Evidenced.State OperationId Claimant Descriptor Reference)
    (observation : WorkerObservation Reference Failure) :
    (registry key = some (request, policy) ∧
      ((request.resolve policy report observation state).1 = some .committed ↔
        ∃ decision,
          request.admits policy report observation ∧
          observation.proposal = some decision ∧
          (state.authority.resolve report.key report.claimant report.assignment decision.status).1 = .committed)) ∧
    (request.propose policy report observation = none →
      request.resolve policy report observation state = (none, state) ∧
        (state.read request.key = .pending →
          (request.resolve policy report observation state).2.read request.key = .pending)) := by
  refine ⟨⟨bound, ?_⟩, ?_⟩
  · constructor
    · intro hcomm
      unfold Request.resolve at hcomm
      cases hp : request.propose policy report observation with
      | none => simp [hp] at hcomm
      | some d =>
        simp only [hp, Prod.map, Option.some.injEq] at hcomm
        obtain ⟨hadm, hprop⟩ := (request.propose_eq_some_iff policy report observation d).mp hp
        refine ⟨d, hadm, hprop, ?_⟩
        unfold Evidenced.State.resolve at hcomm
        dsimp only at hcomm
        split at hcomm
        · assumption
        · split at hcomm <;> [simp at hcomm; exact hcomm]
    · rintro ⟨d, hadm, hprop, hcomm⟩
      exact (request.resolve_committed policy report observation d state hadm hprop hcomm).1
  · intro habstain
    refine ⟨?_, fun hpend => ?_⟩
    · simp [Request.resolve, habstain]
    · simp [Request.resolve, habstain, hpend]

/-- Joint evaluator turnover and Start fencing over one shared retry `intent`
and `retiring := (intent.old.key, intent.assignment)`:
PostgreSQL retry retains the original abstaining failure policy and
eligibility (`Retry.retained_policy`), which under policy faithfulness yields
`request.propose policy report observation = none`; retiring that quiescent
held attempt preserves the completion history (`settleJoined_abstains`),
prevents any subsequent step from regranting it (`no_regrant`), and leaves its
settled phase unable to admit a delayed `Start`. -/
public theorem evaluator_turnover_fenced
    {Owner Worker Work Resource : Type*}
    {source writer : Hydra.Sql.Postgres.Transaction}
    {c : Hydra.Controller.DurableQueue.PostgresAdmission.Identity.Config}
    {intent : Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Intent}
    {item : Hydra.Controller.DurableQueue.PostgresAdmission.Expected}
    {w0 w1 : Hydra.WP.World}
    (pgPredecessor : Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.predecessor
      source writer c intent w0 = .ok item w1)
    (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (report : Attempt Claimant Provenance Time)
    (observation : WorkerObservation Reference Failure)
    (abstainRule : ∀ binding,
      Hydra.Controller.NamedEvaluationConsumer.Postgres.FailureRule.read binding =
        .ok (some .abstain) →
      request.propose policy report observation = none)
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (execution after : ExecutionAuthority.State Context)
    (history : { h : Evidenced.State OperationId Claimant Descriptor Reference //
      execution.authority = h.authority.authority })
    (issued : (execution.authority intent.old.key).assignment = some intent.assignment)
    (held : (intent.old.key, intent.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (intent.old.key, intent.assignment) = .quiescent)
    (later : Relation.ReflTransGen (ExecutionAuthority.Step placement)
      (execution.advance (intent.old.key, intent.assignment) .settle) after) :
    let retiring : ExecutionAuthority.Attempt := (intent.old.key, intent.assignment)
    (∃ scope req binding attempt u,
      Hydra.Controller.DurableQueue.PostgresAdmission.Identity.checkedEnrollment
        source writer c intent.old w0 = .ok (some item) u ∧
      item.entry = .evaluation scope req binding attempt ∧
      Hydra.Controller.NamedEvaluationConsumer.Postgres.FailureRule.read binding = .ok (some .abstain) ∧
      Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Eligibility.verify binding = .ok ()) ∧
    request.propose policy report observation = none ∧
    request.settleJoined policy report observation execution retiring history =
      (execution.advance retiring .settle, none, history.val) ∧
    retiring ∉ after.reservation.held ∧
    Hydra.WorkerExecution.Phase.start ((execution.advance retiring .settle).phase retiring) =
      (.unavailable, .settled) := by
  intro retiring
  have pg := Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.retained_policy pgPredecessor
  rcases pg with ⟨scope, req, binding, attempt, u, hcheck, hentry, hrule, helig⟩
  have hpropose : request.propose policy report observation = none := abstainRule binding hrule
  have settled := request.settleJoined_abstains policy report observation execution retiring history
    held quiet (Or.inr hpropose)
  have stepSettle : Relation.ReflTransGen (ExecutionAuthority.Step placement) execution
      (execution.advance retiring .settle) :=
    .single (.worker execution retiring .settle held trivial)
  have hphase : (execution.advance retiring .settle).phase retiring = .settled := by
    simp [retiring, ExecutionAuthority.State.advance, Hydra.WorkerExecution.Phase.advance, quiet]
  have gone : retiring ∉ (execution.advance retiring .settle).reservation.held := by
    simp [retiring, ExecutionAuthority.State.advance, Hydra.WorkerExecution.Phase.advance, quiet]
  have noRegrant := ExecutionAuthority.no_regrant placement retiring issued stepSettle gone later
  exact ⟨⟨scope, req, binding, attempt, u, hcheck, hentry, hrule, helig⟩,
    hpropose, settled, noRegrant, by rw [hphase]; rfl⟩

end Hydra.RequestResolution.Refinement
