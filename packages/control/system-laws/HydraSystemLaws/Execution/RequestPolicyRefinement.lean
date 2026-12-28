module

public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthority.WorkerExecution

/-!
# Request policy refinement across adapters

Combines abstract request-resolution guards with the immutable registry
policy binding through `adapter_decision_iff`.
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
    (state : GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference))
    (observation : WorkerObservation Reference Failure) :
    (registry key = some (request, policy) ∧
      ((request.resolve policy report observation state).1 = some .committed ↔
        ∃ decision,
          request.admits policy report observation ∧
          observation.proposal = some decision ∧
          ((state.map Evidenced.Decision.status).resolve report.key report.claimant report.assignment decision.status).1 = .committed)) ∧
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
        exact (state.resolve_committed_map_iff Evidenced.Decision.status report.key report.claimant report.assignment d).mpr hcomm
    · rintro ⟨d, hadm, hprop, hcomm⟩
      exact (request.resolve_committed policy report observation d state hadm hprop hcomm).1
  · intro habstain
    refine ⟨?_, fun hpend => ?_⟩
    · simp [Request.resolve, habstain]
    · simp [Request.resolve, habstain, hpend]

end Hydra.RequestResolution.Refinement
