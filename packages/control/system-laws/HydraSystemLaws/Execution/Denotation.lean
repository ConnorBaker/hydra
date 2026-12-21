module

public import HydraStoreApi.AdmissibleRealization
public import HydraStoreApi.AddressedClosure
public import HydraCompletionApi.AuthorizedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.AuthorityHandoff
public import HydraAuthority.AuthorityPromotion
public import HydraStoreApi.Availability
public import HydraSemantics.BackendContract
public import HydraAuthorityLaws.Execution.BackendSubstitution
public import HydraAuthorityLaws.Execution.BackendSubstitution.Ports
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
public import HydraCompletionApi.Capacity
public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraCompletionApi.Completion
public import HydraCompletionLaws.Execution.CompletionContext
public import HydraAuthorityLaws.CompletionFailover
public import HydraAuthorityLaws.Configuration
public import HydraAuthority.CompletionJournal
public import HydraAuthorityLaws.CompletionJournal
public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraSemantics.TwoStageLedger
public import HydraFoundation.Demand
public import HydraAuthorityLaws.Demand.Shared
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraAuthority.DispatchDiscovery
public import HydraAuthorityLaws.DispatchDiscovery
public import HydraStoreApi.Evaluation
public import HydraMetering.EvaluationCost
public import HydraIngestion.EvaluationFailover
public import HydraIngestion.EvaluationIngestion
public import HydraIngestion.EvaluationJournal
public import HydraEvaluationLaws.Execution.ShardReportIdentity
public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthority.ExecutionAdmission
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.ExecutionSettlement
public import HydraSemantics.FencedCell
public import HydraSemantics.FiniteSupport
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraAuthority.GrantProposal
public import HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.InvocationHistory
public import HydraAuthority.InvocationNamespace
public import HydraAuthorityLaws.JobsetObservation
public import HydraAuthorityLaws.JobsetRun
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraEvaluationLaws.Execution.JobPublication.Reads
public import HydraStoreLaws.Execution.JointExecution
public import HydraEvaluationLaws.MembershipHistory
public import HydraAuthorityLaws.Execution.ObservationKeys
public import HydraCompletionLaws.Execution.Persistence
public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraMeteringLaws.EvaluationCost
public import HydraPlacement.Model
public import HydraPlacementLaws.Execution.PlacementAuthority
public import HydraAuthorityLaws.Execution.PrefixService
public import HydraEvaluationLaws.Prelaunch
public import HydraAuthority.PreparedPlacement
public import HydraAuthority.ProposalRetirement
public import HydraMeteringLaws.UsageWindow
public import HydraStoreApi.Publication
public import HydraStoreLaws.Capabilities
public import HydraStoreLaws.Execution.RetentionRelease
public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraStoreApi.Realization
public import HydraStoreLaws.Realization
public import HydraEvaluationLaws.RealizationHandoff
public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraAuthorityLaws.Execution.Release
public import HydraRegistryLaws.Execution.ReleasePolicy
public import HydraRegistryLaws.Execution.ReleaseValidator
public import HydraEvaluationLaws.ReportReordering
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraCompletionApi.Reservation
public import HydraCompletionLaws.Execution.ReservedEvidence
public import HydraCompletionApi.ReservedGrant
public import HydraAuthorityLaws.Execution.RoutedQuiescence
public import HydraAuthorityLaws.Execution.SchedulerProgress
public import HydraAuthorityLaws.Execution.ScopedCompletionObservations
public import HydraAuthorityLaws.Execution.Service
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraEvaluationLaws.Execution.SharedAdmission
public import HydraAuthorityLaws.StandingDemand
public import HydraAuthorityLaws.Execution.StandingObligation
public import HydraAuthorityLaws.Execution.StandingPolicy
public import HydraAuthority.WorkerExecution
public import HydraAuthority.WorkerRecovery
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraAuthorityLaws.StandingDemand

/-! Import this module for Hydra's denotations and their checked representations. -/

namespace Hydra.JobsetFlow

open CausalAdmission JobPublication

public abbrev History := Evaluation.MembershipHistory Nat Nat Nat Nat (List String) Job String
public abbrev Input := Evaluation.InputObservation Nat Nat Nat

variable {R Request Fact Artifact Address : Type} [Fintype R] {n : Nat}
    {run : Cslib.ωSequence (Frame R n)} {tick : Nat} {c : Candidate}

/-- A proposal at the observed scope gives both a fresh admission and a
positive citation if history accepts that prefix. The permitted source
identifies the evaluation request it can serve. Publication at the same
citation still requires admissible outputs and joint destination usability.
The rotating strategy can make this proposal before the evaluation ends. -/
public theorem proposal_attribution (permitted : Request → Set (Nat × Nat)) (request : Request)
    (history : History) (served : Serves run) (proposed : propose rotating run tick = some c)
    (qualifies : (c.work.source.1, c.work.source.2.1) ∈ permitted request)
    (records : history.Accepts c.work.invocation
      ((run tick).scope.reservation.context.reports c.work.invocation).result)
    (allowed : Input → Job → Demand Fact (Realization.Interpretation String String Artifact))
    (asDerivation : Artifact → Option String) (destination : DestinationObservation Artifact Address)
    (facts : Set Fact) :
    let w := c.work
    let result := ((run tick).scope.reservation.context.reports w.invocation).result
    let saved := history.record w.invocation result
    let names : Set String := {w.output}
    GrantAuthorization.Live (run tick).scope.reservation.context c.call 0 (run (tick + 1)).scope ∧
    request ∈ StandingDemand.discharged permitted {result} ∧
    (∃ path, (w.output, path) ∈ w.job.outputs) ∧
    saved.lookup w.invocation w.name = some (result.source, w.job) ∧
    ∀ answer : names → Artifact,
      (result.source, answer) ∈ citedResults saved w.invocation w.name
        (fun source job => directResults (allowed source job) asDerivation
          job.derivation [] names destination) facts ↔
        answer ∈ Realization.admissibleResults (allowed result.source w.job)
          asDerivation w.job.derivation [] names facts ∧
        AddressedClosure.usable destination.references destination.resolve
          destination.accepted (Set.range answer) := by
  intro w result saved names
  obtain ⟨_, ready, granted⟩ := proposed_safe proposed
  obtain ⟨member, output⟩ := (Work.present_iff ..).mp ready.2.2.2.2.2.2.1
  have source := ((Evaluation.Result.membership_iff_lookup ..).mp member).1
  have lookup : saved.lookup w.invocation w.name = some (result.source, w.job) := by
    rw [Evaluation.MembershipHistory.lookup_record_of_accepts _ _ _ _ records, member, source]
  refine ⟨served tick c proposed ▸ granted.2.1, ⟨result, Set.mem_singleton _, source ▸ qualifies⟩,
    output, lookup, fun answer => ?_⟩
  change (∃ job, saved.lookup w.invocation w.name = some (result.source, job) ∧ _) ↔ _
  simp only [lookup, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left',
    directResults, Set.mem_inter_iff, Set.mem_ofPred_eq]

end Hydra.JobsetFlow
