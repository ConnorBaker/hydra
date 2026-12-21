module

import HydraEvaluationLaws.Execution.CausalAdmission
import HydraCompletionApi.GrantRecovery
import HydraAuthorityLaws.Execution.GrantRecovery
import HydraEvaluationLaws.Execution.JobPublication
import HydraAuthorityLaws.Execution.RequestResolution
import HydraSystemLaws.Execution.Denotation

/-! How to read the evidence for one selected job. The order of the
edges here controls presentation only. -/

namespace HydraDocs.JobsetFlow

public inductive Role where
  | request | input | evaluation | scheduling | grant
  | realization | history | publication | destination | journal
  deriving DecidableEq, Repr

public def roles : List Role :=
  [.request, .input, .evaluation, .scheduling, .grant,
   .realization, .history, .publication, .destination, .journal]

public def role : Role → String × String
  | .request => ("Jobset request", "standing-evaluation-evidence")
  | .input => ("Inputs", "input-does-not-identify-membership")
  | .evaluation => ("Evaluation", "job-membership")
  | .scheduling => ("Planner", "causal-policy")
  | .grant => ("Grant authority", "causal-admission-safety")
  | .realization => ("Worker", "grant-authorized-start")
  | .history => ("Job history", "membership-history")
  | .publication => ("Cited publication", "attributed-job-publication")
  | .destination => ("Destination", "addressed-closure-certificate")
  | .journal => ("Dispatch journal", "current-dispatch-recovery")

public inductive Contribution where
  | policy | snapshot | job | proposal | liveGrant
  | dispatchId | membership | citation | outputs | availability
  deriving DecidableEq, Repr

public def overview : List Contribution :=
  [.policy, .snapshot, .job, .proposal, .liveGrant,
   .dispatchId, .membership, .citation, .outputs, .availability]

/-- Each contribution cites the contract or theorem behind its caption. -/
private def entry : Contribution → Role × Role × String × Lean.Name
  | .policy => (.request, .evaluation, "permitted source", ``Hydra.StandingDemand.discharged)
  | .snapshot => (.input, .evaluation, "input observation", ``Hydra.Evaluation.Result.membership_iff_lookup)
  | .job => (.evaluation, .scheduling, "reported job", ``Hydra.CausalAdmission.Work.present_iff)
  | .proposal => (.scheduling, .grant, "proposal", ``Hydra.CausalAdmission.proposed_safe)
  | .liveGrant => (.grant, .realization, "live grant", ``Hydra.JobsetFlow.proposal_attribution)
  | .dispatchId => (.grant, .journal, "dispatch ID",
      ``Hydra.Completion.GrantRecovery.State.pending_dispatch_candidate_iff)
  | .membership => (.evaluation, .history, "membership", ``Hydra.Evaluation.MembershipHistory.lookup_record_of_accepts)
  | .citation => (.history, .publication, "citation", ``Hydra.JobPublication.citedResults_of_lookup)
  | .outputs => (.realization, .publication, "outputs", ``Hydra.JobPublication.mem_directResults_iff)
  | .availability => (.destination, .publication, "availability", ``Hydra.JobPublication.mem_cited_publication_iff)

public def Contribution.source (c : Contribution) : Role := (entry c).1
public def Contribution.target (c : Contribution) : Role := (entry c).2.1
public def contribution (c : Contribution) : String := (entry c).2.2.1

example : roles.Nodup := by decide
example : overview.Nodup := by decide
public theorem roles_complete (r : Role) : r ∈ roles := by cases r <;> decide
public theorem overview_complete (c : Contribution) : c ∈ overview := by cases c <;> decide

end HydraDocs.JobsetFlow
