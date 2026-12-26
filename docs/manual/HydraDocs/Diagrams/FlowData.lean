module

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
  | .realization => ("Worker", "worker-start-replay")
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

private def entry : Contribution → Role × Role × String
  | .policy => (.request, .evaluation, "permitted source")
  | .snapshot => (.input, .evaluation, "input observation")
  | .job => (.evaluation, .scheduling, "reported job")
  | .proposal => (.scheduling, .grant, "proposal")
  | .liveGrant => (.grant, .realization, "live grant")
  | .dispatchId => (.grant, .journal, "dispatch ID")
  | .membership => (.evaluation, .history, "membership")
  | .citation => (.history, .publication, "citation")
  | .outputs => (.realization, .publication, "outputs")
  | .availability => (.destination, .publication, "availability")

public def Contribution.source (c : Contribution) : Role := (entry c).1
public def Contribution.target (c : Contribution) : Role := (entry c).2.1
public def contribution (c : Contribution) : String := (entry c).2.2

example : roles.Nodup := by decide
example : overview.Nodup := by decide
public theorem roles_complete (r : Role) : r ∈ roles := by cases r <;> decide
public theorem overview_complete (c : Contribution) : c ∈ overview := by cases c <;> decide

end HydraDocs.JobsetFlow
