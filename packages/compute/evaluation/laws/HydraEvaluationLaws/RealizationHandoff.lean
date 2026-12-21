module

public import HydraEvaluationLaws.MembershipHistory

/-! A realization request can cite one positive report before the invocation
finishes. The caller supplies the request and the policy for selecting it. -/

namespace Hydra.Realization

open Hydra.Evaluation

/-- The positive report and attributed invocation supplying one realization request. -/
public structure Citation (Invocation Id Key Provenance Name Request Job : Type*) where
  /-- The identity of the invocation that recorded the report. -/
  invocation : Invocation
  /-- The original input observation recorded for that invocation. -/
  source : InputObservation Id Key Provenance
  /-- The name at which the job was reported. -/
  name : Name
  /-- The request selected from the reported job. -/
  request : Request
  /-- The accepted positive report. -/
  job : Job

namespace Citation

variable {Invocation Id Key Provenance Name Request Job Diagnostic : Type*}

/-- Cite an eligible request from an accepted membership. -/
public def fromHistory
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (eligible : Job → Request → Bool) (invocation : Invocation) (name : Name) (request : Request) :
    Option (Citation Invocation Id Key Provenance Name Request Job) :=
  match history.lookup invocation name with
  | none => none
  | some (source, job) =>
    if eligible job request then some ⟨invocation, source, name, request, job⟩ else none

end Citation

end Hydra.Realization
