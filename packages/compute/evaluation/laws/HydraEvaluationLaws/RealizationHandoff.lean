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

/-- The citation recovers the exact accepted source and report at this invocation
and name, and the request satisfies the supplied selection policy. -/
public theorem fromHistory_eq_some_iff
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (eligible : Job → Request → Bool) (invocation : Invocation) (name : Name) (request : Request)
    (source : InputObservation Id Key Provenance) (job : Job) :
    fromHistory history eligible invocation name request =
      some ⟨invocation, source, name, request, job⟩ ↔
      history.lookup invocation name = some (source, job) ∧ eligible job request = true := by
  cases found : history.lookup invocation name with
  | none => simp [fromHistory, found]
  | some membership =>
    obtain ⟨observedSource, observedJob⟩ := membership
    by_cases same : (observedSource, observedJob) = (source, job)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      simp [fromHistory, found]
    · constructor
      · intro cited
        by_cases accepted : eligible observedJob request = true
        · simp only [fromHistory, found, ite_eq_left accepted] at cited
          exact (same (congrArg (fun entry => (entry.source, entry.job)) (Option.some.inj cited))).elim
        · simp [fromHistory, found, accepted] at cited
      · rintro ⟨binding, _⟩
        exact (same (Option.some.inj binding)).elim

/-- Recording further accepted reports or a terminal observation leaves an
already justified citation available under the same selection policy. -/
public theorem fromHistory_record_preserved
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (eligible : Job → Request → Bool) (invocation : Invocation) (name : Name) (request : Request)
    (source : InputObservation Id Key Provenance) (job : Job)
    (other : Invocation) (result : Result Id Key Provenance Name Job Diagnostic)
    (cited : fromHistory history eligible invocation name request =
      some ⟨invocation, source, name, request, job⟩) :
    fromHistory (history.record other result) eligible invocation name request =
      some ⟨invocation, source, name, request, job⟩ := by
  rw [fromHistory_eq_some_iff] at cited ⊢
  exact ⟨history.lookup_record_preserved other result cited.1, cited.2⟩

end Citation

end Hydra.Realization
