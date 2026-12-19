module

public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraAuthorityLaws.StandingDemand
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraAuthorityLaws.StandingDemand

/-! One selected job, from a permitted evaluation prefix to a fresh grant
and an attributed publication question. Neither the grant nor membership
asserts that any realization occurred. -/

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
  refine ⟨?_, ⟨result, Set.mem_singleton _, ?_⟩, output, lookup, ?_⟩
  · rw [served tick c proposed]
    exact granted.2.1
  · rw [← source]
    exact qualifies
  intro answer
  change (∃ job, saved.lookup w.invocation w.name = some (result.source, job) ∧ _) ↔ _
  simp only [lookup, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left',
    directResults, Set.mem_inter_iff, Set.mem_ofPred_eq]

end Hydra.JobsetFlow
