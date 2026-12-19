module

public import HydraPlacementLaws.Admission.Dispatch
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraEvaluationLaws.Execution.CausalAdmission
import Mathlib.Order.Filter.Finite

/-! Polling several watched dispatches on one serialized authority.
The decisions can occur on different turns and leave the holds charged. -/

namespace Hydra.CausalAdmission

open Cslib Completion Filter GrantAuthorization

/-- A decision for another generation preserves the whole watched grant,
including its original proposal and reservation context. -/
public theorem other_decision_live {R : Type} {ctx : Context R} {c d : Candidate} {s after : Scope R}
    {policy : Work → Outcome → Bool} {outcome : Outcome} {reply : Authorized.ResolveResult}
    (separate : c.key ≠ d.key) (live : Live ctx c.call 0 s)
    (decision : decideJob policy s d outcome = some (reply, after)) :
    Live ctx c.call 0 after := by
  unfold decideJob at decision
  split at decision <;> try contradiction
  cases decision
  have different : (s.completion.authority.resolve d.key 0 outcome).2 c.key =
      s.completion.authority c.key := by
    unfold Authorized.State.resolve
    split <;> first | rfl | split <;> simp [separate]
  obtain ⟨record, current, same, held⟩ := live
  refine ⟨?_, ?_, same, held⟩
  · simp only [GrantRecovery.State.resolve]
    split <;> first | exact record | split <;> exact record
  · simp only [GrantRecovery.State.resolve]
    split <;> first | exact current | split <;> try exact current
    simpa only [GrantRecovery.State.pendingDispatch, Candidate.call, Prod.map, id_eq,
      different, GrantRecovery.State.currentRecord] using current

/-- Every member of a fixed finite roster eventually has a past commit.
The cut need not be a simultaneous observation of the terminal entries.
No agreement on service turns or bound on the waiting time is required. -/
public theorem FramedPolls.finite_decisions {R : Type} {run : ωSequence (Scope R)}
    {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
    {ctx : Context R} {roster : Set Candidate} (finite : roster.Finite)
    (calls : Candidate → ωSequence Bool)
    (initial : ∀ c ∈ roster, Live ctx c.call 0 (run 0))
    (steps : ∀ c ∈ roster, FramedPolls accept c run (calls c) report)
    (fair : ∀ c ∈ roster, Continuing accept c run (calls c) report) :
    ∀ᶠ n in atTop, ∀ c ∈ roster, ∃ t < n, ∃ o,
      calls c t = true ∧ report t c = some o ∧ accept c.work o = true ∧
      Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) (calls c t) (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).completion.authority c.key = .terminal 0 o ∧
      (run (t+1)).reservation = (run t).reservation := by
  apply (eventually_all_finite finite).mpr
  intro c member
  have poll := steps c member
  have live := initial c member
  obtain ⟨t, o, committed⟩ := poll.decision live (poll.joint live (fair c member))
  exact (eventually_gt_atTop t).mono fun _ lt => ⟨t, lt, o, committed⟩

end Hydra.CausalAdmission
