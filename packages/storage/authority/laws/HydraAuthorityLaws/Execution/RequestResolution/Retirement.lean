module

public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.RequestResolution

/-! Settlement accounts for an occurrence that can no longer work. The
request's evidence policy separately decides whether to propose an outcome. -/

namespace Hydra.RequestResolution.Request

open Completion

variable {Context Principal Intent Claimant Provenance Time Reference Failure OperationId Descriptor : Type*}
  [Preorder Time] [DecidableEq Claimant] [DecidableEq Reference]

variable (request : Request Principal Intent Time)
  (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
  (report : Attempt Claimant Provenance Time) (observation : WorkerObservation Reference Failure)
  (execution : ExecutionAuthority.State Context) (retiring : ExecutionAuthority.Attempt)
  (history : { h : Evidenced.State OperationId Claimant Descriptor Reference //
    execution.authority = h.authority.authority })

/-- Retire the named occurrence after confirmed quiescence. Only its own
report can then propose a decision. An abstention preserves the completion
history, including the pending assignment stamp. -/
public noncomputable def settleJoined :
    ExecutionAuthority.State Context ×
      (Option Authorized.ResolveResult × Evidenced.State OperationId Claimant Descriptor Reference) :=
  if retiring ∈ execution.reservation.held ∧ execution.phase retiring = .quiescent then
    let decided := if (report.key, report.assignment) = retiring then
      request.resolve policy report observation history.val
      else (none, history.val)
    ({ execution.advance retiring .settle with authority := decided.2.authority.authority }, decided)
  else (execution, none, history.val)

local notation "settlement" => request.settleJoined policy report observation execution retiring history

/-- The two returned views continue to agree on assignment authority. -/
public theorem settleJoined_authority :
    settlement.1.authority = settlement.2.2.authority.authority := by
  classical
  unfold settleJoined
  split
  · rfl
  · exact history.property

/-- A report cannot provide the missing physical precondition for release. -/
public theorem settleJoined_without_quiescence (running : execution.phase retiring ≠ .quiescent) :
    settlement = (execution, none, history.val) := by
  simp [settleJoined, running]

/-- On a charged quiescent occurrence, the released set and retired phase
are identical for every policy and payload. -/
public theorem settleJoined_retires
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent) :
    settlement.1.reservation.held = execution.reservation.held.erase retiring ∧
      settlement.1.phase retiring = .settled := by
  simp [settleJoined, held, quiet, ExecutionAuthority.State.advance, WorkerExecution.Phase.advance]

/-- Abstention or a crossed occurrence preserves the full logical history.
Physical retirement still releases the independently confirmed attempt. -/
public theorem settleJoined_abstains
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (noProposal : (report.key, report.assignment) ≠ retiring ∨
      request.propose policy report observation = none) :
    settlement = (execution.advance retiring .settle, none, history.val) := by
  classical
  have authority := history.property
  rcases noProposal with crossed | abstains
  · simp [settleJoined, held, quiet, crossed, ExecutionAuthority.State.advance, authority]
  · simp [settleJoined, held, quiet, Request.resolve, abstains,
      ExecutionAuthority.State.advance, authority]

/-- The same quiescent retirement can include a terminal decision. Its
exact evidence is visible only after the claimant and assignment guard commits. -/
public theorem settleJoined_commits
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (same : (report.key, report.assignment) = retiring)
    (admitted : request.admits policy report observation) {decision : Evidenced.Decision Reference}
    (proposal : observation.proposal = some decision)
    (commits : (history.val.authority.resolve report.key report.claimant report.assignment
      decision.status).1 = .committed) :
    settlement.2.1 = some .committed ∧ settlement.2.2.read request.key = .terminal decision := by
  simpa [settleJoined, held, quiet, same] using
    request.resolve_committed policy report observation decision history.val admitted proposal commits

private theorem resolveSteps
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (state : ExecutionAuthority.State Context)
    (before : Evidenced.State OperationId Claimant Descriptor Reference)
    (agree : state.authority = before.authority.authority)
    (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment)
    (decision : Evidenced.Decision Reference) :
    Relation.ReflTransGen (ExecutionAuthority.Step placement) state
      { state with authority := (before.resolve key claimant assignment decision).2.authority.authority } := by
  have unchanged : { state with authority := before.authority.authority } = state := by
    rw [← agree]
  rw [Evidenced.State.resolve_forget]
  unfold GrantRecovery.State.resolve
  split
  · rw [unchanged]
  · split
    · simp only [Prod.map, ← agree]
      exact .single (.resolve state (key, assignment) decision.status)
    · rw [unchanged]

/-- The combined operation projects to a legal execution trace. Its
decision transition projects the evidenced guard, including refusals. -/
public theorem settleJoined_steps
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource) :
    Relation.ReflTransGen (ExecutionAuthority.Step placement) execution settlement.1 := by
  classical
  unfold settleJoined
  split
  · rename_i ready
    let retired := execution.advance retiring .settle
    have retire : Relation.ReflTransGen (ExecutionAuthority.Step placement) execution retired :=
      .single (.worker execution retiring .settle ready.1 trivial)
    refine retire.trans ?_
    have agree : retired.authority = history.val.authority.authority := history.property
    have stutter : Relation.ReflTransGen (ExecutionAuthority.Step placement) retired
        { retired with authority := history.val.authority.authority } := by
      rw [← agree]
    dsimp only
    split
    · unfold Request.resolve
      split
      · exact stutter
      · apply resolveSteps placement retired history.val agree
    · exact stutter
  · exact .refl

variable [DecidableEq OperationId] [DecidableEq Descriptor]

/-- Retirement with no terminal proposal leaves the prior stamp available
for comparison. After admissible placement, the fresh operation's receipt
records the same successor stamp as the execution history. -/
public theorem settleJoined_grants_successor
    {Owner Worker Work Resource : Type*}
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (held : retiring ∈ execution.reservation.held) (quiet : execution.phase retiring = .quiescent)
    (noProposal : (report.key, report.assignment) ≠ retiring ∨
      request.propose policy report observation = none)
    (pending : execution.authority retiring.1 = .pending (some retiring.2))
    (operation : OperationId) (next : GrantRecovery.Request Claimant Descriptor)
    (expected : next.expected = some retiring.2)
    (fresh : history.val.authority.records (retiring.1, operation) = none)
    (eligible : ExecutionAuthority.Admissible placement (execution.advance retiring .settle)
      (retiring.1, retiring.2.succ)) :
    let successor := (retiring.1, retiring.2.succ)
    let physical := settlement.1.install successor next.expected
    let logical := settlement.2.2.grant retiring.1 operation next
    ExecutionAuthority.Step placement settlement.1 physical ∧
      (logical.1, logical.2.authority.authority) =
        (.recorded (.granted successor.2), physical.authority) ∧
      retiring ∉ physical.reservation.held ∧ successor ∈ physical.reservation.held ∧
      physical.phase retiring = .settled := by
  rw [settleJoined_abstains _ _ _ _ _ _ _ held quiet noProposal]
  dsimp only
  have assigned := (execution.authority.assign_successor retiring.1 retiring.2 pending).1
  have sound := history.val.authority.fresh_grant_refines retiring.1 operation next fresh
  have different : retiring ≠ (retiring.1, retiring.2.succ) :=
    fun same => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Prod.snd same)
  have authority : (execution.advance retiring .settle).authority = execution.authority := by
    simp [ExecutionAuthority.State.advance]
  refine ⟨.grant _ _ _ (by simpa [expected, authority] using assigned) eligible, ?_, ?_, ?_, ?_⟩
  · simpa [Evidenced.State.grant, ExecutionAuthority.State.install, authority, ← history.property,
      expected, assigned] using sound
  · simp [ExecutionAuthority.State.install, ExecutionAuthority.State.advance,
      quiet, WorkerExecution.Phase.advance, different]
  · simp [ExecutionAuthority.State.install]
  · simp [ExecutionAuthority.State.install, ExecutionAuthority.State.advance,
      quiet, WorkerExecution.Phase.advance, different]

/-- One diagnostic is definitive for a one-shot policy with original
provenance, and retryable for another policy. With joined work both policies
retire the same occurrence. Missing provenance leaves completion pending.
Reporting the same diagnostic during active work keeps the hold charged. -/
public theorem same_exit_changes_outcome :
    let key : Key := ⟨5, 0⟩
    let retiring : ExecutionAuthority.Attempt := (key, 0)
    let request : Request Unit Unit Nat := ⟨key, (), (), none, none⟩
    let report : Attempt Unit Bool Nat := ⟨key, (), 0, true, 0, none⟩
    let observation : WorkerObservation Unit Nat := .failure 1
    let oneShot : Policy Unit Unit Unit Bool Nat Unit Nat :=
      ⟨fun _ _ _ => False, fun _ attempt _ => attempt.provenance = true⟩
    let retrying := { oneShot with establishesFailure := fun _ _ _ => False }
    let empty : Evidenced.State Nat Unit Unit Unit := .empty
    let pending := empty.reserve key
    let history := (pending.grant key 0 ⟨(), none, ()⟩).2
    let held : ExecutionAuthority.State Unit :=
      ⟨⟨{retiring}, ()⟩, history.authority.authority,
        Function.update (fun _ => .settled) retiring .held⟩
    let active := (held.advance retiring .begin).advance retiring .start
    let joined := active.advance retiring .confirmQuiescence
    let activeHistory := (⟨history, by
      simp [active, held, ExecutionAuthority.State.advance]⟩ :
        {h // active.authority = h.authority.authority})
    let joinedHistory := (⟨history, by
      simp [joined, active, held, ExecutionAuthority.State.advance]⟩ :
        {h // joined.authority = h.authority.authority})
    let once := request.settleJoined oneShot report observation joined retiring joinedHistory
    let retry := request.settleJoined retrying report observation joined retiring joinedHistory
    let unknown := request.settleJoined oneShot { report with provenance := false } observation
      joined retiring joinedHistory
    let early := request.settleJoined oneShot report observation active retiring activeHistory
    once.2.1 = some .committed ∧ once.2.2.read key = .terminal .failed ∧
      once.1.reservation = retry.1.reservation ∧ once.1.phase = retry.1.phase ∧
      retry.2 = (none, history) ∧ retry.2.2.read key = .pending ∧ retry.1.reservation.held = ∅ ∧
      unknown = retry ∧ early = (active, none, history) ∧ retiring ∈ early.1.reservation.held := by
  intro key retiring request report observation oneShot retrying empty pending history held active
    joined activeHistory joinedHistory once retry unknown early
  have confirmed : joined.phase retiring = .quiescent := by
    simp [joined, active, held, ExecutionAuthority.State.advance,
      WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  have charged : retiring ∈ joined.reservation.held := by
    simp [joined, active, held, ExecutionAuthority.State.advance,
      WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  have running : active.phase retiring = .active := by
    simp [active, held, ExecutionAuthority.State.advance,
      WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  have live : retiring ∈ active.reservation.held := by
    simp [active, held, ExecutionAuthority.State.advance,
      WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  have finished :=
    settleJoined_commits request oneShot report observation joined retiring joinedHistory
      charged confirmed rfl (by simp [admits, report, request, oneShot, observation]) (decision := .failed) rfl rfl
  have retried : retry = (joined.advance retiring .settle, none, history) :=
    settleJoined_abstains _ _ _ _ _ _ _ charged confirmed (.inr (by
      simp [propose, admits, request, report, observation, retrying]))
  have lacking : unknown = (joined.advance retiring .settle, none, history) :=
    settleJoined_abstains _ _ _ _ _ _ _ charged confirmed (.inr (by
      simp [propose, admits, request, report, observation, oneShot]))
  have tooSoon : early = (active, none, history) :=
    settleJoined_without_quiescence _ _ _ _ _ _ _ (by simp [running])
  have noneHeld : (joined.advance retiring .settle).reservation.held = ∅ := by
    simp [joined, active, held, ExecutionAuthority.State.advance,
      WorkerExecution.Phase.advance, WorkerExecution.Phase.start]
  refine ⟨finished.1, finished.2, ?_, ?_, ?_, ?_, ?_, lacking.trans retried.symm, tooSoon, ?_⟩
  · simp [once, retried, settleJoined, charged, confirmed]
  · simp [once, retried, settleJoined, charged, confirmed]
  · rw [retried]
  · rw [retried]
    rfl
  · simpa only [retried] using noneHeld
  · simpa only [tooSoon] using live

end Hydra.RequestResolution.Request
