module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraAuthorityLaws.Execution.RequestResolution.Retirement
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraEvaluationApi.ExecutionEvidence
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.Terminal
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution.Retirement
public import HydraFoundationProof.WP

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Completion Hydra.Evaluator Hydra.RequestResolution
open Hydra.WP
local notation "Token" => World

private theorem checkedReceipt {id : JournalAuthority.Id} {route : Protected ε id}
    {store : ResourceReservation.Store} {call : GrantCall} {assignment : Authorized.Assignment}
    {work : Descriptor} {s u : Token} (same : work.authority = id.val)
    (decoded : interpret call.request.descriptor = .ok work) (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u) :
    checkedUsing interpret store.authority (.bound route) call s =
      .ok (.ok ⟨work, .bound route same, assignment⟩) u := by
  unfold checkedUsing; simp only [decoded]
  refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨work, s, EIO.pure_eq _ s, ?_⟩
  simp only [Endpoint.check, Endpoint.claimant, same, ↓reduceDIte, claimant, beq_self_eq_true, ↓reduceIte]
  exact Hydra.WP.ExceptT.bind_ok_iff.mpr
    ⟨some (.recorded (.granted assignment)), u, Hydra.WP.ExceptT.lift_ok_iff.mpr receipt, EIO.pure_eq _ u⟩

private theorem afterObserved {id : JournalAuthority.Id} {route : Protected ε id}
    {decode : ExecutionDecoder} {store : ResourceReservation.Store} {q : Seal → IO Bool}
    {call : GrantCall} {assignment : Authorized.Assignment} {work : Descriptor}
    {classify : Option (FailurePolicy call assignment)} {s u v : Token} {n code diagnostic join}
    (same : work.authority = id.val) (decoded : interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (observed : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩)) v) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩
    settleSupersededWithPolicy decode store (.bound route) call assignment q false classify s =
      (match classify with
      | some f => (do
        unless ← q evidence do return .awaitingQuiescence evidence
        let .definitive ← f ⟨⟨evidence, code, diagnostic, rfl⟩, rfl, rfl⟩ | return .withheldDecision evidence
        return ← settleSeal (executionAdapter decode).proposal store.authority evidence (fun _ => pure true)
        : ExceptT (Error ε) IO Settlement)
      | none => ExceptT.lift (settleSeal (executionAdapter decode).proposal store.authority evidence q)).run v := by
  unfold settleSupersededWithPolicy
  rw [ExceptT.run_bind]; erw [EIO.bind_of_ok _ (checkedReceipt same decoded claimant receipt)]
  dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
  rw [ExceptT.run_bind, ExceptT.run_lift, map_eq_pure_bind, bind_assoc]; erw [EIO.bind_of_ok _ observed]
  simp only [pure_bind, ite_eq_right (show ¬(.commandFailed code diagnostic : IetsJournal.TerminalOutcome) ==
    Prelaunch.outcome by intro h; cases h)]
  cases classify with
  | none => rfl
  | some f => simp only [and_self, ↓reduceDIte]; rfl

/-- Reobserve one original command failure under its attributable grant. -/
public theorem one_shot_command_failure {id : JournalAuthority.Id} {route : Protected ε id}
    {decode : ExecutionDecoder} {store : ResourceReservation.Store} {q : Seal → IO Bool}
    {call : GrantCall} {assignment : Authorized.Assignment} {work : Descriptor}
    {s u v w : Token} {n code diagnostic join quiet} (same : work.authority = id.val)
    (decoded : interpret call.request.descriptor = .ok work) (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (observed : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩)) v)
    (quiescent : q ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩ v = .ok quiet w) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩
    settleSuperseded decode store (.bound route) call assignment q false s =
      if quiet then
        (do
          let decision ← store.authority.resolve call.key call.request.claimant assignment .failed
          let released ← store.authority.release call.key assignment
          return .ok (.settled evidence decision released) : IO (Except (Error ε) Settlement)) w
      else .ok (.ok (.awaitingQuiescence evidence)) w := by
  intro evidence
  rw [settleSuperseded, afterObserved (classify := none) same decoded claimant receipt observed]
  erw [ExceptT.run_lift]; rw [map_eq_pure_bind]; unfold settleSeal
  erw [bind_assoc, EIO.bind_of_ok _ quiescent]
  cases quiet
  · simp [EIO.pure_eq, evidence]
  · simp only [↓reduceIte, bind_assoc, pure_bind]; dsimp only [executionAdapter]

/-- Classify the exact confirmed failure after the quiescence observation. -/
public theorem retained_command_failure {id : JournalAuthority.Id} {route : Protected ε id}
    {decode : ExecutionDecoder} {store : ResourceReservation.Store} {q : Seal → IO Bool}
    {call : GrantCall} {assignment : Authorized.Assignment} {work : Descriptor}
    {classify : FailurePolicy call assignment} {s u v w t : Token} {n code diagnostic join ruling}
    (same : work.authority = id.val) (decoded : interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (observed : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩)) v)
    (quiescent : q ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩ v = .ok true w)
    (classified : let observation : Seal := ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩
      classify ⟨⟨observation, code, diagnostic, rfl⟩, rfl, rfl⟩ w = .ok ruling t) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, .commandFailed code diagnostic⟩, join⟩
    settleSupersededWithPolicy decode store (.bound route) call assignment q false (some classify) s =
      match ruling with
      | .abstain => .ok (.ok (.withheldDecision evidence)) t
      | .definitive => (do
          let decision ← store.authority.resolve call.key call.request.claimant assignment .failed
          let released ← store.authority.release call.key assignment
          return .ok (.settled evidence decision released) : IO (Except (Error ε) Settlement)) t := by
  intro evidence
  rw [afterObserved (classify := some classify) same decoded claimant receipt observed]
  rw [ExceptT.run_bind]; erw [ExceptT.run_lift]; rw [map_eq_pure_bind, bind_assoc]
  erw [EIO.bind_of_ok _ quiescent]; simp only [pure_bind, ↓reduceIte]
  rw [ExceptT.run_bind]; erw [ExceptT.run_lift]; rw [map_eq_pure_bind, bind_assoc]
  erw [EIO.bind_of_ok _ classified]; simp only [pure_bind]
  cases ruling with
  | abstain => exact EIO.pure_eq _ t
  | definitive =>
    erw [ExceptT.run_lift]; rw [map_eq_pure_bind]; unfold settleSeal; dsimp only
    erw [bind_assoc, EIO.bind_of_ok _ (EIO.pure_eq true t)]
    simp only [↓reduceIte, bind_assoc, pure_bind]; dsimp only [executionAdapter]

/-- The terminal kind addressed by the ordinary one-shot failure rule. -/
public abbrev CommandFailure := RemoteEvaluationWork.CommandFailure

/-- Form a policy report from the whole original seal and separately supplied
input and execution times. Receipt recovery alone does not establish either. -/
@[expose] public def CommandFailure.report (failure : CommandFailure) (input : Time)
    (started : Option Time) : Attempt UInt64 Seal Time :=
  let evidence := failure.val
  ⟨evidence.call.key, evidence.call.request.claimant, evidence.assignment, evidence, input, started⟩

/-- A one-shot failure proposal agrees with the accepted request precisely
when the generation and definitive failure rule both match. A scalar worker
outcome does not settle acceptance under another request or a retry policy. -/
public theorem one_shot_proposal_iff {Principal Demand Time Reference : Type} [Preorder Time]
    (failure : CommandFailure) (input : Time) (started : Option Time)
    (request : Request Principal Demand Time)
    (policy : Policy Principal Demand UInt64 Seal Time Reference Seal) :
    request.propose policy (failure.report input started) (.failure failure.val) = some .failed ↔
      request.key = failure.val.call.key ∧ policy.establishesFailure request
        (failure.report input started) failure.val := by
  rw [Request.propose_eq_some_iff]
  simp [Request.admits, CommandFailure.report, WorkerObservation.proposal, eq_comm]

/-- At a faithfully modeled cut, an accepted failure retires exactly this
hold and projects to the same scalar decision transition as the installed
call. Quiescence and provider continuity are supplied independently. -/
public theorem one_shot_retires {Context Principal Demand Time Reference : Type}
    [Preorder Time] [DecidableEq Reference] (failure : CommandFailure) (input : Time) (started : Option Time)
    (request : Request Principal Demand Time)
    (policy : Policy Principal Demand UInt64 Seal Time Reference Seal)
    (execution : Hydra.ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference //
      execution.authority = h.authority.authority })
    (accepted : request.key = failure.val.call.key ∧ policy.establishesFailure request
      (failure.report input started) failure.val)
    (held : (failure.val.call.key, failure.val.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (failure.val.call.key, failure.val.assignment) = .quiescent) :
    let evidence := failure.val
    let retired := (evidence.call.key, evidence.assignment)
    let step := request.settleJoined policy (failure.report input started)
      (.failure evidence) execution retired history
    step.1.reservation.held = execution.reservation.held.erase retired ∧
      step.1.phase retired = .settled ∧
      step.2.2.authority = (history.val.authority.resolve evidence.call.key
        evidence.call.request.claimant evidence.assignment .failed).2 := by
  intro evidence retired step
  have proposal : request.propose policy (failure.report input started) (.failure evidence) = some .failed :=
    (one_shot_proposal_iff failure input started request policy).mpr accepted
  have physical := Request.settleJoined_retires request policy (failure.report input started)
    (.failure evidence) execution retired history held quiet
  refine ⟨physical.1, physical.2, ?_⟩
  have matching : ((failure.report input started).key, (failure.report input started).assignment) = retired := rfl
  dsimp only [step]
  simp only [Request.settleJoined, show retired ∈ execution.reservation.held from held,
    show execution.phase retired = .quiescent from quiet, and_self, ite_true, matching, Request.resolve, proposal]
  exact Evidenced.State.resolve_forget history.val evidence.call.key evidence.call.request.claimant
    evidence.assignment .failed

/-- On a live exact grant, the default failed proposal can change the
decision where a retry policy would leave the full history intact. The
same physical retirement remains valid under the retry policy. -/
public theorem retry_disagrees {Context Principal Demand Time Reference : Type}
    [Preorder Time] [DecidableEq Reference] (failure : CommandFailure) (input : Time) (started : Option Time)
    (request : Request Principal Demand Time)
    (retry : Policy Principal Demand UInt64 Seal Time Reference Seal)
    (execution : Hydra.ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference //
      execution.authority = h.authority.authority })
    (declined : ¬retry.establishesFailure request (failure.report input started) failure.val)
    (held : (failure.val.call.key, failure.val.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (failure.val.call.key, failure.val.assignment) = .quiescent)
    (guarded : (history.val.authority.resolve failure.val.call.key failure.val.call.request.claimant
      failure.val.assignment .failed).1 = .committed) :
    let retired := (failure.val.call.key, failure.val.assignment)
    (history.val.resolve failure.val.call.key failure.val.call.request.claimant
      failure.val.assignment .failed).2.read failure.val.call.key = .terminal .failed ∧
    request.settleJoined retry (failure.report input started) (.failure failure.val) execution retired history =
      (execution.advance retired .settle, none, history.val) := by
  refine ⟨(Evidenced.State.resolve_committed history.val failure.val.call.key failure.val.call.request.claimant
    failure.val.assignment .failed guarded).2, ?_⟩
  apply Request.settleJoined_abstains _ _ _ _ _ _ _ held quiet
  exact .inr (by simp [Request.propose, Request.admits, declined])

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
