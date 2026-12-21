module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraAuthorityLaws.Execution.RequestResolution.Retirement
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluation.ManagedIets.Descriptor
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
public import HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraFoundationProof.WP
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution.Retirement
import all HydraEvaluation.IetsInventoryProfile
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluationApi.ExecutionEvidence
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.Terminal
import all HydraEvaluationSession.Protocol.EvaluationPrelaunch
import all HydraNixApi.ExecutionPolicy
import all HydraRegistry.EvaluationWork
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-! Observe the scheduler settling a managed command after the protected
Start call, including one-shot failure rules and supersession retirement.
Sampling and logical termination do not discharge a hold. -/

namespace Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
open Hydra.WP
local notation "Token" => World
variable {e : Type} {id : JournalAuthority.Id} {route : Protected e id}
  {call : GrantCall} {work : Descriptor} {store : Hydra.Completion.ReservedStore} {s t : Token}

/-- The submitted work is indexed by the same identity as the protected reply.
The receipt lookup and dispatch check are successive observations. -/
@[expose] public def Sent (store : Hydra.Completion.ReservedStore) (route : Protected e id) (call : GrantCall)
    (work : Descriptor) (assignment : Assignment)
    (answer : Except e (JournalAuthority.Receipt id Profiles.Admission)) (s t : Token) : Prop :=
  work.authority = id.val ∧ call.request.claimant = route.claimant ∧
  ∃ u v, store.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u ∧
    store.dispatch call.key u =
      .ok (some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩) v ∧
    route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation v = .ok answer t

private theorem beginUsing_sent {interpret : DescriptorInterpreter} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : beginUsing interpret store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧ answer.map JournalAuthority.Receipt.value = result := by
  unfold beginUsing at ran; dsimp only [Except.mapError] at ran
  set_option experimental.vcgen true in
  by_cases auth : work.authority = id.val <;> by_cases claim : call.request.claimant = route.claimant
  · cases result with
    | ok val =>
      apply Triple.of_ExceptT_ok (x := _) ran
      unfold checkedUsing Checked.start; simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; simp_all; apply Triple.of_ExceptT_ok (α := (w : Descriptor) × Checked e w × Assignment) ‹_›
      vcgen; simp_all; cases (‹_› : (⟨work, _⟩ : (w : Descriptor) × Checked e w × Assignment) = _)
      apply Triple.of_ok (α := Except (Error e) Profiles.Admission) ‹_›; vcgen; simp_all [Sent]
      cases ‹Completion.GrantRecovery.Dispatch UInt64 UInt64 String›
      cases ‹Except e (JournalAuthority.Receipt id Profiles.Admission)› <;> simp_all [Except.map]
    | error err =>
      apply Triple.of_ExceptT_error (x := _) ran
      unfold checkedUsing Checked.start; simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; all_goals simp_all
      · apply Triple.of_ExceptT_ok (α := (w : Descriptor) × Checked e w × Assignment) ‹_›
        vcgen; simp_all; cases (‹_› : (⟨work, _⟩ : (w : Descriptor) × Checked e w × Assignment) = _)
        apply Triple.of_ok (α := Except (Error e) Profiles.Admission) ‹_›; vcgen; simp_all [Sent]
        cases ‹Completion.GrantRecovery.Dispatch UInt64 UInt64 String›
        cases ‹Except e (JournalAuthority.Receipt id Profiles.Admission)› <;> simp_all [Except.map]
      · apply Triple.of_ExceptT_error (α := (w : Descriptor) × Checked e w × Assignment) ‹_›; vcgen; simp_all
  all_goals
    set_option experimental.vcgen true in
    cases result with
    | ok val =>
      apply Triple.of_ExceptT_ok (x := _) ran
      unfold checkedUsing Checked.start; simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; simp_all [EIO.pure_ok_iff]
    | error err =>
      apply Triple.of_ExceptT_error (x := _) ran
      unfold checkedUsing Checked.start; simp only [decoded, Endpoint.check, Endpoint.claimant, Option.pure_def]
      vcgen; all_goals simp_all [EIO.pure_ok_iff]

/-- A direct protected Start follows an exact grant lookup and dispatch. -/
public theorem begin_sent {result : Except e Profiles.Admission}
    (decoded : Descriptor.decode call.request.descriptor = .ok work)
    (ran : begin store (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent store route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result :=
  beginUsing_sent decoded ran

namespace NamedCapacity

/-- The same observations on the named pool's underlying grant authority. -/
public abbrev Sent (pool : Store) (route : Protected e id) (call : GrantCall)
    (work : Descriptor) (assignment : Assignment)
    (answer : Except e (JournalAuthority.Receipt id Profiles.Admission)) (s t : Token) :=
  RemoteEvaluationWork.Sent pool.authority route call work assignment answer s t

/-- Named capacity interprets the charged wrapper before checking dispatch. -/
public theorem begin_sent {pool : Store} {result : Except e Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin pool (.bound route) call s = .ok (result.mapError Error.start) t) :
    ∃ n answer, Sent pool route call work n answer s t ∧
      answer.map JournalAuthority.Receipt.value = result :=
  beginUsing_sent decoded ran

private theorem checkedReceipt {ε : Type} {id : JournalAuthority.Id} {route : Protected ε id}
    {store : Store} {call : GrantCall} {assignment : Assignment} {work : Descriptor} {s u : Token}
    (same : work.authority = id.val) (decoded : interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u) :
    checkedUsing interpret store.authority (.bound route) call s =
      .ok (.ok ⟨work, .bound route same, assignment⟩) u := by
  unfold checkedUsing; simp only [decoded]
  refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨work, s, EIO.pure_eq _ s, ?_⟩
  simp only [Endpoint.check, Endpoint.claimant, same, ↓reduceDIte, claimant, beq_self_eq_true, ↓reduceIte]
  exact Hydra.WP.ExceptT.bind_ok_iff.mpr
    ⟨some (.recorded (.granted assignment)), u, Hydra.WP.ExceptT.lift_ok_iff.mpr receipt, EIO.pure_eq _ u⟩

private theorem settleSeal_of_ok {ε : Type} {decode : ExecutionDecoder} {store : Store}
    {q : Seal → IO Bool} {evidence : Seal} {v w : Token} {quiet : Bool}
    (quiescent : q evidence v = .ok quiet w) :
    (ExceptT.lift (settleSeal (executionAdapter decode).proposal store.authority evidence q)
      : ExceptT (Error ε) IO Settlement).run v =
      (if quiet then (do
        let decision ← store.authority.resolve evidence.call.key evidence.call.request.claimant
          evidence.assignment ((executionAdapter decode).proposal evidence.terminal.outcome)
        let released ← store.authority.release evidence.call.key evidence.assignment
        return .ok (.settled evidence decision released) : IO (Except (Error ε) Settlement))
      else .ok (.ok (.awaitingQuiescence evidence))) w := by
  erw [ExceptT.run_lift]; rw [map_eq_pure_bind]; unfold settleSeal; erw [bind_assoc, EIO.bind_of_ok _ quiescent]
  cases quiet <;> simp [EIO.pure_eq]

private theorem settle_after_observe {ε : Type} {id : JournalAuthority.Id} {route : Protected ε id}
    {decode : ExecutionDecoder} {store : Store} {q : Seal → IO Bool} {call : GrantCall}
    {assignment : Assignment} {work : Descriptor} {classify : Option (FailurePolicy call assignment)}
    {fence : Bool} {s u v : Token} {n outcome join}
    (same : work.authority = id.val) (decoded : interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (observed : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, outcome⟩, join⟩)) v)
    (notPrelaunch : ¬(outcome == Prelaunch.outcome) = true) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, outcome⟩, join⟩
    settleSupersededWithPolicy decode store (.bound route) call assignment q fence classify s =
      (match classify with
      | some f => match h : outcome with
        | .commandFailed code diagnostic => (do
          unless ← q evidence do return .awaitingQuiescence evidence
          let .definitive ← f ⟨⟨evidence, code, diagnostic, h⟩, rfl, rfl⟩ | return .withheldDecision evidence
          return ← settleSeal (executionAdapter decode).proposal store.authority evidence (fun _ => pure true)
          : ExceptT (Error ε) IO Settlement)
        | _ => ExceptT.lift (settleSeal (executionAdapter decode).proposal store.authority evidence q)
      | none => ExceptT.lift (settleSeal (executionAdapter decode).proposal store.authority evidence q)).run v := by
  unfold settleSupersededWithPolicy
  rw [ExceptT.run_bind]; erw [EIO.bind_of_ok _ (checkedReceipt same decoded claimant receipt)]
  dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
  rw [ExceptT.run_bind, ExceptT.run_lift, map_eq_pure_bind, bind_assoc]; erw [EIO.bind_of_ok _ observed]
  simp only [pure_bind, ite_eq_right notPrelaunch]
  cases classify with
  | none => rfl
  | some f => cases outcome with
    | commandFailed _ _ => simp only [and_self, ↓reduceDIte]; rfl
    | completed | prelaunchRejected _ => rfl

section OneShotPolicy
open Hydra.Completion Hydra.RequestResolution Std.WP

/-- Reobserve one original command failure under its attributable grant. -/
public theorem one_shot_command_failure {id : JournalAuthority.Id} {route : Protected ε id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {q : Seal → IO Bool} {call : GrantCall} {assignment : Authorized.Assignment}
    {work : Descriptor} {s u v w : Token} {n code diagnostic join quiet} (same : work.authority = id.val)
    (decoded : interpret call.request.descriptor = .ok work) (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s = .ok (some (.recorded (.granted assignment))) u)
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
  rw [settleSuperseded, settle_after_observe (classify := none) same decoded claimant receipt observed
    (fun h => nomatch h), settleSeal_of_ok quiescent]
  cases quiet <;> simp [evidence, executionAdapter]

/-- Classify the exact confirmed failure after the quiescence observation. -/
public theorem retained_command_failure {id : JournalAuthority.Id} {route : Protected ε id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {q : Seal → IO Bool} {call : GrantCall} {assignment : Authorized.Assignment}
    {work : Descriptor} {classify : FailurePolicy call assignment} {s u v w t : Token} {n code diagnostic join ruling}
    (same : work.authority = id.val) (decoded : interpret call.request.descriptor = .ok work)
    (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s = .ok (some (.recorded (.granted assignment))) u)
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
  rw [settle_after_observe (classify := some classify) same decoded claimant receipt observed (fun h => nomatch h),
    ExceptT.run_bind]; erw [ExceptT.run_lift]; rw [map_eq_pure_bind, bind_assoc]; erw [EIO.bind_of_ok _ quiescent]
  simp only [pure_bind, ↓reduceIte]; rw [ExceptT.run_bind]; erw [ExceptT.run_lift]
  rw [map_eq_pure_bind, bind_assoc]; erw [EIO.bind_of_ok _ classified]; simp only [pure_bind]
  cases ruling with
  | abstain => exact EIO.pure_eq _ t
  | definitive =>
    simpa [evidence, executionAdapter] using settleSeal_of_ok (ε := ε) (decode := decode)
      (store := store) (q := fun _ => pure true) (evidence := evidence) (EIO.pure_eq true t)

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
  rw [Request.propose_eq_some_iff]; simp [Request.admits, CommandFailure.report, WorkerObservation.proposal, eq_comm]

/-- At a faithfully modeled cut, an accepted failure retires exactly this
hold and projects to the same scalar decision transition as the installed
call. Quiescence and provider continuity are supplied independently. -/
public theorem one_shot_retires {Context Principal Demand Time Reference : Type} [Preorder Time] [DecidableEq Reference]
    (failure : CommandFailure) (input : Time) (started : Option Time) (request : Request Principal Demand Time)
    (policy : Policy Principal Demand UInt64 Seal Time Reference Seal) (execution : Hydra.ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference // execution.authority = h.authority.authority })
    (accepted : request.key = failure.val.call.key ∧ policy.establishesFailure request (failure.report input started) failure.val)
    (held : (failure.val.call.key, failure.val.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (failure.val.call.key, failure.val.assignment) = .quiescent) :
    let evidence := failure.val
    let retired := (evidence.call.key, evidence.assignment)
    let step := request.settleJoined policy (failure.report input started) (.failure evidence) execution retired history
    step.1.reservation.held = execution.reservation.held.erase retired ∧ step.1.phase retired = .settled ∧
      step.2.2.authority = (history.val.authority.resolve evidence.call.key evidence.call.request.claimant evidence.assignment .failed).2 := by
  intro evidence retired step
  have proposal : request.propose policy (failure.report input started) (.failure evidence) = some .failed :=
    (one_shot_proposal_iff failure input started request policy).mpr accepted
  have physical := Request.settleJoined_retires request policy (failure.report input started)
    (.failure evidence) execution retired history held quiet
  refine ⟨physical.1, physical.2, ?_⟩
  simp only [step, Request.settleJoined, show retired ∈ execution.reservation.held from held,
    show execution.phase retired = .quiescent from quiet, and_self, ite_true,
    show ((failure.report input started).key, (failure.report input started).assignment) = retired from rfl,
    Request.resolve, proposal]
  exact Evidenced.State.resolve_forget history.val evidence.call.key evidence.call.request.claimant
    evidence.assignment .failed

/-- On a live exact grant, the default failed proposal can change the
decision where a retry policy would leave the full history intact. The
same physical retirement remains valid under the retry policy. -/
public theorem retry_disagrees {Context Principal Demand Time Reference : Type} [Preorder Time] [DecidableEq Reference]
    (failure : CommandFailure) (input : Time) (started : Option Time) (request : Request Principal Demand Time)
    (retry : Policy Principal Demand UInt64 Seal Time Reference Seal) (execution : Hydra.ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference // execution.authority = h.authority.authority })
    (declined : ¬retry.establishesFailure request (failure.report input started) failure.val)
    (held : (failure.val.call.key, failure.val.assignment) ∈ execution.reservation.held)
    (quiet : execution.phase (failure.val.call.key, failure.val.assignment) = .quiescent)
    (guarded : (history.val.authority.resolve failure.val.call.key failure.val.call.request.claimant failure.val.assignment .failed).1 = .committed) :
    let retired := (failure.val.call.key, failure.val.assignment)
    (history.val.resolve failure.val.call.key failure.val.call.request.claimant failure.val.assignment .failed).2.read failure.val.call.key = .terminal .failed ∧
    request.settleJoined retry (failure.report input started) (.failure failure.val) execution retired history =
      (execution.advance retired .settle, none, history.val) :=
  ⟨(Evidenced.State.resolve_committed history.val failure.val.call.key failure.val.call.request.claimant
    failure.val.assignment .failed guarded).2, Request.settleJoined_abstains _ _ _ _ _ _ _ held quiet
    (.inr (by simp [Request.propose, Request.admits, declined]))⟩

end OneShotPolicy

open Hydra.WP Std.WP
variable {store : Store} {u v w : Token}
  {assignment : Assignment} {answer : Except e (JournalAuthority.Receipt id Profiles.Admission)}
  {profile : Lean.Json} {n : Nat} {outcome : IetsJournal.TerminalOutcome} {join : Option IetsJournal.ExecutionJoin}

private theorem observed (same : work.authority = id.val)
    (ordinary : IetsInventoryProfile.ofBinding work.profileBinding = .ok none) {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩) :
    observeSeal IetsInventoryProfile.executionDecoder (.bound route same) call assignment v =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, outcome⟩, join⟩)) w := by
  unfold observeSeal observeWith
  simp only [executionAdapter, IetsInventoryProfile.executionDecoder, ordinary, Checked.reader]
  have sealedPage : EvaluationWork.observe (IetsJournal.executionReader route.reader.reader)
      ⟨work.attempt, work.source⟩ v = .ok (.ok (.sealed ⟨⟨work.attempt, work.source⟩, n, outcome, join⟩)) w := by
    unfold EvaluationWork.observe; erw [EIO.bind_of_ok _ read]; simp [Except.map, marker, EIO.pure_eq]
  unfold IetsJournal.executionReader IetsJournal.readWith at sealedPage
  rw [ExceptT.run_bind]; erw [ExceptT.run_lift]
  rw [map_eq_pure_bind, bind_assoc, EIO.bind_of_ok _ sealedPage, pure_bind]; exact EIO.pure_eq _ w

private theorem managed (profileRead : Lean.Json.parse work.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason) (direct : Bool) :
    Seal.quiescent ⟨call, assignment, work, ⟨n, outcome⟩, join⟩ direct w = .ok join.isSome w := by
  have descEq : ∃ desc, Hydra.Config.decodeObj profile (Hydra.Config.optField · "bindingDescriptor") =
      .ok (some desc) ∧ ExecutionPolicy.requiresJoin (some desc) = .ok true := by
    unfold ManagedIets.enabled at policy; unfold ExecutionPolicy.requiresJoin at policy ⊢
    cases profile with
    | obj profObj =>
      simp only [Lean.Json.getObjVal?] at policy
      cases hDesc : profObj.get? "bindingDescriptor" with
      | none => simp [hDesc, Pure.pure, Except.pure, Except.toOption] at policy
      | some desc =>
        cases desc with
        | obj dObj =>
          refine ⟨.obj dObj, ?_, by simpa [hDesc, Pure.pure, Except.pure, Except.toOption] using policy⟩
          simp [Hydra.Config.decodeObj, Lean.Json.getObj?, Hydra.Config.optField, hDesc, Hydra.Config.Validate.ofExcept,
            Lean.fromJson?, Lean.FromJson.fromJson?, Lean.Option.fromJson?, Bind.bind, Except.bind, Pure.pure,
            Except.pure, Hydra.Config.Validate.mapErrors, Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept]
        | _ => simp [hDesc, Pure.pure, Except.pure, Except.toOption, Lean.Json.getObj?] at policy
    | _ => simp [Lean.Json.getObjVal?, Pure.pure, Except.pure, Except.toOption] at policy
  obtain ⟨desc, parsedDesc, enabledDesc⟩ := descEq
  unfold Seal.quiescent
  rw [profileRead, IO.ofExcept_ok_eq, pure_bind, parsedDesc, IO.ofExcept_ok_eq, pure_bind, enabledDesc]
  cases outcome with
  | prelaunchRejected reason => exact (command reason rfl).elim
  | _ => rw [IO.ofExcept_ok_eq, pure_bind]; exact EIO.pure_eq _ w

/-- A delayed or lost Start answer permits a new observation of the exact
receipt and an attributed first page. For an ordinary managed command,
even a trusted direct-success route must wait for the manager join.
With it, resolution precedes release of precisely the original hold. -/
public theorem Sent.command (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (ordinary : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (profileRead : Lean.Json.parse work.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v) {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason) (direct fence : Bool) :
    let evidence : Seal := ⟨call, assignment, work, ⟨n, outcome⟩, join⟩
    let proposal : Hydra.Completion.Outcome := match (generalizing := false) outcome with
      | .completed => .succeeded
      | .commandFailed .. | .prelaunchRejected .. => .failed
    settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route) call assignment (·.quiescent direct) fence u =
      if join.isSome then
        (do
          let decision ← store.authority.resolve call.key call.request.claimant assignment proposal
          let released ← store.authority.release call.key assignment
          return .ok (.settled evidence decision released) : IO (Except (Error e) Settlement)) w
      else .ok (.ok (.awaitingQuiescence evidence)) w := by
  intro evidence proposal
  have ne : ¬(outcome == Prelaunch.outcome) = true := by
    cases outcome <;> first | exact (command _ rfl).elim | decide | (intro h; cases h)
  rw [settleSuperseded, settle_after_observe (classify := none) sent.1 decoded sent.2.1 again
    (observed (call := call) (assignment := assignment) sent.1 ordinary read marker) ne,
    settleSeal_of_ok (managed (call := call) (assignment := assignment) (join := join) (n := n) profileRead policy command direct)]
  cases hjoin : join.isSome
  · simp [evidence]
  · simp only [↓reduceIte, evidence]; rfl

open Hydra.Protocol.EvaluationPrelaunch

private theorem reserved {result : IetsJournal.TerminalOutcome} (ok : result == Prelaunch.outcome) :
    result = Prelaunch.outcome := by
  cases result with
  | completed | commandFailed _ _ => contradiction
  | prelaunchRejected text =>
    change (text == "Evaluation cancelled before journal admission") = true at ok
    rw [beq_iff_eq] at ok; subst text; rfl

private theorem observed_origin {evidence : Seal} {proof : work.authority = id.val}
    (observed : observeSeal IetsInventoryProfile.executionDecoder (.bound route proof) call assignment v =
      .ok (.ok (some evidence)) w) :
    evidence.call = call ∧ evidence.assignment = assignment ∧ evidence.descriptor = work := by
  unfold observeSeal observeWith at observed
  cases decoder : (executionAdapter IetsInventoryProfile.executionDecoder).decoder work <;> rw [decoder] at observed
  case error => cases (EIO.pure_ok observed).1
  apply Triple.of_ExceptT_ok observed
  set_option experimental.vcgen true in vcgen
  all_goals simp_all
  all_goals (obtain rfl := ‹_ = evidence›; rfl)

/-- Prelaunch is indexed by the same profile, attempt and operation as
the original dispatch. The grant operation and producer token are distinct. -/
@[expose] public def retirement (work : Descriptor) : Prelaunch.Request :=
  ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩

/-- The prelaunch receipt is paired with a delivered response at the
protected authority, including a retry after disconnection. -/
public def PairedRetirement (route : Protected e id) (work : Descriptor)
    (history : Token → Token → History → History → Prop) : Prop :=
  ∀ s t receipt, route.prelaunch (retirement work) s = .ok (.ok receipt) t →
    ∃ initial final events, history s t initial final ∧ (network (retirement work)).MTr
      (initial, .ready) events (final, .answered receipt.value)

private theorem throw_absurd {ε ε' α β : Type} {err : ε} {k : α → ExceptT ε (EIO ε') β}
    {s t : Token} {res : β} (h : (throw err >>= k).run s = .ok (.ok res) t) : False := by
  obtain ⟨_, _, h₁, _⟩ := Hydra.WP.ExceptT.bind_ok h; cases (EIO.pure_ok h₁).1

/-- Release after absence or a previous cancellation marker requires the protected
prelaunch receipt, a new zero-report read, stale resolution, then release
of precisely the original charge. Every preserved history fences even a
delayed request carrying a different binding. -/
public theorem retired {decision evidence direct released}
    (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v)
    (probe : observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) call assignment v =
      .ok (.error (.journal .unknownAttempt)) w ∨
      ∃ prior, observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) call assignment v =
        .ok (.ok (some prior)) w ∧ prior.terminal.outcome = Prelaunch.outcome)
    {history : Token → Token → History → History → Prop} (paired : PairedRetirement route work history)
    (done : settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      call assignment (·.quiescent direct) true u = .ok (.ok (.settled evidence decision released)) z) :
    decision = .stale ∧
    ∃ winner successor a b c d receipt,
      store.winnerWhileHeld call.key ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ w =
        .ok (some winner) a ∧
      assignment < winner.assignment ∧ winner.operation ≠ call.operation ∧
      interpret winner.descriptor = .ok successor ∧
      ¬(successor.authority = work.authority ∧ successor.attempt = work.attempt) ∧
      route.prelaunch (retirement work) a = .ok (.ok receipt) b ∧
      (receipt.value = .created ∨ receipt.value = .replayed) ∧
      observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) call assignment b =
        .ok (.ok (some evidence)) c ∧
      evidence.call = call ∧ evidence.assignment = assignment ∧ evidence.descriptor = work ∧
      evidence.terminal.reportCount = 0 ∧ evidence.terminal.outcome = Prelaunch.outcome ∧
      evidence.joined = none ∧
      store.authority.resolve call.key call.request.claimant assignment .failed c = .ok .stale d ∧
      store.authority.release call.key assignment d = .ok released z ∧
      ∃ initial final events, history a b initial final ∧ (network (retirement work)).MTr
        (initial, .ready) events (final, .answered receipt.value) ∧
        ∀ recovered, Preserves final recovered →
        ∀ source, (Hydra.Evaluation.Prelaunch.begin (recovered work.attempt) source).1 ≠ .created := by
  unfold settleSuperseded settleSupersededWithPolicy at done
  obtain ⟨⟨desc, checked, rec⟩, v', hchk, done⟩ := Hydra.WP.ExceptT.bind_ok done
  dsimp only [ExceptT.run_mk] at hchk; cases (checkedReceipt sent.1 decoded sent.2.1 again).symm.trans hchk
  dsimp only at done; simp only [beq_self_eq_true, ↓reduceIte] at done
  obtain ⟨obsRes, w', hobs, done⟩ := Hydra.WP.ExceptT.bind_ok done
  have hobs' := Hydra.WP.ExceptT.lift_ok_iff.mp hobs
  rcases probe with absent | ⟨prior, read, cancelled⟩
  case' inl => cases absent.symm.trans hobs'; dsimp only at done
  case' inr =>
    cases read.symm.trans hobs'; dsimp only at done
    simp only [cancelled, show (Prelaunch.outcome == Prelaunch.outcome) = true by decide, ↓reduceIte] at done
  all_goals
    obtain ⟨_ | winner, a, hsel, done⟩ := Hydra.WP.ExceptT.bind_ok done; · cases (EIO.pure_ok done).1
    dsimp only at done; split at done; case isFalse => cases (EIO.pure_ok done).1
    rename_i superseded
    cases successorAt : interpret winner.descriptor <;> rw [successorAt] at done
    case error => exact (throw_absurd done).elim
    dsimp only at done; obtain ⟨successor, a1, hpure, done⟩ := Hydra.WP.ExceptT.bind_ok done
    obtain ⟨hsuc, rfl⟩ := EIO.pure_ok hpure; cases hsuc
    split at done; case isTrue => exact (throw_absurd done).elim
    rename_i distinct
    cases checked : (retirement work).validate <;> erw [checked] at done
    case error => exact (throw_absurd done).elim
    dsimp only at done; obtain ⟨_ | receipt, b, hconf, done⟩ := Hydra.WP.ExceptT.bind_ok done
    · exact (throw_absurd done).elim
    have confirmed := Hydra.WP.ExceptT.lift_ok_iff.mp hconf
    obtain ⟨rec2, b', hpure2, done⟩ := Hydra.WP.ExceptT.bind_ok done
    obtain ⟨hrec2, rfl⟩ := EIO.pure_ok hpure2; cases hrec2
    have win : receipt.value = .created ∨ receipt.value = .replayed := by
      cases h : receipt.value <;> rw [h] at done <;>
        first | exact .inl rfl | exact .inr rfl | cases (EIO.pure_ok done).1 | exact (throw_absurd done).elim
    obtain ⟨initial, final, events, link, trace⟩ := paired a b receipt confirmed
    have excludes : phase (.answered receipt.value) = .excluded := by rcases win with w | w <;> rw [w] <;> rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at superseded
    rcases win with won | won <;> rw [won] at done <;> dsimp only at done
    all_goals
      obtain ⟨_ | checked, c, seen, done⟩ := Hydra.WP.ExceptT.bind_ok done; · cases (EIO.pure_ok done).1
      dsimp only [ExceptT.run_mk] at seen; dsimp only at done; split at done
      case isFalse => exact (throw_absurd done).elim
      rename_i valid
      obtain ⟨resolution, d, hres, done⟩ := Hydra.WP.ExceptT.bind_ok done
      cases resolution <;> try (cases (EIO.pure_ok done).1)
      obtain ⟨rel, z', hrel, done⟩ := Hydra.WP.ExceptT.bind_ok done; obtain ⟨⟨⟨⟩⟩, rfl⟩ := EIO.pure_ok done
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at valid
      exact ⟨rfl, winner, _, a, b, c, d, receipt, Hydra.WP.ExceptT.lift_ok_iff.mp hsel, superseded.1, superseded.2,
        successorAt, distinct, confirmed, (by simp [won]), seen, (observed_origin seen).1, (observed_origin seen).2.1,
        (observed_origin seen).2.2, valid.1.1, reserved valid.1.2, valid.2, Hydra.WP.ExceptT.lift_ok_iff.mp hres,
        Hydra.WP.ExceptT.lift_ok_iff.mp hrel, initial, final, events, link, trace,
        fun _ covered => (confirmed_fences_start trace excludes covered).2⟩

/-- An already occupied but unsealed attempt stops at the read, even
after a supersession. Neither the quiescence callback nor the retirement
operation can convert this observation into a release. -/
public theorem Sent.pending (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v)
    (pending : observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) call assignment v =
      .ok (.ok none) w)
    (quiescent : Seal → IO Bool) (fence : Bool) :
    settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      call assignment quiescent fence u = .ok (.ok .open) w := by
  unfold settleSuperseded settleSupersededWithPolicy
  rw [ExceptT.run_bind]; erw [EIO.bind_of_ok _ (checkedReceipt sent.1 decoded sent.2.1 again)]
  dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; rw [ExceptT.run_bind]; erw [ExceptT.run_lift]
  rw [map_eq_pure_bind, bind_assoc, EIO.bind_of_ok _ pending]; simp [EIO.pure_eq]

end NamedCapacity
end Hydra.Controller.RemoteEvaluationWork
