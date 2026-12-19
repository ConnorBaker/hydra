module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity
public import HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
import all HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraEvaluation.ManagedIets.Descriptor
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraRegistry.EvaluationWork
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.Terminal
public import HydraEvaluation.IetsInventoryProfile
import all HydraEvaluation.IetsInventoryProfile
import all HydraEvaluation.IetsJournal.Reader
import HydraFoundationProof.WP
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all HydraNixApi.ExecutionPolicy

/-! Observe the scheduler settling a managed command after the protected
Start call. Sampling and logical termination do not discharge a hold. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Completion.Authorized (Assignment)
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {e : Type} {id : JournalAuthority.Id} {route : Protected e id}
  {call : GrantCall} {work : Descriptor} {store : Store} {s t u v w : Token}
  {assignment : Assignment} {answer : Except e (JournalAuthority.Receipt id Profiles.Admission)}
  {profile : Lean.Json} {n : Nat} {outcome : IetsJournal.TerminalOutcome} {join : Option IetsJournal.ExecutionJoin}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem bind_apply {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : Token) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

end

private theorem recheck (sent : Sent store route call work assignment answer s t)
    (decoded : interpret call.request.descriptor = .ok work)
    (again : store.authority.lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted assignment))) v) :
    checkedUsing interpret store.authority (.bound route) call u =
      .ok (.ok ⟨work, .bound route sent.1, assignment⟩) v := by
  unfold checkedUsing
  simp only [decoded, Endpoint.check, Endpoint.claimant]
  erw [EIO.bind_of_ok _ (pure_apply work u)]
  simp [sent.1, sent.2.1]
  erw [EIO.bind_of_ok _ again]
  exact pure_apply _ v

private theorem observed (same : work.authority = id.val)
    (ordinary : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩) :
    observeSeal IetsInventoryProfile.executionDecoder (.bound route same) call assignment v =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, outcome⟩, join⟩)) w := by
  let d : EvaluationWork.Descriptor ByteArray := ⟨work.attempt, work.source⟩
  have sealedPage : EvaluationWork.observe (IetsJournal.executionReader route.reader.reader) d v =
      .ok (.ok (.sealed ⟨d, n, outcome, join⟩)) w := by
    unfold EvaluationWork.observe
    erw [EIO.bind_of_ok _ read]
    simp [Except.map, marker]
    exact pure_apply _ w
  simp only [observeSeal, observeWith, executionAdapter, IetsInventoryProfile.executionDecoder, ordinary, Checked.reader]
  unfold IetsJournal.executionReader IetsJournal.readWith at sealedPage
  erw [EIO.bind_of_ok _ sealedPage]
  exact pure_apply _ w

private theorem managed (profileRead : Lean.Json.parse work.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (direct : Bool) :
    Seal.quiescent ⟨call, assignment, work, ⟨n, outcome⟩, join⟩ direct w = .ok join.isSome w := by
  have descEq : ∃ desc,
      Hydra.Config.decodeObj profile (Hydra.Config.optField · "bindingDescriptor") = .ok (some desc) ∧
      ExecutionPolicy.requiresJoin (some desc) = .ok true := by
    unfold ManagedIets.enabled at policy
    unfold ExecutionPolicy.requiresJoin at policy ⊢
    cases profile with
    | obj profObj =>
      simp only [Lean.Json.getObjVal?] at policy
      cases hDesc : profObj.get? "bindingDescriptor" with
      | none => simp [hDesc, Pure.pure, Except.pure, Except.toOption] at policy
      | some desc =>
        rw [hDesc] at policy
        dsimp only [Pure.pure, Except.pure, Except.toOption] at policy
        cases desc with
        | obj dObj =>
          refine ⟨.obj dObj, ?_, policy⟩
          simp [Hydra.Config.decodeObj, Lean.Json.getObj?, Hydra.Config.optField, hDesc,
            Hydra.Config.Validate.ofExcept, Lean.fromJson?, Lean.FromJson.fromJson?,
            Lean.Option.fromJson?, Bind.bind, Except.bind, Pure.pure, Except.pure,
            Hydra.Config.Validate.mapErrors, Hydra.Config.Validate.toExceptString,
            Hydra.Config.Validate.toExcept]
        | null => simp [Lean.Json.getObj?] at policy
        | str _ => simp [Lean.Json.getObj?] at policy
        | bool _ => simp [Lean.Json.getObj?] at policy
        | num _ => simp [Lean.Json.getObj?] at policy
        | arr _ => simp [Lean.Json.getObj?] at policy
    | _ => simp [Lean.Json.getObjVal?, Pure.pure, Except.pure, Except.toOption] at policy
  obtain ⟨desc, parsedDesc, enabledDesc⟩ := descEq
  unfold Seal.quiescent
  simp only [profileRead]
  erw [EIO.bind_of_ok _ (ofExcept_ok profile w)]
  rw [parsedDesc]
  erw [EIO.bind_of_ok _ (ofExcept_ok (some desc) w)]
  rw [enabledDesc]
  cases outcome with
  | prelaunchRejected reason => exact (command reason rfl).elim
  | completed => rw [EIO.bind_of_ok _ (ofExcept_ok true w)]; exact pure_apply _ w
  | commandFailed _ _ => rw [EIO.bind_of_ok _ (ofExcept_ok true w)]; exact pure_apply _ w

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
      .ok (some (.recorded (.granted assignment))) v)
    {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      work.attempt work.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (direct fence : Bool) :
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
  unfold settleSuperseded settleSupersededWithPolicy
  erw [EIO.bind_of_ok _ (recheck sent decoded again)]
  dsimp only
  erw [EIO.bind_of_ok _ (pure_apply _ v)]
  simp only [beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ (observed (call := call) (assignment := assignment) sent.1 ordinary read marker)]
  dsimp only
  have ne : ¬(outcome == Prelaunch.outcome) = true := by
    cases outcome with
    | prelaunchRejected reason => exact (command reason rfl).elim
    | completed => decide
    | commandFailed _ _ => intro h; cases h
  rw [ite_eq_right ne]
  unfold settleSeal
  erw [bind_apply]
  erw [EIO.bind_of_ok _ (managed (call := call) (assignment := assignment)
    (join := join) (n := n) profileRead policy command direct)]
  by_cases joined : join.isSome = true
  · simp only [joined, ↓reduceIte]
    erw [bind_apply, bind_apply]
    cases h : store.authority.resolve call.key call.request.claimant assignment proposal w with
    | error => erw [h]
    | ok decision z =>
      erw [h]
      dsimp only
      erw [bind_apply, bind_apply]
      cases hrel : store.authority.release call.key assignment z with
      | ok released u' => simp only [evidence, pure_apply]
      | error e u' => rfl
  · have bf : (false = true) = False := by decide
    simp only [joined, bf, ↓reduceIte, evidence, pure_apply]

open Hydra.Protocol.EvaluationPrelaunch

private theorem reserved {result : IetsJournal.TerminalOutcome} (ok : result == Prelaunch.outcome) :
    result = Prelaunch.outcome := by
  cases result with
  | completed => contradiction
  | commandFailed _ _ => contradiction
  | prelaunchRejected text =>
    change (text == "Evaluation cancelled before journal admission") = true at ok
    rw [beq_iff_eq] at ok
    subst text
    rfl

private theorem observed_origin {evidence : Seal} {proof : work.authority = id.val}
    (observed : observeSeal IetsInventoryProfile.executionDecoder (.bound route proof) call assignment v =
      .ok (.ok (some evidence)) w) :
    evidence.call = call ∧ evidence.assignment = assignment ∧ evidence.descriptor = work := by
  unfold observeSeal observeWith at observed
  cases decoder : (executionAdapter IetsInventoryProfile.executionDecoder).decoder work <;> rw [decoder] at observed
  case error => dsimp only at observed; rw [pure_apply] at observed; cases observed
  rename_i result
  obtain ⟨event, decoder⟩ := result
  dsimp only at observed
  obtain ⟨_ | (_ | sealed), _, _, got⟩ := bind_ok.mp observed
  · dsimp only at got; rw [pure_apply] at got; cases got
  · dsimp only at got; rw [pure_apply] at got; cases got
  dsimp only at got; rw [pure_apply] at got; cases got
  exact ⟨rfl, rfl, rfl⟩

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
    {history : Token → Token → History → History → Prop}
    (paired : PairedRetirement route work history)
    (done : settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      call assignment (·.quiescent direct) true u =
      .ok (.ok (.settled evidence decision released)) z) :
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
  erw [EIO.bind_of_ok _ (recheck sent decoded again)] at done
  dsimp only at done
  erw [EIO.bind_of_ok _ (pure_apply _ v)] at done
  simp only [beq_self_eq_true, ↓reduceIte] at done
  rcases probe with absent | ⟨prior, read, cancelled⟩
  case' inl =>
    erw [EIO.bind_of_ok _ absent] at done
    dsimp only at done
  case' inr =>
    erw [EIO.bind_of_ok _ read] at done
    dsimp only at done
    rw [cancelled] at done
    have eq : (Prelaunch.outcome == Prelaunch.outcome) = true := by decide
    simp only [eq, ↓reduceIte] at done
  all_goals
    obtain ⟨_ | winner, a, selected, done⟩ := bind_ok.mp done
    · dsimp only at done; rw [pure_apply] at done; cases done
    dsimp only at done
    split at done
    case isFalse => rw [pure_apply] at done; cases done
    rename_i superseded
    cases successorAt : interpret winner.descriptor <;> rw [successorAt] at done
    case error => dsimp only at done; rw [pure_apply] at done; cases done
    dsimp only at done
    obtain ⟨successor, _, lifted, done⟩ := bind_ok.mp done
    rw [pure_apply] at lifted
    cases lifted
    split at done
    case isTrue => rw [pure_apply] at done; cases done
    rename_i distinct
    cases checked : (retirement work).validate <;> erw [checked] at done
    case error => dsimp only at done; rw [pure_apply] at done; cases done
    dsimp only at done
    obtain ⟨_ | receipt, b, confirmed, done⟩ := bind_ok.mp done
    · dsimp only at done; rw [pure_apply] at done; cases done
    obtain ⟨_, _, lifted, done⟩ := bind_ok.mp done
    rw [pure_apply] at lifted
    cases lifted
    have win : receipt.value = .created ∨ receipt.value = .replayed := by
      cases h : receipt.value <;> rw [h] at done <;> first | exact .inl rfl | exact .inr rfl | (dsimp only at done; rw [pure_apply] at done; cases done)
    obtain ⟨initial, final, events, link, trace⟩ := paired a b receipt confirmed
    have excludes : phase (.answered receipt.value) = .excluded := by
      rcases win with won | won <;> rw [won] <;> rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at superseded
    rcases win with won | won <;> rw [won] at done <;> dsimp only at done
    all_goals
      obtain ⟨_ | (_ | checked), c, seen, done⟩ := bind_ok.mp done
      · dsimp only at done; rw [pure_apply] at done; cases done
      · dsimp only at done; rw [pure_apply] at done; cases done
      obtain ⟨_, _, lifted, done⟩ := bind_ok.mp done
      rw [pure_apply] at lifted
      cases lifted
      split at done
      case isFalse => rw [pure_apply] at done; cases done
      rename_i valid
      obtain ⟨resolution, d, resolved, done⟩ := bind_ok.mp done
      cases resolution <;> try (dsimp only at done; rw [pure_apply] at done; cases done)
      obtain ⟨_, _, release, done⟩ := bind_ok.mp done
      rw [pure_apply] at done
      cases done
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at valid
      exact ⟨rfl, winner, _, a, b, c, d, receipt, selected, superseded.1, superseded.2, successorAt, distinct,
        confirmed, (by simp [won]),
        seen, (observed_origin seen).1, (observed_origin seen).2.1, (observed_origin seen).2.2,
        valid.1.1, reserved valid.1.2, valid.2, resolved, release, initial, final, events, link, trace,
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
  erw [EIO.bind_of_ok _ (recheck sent decoded again)]
  dsimp only
  erw [EIO.bind_of_ok _ (pure_apply _ v)]
  simp only [beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ pending]
  exact pure_apply _ w

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
