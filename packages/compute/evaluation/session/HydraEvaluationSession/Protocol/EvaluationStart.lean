module

public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraSessions.AuthorityCall

/-! One exact evaluation start against an immutable profile inventory. The
observed reply describes the journal begin. Launch and liveness are separate
observations. -/

namespace Hydra.Protocol.EvaluationStart

open Hydra.Evaluator.Journal (Attempt Page)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)

/-- The configured profile and the exact invocation and attempt it may bind. -/
public structure Request (Profile Binding : Type) where
  /-- The logical invocation and attempt identity. -/
  attempt : Attempt
  /-- A key selecting a binding from an immutable profile inventory. -/
  profile : Profile
  /-- An optional precondition that the configured binding match exactly. -/
  expectedBinding : Option Binding := none
  /-- The retained registration token for an attributed operation. -/
  operation : Option ByteArray := none

/-- A confirmed result of the journal begin. -/
public inductive Admission where
  /-- This begin first recorded the exact binding. -/
  | admitted
  /-- This begin observed the exact binding already recorded. -/
  | existing

/-- A confirmed reason for refusing the requested begin. -/
public inductive Refusal where
  /-- The worker's immutable inventory does not contain the profile. -/
  | unknownProfile
  /-- The attempt is already bound to different inputs. -/
  | bindingConflict
  /-- The configured binding differs from the caller's precondition. -/
  | bindingMismatch

/-- Observations returned by the evaluator start boundary. -/
public inductive Reply where
  /-- An exact journal begin was observed. -/
  | accepted (admission : Admission)
  /-- The authority refused to begin this attempt under the requested profile. -/
  | refused (reason : Refusal)
  /-- The end of this call supplied no confirmed begin observation. -/
  | unavailable

variable {Profile Binding Outcome Report : Type}

/-- A supplied precondition must agree with the configured binding. -/
public def Request.permits (request : Request Profile Binding) (binding : Binding) : Prop :=
  ∀ expected, request.expectedBinding = some expected → binding = expected

/-- Observe one begin at the relevant committed states. The request checks the
configured profile before the authority combines it with the operation token.
An unavailable reply supplies no observation of this operation's effect. -/
public def observesWith (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) : Reply → Prop
  | .accepted .admitted =>
    ∃ binding, profiles request.profile = some binding ∧ request.permits binding ∧
      before request.attempt = none ∧ after request.attempt = some (journalBinding binding request.operation)
  | .accepted .existing =>
    ∃ binding, profiles request.profile = some binding ∧ request.permits binding ∧
      before request.attempt = some (journalBinding binding request.operation) ∧
      after request.attempt = some (journalBinding binding request.operation)
  | .refused .unknownProfile =>
    profiles request.profile = none ∧ after request.attempt = before request.attempt
  | .refused .bindingConflict =>
    ∃ binding recorded, profiles request.profile = some binding ∧ request.permits binding ∧
      before request.attempt = some recorded ∧ recorded ≠ journalBinding binding request.operation ∧
      after request.attempt = some recorded
  | .refused .bindingMismatch =>
    ∃ binding, profiles request.profile = some binding ∧ ¬request.permits binding ∧
      after request.attempt = before request.attempt
  | .unavailable => True

/-- Use the configured binding directly when no attribution is required. -/
public def observes (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) : Reply → Prop :=
  observesWith (fun binding _ => binding) profiles before after request

/-- Every confirmed refusal preserves the requested attempt's journal binding. -/
public theorem refusal_preserves_attempt (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (reason : Refusal)
    (heard : observesWith journalBinding profiles before after request (.refused reason)) :
    after request.attempt = before request.attempt := by
  cases reason with
  | unknownProfile => exact heard.2
  | bindingConflict => obtain ⟨_, _, _, _, prior, _, retained⟩ := heard; exact retained.trans prior.symm
  | bindingMismatch => obtain ⟨_, _, _, retained⟩ := heard; exact retained

/-- Admission records the journal binding formed from the configured profile and
the retained operation token. -/
public theorem recorded_journal_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (configured : profiles request.profile = some binding)
    (received : observesWith journalBinding profiles before after request (.accepted admission)) :
    after request.attempt = some (journalBinding binding request.operation) := by
  cases admission <;> obtain ⟨_, profile, _, _, stored⟩ := received <;>
    exact stored.trans (congrArg (fun v => some (journalBinding v request.operation))
      (Option.some.inj (profile.symm.trans configured)))

/-- A confirmed begin identifies the exact recorded profile binding. -/
public theorem recorded_binding (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (configured : profiles request.profile = some binding)
    (received : observes profiles before after request (.accepted admission)) : after request.attempt = some binding :=
  recorded_journal_binding (fun v _ => v) profiles before after request admission configured received

/-- Admission under a retained precondition records the expected profile
combined with the exact operation token. -/
public theorem expected_journal_binding_recorded (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (expected : request.expectedBinding = some binding)
    (received : observesWith journalBinding profiles before after request (.accepted admission)) :
    after request.attempt = some (journalBinding binding request.operation) := by
  cases admission <;> obtain ⟨_, _, permitted, _, stored⟩ := received <;>
    exact stored.trans (congrArg (fun v => some (journalBinding v request.operation)) (permitted binding expected))

/-- A confirmed response to a bound start records the caller's exact expected binding. -/
public theorem expected_binding_recorded (profiles : Profile → Option Binding)
    (before after : Attempt → Option Binding) (request : Request Profile Binding)
    (admission : Admission) {binding : Binding} (expected : request.expectedBinding = some binding)
    (received : observes profiles before after request (.accepted admission)) :
    after request.attempt = some binding :=
  expected_journal_binding_recorded (fun v _ => v) profiles before after request admission expected received

/-- A page accepted by a cursor for the confirmed attempt and operation-bound
journal describes that recorded attempt. Start does not supply the page, cursor
offset, or proof of report delivery. -/
public theorem report_page_matches_journal_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) (cursor : Cursor Binding Outcome)
    (received : observesWith journalBinding profiles before after request (.accepted admission))
    (expectedAttempt : cursor.attempt = request.attempt)
    {binding : Binding} (configured : profiles request.profile = some binding)
    (expectedSource : cursor.source = journalBinding binding request.operation)
    {limit : Nat} {page : Page Binding Report Outcome} (accepted : Accepts cursor limit page) :
    page.attempt = request.attempt ∧ after page.attempt = some page.source := by
  have attempt := accepted.sameAttempt.trans expectedAttempt
  have recorded := recorded_journal_binding journalBinding profiles before after request admission configured received
  exact ⟨attempt, attempt ▸ recorded.trans (congrArg some (accepted.sameSource.trans expectedSource).symm)⟩

/-- A page accepted by a cursor using the confirmed attempt and the trusted
profile binding describes that recorded attempt. -/
public theorem report_page_matches_begin (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) (cursor : Cursor Binding Outcome)
    (received : observes profiles before after request (.accepted admission))
    (expectedAttempt : cursor.attempt = request.attempt)
    (expectedBinding : profiles request.profile = some cursor.source)
    {limit : Nat} {page : Page Binding Report Outcome} (accepted : Accepts cursor limit page) :
    page.attempt = request.attempt ∧ after page.attempt = some page.source :=
  report_page_matches_journal_binding (fun value _ => value) profiles before after request admission
    cursor received expectedAttempt expectedBinding rfl accepted

/-- Only a cut or explicit unavailability permits another attempt. The
latter is an observed response, not an authoritative refusal. -/
@[expose] public def retryable (_ : Request Profile Binding) : Option Reply → Bool
  | none | some .unavailable => true
  | _ => false

/-- When the exact begin is already recorded, a retry after a cut admits a
historical reply. The premise concerns the binding, independent of the
producer's execution or the cause of the earlier cut. -/
public theorem replay_after_cut_with (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (journal : Attempt → Option Binding)
    (request : Request Profile Binding) {binding : Binding} (configured : profiles request.profile = some binding)
    (permitted : request.permits binding)
    (recorded : journal request.attempt = some (journalBinding binding request.operation)) :
    (AuthorityCall.caller request (observesWith journalBinding profiles journal journal) retryable).MTr .ready
      [.call request, .cut request, .call request, .response request (.accepted .existing)]
      (.answered (.accepted .existing)) :=
  (AuthorityCall.retry_iff rfl).mpr ⟨binding, configured, permitted, recorded, recorded⟩

/-- Unattributed replay uses the configured binding directly and ignores any token. -/
public theorem replay_after_cut (profiles : Profile → Option Binding) (journal : Attempt → Option Binding)
    (request : Request Profile Binding) {binding : Binding} (configured : profiles request.profile = some binding)
    (permitted : request.permits binding)
    (recorded : journal request.attempt = some binding) :
    (AuthorityCall.caller request (observes profiles journal journal) retryable).MTr .ready
      [.call request, .cut request, .call request, .response request (.accepted .existing)]
      (.answered (.accepted .existing)) :=
  replay_after_cut_with (fun value _ => value) profiles journal request configured permitted recorded

end Hydra.Protocol.EvaluationStart
