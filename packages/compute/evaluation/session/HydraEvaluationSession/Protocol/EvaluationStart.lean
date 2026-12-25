module

public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraSessions.AuthorityCall
public import HydraSessions.RequestReplyChoreo
import all HydraSessions.AuthorityCall
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation

/-! One exact evaluation start against an immutable profile inventory. The
observed reply describes the journal begin. Launch and liveness are separate
observations. -/

namespace Hydra.Protocol.EvaluationStart

open Cslib Cslib.StatefulProcesses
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
  | bindingConflict =>
    obtain ⟨_, _, _, _, prior, _, retained⟩ := heard
    exact retained.trans prior.symm
  | bindingMismatch =>
    obtain ⟨_, _, _, retained⟩ := heard
    exact retained

private theorem accepted_exact (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission)
    (received : observesWith journalBinding profiles before after request (.accepted admission)) :
    ∃ source, profiles request.profile = some source ∧ request.permits source ∧
      after request.attempt = some (journalBinding source request.operation) := by
  cases admission <;>
    obtain ⟨source, configured, permitted, _, stored⟩ := received <;>
    exact ⟨source, configured, permitted, stored⟩

/-- Admission records the journal binding formed from the configured profile and
the retained operation token. -/
public theorem recorded_journal_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (configured : profiles request.profile = some binding)
    (received : observesWith journalBinding profiles before after request (.accepted admission)) :
    after request.attempt = some (journalBinding binding request.operation) := by
  obtain ⟨source, profile, _, stored⟩ := accepted_exact journalBinding profiles before after request admission received
  exact stored.trans (congrArg (fun value => some (journalBinding value request.operation))
    (Option.some.inj (profile.symm.trans configured)))

/-- A confirmed begin identifies the exact recorded profile binding. -/
public theorem recorded_binding (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (configured : profiles request.profile = some binding)
    (received : observes profiles before after request (.accepted admission)) : after request.attempt = some binding :=
  recorded_journal_binding (fun value _ => value) profiles before after request admission configured received

/-- Admission under a retained precondition records the expected profile
combined with the exact operation token. -/
public theorem expected_journal_binding_recorded (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    (request : Request Profile Binding) (admission : Admission) {binding : Binding}
    (expected : request.expectedBinding = some binding)
    (received : observesWith journalBinding profiles before after request (.accepted admission)) :
    after request.attempt = some (journalBinding binding request.operation) := by
  obtain ⟨source, _, permitted, stored⟩ := accepted_exact journalBinding profiles before after request admission received
  exact stored.trans (congrArg (fun value => some (journalBinding value request.operation)) (permitted binding expected))

/-- A confirmed response to a bound start records the caller's exact expected binding. -/
public theorem expected_binding_recorded (profiles : Profile → Option Binding)
    (before after : Attempt → Option Binding) (request : Request Profile Binding)
    (admission : Admission) {binding : Binding} (expected : request.expectedBinding = some binding)
    (received : observes profiles before after request (.accepted admission)) :
    after request.attempt = some binding :=
  expected_journal_binding_recorded (fun value _ => value) profiles before after request admission expected received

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

/-- The caller phases of one immutable start and its exact retries. -/
public inductive Phase (request : Request Profile Binding) where
  /-- The proposal may be submitted. -/
  | ready
  /-- The caller awaits an observation of its submission. -/
  | awaiting
  /-- The call left the begin effect uncertain. -/
  | uncertain
  /-- The caller observed the first successful begin. -/
  | admitted
  /-- The caller observed an exact historical begin. -/
  | existing
  /-- The caller observed a refusal. -/
  | refused (reason : Refusal)

/-- Legal caller moves, indexed by the exact request and supported replies. -/
public inductive Message (request : Request Profile Binding) (Observed : Request Profile Binding → Reply → Prop) :
    Phase request → Phase request → Type where
  /-- Attempt to start the fixed profile and attempt. -/
  | request : Message request Observed .ready .awaiting
  /-- Retry the original request after an uncertain observation. -/
  | retry : Message request Observed .uncertain .awaiting
  /-- Receive no response after a cut. -/
  | cut : Message request Observed .awaiting .uncertain
  /-- Observe an unavailable reply. -/
  | unavailable (heard : Observed request .unavailable) : Message request Observed .awaiting .uncertain
  /-- Observe a first successful begin. -/
  | admitted (heard : Observed request (.accepted .admitted)) : Message request Observed .awaiting .admitted
  /-- Observe the same binding from an earlier begin. -/
  | existing (heard : Observed request (.accepted .existing)) : Message request Observed .awaiting .existing
  /-- Observe an authority refusal for this request. -/
  | refused (reason : Refusal) (heard : Observed request (.refused reason)) :
      Message request Observed .awaiting (.refused reason)

/-- The caller's labeled observations. -/
public inductive Event (Profile Binding : Type) where
  /-- The original request or its exact retry. -/
  | submit (request : Request Profile Binding)
  /-- No reply was observed for the pending request. -/
  | cut
  /-- A reply was observed. -/
  | response (reply : Reply)

variable {request : Request Profile Binding} {Observed : Request Profile Binding → Reply → Prop}

private def Message.event {before after : Phase request} : Message request Observed before after → Event Profile Binding
  | .request | .retry => .submit request
  | .cut => .cut
  | .unavailable _ => .response .unavailable
  | .admitted _ => .response (.accepted .admitted)
  | .existing _ => .response (.accepted .existing)
  | .refused reason _ => .response (.refused reason)

/-- Admit exactly the typed caller transitions in CSLib's LTS. -/
public def caller (request : Request Profile Binding) (Observed : Request Profile Binding → Reply → Prop) :
    LTS (Phase request) (Event Profile Binding) :=
  ⟨fun before event after => ∃ message : Message request Observed before after, message.event = event⟩

/-- Every submission along a finite caller trace retains the original request. -/
public theorem trace_keeps_request {before after : Phase request} {events : List (Event Profile Binding)}
    (trace : (caller request Observed).MTr before events after) :
    ∀ sent, .submit sent ∈ events → sent = request := by
  induction trace with
  | refl => simp
  | stepL first _ ih =>
    obtain ⟨message, rfl⟩ := first
    intro sent member
    rcases List.mem_cons.mp member with head | tail
    · cases message <;> simp_all [Message.event]
    · exact ih sent tail

/-- When the exact begin is already recorded, a retry after a cut admits a
historical reply. The premise concerns the binding, independent of the
producer's execution or the cause of the earlier cut. -/
public theorem replay_after_cut_with (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (journal : Attempt → Option Binding)
    (request : Request Profile Binding) {binding : Binding} (configured : profiles request.profile = some binding)
    (permitted : request.permits binding)
    (recorded : journal request.attempt = some (journalBinding binding request.operation)) :
    (caller request (observesWith journalBinding profiles journal journal)).MTr .ready
      [.submit request, .cut, .submit request, .response (.accepted .existing)] .existing :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.cut, rfl⟩ (.stepL ⟨.retry, rfl⟩
    (.stepL ⟨.existing ⟨binding, configured, permitted, recorded, recorded⟩, rfl⟩ .refl)))

/-- Unattributed replay uses the configured binding directly and ignores any token. -/
public theorem replay_after_cut (profiles : Profile → Option Binding) (journal : Attempt → Option Binding)
    (request : Request Profile Binding) {binding : Binding} (configured : profiles request.profile = some binding)
    (permitted : request.permits binding)
    (recorded : journal request.attempt = some binding) :
    (caller request (observes profiles journal journal)).MTr .ready
      [.submit request, .cut, .submit request, .response (.accepted .existing)] .existing :=
  replay_after_cut_with (fun value _ => value) profiles journal request configured permitted recorded

/-- The caller and evaluator controlling one begin. -/
public inductive Role where
  /-- The caller selects the configured profile and attempt. -/
  | caller
  /-- The evaluator observes the begin result for the actual request. -/
  | evaluator
  deriving DecidableEq

/-- The messages communicated in one start call. -/
public inductive Value (Profile Binding : Type) where
  /-- The profile, attempt, and optional operation token sent by the caller. -/
  | request (request : Request Profile Binding)
  /-- The evaluator's observation of that request. -/
  | reply (reply : Reply)

/-- Evaluator reply relation lifted to `Value Profile Binding`. -/
@[expose] public def replyRel (observed : Request Profile Binding → Reply → Prop) :
    Value Profile Binding → Value Profile Binding → Prop
  | .request req, .reply ans => observed req ans
  | _, _ => False

open _root_.Hydra.Sessions

/-- One synchronous call. The evaluator computes the reply from the received request. -/
@[expose] public def exchange (observed : Request Profile Binding → Reply → Prop) :
    Languages.Mech.Choreography Role (RequestReplyChoreo.sig Role (Value Profile Binding)) Empty Empty :=
  RequestReplyChoreo.exchange .caller .evaluator (by decide) (replyRel observed)

/-- A role's synchronous program for the call. -/
public abbrev Endpoint (Profile Binding : Type) :=
  Process Role (RequestReplyChoreo.localSig (Value Profile Binding)) Empty Empty

/-- Project the two communication prefixes to the caller and evaluator roles. -/
@[expose] public def endpoints (observed : Request Profile Binding → Reply → Prop) (role : Role) :
    Endpoint Profile Binding :=
  RequestReplyChoreo.endpoints .caller .evaluator (by decide) (replyRel observed) role

/-- The synchronous network configuration for one start exchange. -/
public abbrev Configuration (Profile Binding : Type) :=
  Cfg Role (RequestReplyChoreo.sig Role (Value Profile Binding)) Empty Empty

/-- Labels recording communication of the exact request and its result. -/
public abbrev Label (_Profile _Binding : Type) := Cfg.TrLabel.{0} Role Empty

/-- Execute the projected network with the embedded observation relation. -/
public abbrev endpointLts {Profile Binding : Type} :
    LTS (Configuration Profile Binding) (Label Profile Binding) :=
  Cfg.lts

/-- Load the caller's proposed profile and attempt. -/
public def initial (observed : Request Profile Binding → Reply → Prop) (request : Request Profile Binding)
    (evaluatorValue : Value Profile Binding) : Configuration Profile Binding :=
  ⟨endpoints observed, fun | .caller, _ => .request request | .evaluator, _ => evaluatorValue⟩

/-- With a supplied valid response, the projected endpoints trace the exact
start and response. Both endpoints terminate and the caller retains the reply. -/
public theorem exchange_trace (observed : Request Profile Binding → Reply → Prop) (request : Request Profile Binding)
    (evaluatorValue : Value Profile Binding) (answer : Reply) (heard : observed request answer) :
    ∃ final : Configuration Profile Binding,
      (endpointLts (Profile := Profile) (Binding := Binding)).MTr (initial observed request evaluatorValue)
        [.com .caller .evaluator (.request request : Value Profile Binding),
         .com .evaluator .caller (.reply answer : Value Profile Binding)] final ∧
      final.store .caller () = .reply answer ∧ ∀ role, final.net role = .nil :=
  let ⟨final, run, hcaller, _, done⟩ :=
    RequestReplyChoreo.trace Role.caller Role.evaluator (by decide) (replyRel observed)
      (req := .request request) (resp := .reply answer) heard
      (fun | .caller, _ => .request request | .evaluator, _ => evaluatorValue) rfl
  ⟨final, run, hcaller, done⟩

/-- Generic `AuthorityCall.caller` instantiation for an evaluation start request. -/
public abbrev authorityCaller (request : Request Profile Binding)
    (observed : Request Profile Binding → Reply → Prop) :=
  AuthorityCall.caller request (observed request)

/-- Generic `AuthorityCall.exchange` instantiation for an evaluation start observation relation. -/
public abbrev authorityExchange (observed : Request Profile Binding → Reply → Prop) :=
  AuthorityCall.exchange observed

/-- Project an `EvaluationStart` phase to its `AuthorityCall.Phase`. -/
@[expose] public def callPhase : Phase request → AuthorityCall.Phase Reply
  | .ready => .ready
  | .awaiting => .awaiting
  | .uncertain => .uncertain
  | .admitted => .answered (.accepted .admitted)
  | .existing => .answered (.accepted .existing)
  | .refused reason => .answered (.refused reason)

/-- Project an `EvaluationStart` event to its `AuthorityCall.Event`, treating
an `.unavailable` response as a cut. -/
@[expose] public def callEvent (request : Request Profile Binding) :
    Event Profile Binding → AuthorityCall.Event (Request Profile Binding) Reply
  | .submit req => .call req
  | .cut => .cut request
  | .response .unavailable => .cut request
  | .response reply => .response request reply

/-- Every finite `EvaluationStart.caller` trace simulates `AuthorityCall.caller`. -/
public theorem project_to_authorityCall {before after : Phase request}
    {events : List (Event Profile Binding)}
    (trace : (caller request Observed).MTr before events after) :
    (authorityCaller request Observed).MTr
      (callPhase before) (events.map (callEvent request)) (callPhase after) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    obtain ⟨msg, rfl⟩ := first
    cases msg with
    | request => exact .stepL ⟨.request, rfl⟩ ih
    | retry => exact .stepL ⟨.retry, rfl⟩ ih
    | cut => exact .stepL ⟨.transportCut, rfl⟩ ih
    | unavailable _ => exact .stepL ⟨.transportCut, rfl⟩ ih
    | admitted heard =>
      exact .stepL ⟨.response (.accepted .admitted) heard, rfl⟩ (by simpa [callPhase] using ih)
    | existing heard =>
      exact .stepL ⟨.response (.accepted .existing) heard, rfl⟩ (by simpa [callPhase] using ih)
    | refused reason heard =>
      exact .stepL ⟨.response (.refused reason) heard, rfl⟩ (by simpa [callPhase] using ih)

end Hydra.Protocol.EvaluationStart
