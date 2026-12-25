module

public import HydraEvaluationSession.Protocol.EvaluationStart
public import HydraSessions.AsyncAuthorityCall
import all HydraEvaluationSession.Protocol.EvaluationStart
import Mathlib.Data.List.Basic

/-!
A caller's transport observations for one logical evaluator Start and its
exact retries. A physical call identity is unique across these retries,
including reconnects. Retiring a call discards later responses for that call
even when its logical request matches the one still pending.

Positive replies carry a decoded admission and its trusted dispatch context.
The supplied observation relation interprets the service effect of that
physical call, including a definitive refusal when the endpoint establishes
one. Projecting a trace hides discarded envelopes and physical identities.
-/

namespace Hydra.Protocol.AsyncEvaluationStart

open Cslib
open Hydra.Evaluator.Journal (Attempt)
open EvaluationStart (Admission Refusal Reply Request)

/-- The evaluator operations carried by the transport. -/
public inductive Method where
  /-- Bind or recover the configured evaluator invocation. -/
  | start
  /-- Read the report journal for a previously identified attempt. -/
  | readPage
  deriving DecidableEq

/-- A decoded positive admission with its transport context and echoed fields.
The physical identity and method come from the dispatch context. -/
public structure Envelope (Profile : Type) where
  /-- Correlation identity of the physical RPC, including its connection scope. -/
  call : Nat
  /-- Operation to which the transport attributed the reply. -/
  method : Method
  /-- The invocation and attempt echoed by the Start reply. -/
  attempt : Attempt
  /-- The configured profile key echoed by the Start reply. -/
  profile : Profile
  /-- The echoed registration token, absent for an unattributed operation. -/
  operation : Option ByteArray
  /-- The begin decision observed by the responding authority. -/
  admission : Admission

variable {Profile Binding : Type}

/-- The supplied service evidence for an observation on one physical call. -/
public abbrev Observation (Profile Binding : Type) := Nat → Request Profile Binding → Reply → Prop

/-- The local session only sees the request and its observation. The transport
supplies the witness that some physical call is responsible for that effect. -/
@[expose] public def Observation.logical (observed : Observation Profile Binding) :
    Request Profile Binding → Reply → Prop :=
  fun request reply => ∃ call, observed call request reply

/-- A response belongs to the active physical Start and the retained request. -/
@[expose] public def Envelope.matches (envelope : Envelope Profile) (call : Nat)
    (request : Request Profile Binding) : Prop :=
  envelope.call = call ∧ envelope.method = .start ∧
    envelope.attempt = request.attempt ∧ envelope.profile = request.profile ∧
    envelope.operation = request.operation

/-- Finite observations of one exact caller, including the latest call index. -/
public inductive State where
  /-- The caller can make its initial submission. -/
  | ready
  /-- An active physical call is waiting for its reply. -/
  | pending (call : Nat)
  /-- A physical call ended without a confirmed admission and may be retried. -/
  | uncertain (retired : Nat)
  /-- The caller consumed a confirmed admission and retired that call. -/
  | complete (retired : Nat) (admission : Admission)
  /-- The caller observed a definitive refusal and retired that call. -/
  | refused (retired : Nat) (reason : Refusal)

/-- Only an active call can consume a matching response. -/
@[expose] public def State.accepts (state : State) (request : Request Profile Binding)
    (envelope : Envelope Profile) : Prop :=
  match state with
  | .pending call => envelope.matches call request
  | _ => False

/-- The smallest possible call index at a subsequent confirmation. -/
@[expose] public def State.callFloor : State → Nat
  | .ready => 0
  | .pending call => call
  | .uncertain retired | .complete retired _ | .refused retired _ => retired + 1

/-- Forget transport identities, retaining the phase of the logical caller. -/
@[expose] public def State.phase (request : Request Profile Binding) : State → EvaluationStart.Phase request
  | .ready => .ready
  | .pending _ => .awaiting
  | .uncertain _ => .uncertain
  | .complete _ .admitted => .admitted
  | .complete _ .existing => .existing
  | .refused _ reason => .refused reason

/-- Observations at the transport boundary. A discarded envelope has no caller-visible effect. -/
public inductive TransportEvent (Profile : Type) where
  /-- An initial or retried physical Start was submitted. -/
  | submit (call : Nat)
  /-- A call supplied no confirmed outcome. -/
  | cut (call : Nat)
  /-- A correlated, authoritative begin observation was consumed. -/
  | confirm (envelope : Envelope Profile)
  /-- A definitive refusal was observed on the active call. -/
  | refuse (call : Nat) (reason : Refusal)
  /-- A stale, mismatched, duplicate, or unsupported envelope was discarded. -/
  | discard (envelope : Envelope Profile)

/-- The observed caller label after erasing transport information. -/
@[expose] public def TransportEvent.visible (request : Request Profile Binding) :
    TransportEvent Profile → Option (EvaluationStart.Event Profile Binding)
  | .submit _ => some (.submit request)
  | .cut _ => some .cut
  | .confirm envelope => some (.response (.accepted envelope.admission))
  | .refuse _ reason => some (.response (.refused reason))
  | .discard _ => none

/-- Transport moves for a fixed logical Start. A retry issues a fresh physical
identity. Only an active, correlated response backed by the supplied authority
relation confirms admission. An unconfirmed end says nothing about the effect. -/
public inductive Step (request : Request Profile Binding) (observed : Observation Profile Binding) :
    State → TransportEvent Profile → State → Prop where
  /-- Submit the original Start. -/
  | submit : Step request observed .ready (.submit 0) (.pending 0)
  /-- Submit the same Start on a fresh call. -/
  | retry (retired : Nat) : Step request observed (.uncertain retired)
      (.submit (retired + 1)) (.pending (retired + 1))
  /-- Retire the active call without learning the begin outcome. -/
  | cut (call : Nat) : Step request observed (.pending call) (.cut call) (.uncertain call)
  /-- Confirm only a matching active call with authoritative admission evidence. -/
  | confirm {call : Nat} {envelope : Envelope Profile}
      (correlation : envelope.matches call request) (heard : observed call request (.accepted envelope.admission)) :
      Step request observed (.pending call) (.confirm envelope) (.complete call envelope.admission)
  /-- A confirmed refusal needs authority evidence for the actual call. -/
  | refuse (call : Nat) (reason : Refusal) (heard : observed call request (.refused reason)) :
      Step request observed (.pending call) (.refuse call reason) (.refused call reason)
  /-- An envelope lacking active correlation or evidence can be discarded. -/
  | discard {state : State} {envelope : Envelope Profile}
      (unconfirmed : ¬ (state.accepts request envelope ∧
        observed envelope.call request (.accepted envelope.admission))) :
      Step request observed state (.discard envelope) state

/-- The transport traces use the same finite-trace machinery as the local caller. -/
@[expose] public def transport (request : Request Profile Binding)
    (observed : Observation Profile Binding) : LTS State (TransportEvent Profile) :=
  ⟨Step request observed⟩

variable {request : Request Profile Binding} {observed : Observation Profile Binding}

/-- Metadata carried alongside an `Envelope` for `AsyncAuthorityCall` instantiation. -/
public abbrev EnvelopeMeta (Profile : Type) :=
  Method × Attempt × Profile × Option ByteArray

/-- Predicate matching an `AsyncAuthorityCall` metadata tuple against a Start request. -/
@[expose] public def matchesStartMeta (_call : Nat) (request : Request Profile Binding)
    (context : EnvelopeMeta Profile) : Prop :=
  context.1 = .start ∧ context.2.1 = request.attempt ∧
    context.2.2.1 = request.profile ∧ context.2.2.2 = request.operation

/-- Confirmable replies for `AsyncEvaluationStart`. -/
@[expose] public def isAdmissionReply : Reply → Prop
  | .accepted _ => True
  | _ => False

/-- Refusal replies for `AsyncEvaluationStart`. -/
@[expose] public def isRefusalReply : Reply → Prop
  | .refused _ => True
  | _ => False

/-- Generic `AsyncAuthorityCall` transport instantiated for `EvaluationStart`. -/
private abbrev asyncTransport (request : Request Profile Binding)
    (observed : Observation Profile Binding) :=
  AsyncAuthorityCall.transport
    (matchesStartMeta (Profile := Profile) (Binding := Binding))
    isAdmissionReply isRefusalReply request observed

/-- Embed a Start `Envelope` into `AsyncAuthorityCall.Envelope`. -/
@[expose] public def Envelope.toAsync (envelope : Envelope Profile) :
    AsyncAuthorityCall.Envelope Reply (EnvelopeMeta Profile) :=
  ⟨envelope.call, (envelope.method, envelope.attempt, envelope.profile, envelope.operation),
    .accepted envelope.admission⟩

/-- Embed a Start `State` into `AsyncAuthorityCall.State Reply`. -/
@[expose] public def State.toAsync : State → AsyncAuthorityCall.State Reply
  | .ready => .ready
  | .pending call => .pending call
  | .uncertain retired => .uncertain retired
  | .complete retired admission => .complete retired (.accepted admission)
  | .refused retired reason => .refused retired (.refused reason)

/-- Embed a Start `TransportEvent` into `AsyncAuthorityCall.Event`. -/
@[expose] public def TransportEvent.toAsync :
    TransportEvent Profile → AsyncAuthorityCall.Event Reply (EnvelopeMeta Profile)
  | .submit call => .submit call
  | .cut call => .cut call
  | .confirm envelope => .confirm envelope.toAsync
  | .refuse call reason => .refuse call (.refused reason)
  | .discard envelope => .discard envelope.toAsync

private theorem step_toAsync {source target : State} {event : TransportEvent Profile}
    (step : Step request observed source event target) :
    (asyncTransport request observed).Tr source.toAsync event.toAsync target.toAsync := by
  cases step with
  | submit => exact .submit
  | retry retired => exact .retry retired
  | cut call => exact .cut call
  | confirm corr heard =>
    exact .confirm ⟨corr.1, corr.2⟩ trivial heard
  | refuse call reason heard =>
    exact .refuse call (Reply.refused reason) trivial heard
  | discard unconfirmed =>
    refine .discard ?_
    rintro ⟨acc, _, heard⟩
    apply unconfirmed
    refine ⟨?_, heard⟩
    cases source <;> simp [State.toAsync, AsyncAuthorityCall.State.accepts,
      Envelope.toAsync, matchesStartMeta] at acc
    exact acc

private theorem trace_toAsync {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) :
    (asyncTransport request observed).MTr source.toAsync (events.map TransportEvent.toAsync)
      target.toAsync := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih => exact .stepL (step_toAsync first) ih

private theorem State.toAsync_injective : Function.Injective State.toAsync := by
  intro a b h
  cases a <;> cases b <;> simp [State.toAsync] at h ⊢ <;> exact h

private theorem State.accepts_toAsync {state : State} {envelope : Envelope Profile} :
    state.toAsync.accepts (matchesStartMeta (Profile := Profile) (Binding := Binding))
      request envelope.toAsync ↔ state.accepts request envelope := by
  cases state <;> simp [State.toAsync, AsyncAuthorityCall.State.accepts,
    Envelope.toAsync, matchesStartMeta, State.accepts, Envelope.matches]

private def mapAuthorityEvent :
    AuthorityCall.Event (Request Profile Binding) Reply → EvaluationStart.Event Profile Binding
  | .call r => .submit r
  | .cut _ => .cut
  | .response _ reply => .response reply

private def mapAuthorityPhase (request : Request Profile Binding) :
    AuthorityCall.Phase Reply → EvaluationStart.Phase request
  | .ready => .ready
  | .awaiting => .awaiting
  | .uncertain => .uncertain
  | .answered (.accepted .admitted) => .admitted
  | .answered (.accepted .existing) => .existing
  | .answered (.refused reason) => .refused reason
  | .answered .unavailable => .uncertain

private theorem mapAuthorityPhase_toAsync (state : State) :
    mapAuthorityPhase request state.toAsync.toAuthorityPhase = state.phase request := by
  cases state with
  | complete _ admission => cases admission <;> rfl
  | _ => rfl

private theorem visible_eq_map_toAuthority (events : List (TransportEvent Profile)) :
    events.filterMap (TransportEvent.visible request) =
      ((events.map TransportEvent.toAsync).filterMap
        (AsyncAuthorityCall.Event.toAuthority request)).map mapAuthorityEvent := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [List.filterMap_cons, TransportEvent.visible, TransportEvent.toAsync,
      Envelope.toAsync, AsyncAuthorityCall.Event.toAuthority, mapAuthorityEvent, ih]

private theorem trace_no_unavailable {events : List (TransportEvent Profile)} :
    ∀ ev ∈ (events.map TransportEvent.toAsync).filterMap
      (AsyncAuthorityCall.Event.toAuthority request),
      ev ≠ .response request .unavailable := by
  intro ev mem
  simp only [List.mem_filterMap, List.mem_map] at mem
  obtain ⟨_, ⟨e, _, rfl⟩, heq⟩ := mem
  cases e <;> simp [TransportEvent.toAsync, AsyncAuthorityCall.Event.toAuthority] at heq <;>
    exact fun h => by subst heq; cases h

private theorem authority_trace_to_start {before after : AuthorityCall.Phase Reply}
    {events : List (AuthorityCall.Event (Request Profile Binding) Reply)}
    (trace : (AuthorityCall.caller request (observed.logical request)).MTr before events after)
    (noUnavail : ∀ ev ∈ events, ev ≠ .response request .unavailable) :
    (EvaluationStart.caller request observed.logical).MTr
      (mapAuthorityPhase request before) (events.map mapAuthorityEvent)
      (mapAuthorityPhase request after) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    obtain ⟨msg, rfl⟩ := first
    have tail := ih (fun ev mem => noUnavail ev (List.mem_cons_of_mem _ mem))
    cases msg with
    | request => exact .stepL ⟨.request, rfl⟩ tail
    | retry => exact .stepL ⟨.retry, rfl⟩ tail
    | transportCut => exact .stepL ⟨.cut, rfl⟩ tail
    | response reply heard =>
      cases reply with
      | accepted admission =>
        cases admission with
        | admitted => exact .stepL ⟨.admitted heard, rfl⟩ tail
        | existing => exact .stepL ⟨.existing heard, rfl⟩ tail
      | refused reason => exact .stepL ⟨.refused reason heard, rfl⟩ tail
      | unavailable => exact absurd rfl (noUnavail _ List.mem_cons_self)

/-- Discarding preserves the exact state and requires either a mismatch
or missing evidence for that physical call. -/
public theorem discard_iff {source target : State} {envelope : Envelope Profile} :
    (transport request observed).Tr source (.discard envelope) target ↔
      target = source ∧ ¬ (source.accepts request envelope ∧
        observed envelope.call request (.accepted envelope.admission)) := by
  constructor
  · intro step
    obtain ⟨hTarget, hUnconf⟩ := AsyncAuthorityCall.discard_iff.mp (step_toAsync step)
    exact ⟨State.toAsync_injective hTarget, fun ⟨acc, heard⟩ =>
      hUnconf ⟨State.accepts_toAsync.mpr acc, trivial, heard⟩⟩
  · rintro ⟨rfl, unconfirmed⟩
    exact .discard unconfirmed

/-- A reply to another method can be discarded in every Start state. -/
public theorem wrong_method_discards (request : Request Profile Binding)
    (observed : Observation Profile Binding) (state : State) (envelope : Envelope Profile)
    (wrong : envelope.method ≠ .start) :
    (transport request observed).Tr state (.discard envelope) state := by
  refine discard_iff.mpr ⟨rfl, ?_⟩
  rintro ⟨accepts, _⟩
  cases state <;> simp [State.accepts, Envelope.matches, wrong] at accepts

/-- Erasing physical call identities and discarded packets projects every
finite transport trace to a trace of the existing evaluator Start session. -/
public theorem project_trace {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) :
    (EvaluationStart.caller request observed.logical).MTr (source.phase request)
      (events.filterMap (TransportEvent.visible request)) (target.phase request) := by
  have auth := AsyncAuthorityCall.project_to_authorityCall (trace_toAsync trace)
  have proj := authority_trace_to_start auth (trace_no_unavailable (request := request))
  simpa only [mapAuthorityPhase_toAsync, ← visible_eq_map_toAuthority] using proj

/-- A confirmation step identifies the exact active call, method and echoed
fields, and carries the original authority observation. -/
public theorem confirmation_matches {source target : State} {envelope : Envelope Profile}
    (step : (transport request observed).Tr source (.confirm envelope) target) :
    ∃ call, source = .pending call ∧ envelope.matches call request ∧
      observed call request (.accepted envelope.admission) ∧ target = .complete call envelope.admission := by
  change Step request observed source (.confirm envelope) target at step
  cases step with
  | confirm correlation heard => exact ⟨_, rfl, correlation, heard, rfl⟩

/-- Every future confirmation belongs to a call at or above the initial
state's lower bound. Method and request echoes alone cannot bypass the floor. -/
public theorem confirmation_callFloor {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) (envelope : Envelope Profile)
    (member : .confirm envelope ∈ events) : source.callFloor ≤ envelope.call := by
  have floor := AsyncAuthorityCall.confirmation_callFloor (trace_toAsync trace) envelope.toAsync
    (List.mem_map_of_mem (f := TransportEvent.toAsync) member)
  have hfloor : source.toAsync.callFloor = source.callFloor := by cases source <;> rfl
  exact hfloor ▸ floor

/-- An envelope from a retired physical call can never confirm over a later
finite suffix, even when the retry has the same logical invocation. -/
public theorem retired_call_never_confirms {retired : Nat} {target : State}
    {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr (.uncertain retired) events target)
    {envelope : Envelope Profile} (old : envelope.call = retired) : .confirm envelope ∉ events := by
  intro confirmed
  exact AsyncAuthorityCall.retired_call_never_confirms (trace_toAsync trace) old
    (List.mem_map_of_mem (f := TransportEvent.toAsync) confirmed)

/-- Every confirmation in a finite trace matches the logical request and is
supported by an authority observation for that request. -/
public theorem trace_confirmation_matches {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target)
    {envelope : Envelope Profile} (confirmed : .confirm envelope ∈ events) :
    envelope.matches envelope.call request ∧ observed envelope.call request (.accepted envelope.admission) := by
  obtain ⟨hmeta, _, heard⟩ := AsyncAuthorityCall.trace_confirmation_matches
    (trace_toAsync trace) (List.mem_map_of_mem (f := TransportEvent.toAsync) confirmed)
  exact ⟨⟨rfl, hmeta⟩, heard⟩

/-- A response for another method cannot confirm at any point in a trace. -/
public theorem wrong_method_never_confirms {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target)
    {envelope : Envelope Profile} (wrong : envelope.method ≠ .start) : .confirm envelope ∉ events := by
  intro confirmed
  exact AsyncAuthorityCall.wrong_meta_never_confirms (trace_toAsync trace)
    (fun h => wrong h.1) (List.mem_map_of_mem (f := TransportEvent.toAsync) confirmed)

/-- An incorrect echo of the logical attempt, profile, or operation cannot confirm when
the envelope has the active physical identity and the right method. -/
public theorem wrong_echo_never_confirms {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) {envelope : Envelope Profile}
    (wrong : envelope.attempt ≠ request.attempt ∨ envelope.profile ≠ request.profile ∨
      envelope.operation ≠ request.operation) :
    .confirm envelope ∉ events := by
  intro confirmed
  refine AsyncAuthorityCall.wrong_meta_never_confirms (trace_toAsync trace) ?_
    (List.mem_map_of_mem (f := TransportEvent.toAsync) confirmed)
  rintro ⟨_, sameAttempt, sameProfile, sameOperation⟩
  rcases wrong with attempt | profile | operation
  · exact attempt sameAttempt
  · exact profile sameProfile
  · exact operation sameOperation

/-- After consuming an admission, any later observations preserve the result.
In particular, arbitrarily many duplicate envelopes are invisible. -/
public theorem complete_stutters {retired : Nat} {admission : Admission} {target : State}
    {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr (.complete retired admission) events target) :
    target = .complete retired admission ∧ events.filterMap (TransportEvent.visible request) = [] := by
  obtain ⟨sameTarget, hidden⟩ := AsyncAuthorityCall.complete_stutters (trace_toAsync trace)
  exact ⟨State.toAsync_injective sameTarget, by rw [visible_eq_map_toAuthority, hidden]; rfl⟩

/-- For a concrete Start observation relation, a correlated bound confirmation
gives the original expected binding at the journal observation. -/
public theorem confirmation_records_expected_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding)
    (before after : Attempt → Option Binding) {source target : State} {envelope : Envelope Profile}
    (step : (transport request observed).Tr source (.confirm envelope) target)
    (authority : observed envelope.call request (.accepted envelope.admission) →
      EvaluationStart.observesWith journalBinding profiles before after request (.accepted envelope.admission))
    {binding : Binding} (expected : request.expectedBinding = some binding) :
    after request.attempt = some (journalBinding binding request.operation) := by
  obtain ⟨_, _, correlation, heard, _⟩ := confirmation_matches step
  rw [← correlation.1] at heard
  exact EvaluationStart.expected_journal_binding_recorded journalBinding profiles before after request
    envelope.admission expected (authority heard)

/-- A matched, authoritative refusal leaves the retained attempt unchanged.
An uncorroborated status can instead be modeled as a cut. -/
public theorem refusal_preserves_attempt (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    {source target : State} {call : Nat} {reason : Refusal}
    (step : (transport request observed).Tr source (.refuse call reason) target)
    (authority : observed call request (.refused reason) →
      EvaluationStart.observesWith journalBinding profiles before after request (.refused reason)) :
    after request.attempt = before request.attempt := by
  change Step request observed source (.refuse call reason) target at step
  cases step with
  | refuse _ _ heard =>
    exact EvaluationStart.refusal_preserves_attempt journalBinding profiles before after request reason (authority heard)

/-- A Start envelope whose method and echoes are formed from the exact request. -/
@[expose] public def Envelope.forStart (request : Request Profile Binding)
    (call : Nat) (admission : Admission) : Envelope Profile :=
  ⟨call, .start, request.attempt, request.profile, request.operation, admission⟩

/-- A different operation token can be discarded even when the call identity,
method, attempt, and profile all agree with the pending request. -/
public theorem wrong_operation_discards (request : Request Profile Binding)
    (observed : Observation Profile Binding) (call : Nat) (admission : Admission)
    (other : Option ByteArray) (wrong : other ≠ request.operation) :
    let envelope := { Envelope.forStart request call admission with operation := other }
    (transport request observed).Tr (.pending call) (.discard envelope) (.pending call) ∧
      ∀ {final events}, (transport request observed).MTr (.pending call) events final →
        .confirm envelope ∉ events := by
  refine ⟨Step.discard ?_, ?_⟩
  · rintro ⟨⟨_, _, _, _, sameOperation⟩, _⟩
    exact wrong sameOperation
  · intro _ _ trace
    exact wrong_echo_never_confirms trace (.inr (.inr wrong))

/-- Changing the call identity of an old admission can pass the envelope
comparison. It cannot turn evidence for call zero into evidence for call one. -/
public theorem relabelled_admission_never_confirms (request : Request Profile Binding) :
    let observation : Observation Profile Binding := fun call submitted reply =>
      call = 0 ∧ submitted = request ∧ reply = .accepted .admitted
    let relabelled := Envelope.forStart request 1 .admitted
    relabelled.matches 1 request ∧
      ∀ {target events}, (transport request observation).MTr (.pending 1) events target →
        .confirm relabelled ∉ events := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun trace confirmed => ?_⟩
  have heard := (trace_confirmation_matches trace confirmed).2
  exact Nat.noConfusion heard.1

/-- When both calls observe a replay, changing only the retired call number
gives exactly the current reply. The trace records values, so it cannot
distinguish their physical origins. -/
public theorem coincident_replay (request : Request Profile Binding) :
    let observed : Observation Profile Binding := fun call submitted reply =>
      call ≤ 1 ∧ submitted = request ∧ reply = .accepted .existing
    let retired := Envelope.forStart request 0 .existing
    let relabelled := { retired with call := 1 }
    relabelled = Envelope.forStart request 1 .existing ∧
      observed 0 request (.accepted retired.admission) ∧
      (transport request observed).MTr .ready
        [.submit 0, .cut 0, .submit 1, .discard retired, .confirm relabelled]
        (.complete 1 .existing) := by
  intro observed retired relabelled
  refine ⟨rfl, ⟨by decide, rfl, rfl⟩, .stepL Step.submit (.stepL (Step.cut 0) (.stepL (Step.retry 0) ?_))⟩
  refine .stepL (Step.discard ?_) (.stepL (Step.confirm ?_ ⟨le_rfl, rfl, rfl⟩) .refl)
  · simp [State.accepts, Envelope.matches, retired, Envelope.forStart]
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Same logical request, two physical calls. A delayed first-start response
and a duplicate replay response are discarded. The current replay confirms. -/
public theorem delayed_and_duplicate_reply (request : Request Profile Binding)
    (observed : Observation Profile Binding) (replayed : observed 1 request (.accepted .existing)) :
    let delayed := Envelope.forStart request 0 .admitted
    let current := Envelope.forStart request 1 .existing
    (transport request observed).MTr .ready
      [.submit 0, .cut 0, .submit 1, .discard delayed, .confirm current, .discard current]
      (.complete 1 .existing) := by
  refine .stepL Step.submit (.stepL (Step.cut 0) (.stepL (Step.retry 0) ?_))
  refine .stepL (Step.discard ?_) (.stepL (Step.confirm ?_ replayed) (.stepL (Step.discard ?_) .refl))
  · simp [State.accepts, Envelope.matches, Envelope.forStart]
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [State.accepts]

end Hydra.Protocol.AsyncEvaluationStart
