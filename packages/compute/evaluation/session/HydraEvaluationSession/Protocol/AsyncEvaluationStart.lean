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

private abbrev Meta (Profile : Type) := Method × Attempt × Profile × Option ByteArray
private def matchMeta (_ : Nat) (r : Request Profile Binding) (m : Meta Profile) : Prop :=
  m.1 = .start ∧ m.2.1 = r.attempt ∧ m.2.2.1 = r.profile ∧ m.2.2.2 = r.operation
private def isAdm : Reply → Prop | .accepted _ => True | _ => False
private def isRef : Reply → Prop | .refused _ => True | _ => False
private def Envelope.toAsync (e : Envelope Profile) : AsyncAuthorityCall.Envelope Reply (Meta Profile) :=
  ⟨e.call, (e.method, e.attempt, e.profile, e.operation), .accepted e.admission⟩
private def State.toAsync : State → AsyncAuthorityCall.State Reply
  | .ready => .ready | .pending c => .pending c | .uncertain r => .uncertain r
  | .complete r a => .complete r (.accepted a) | .refused r x => .refused r (.refused x)
private def TransportEvent.toAsync : TransportEvent Profile → AsyncAuthorityCall.Event Reply (Meta Profile)
  | .submit c => .submit c | .cut c => .cut c | .confirm e => .confirm e.toAsync
  | .refuse c x => .refuse c (.refused x) | .discard e => .discard e.toAsync
private theorem toAsync_inj : Function.Injective State.toAsync := by
  intro a b h; cases a <;> cases b <;> simp [State.toAsync] at h ⊢ <;> exact h
private theorem step_toAsync {s t : State} {ev : TransportEvent Profile}
    (step : Step request observed s ev t) :
    (AsyncAuthorityCall.transport (matchMeta (Profile := Profile) (Binding := Binding))
      isAdm isRef request observed).Tr s.toAsync ev.toAsync t.toAsync := by
  cases step with
  | submit => exact .submit
  | retry r => exact .retry r
  | cut c => exact .cut c
  | confirm corr heard => exact .confirm ⟨corr.1, corr.2⟩ trivial heard
  | refuse c x heard => exact .refuse c (Reply.refused x) trivial heard
  | discard unconf =>
    refine .discard fun ⟨acc, _, heard⟩ => unconf ⟨?_, heard⟩
    cases s <;> simp [State.toAsync, AsyncAuthorityCall.State.accepts, Envelope.toAsync, matchMeta] at acc
    exact acc
private theorem trace_toAsync {s t : State} {evs : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr s evs t) :
    (AsyncAuthorityCall.transport (matchMeta (Profile := Profile) (Binding := Binding))
      isAdm isRef request observed).MTr s.toAsync (evs.map TransportEvent.toAsync) t.toAsync := by
  induction trace with | refl => exact .refl | stepL h _ ih => exact .stepL (step_toAsync h) ih
private def mapEv : AuthorityCall.Event (Request Profile Binding) Reply → EvaluationStart.Event Profile Binding
  | .call r => .submit r | .cut _ => .cut | .response _ reply => .response reply
private def mapPh (r : Request Profile Binding) : AuthorityCall.Phase Reply → EvaluationStart.Phase r
  | .ready => .ready | .awaiting => .awaiting | .uncertain => .uncertain
  | .answered (.accepted .admitted) => .admitted | .answered (.accepted .existing) => .existing
  | .answered (.refused x) => .refused x | .answered .unavailable => .uncertain
private theorem vis_eq (evs : List (TransportEvent Profile)) :
    evs.filterMap (TransportEvent.visible request) =
      ((evs.map TransportEvent.toAsync).filterMap (AsyncAuthorityCall.Event.toAuthority request)).map mapEv := by
  induction evs with
  | nil => rfl
  | cons e es ih => cases e <;> simp [List.filterMap_cons, TransportEvent.visible, TransportEvent.toAsync, Envelope.toAsync,
      AsyncAuthorityCall.Event.toAuthority, mapEv, ih]

/-- Discarding preserves the exact state and requires either a mismatch
or missing evidence for that physical call. -/
public theorem discard_iff {source target : State} {envelope : Envelope Profile} :
    (transport request observed).Tr source (.discard envelope) target ↔
      target = source ∧ ¬ (source.accepts request envelope ∧
        observed envelope.call request (.accepted envelope.admission)) := by
  constructor
  · intro step
    obtain ⟨hT, hU⟩ := AsyncAuthorityCall.discard_iff.mp (step_toAsync step)
    exact ⟨toAsync_inj hT, fun ⟨acc, h⟩ => hU ⟨by
      cases source with
      | pending c => simpa [State.toAsync, AsyncAuthorityCall.State.accepts, Envelope.toAsync,
          matchMeta, State.accepts, Envelope.matches] using acc
      | _ => simp [State.accepts] at acc, trivial, h⟩⟩
  · rintro ⟨rfl, h⟩; exact .discard h

/-- A reply to another method can be discarded in every Start state. -/
public theorem wrong_method_discards (request : Request Profile Binding)
    (observed : Observation Profile Binding) (state : State) (envelope : Envelope Profile)
    (wrong : envelope.method ≠ .start) :
    (transport request observed).Tr state (.discard envelope) state :=
  discard_iff.mpr ⟨rfl, fun ⟨acc, _⟩ => by cases state <;> simp [State.accepts, Envelope.matches, wrong] at acc⟩

/-- Erasing physical call identities and discarded packets projects every
finite transport trace to a trace of the existing evaluator Start session. -/
public theorem project_trace {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) :
    (EvaluationStart.caller request observed.logical).MTr (source.phase request)
      (events.filterMap (TransportEvent.visible request)) (target.phase request) := by
  have auth := AsyncAuthorityCall.project_to_authorityCall (trace_toAsync trace)
  have noUnavail : ∀ ev ∈ (events.map TransportEvent.toAsync).filterMap
      (AsyncAuthorityCall.Event.toAuthority request), ev ≠ .response request .unavailable := by
    rintro ev mem; simp only [List.mem_filterMap, List.mem_map] at mem
    obtain ⟨_, ⟨e, _, rfl⟩, heq⟩ := mem
    cases e <;> simp [TransportEvent.toAsync, AsyncAuthorityCall.Event.toAuthority] at heq <;>
      exact fun h => by subst heq; cases h
  have lift : ∀ {b a} {es}, (AuthorityCall.caller request (observed.logical request)).MTr b es a →
      (∀ ev ∈ es, ev ≠ .response request .unavailable) →
      (EvaluationStart.caller request observed.logical).MTr (mapPh request b) (es.map mapEv) (mapPh request a) := by
    intro b a es tr; induction tr with
    | refl => exact fun _ => .refl
    | stepL first _ ih =>
      intro hno; obtain ⟨msg, rfl⟩ := first; have tail := ih (fun ev m => hno ev (List.mem_cons_of_mem _ m))
      cases msg with
      | request => exact .stepL ⟨.request, rfl⟩ tail
      | retry => exact .stepL ⟨.retry, rfl⟩ tail
      | transportCut => exact .stepL ⟨.cut, rfl⟩ tail
      | response reply h => cases reply with
        | accepted adm => cases adm <;> exact .stepL ⟨by constructor; exact h, rfl⟩ tail
        | refused x => exact .stepL ⟨.refused x h, rfl⟩ tail
        | unavailable => exact absurd rfl (hno _ List.mem_cons_self)
  have hph : ∀ s : State, mapPh request s.toAsync.toAuthorityPhase = s.phase request := by
    intro s; cases s with | complete _ a => cases a <;> rfl | _ => rfl
  simpa only [hph, ← vis_eq] using lift auth noUnavail

/-- A confirmation step identifies the exact active call, method and echoed
fields, and carries the original authority observation. -/
public theorem confirmation_matches {source target : State} {envelope : Envelope Profile}
    (step : (transport request observed).Tr source (.confirm envelope) target) :
    ∃ call, source = .pending call ∧ envelope.matches call request ∧
      observed call request (.accepted envelope.admission) ∧ target = .complete call envelope.admission := by
  change Step request observed source (.confirm envelope) target at step
  cases step with | confirm c h => exact ⟨_, rfl, c, h, rfl⟩

/-- Every future confirmation belongs to a call at or above the initial
state's lower bound. Method and request echoes alone cannot bypass the floor. -/
public theorem confirmation_callFloor {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) (envelope : Envelope Profile)
    (member : .confirm envelope ∈ events) : source.callFloor ≤ envelope.call :=
  (show source.toAsync.callFloor = source.callFloor by cases source <;> rfl) ▸
    AsyncAuthorityCall.confirmation_callFloor (trace_toAsync trace) envelope.toAsync
      (List.mem_map_of_mem (f := TransportEvent.toAsync) member)

/-- An envelope from a retired physical call can never confirm over a later
finite suffix, even when the retry has the same logical invocation. -/
public theorem retired_call_never_confirms {retired : Nat} {target : State}
    {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr (.uncertain retired) events target)
    {envelope : Envelope Profile} (old : envelope.call = retired) : .confirm envelope ∉ events := fun c =>
  AsyncAuthorityCall.retired_call_never_confirms (trace_toAsync trace) old
    (List.mem_map_of_mem (f := TransportEvent.toAsync) c)

/-- Every confirmation in a finite trace matches the logical request and is
supported by an authority observation for that request. -/
public theorem trace_confirmation_matches {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target)
    {envelope : Envelope Profile} (confirmed : .confirm envelope ∈ events) :
    envelope.matches envelope.call request ∧ observed envelope.call request (.accepted envelope.admission) :=
  let ⟨hm, _, h⟩ := AsyncAuthorityCall.trace_confirmation_matches (trace_toAsync trace)
    (List.mem_map_of_mem (f := TransportEvent.toAsync) confirmed)
  ⟨⟨rfl, hm⟩, h⟩

/-- A response for another method cannot confirm at any point in a trace. -/
public theorem wrong_method_never_confirms {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target)
    {envelope : Envelope Profile} (wrong : envelope.method ≠ .start) : .confirm envelope ∉ events := fun c =>
  AsyncAuthorityCall.wrong_meta_never_confirms (trace_toAsync trace) (fun h => wrong h.1)
    (List.mem_map_of_mem (f := TransportEvent.toAsync) c)

/-- An incorrect echo of the logical attempt, profile, or operation cannot confirm when
the envelope has the active physical identity and the right method. -/
public theorem wrong_echo_never_confirms {source target : State} {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr source events target) {envelope : Envelope Profile}
    (wrong : envelope.attempt ≠ request.attempt ∨ envelope.profile ≠ request.profile ∨
      envelope.operation ≠ request.operation) :
    .confirm envelope ∉ events := fun c =>
  AsyncAuthorityCall.wrong_meta_never_confirms (trace_toAsync trace) (fun ⟨_, a, p, o⟩ => by
    rcases wrong with h | h | h <;> exact h (by assumption))
    (List.mem_map_of_mem (f := TransportEvent.toAsync) c)

/-- After consuming an admission, any later observations preserve the result.
In particular, arbitrarily many duplicate envelopes are invisible. -/
public theorem complete_stutters {retired : Nat} {admission : Admission} {target : State}
    {events : List (TransportEvent Profile)}
    (trace : (transport request observed).MTr (.complete retired admission) events target) :
    target = .complete retired admission ∧ events.filterMap (TransportEvent.visible request) = [] := by
  obtain ⟨sameT, hidden⟩ := AsyncAuthorityCall.complete_stutters (trace_toAsync trace)
  exact ⟨toAsync_inj sameT, by rw [vis_eq, hidden]; rfl⟩

/-- For a concrete Start observation relation, a correlated bound confirmation
gives the original expected binding at the journal observation. -/
public theorem confirmation_records_expected_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    {source target : State} {envelope : Envelope Profile}
    (step : (transport request observed).Tr source (.confirm envelope) target)
    (authority : observed envelope.call request (.accepted envelope.admission) →
      EvaluationStart.observesWith journalBinding profiles before after request (.accepted envelope.admission))
    {binding : Binding} (expected : request.expectedBinding = some binding) :
    after request.attempt = some (journalBinding binding request.operation) := by
  obtain ⟨_, _, corr, heard, _⟩ := confirmation_matches step; rw [← corr.1] at heard
  exact EvaluationStart.expected_journal_binding_recorded journalBinding profiles before after request
    envelope.admission expected (authority heard)

/-- A matched, authoritative refusal leaves the retained attempt unchanged. -/
public theorem refusal_preserves_attempt (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    {source target : State} {call : Nat} {reason : Refusal}
    (step : (transport request observed).Tr source (.refuse call reason) target)
    (authority : observed call request (.refused reason) →
      EvaluationStart.observesWith journalBinding profiles before after request (.refused reason)) :
    after request.attempt = before request.attempt := by
  change Step request observed source (.refuse call reason) target at step
  cases step with
  | refuse _ _ h => exact EvaluationStart.refusal_preserves_attempt journalBinding profiles before after request reason (authority h)

/-- A Start envelope whose method and echoes are formed from the exact request. -/
@[expose] public def Envelope.forStart (request : Request Profile Binding)
    (call : Nat) (admission : Admission) : Envelope Profile :=
  ⟨call, .start, request.attempt, request.profile, request.operation, admission⟩

/-- A different operation token can be discarded even when all other fields match. -/
public theorem wrong_operation_discards (request : Request Profile Binding)
    (observed : Observation Profile Binding) (call : Nat) (admission : Admission)
    (other : Option ByteArray) (wrong : other ≠ request.operation) :
    let envelope := { Envelope.forStart request call admission with operation := other }
    (transport request observed).Tr (.pending call) (.discard envelope) (.pending call) ∧
      ∀ {final events}, (transport request observed).MTr (.pending call) events final →
        .confirm envelope ∉ events :=
  ⟨Step.discard (fun ⟨⟨_, _, _, _, same⟩, _⟩ => wrong same),
    fun trace => wrong_echo_never_confirms trace (.inr (.inr wrong))⟩

/-- Changing the call identity of an old admission cannot turn call-0 evidence into call-1 evidence. -/
public theorem relabelled_admission_never_confirms (request : Request Profile Binding) :
    let observation : Observation Profile Binding := fun call submitted reply =>
      call = 0 ∧ submitted = request ∧ reply = .accepted .admitted
    let relabelled := Envelope.forStart request 1 .admitted
    relabelled.matches 1 request ∧
      ∀ {target events}, (transport request observation).MTr (.pending 1) events target →
        .confirm relabelled ∉ events :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun trace c => Nat.noConfusion (trace_confirmation_matches trace c).2.1⟩

/-- When both calls observe a replay, relabelling the retired call number yields the current reply. -/
public theorem coincident_replay (request : Request Profile Binding) :
    let observed : Observation Profile Binding := fun call submitted reply =>
      call ≤ 1 ∧ submitted = request ∧ reply = .accepted .existing
    let retired := Envelope.forStart request 0 .existing
    let relabelled := { retired with call := 1 }
    relabelled = Envelope.forStart request 1 .existing ∧
      observed 0 request (.accepted retired.admission) ∧
      (transport request observed).MTr .ready
        [.submit 0, .cut 0, .submit 1, .discard retired, .confirm relabelled]
        (.complete 1 .existing) :=
  ⟨rfl, ⟨by decide, rfl, rfl⟩, .stepL .submit (.stepL (.cut 0) (.stepL (.retry 0)
    (.stepL (.discard (by simp [State.accepts, Envelope.matches, Envelope.forStart]))
      (.stepL (.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨le_rfl, rfl, rfl⟩) .refl))))⟩

/-- Delayed first-start and duplicate replay responses are discarded; the current replay confirms. -/
public theorem delayed_and_duplicate_reply (request : Request Profile Binding)
    (observed : Observation Profile Binding) (replayed : observed 1 request (.accepted .existing)) :
    let delayed := Envelope.forStart request 0 .admitted
    let current := Envelope.forStart request 1 .existing
    (transport request observed).MTr .ready
      [.submit 0, .cut 0, .submit 1, .discard delayed, .confirm current, .discard current]
      (.complete 1 .existing) :=
  .stepL .submit (.stepL (.cut 0) (.stepL (.retry 0)
    (.stepL (.discard (by simp [State.accepts, Envelope.matches, Envelope.forStart]))
      (.stepL (.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ replayed) (.stepL (.discard (by simp [State.accepts])) .refl)))))

end Hydra.Protocol.AsyncEvaluationStart
