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

open AsyncAuthorityCall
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

/-- Physical Start dispatch. Only matching method and exact echoed fields
identify a confirmation. A refusal is a reason, not an admission envelope. -/
@[expose] public def dispatch : Dispatch (Request Profile Binding) Reply (Envelope Profile) Admission Refusal where
  call := Envelope.call
  matchesMeta _ request e := e.method = .start ∧ e.attempt = request.attempt ∧
    e.profile = request.profile ∧ e.operation = request.operation
  payload := Envelope.admission
  confirm := Reply.accepted
  refuse := Reply.refused

variable {request : Request Profile Binding} {observed : Observation (Request Profile Binding) Reply}

/-- Erase physical identity, but not evidence or the original Start reply. -/
public theorem project_trace {source target events}
    (trace : (dispatch.transport request observed).MTr source events target) :
    (AuthorityCall.caller request observed.logical EvaluationStart.retryable).MTr
      ((@dispatch Profile Binding).phase source) (events.filterMap (dispatch.visible request))
      ((@dispatch Profile Binding).phase target) :=
  AsyncAuthorityCall.project_trace trace rfl

/-- Responses to other methods can always be discarded. -/
public theorem wrong_method_discards (request : Request Profile Binding)
    (observed : Observation (Request Profile Binding) Reply) (state : State Admission Refusal)
    (envelope : Envelope Profile) (wrong : envelope.method ≠ .start) :
    (dispatch.transport request observed).Tr state (.discard envelope) state :=
  discard_of_bad_meta _ _ fun _ h => wrong h.1

/-- A wrong method or echo cannot confirm on any physical call. -/
public theorem wrong_echo_never_confirms {source target events}
    (trace : (dispatch.transport request observed).MTr source events target) {envelope : Envelope Profile}
    (wrong : envelope.method ≠ .start ∨ envelope.attempt ≠ request.attempt ∨
      envelope.profile ≠ request.profile ∨ envelope.operation ≠ request.operation) :
    .confirm envelope ∉ events :=
  wrong_meta_never_confirms trace fun ⟨m, a, p, o⟩ => by
    rcases wrong with h | h | h | h <;> exact h (by assumption)

/-- For a concrete Start observation relation, a correlated bound confirmation
gives the original expected binding at the journal observation. -/
public theorem confirmation_records_expected_binding (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    {source target : State Admission Refusal} {envelope : Envelope Profile}
    (step : (dispatch.transport request observed).Tr source (.confirm envelope) target)
    (authority : observed envelope.call request (.accepted envelope.admission) →
      EvaluationStart.observesWith journalBinding profiles before after request (.accepted envelope.admission))
    {binding : Binding} (expected : request.expectedBinding = some binding) :
    after request.attempt = some (journalBinding binding request.operation) := by
  obtain ⟨_, _, heard, _⟩ := confirmation_matches step
  exact EvaluationStart.expected_journal_binding_recorded journalBinding profiles before after request
    envelope.admission expected (authority heard)

/-- A matched, authoritative refusal leaves the retained attempt unchanged. -/
public theorem refusal_preserves_attempt (journalBinding : Binding → Option ByteArray → Binding)
    (profiles : Profile → Option Binding) (before after : Attempt → Option Binding)
    {source target : State Admission Refusal} {call : Nat} {reason : Refusal}
    (step : (dispatch.transport request observed).Tr source (.refuse call reason) target)
    (authority : observed call request (.refused reason) →
      EvaluationStart.observesWith journalBinding profiles before after request (.refused reason)) :
    after request.attempt = before request.attempt := by
  cases step with
  | refuse _ _ h =>
    exact EvaluationStart.refusal_preserves_attempt journalBinding profiles before after request reason (authority h)

/-- A Start envelope whose method and echoes are formed from the exact request. -/
@[expose] public def Envelope.forStart (request : Request Profile Binding)
    (call : Nat) (admission : Admission) : Envelope Profile :=
  ⟨call, .start, request.attempt, request.profile, request.operation, admission⟩

/-- A different operation token can be discarded even when all other fields match. -/
public theorem wrong_operation_discards (request : Request Profile Binding)
    (observed : Observation (Request Profile Binding) Reply) (call : Nat) (admission : Admission)
    (other : Option ByteArray) (wrong : other ≠ request.operation) :
    let envelope := { Envelope.forStart request call admission with operation := other }
    (dispatch.transport request observed).Tr (.pending call) (.discard envelope) (.pending call) ∧
      ∀ {final events}, (dispatch.transport request observed).MTr (.pending call) events final →
        .confirm envelope ∉ events :=
  ⟨Step.discard (fun ⟨⟨_, _, _, _, same⟩, _⟩ => wrong same),
    fun trace => wrong_echo_never_confirms trace (.inr (.inr (.inr wrong)))⟩

/-- Changing the call identity of an old admission cannot turn call-0 evidence into call-1 evidence. -/
public theorem relabelled_admission_never_confirms (request : Request Profile Binding) :
    let observation : Observation (Request Profile Binding) Reply := fun call submitted reply =>
      call = 0 ∧ submitted = request ∧ reply = .accepted .admitted
    let relabelled := Envelope.forStart request 1 .admitted
    dispatch.correlates 1 request relabelled ∧
      ∀ {target events}, (dispatch.transport request observation).MTr (.pending 1) events target →
        .confirm relabelled ∉ events :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun trace c => Nat.noConfusion (trace_confirmation_matches trace c).2.1⟩

/-- When both calls observe a replay, relabelling the retired call number yields the current reply. -/
public theorem coincident_replay (request : Request Profile Binding) :
    let observed : Observation (Request Profile Binding) Reply := fun call submitted reply =>
      call ≤ 1 ∧ submitted = request ∧ reply = .accepted .existing
    let retired := Envelope.forStart request 0 .existing
    let relabelled := { retired with call := 1 }
    relabelled = Envelope.forStart request 1 .existing ∧
      observed 0 request (.accepted retired.admission) ∧
      (dispatch.transport request observed).MTr .ready
        [.submit 0, .cut 0, .submit 1, .discard retired, .confirm relabelled]
        (.complete 1 .existing) :=
  ⟨rfl, ⟨by decide, rfl, rfl⟩, .stepL .submit (.stepL (.cut 0) (.stepL (.retry 0)
    (.stepL (.discard (by simp [State.accepts, Dispatch.correlates, dispatch, Envelope.forStart]))
      (.stepL (.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨le_rfl, rfl, rfl⟩) .refl))))⟩

/-- Delayed first-start and duplicate replay responses are discarded; the current replay confirms. -/
public theorem delayed_and_duplicate_reply (request : Request Profile Binding)
    (observed : Observation (Request Profile Binding) Reply) (replayed : observed 1 request (.accepted .existing)) :
    let delayed := Envelope.forStart request 0 .admitted
    let current := Envelope.forStart request 1 .existing
    (dispatch.transport request observed).MTr .ready
      [.submit 0, .cut 0, .submit 1, .discard delayed, .confirm current, .discard current]
      (.complete 1 .existing) :=
  .stepL .submit (.stepL (.cut 0) (.stepL (.retry 0)
    (.stepL (.discard (by simp [State.accepts, Dispatch.correlates, dispatch, Envelope.forStart]))
      (.stepL (.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ replayed) (.stepL (.discard (by simp [State.accepts])) .refl)))))

end Hydra.Protocol.AsyncEvaluationStart
