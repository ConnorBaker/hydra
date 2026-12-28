module

public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
public import HydraSessions.AuthorityCall
import all HydraSessions.AuthorityCall

/-!
Generic call-ID correlation and stale-reply discard for one logical authority
call over an asynchronous transport. Retrying after a cut allocates a strictly
larger physical call identity; responses bearing retired identities, mismatched
metadata, or missing authority evidence are discarded without changing state.
-/

namespace Hydra.Protocol.AsyncAuthorityCall

open Cslib

/-- A protocol identifies the physical call, checks its echoed metadata,
and maps typed confirmations and refusals to logical replies. Their images
need not be disjoint in general. Evaluator Start uses distinct constructors. -/
public structure Dispatch (Request Reply Envelope Positive Negative : Type) where
  call : Envelope → Nat
  matchesMeta : Nat → Request → Envelope → Prop
  payload : Envelope → Positive
  confirm : Positive → Reply
  refuse : Negative → Reply

variable {Request Reply Envelope Positive Negative : Type}

/-- Supplied authority evidence for an observation on one physical call. -/
public abbrev Observation (Request Reply : Type) := Nat → Request → Reply → Prop

/-- Erase the physical call identity, retaining the logical observation relation. -/
@[expose] public def Observation.logical {Request Reply : Type}
    (observed : Observation Request Reply) : Request → Reply → Prop :=
  fun request reply => ∃ call, observed call request reply

/-- Caller transport state tracking the active or most recently retired call ID. -/
public inductive State (Positive Negative : Type) where
  /-- The caller may issue its initial physical call. -/
  | ready
  /-- Physical call `call` is active and awaiting a response. -/
  | pending (call : Nat)
  /-- Physical call `retired` ended without confirmation and may be retried. -/
  | uncertain (retired : Nat)
  /-- Physical call `retired` completed with a confirmed reply. -/
  | complete (retired : Nat) (reply : Positive)
  /-- Physical call `retired` ended with a confirmed refusal. -/
  | refused (retired : Nat) (reason : Negative)

/-- Smallest physical call index eligible for any subsequent confirmation. -/
@[expose] public def State.callFloor : State Positive Negative → Nat
  | .ready => 0
  | .pending call => call
  | .uncertain retired | .complete retired _ | .refused retired _ => retired + 1

/-- Transport-level events for one correlated logical authority call. -/
public inductive Event (Envelope Negative : Type) where
  /-- Submit the initial or retried physical call with identity `call`. -/
  | submit (call : Nat)
  /-- Retire the active physical call without a confirmed outcome. -/
  | cut (call : Nat)
  /-- Consume a correlated, authoritative confirming reply. -/
  | confirm (envelope : Envelope)
  /-- Consume an authoritative refusal on the active call. -/
  | refuse (call : Nat) (reason : Negative)
  /-- Discard a stale, mismatched, duplicate, or unsupported envelope. -/
  | discard (envelope : Envelope)

variable (p : Dispatch Request Reply Envelope Positive Negative)

/-- Correlation includes physical identity as well as application metadata. -/
@[expose] public def Dispatch.correlates (call : Nat) (request : Request) (e : Envelope) : Prop :=
  p.call e = call ∧ p.matchesMeta call request e

/-- Only a matching active call accepts an envelope. -/
@[expose] public def State.accepts (request : Request) (e : Envelope) : State Positive Negative → Prop
  | .pending call => p.correlates call request e
  | _ => False

/-- Hide transport identities and discarded envelopes. -/
@[expose] public def Dispatch.visible (request : Request) :
    Event Envelope Negative → Option (AuthorityCall.Event Request (fun _ => Reply))
  | .submit _ => some (.call request)
  | .cut _ => some (.cut request)
  | .confirm e => some (.response request (p.confirm (p.payload e)))
  | .refuse _ reason => some (.response request (p.refuse reason))
  | .discard _ => none

/-- Forget physical call identities and project outcomes through the supplied maps. -/
@[expose] public def Dispatch.phase : State Positive Negative → AuthorityCall.Phase Reply
  | .ready => .ready
  | .pending _ => .awaiting
  | .uncertain _ => .uncertain
  | .complete _ reply => .answered (p.confirm reply)
  | .refused _ reason => .answered (p.refuse reason)

/-- Retry allocates a fresh call. Only correlated, supported outcomes can
confirm the request. A discard changes neither the call nor its result. -/
public inductive Step (request : Request) (observed : Observation Request Reply) :
    State Positive Negative → Event Envelope Negative → State Positive Negative → Prop where
  | submit : Step request observed .ready (.submit 0) (.pending 0)
  | retry (retired : Nat) : Step request observed (.uncertain retired)
      (.submit (retired + 1)) (.pending (retired + 1))
  | cut (call : Nat) : Step request observed (.pending call) (.cut call) (.uncertain call)
  | confirm {call : Nat} {e : Envelope} (correlation : p.correlates call request e)
      (heard : observed call request (p.confirm (p.payload e))) :
      Step request observed (.pending call) (.confirm e) (.complete call (p.payload e))
  | refuse (call : Nat) (reason : Negative) (heard : observed call request (p.refuse reason)) :
      Step request observed (.pending call) (.refuse call reason) (.refused call reason)
  | discard {state : State Positive Negative} {e : Envelope}
      (unconfirmed : ¬ (state.accepts p request e ∧ observed (p.call e) request (p.confirm (p.payload e)))) :
      Step request observed state (.discard e) state

/-- CSLib LTS of the physical protocol. -/
@[expose] public def Dispatch.transport (request : Request) (observed : Observation Request Reply) :
    LTS (State Positive Negative) (Event Envelope Negative) :=
  ⟨Step p request observed⟩

variable {p} {request : Request} {observed : Observation Request Reply}

/-- Discarding leaves the state unchanged and requires a correlation or evidence failure. -/
public theorem discard_iff {source target : State Positive Negative} {e : Envelope} :
    (p.transport request observed).Tr source (.discard e) target ↔
      target = source ∧ ¬ (source.accepts p request e ∧ observed (p.call e) request (p.confirm (p.payload e))) := by
  constructor
  · intro step; cases step with | discard h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact .discard h

/-- Unmatched metadata can be discarded even on a pending call. -/
public theorem discard_of_bad_meta (state : State Positive Negative) (e : Envelope)
    (bad : ∀ call, ¬ p.matchesMeta call request e) :
    (p.transport request observed).Tr state (.discard e) state := by
  refine .discard ?_
  rintro ⟨accepts, _⟩
  cases state with
  | pending call => exact bad call accepts.2
  | _ => cases accepts

/-- Confirmation identifies the exact active call, including its supporting evidence. -/
public theorem confirmation_matches {source target : State Positive Negative} {e : Envelope}
    (step : (p.transport request observed).Tr source (.confirm e) target) :
    source = .pending (p.call e) ∧ p.correlates (p.call e) request e ∧
    observed (p.call e) request (p.confirm (p.payload e)) ∧ target = .complete (p.call e) (p.payload e) := by
  cases step with
  | confirm corr heard => rw [corr.1]; exact ⟨rfl, corr, heard, rfl⟩

/-- Every transport transition is monotone in `State.callFloor`. -/
public theorem callFloor_le_step {source target : State Positive Negative} {event : Event Envelope Negative}
    (step : Step p request observed source event target) :
    source.callFloor ≤ target.callFloor := by
  cases step <;> simp [State.callFloor]

/-- Every confirmation in a finite trace carries a call index at or above the
initial state's `callFloor`. -/
public theorem confirmation_callFloor {source target : State Positive Negative}
    {events : List (Event Envelope Negative)}
    (trace : (p.transport request observed).MTr
      source events target)
    (envelope : Envelope) (member : .confirm envelope ∈ events) :
    source.callFloor ≤ p.call envelope := by
  induction trace with
  | refl => simp at member
  | stepL first _ later =>
    rcases List.mem_cons.mp member with head | tail
    · subst head
      obtain ⟨rfl, _⟩ := confirmation_matches first
      exact le_rfl
    · exact (callFloor_le_step first).trans (later tail)

/-- An envelope bearing a retired call identity can never confirm along any suffix. -/
public theorem retired_call_never_confirms {retired : Nat} {target : State Positive Negative}
    {events : List (Event Envelope Negative)}
    (trace : (p.transport request observed).MTr
      (.uncertain retired) events target)
    {envelope : Envelope} (old : p.call envelope = retired) :
    .confirm envelope ∉ events := by
  intro confirmed
  have floor := confirmation_callFloor trace envelope confirmed
  exact Nat.not_succ_le_self retired (old ▸ floor)

/-- Every confirmation in a finite trace carries correlated metadata and
an observation for its own physical identity. -/
public theorem trace_confirmation_matches {source target events}
    (trace : (p.transport request observed).MTr source events target)
    {e : Envelope} (confirmed : .confirm e ∈ events) :
    p.correlates (p.call e) request e ∧ observed (p.call e) request (p.confirm (p.payload e)) := by
  induction trace with
  | refl => simp at confirmed
  | stepL first _ later =>
    rcases List.mem_cons.mp confirmed with rfl | tail
    · obtain ⟨_, corr, heard, _⟩ := confirmation_matches first
      exact ⟨corr, heard⟩
    · exact later tail

/-- Bad metadata precludes confirmation anywhere in the trace. -/
public theorem wrong_meta_never_confirms {source target events}
    (trace : (p.transport request observed).MTr source events target)
    {e : Envelope} (bad : ¬ p.matchesMeta (p.call e) request e) : .confirm e ∉ events :=
  fun h => bad (trace_confirmation_matches trace h).1.2

private theorem complete_step {retired : Nat} {reply : Positive} {target : State Positive Negative}
    {event : Event Envelope Negative}
    (step : Step p request observed
      (.complete retired reply) event target) :
    target = .complete retired reply ∧ p.visible request event = none := by
  cases step with
  | discard _ => exact ⟨rfl, rfl⟩

/-- Once a confirming reply is consumed, all subsequent steps stutter and are invisible. -/
public theorem complete_stutters {retired : Nat} {reply : Positive} {target : State Positive Negative}
    {events : List (Event Envelope Negative)}
    (trace : (p.transport request observed).MTr
      (.complete retired reply) events target) :
    target = .complete retired reply ∧
      events.filterMap (p.visible request) = [] := by
  generalize sameSource : State.complete retired reply = source at trace
  induction trace with
  | refl => exact ⟨rfl, rfl⟩
  | @stepL before _ _ _ _ first _ later =>
    subst before
    obtain ⟨sameMiddle, hidden⟩ := complete_step first
    obtain ⟨sameTarget, tail⟩ := later sameMiddle.symm
    exact ⟨sameTarget.trans sameMiddle, by simp [hidden, tail]⟩

/-- Erasing identities and discards projects any physical trace to the
logical session, for any policy permitting retries after a cut. -/
public theorem project_trace {source target events}
    (trace : (p.transport request observed).MTr source events target)
    {retryable : Request → Option Reply → Bool} (allowed : retryable request none) :
    (AuthorityCall.caller request observed.logical retryable).MTr (p.phase source)
      (events.filterMap (p.visible request)) (p.phase target) := by
  let labels := Language.Hom.lift fun ev => (p.visible request ev).toList
  have sim : (p.transport request observed).IsSimulationMap
      ((AuthorityCall.caller request observed.logical retryable).mapHom labels) p.phase := by
    intro before ev after step
    simp only [LTS.mapHom_tr, labels, Language.Hom.lift_eq_flatMap]
    cases step with
    | submit => exact .stepL ⟨.request, rfl⟩ .refl
    | retry _ => exact .stepL ⟨.retry allowed, rfl⟩ .refl
    | cut _ => exact .stepL ⟨.transportCut, rfl⟩ .refl
    | confirm _ heard | refuse _ _ heard => exact .stepL ⟨.response _ ⟨_, heard⟩, rfl⟩ .refl
    | discard _ => exact .refl
  simpa only [labels, Language.Hom.lift_eq_flatMap, List.filterMap_eq_flatMap_toList] using
    LTS.mapHom_mTr.mp (sim.sim_trace trace)

end Hydra.Protocol.AsyncAuthorityCall
