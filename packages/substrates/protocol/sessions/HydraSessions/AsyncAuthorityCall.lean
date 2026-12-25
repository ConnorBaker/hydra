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

/-- A decoded response paired with its physical call identity and metadata. -/
public structure Envelope (Reply Meta : Type) where
  /-- Correlation identity of the physical RPC, unique across retries and reconnects. -/
  call : Nat
  /-- Protocol-specific dispatch context and echoed request fields. -/
  context : Meta
  /-- Decoded reply carried by this response. -/
  reply : Reply

/-- Supplied authority evidence for an observation on one physical call. -/
public abbrev Observation (Request Reply : Type) := Nat → Request → Reply → Prop

/-- Erase the physical call identity, retaining the logical observation relation. -/
@[expose] public def Observation.logical {Request Reply : Type}
    (observed : Observation Request Reply) : Request → Reply → Prop :=
  fun request reply => ∃ call, observed call request reply

/-- Caller transport state tracking the active or most recently retired call ID. -/
public inductive State (Reply : Type) where
  /-- The caller may issue its initial physical call. -/
  | ready
  /-- Physical call `call` is active and awaiting a response. -/
  | pending (call : Nat)
  /-- Physical call `retired` ended without confirmation and may be retried. -/
  | uncertain (retired : Nat)
  /-- Physical call `retired` completed with a confirmed reply. -/
  | complete (retired : Nat) (reply : Reply)
  /-- Physical call `retired` ended with a confirmed refusal. -/
  | refused (retired : Nat) (reply : Reply)

/-- Smallest physical call index eligible for any subsequent confirmation. -/
@[expose] public def State.callFloor {Reply : Type} : State Reply → Nat
  | .ready => 0
  | .pending call => call
  | .uncertain retired | .complete retired _ | .refused retired _ => retired + 1

/-- Only an active call whose metadata matches `matchesMeta` can accept an envelope. -/
@[expose] public def State.accepts {Request Reply Meta : Type}
    (matchesMeta : Nat → Request → Meta → Prop)
    (state : State Reply) (request : Request) (envelope : Envelope Reply Meta) : Prop :=
  match state with
  | .pending call => envelope.call = call ∧ matchesMeta call request envelope.context
  | _ => False

/-- Transport-level events for one correlated logical authority call. -/
public inductive Event (Reply Meta : Type) where
  /-- Submit the initial or retried physical call with identity `call`. -/
  | submit (call : Nat)
  /-- Retire the active physical call without a confirmed outcome. -/
  | cut (call : Nat)
  /-- Consume a correlated, authoritative confirming reply. -/
  | confirm (envelope : Envelope Reply Meta)
  /-- Consume an authoritative refusal on the active call. -/
  | refuse (call : Nat) (reply : Reply)
  /-- Discard a stale, mismatched, duplicate, or unsupported envelope. -/
  | discard (envelope : Envelope Reply Meta)

/-- Erase transport details, mapping events to `Option (AuthorityCall.Event Request Reply)`. -/
@[expose] public def Event.toAuthority {Request Reply Meta : Type} (request : Request) :
    Event Reply Meta → Option (AuthorityCall.Event Request Reply)
  | .submit _ => some (.call request)
  | .cut _ => some (.cut request)
  | .confirm envelope => some (.response request envelope.reply)
  | .refuse _ reply => some (.response request reply)
  | .discard _ => none

/-- Forget transport identities, retaining the corresponding `AuthorityCall.Phase`. -/
@[expose] public def State.toAuthorityPhase {Reply : Type} : State Reply → AuthorityCall.Phase Reply
  | .ready => .ready
  | .pending _ => .awaiting
  | .uncertain _ => .uncertain
  | .complete _ reply => .answered reply
  | .refused _ reply => .answered reply

/-- Transport transitions for one logical authority call with monotonic call IDs,
metadata correlation, and silent discard of stale or unsupported envelopes. -/
public inductive Step {Request Reply Meta : Type}
    (matchesMeta : Nat → Request → Meta → Prop)
    (isConfirm : Reply → Prop) (isRefuse : Reply → Prop)
    (request : Request) (observed : Observation Request Reply) :
    State Reply → Event Reply Meta → State Reply → Prop where
  /-- Submit the initial call with identity `0`. -/
  | submit : Step matchesMeta isConfirm isRefuse request observed .ready (.submit 0) (.pending 0)
  /-- Retry the same logical request under a strictly larger call identity. -/
  | retry (retired : Nat) : Step matchesMeta isConfirm isRefuse request observed
      (.uncertain retired) (.submit (retired + 1)) (.pending (retired + 1))
  /-- Retire the active call without observing an authoritative outcome. -/
  | cut (call : Nat) : Step matchesMeta isConfirm isRefuse request observed
      (.pending call) (.cut call) (.uncertain call)
  /-- Confirm an active, correlated envelope supported by `observed`. -/
  | confirm {call : Nat} {envelope : Envelope Reply Meta}
      (correlation : envelope.call = call ∧ matchesMeta call request envelope.context)
      (confirmable : isConfirm envelope.reply)
      (heard : observed call request envelope.reply) :
      Step matchesMeta isConfirm isRefuse request observed
        (.pending call) (.confirm envelope) (.complete call envelope.reply)
  /-- Record an authoritative refusal on the active call. -/
  | refuse (call : Nat) (reply : Reply)
      (refusable : isRefuse reply)
      (heard : observed call request reply) :
      Step matchesMeta isConfirm isRefuse request observed
        (.pending call) (.refuse call reply) (.refused call reply)
  /-- Discard any envelope lacking active correlation, confirmability, or evidence. -/
  | discard {state : State Reply} {envelope : Envelope Reply Meta}
      (unconfirmed : ¬ (state.accepts matchesMeta request envelope ∧
        isConfirm envelope.reply ∧ observed envelope.call request envelope.reply)) :
      Step matchesMeta isConfirm isRefuse request observed state (.discard envelope) state

/-- CSLib LTS for `AsyncAuthorityCall.Step`. -/
@[expose] public def transport {Request Reply Meta : Type}
    (matchesMeta : Nat → Request → Meta → Prop)
    (isConfirm : Reply → Prop) (isRefuse : Reply → Prop)
    (request : Request) (observed : Observation Request Reply) :
    LTS (State Reply) (Event Reply Meta) :=
  ⟨Step matchesMeta isConfirm isRefuse request observed⟩

section Laws

variable {Request Reply Meta : Type}
  {matchesMeta : Nat → Request → Meta → Prop}
  {isConfirm : Reply → Prop} {isRefuse : Reply → Prop}
  {request : Request} {observed : Observation Request Reply}

/-- Discarding leaves the state unchanged and requires a correlation,
confirmability, or evidence failure. -/
public theorem discard_iff {source target : State Reply} {envelope : Envelope Reply Meta} :
    (transport matchesMeta isConfirm isRefuse request observed).Tr
      source (.discard envelope) target ↔
      target = source ∧ ¬ (source.accepts matchesMeta request envelope ∧
        isConfirm envelope.reply ∧ observed envelope.call request envelope.reply) := by
  change Step matchesMeta isConfirm isRefuse request observed source (.discard envelope) target ↔ _
  constructor
  · intro step; cases step with | discard h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact .discard h

/-- Any envelope failing `matchesMeta` can be discarded in every state. -/
public theorem discard_of_bad_meta (state : State Reply) (envelope : Envelope Reply Meta)
    (bad : ∀ call, ¬ matchesMeta call request envelope.context) :
    (transport matchesMeta isConfirm isRefuse request observed).Tr
      state (.discard envelope) state := by
  refine discard_iff.mpr ⟨rfl, ?_⟩
  rintro ⟨accepts, _, _⟩
  cases state with
  | pending call => exact bad call accepts.2
  | _ => cases accepts

/-- A confirmation step identifies the active call, matching metadata,
confirmability predicate, and supporting authority observation. -/
public theorem confirmation_matches {source target : State Reply}
    {envelope : Envelope Reply Meta}
    (step : (transport matchesMeta isConfirm isRefuse request observed).Tr
      source (.confirm envelope) target) :
    ∃ call, source = .pending call ∧
      envelope.call = call ∧ matchesMeta call request envelope.context ∧
      isConfirm envelope.reply ∧ observed call request envelope.reply ∧
      target = .complete call envelope.reply := by
  change Step matchesMeta isConfirm isRefuse request observed source (.confirm envelope) target at step
  cases step with
  | confirm corr conf heard => exact ⟨_, rfl, corr.1, corr.2, conf, heard, rfl⟩

/-- Every transport transition is monotone in `State.callFloor`. -/
public theorem callFloor_le_step {source target : State Reply} {event : Event Reply Meta}
    (step : Step matchesMeta isConfirm isRefuse request observed source event target) :
    source.callFloor ≤ target.callFloor := by
  cases step <;> simp [State.callFloor]

/-- Every confirmation in a finite trace carries a call index at or above the
initial state's `callFloor`. -/
public theorem confirmation_callFloor {source target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      source events target)
    (envelope : Envelope Reply Meta) (member : .confirm envelope ∈ events) :
    source.callFloor ≤ envelope.call := by
  induction trace with
  | refl => simp at member
  | stepL first _ later =>
    rcases List.mem_cons.mp member with head | tail
    · subst head
      obtain ⟨_, rfl, heq, _, _, _, _⟩ := confirmation_matches first
      exact heq.ge
    · exact (callFloor_le_step first).trans (later tail)

/-- An envelope bearing a retired call identity can never confirm along any suffix. -/
public theorem retired_call_never_confirms {retired : Nat} {target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      (.uncertain retired) events target)
    {envelope : Envelope Reply Meta} (old : envelope.call = retired) :
    .confirm envelope ∉ events := by
  intro confirmed
  have floor := confirmation_callFloor trace envelope confirmed
  exact Nat.not_succ_le_self retired (old ▸ floor)

/-- Every confirmation in a finite trace satisfies `matchesMeta`, `isConfirm`,
and `observed` at its own call identity. -/
public theorem trace_confirmation_matches {source target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      source events target)
    {envelope : Envelope Reply Meta} (confirmed : .confirm envelope ∈ events) :
    matchesMeta envelope.call request envelope.context ∧
      isConfirm envelope.reply ∧
      observed envelope.call request envelope.reply := by
  induction trace with
  | refl => simp at confirmed
  | stepL first _ later =>
    rcases List.mem_cons.mp confirmed with head | tail
    · subst head
      obtain ⟨call, _, heq, hmeta, hconf, hobs, _⟩ := confirmation_matches first
      rw [← heq] at hmeta hobs
      exact ⟨hmeta, hconf, hobs⟩
    · exact later tail

/-- An envelope whose metadata fails `matchesMeta` cannot confirm anywhere in a trace. -/
public theorem wrong_meta_never_confirms {source target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      source events target)
    {envelope : Envelope Reply Meta}
    (bad : ¬ matchesMeta envelope.call request envelope.context) :
    .confirm envelope ∉ events := fun confirmed =>
  bad (trace_confirmation_matches trace confirmed).1

private theorem complete_step {retired : Nat} {reply : Reply} {target : State Reply}
    {event : Event Reply Meta}
    (step : Step matchesMeta isConfirm isRefuse request observed
      (.complete retired reply) event target) :
    target = .complete retired reply ∧ event.toAuthority request = none := by
  cases step with
  | discard _ => exact ⟨rfl, rfl⟩

/-- Once a confirming reply is consumed, all subsequent steps stutter and are invisible. -/
public theorem complete_stutters {retired : Nat} {reply : Reply} {target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      (.complete retired reply) events target) :
    target = .complete retired reply ∧
      events.filterMap (Event.toAuthority request) = [] := by
  generalize sameSource : State.complete retired reply = source at trace
  induction trace with
  | refl => exact ⟨rfl, rfl⟩
  | @stepL before _ _ _ _ first _ later =>
    subst before
    obtain ⟨sameMiddle, hidden⟩ := complete_step first
    obtain ⟨sameTarget, tail⟩ := later sameMiddle.symm
    exact ⟨sameTarget.trans sameMiddle, by simp [hidden, tail]⟩

/-- Projecting away call identities and discarded envelopes yields a valid
finite trace of `AuthorityCall.caller` under `observed.logical`. -/
public theorem project_to_authorityCall {source target : State Reply}
    {events : List (Event Reply Meta)}
    (trace : (transport matchesMeta isConfirm isRefuse request observed).MTr
      source events target) :
    (AuthorityCall.caller request (observed.logical request)).MTr
      source.toAuthorityPhase
      (events.filterMap (Event.toAuthority request))
      target.toAuthorityPhase := by
  let labels := Language.Hom.lift fun ev : Event Reply Meta => (ev.toAuthority request).toList
  have sim : (transport matchesMeta isConfirm isRefuse request observed).IsSimulationMap
      ((AuthorityCall.caller request (observed.logical request)).mapHom labels)
      State.toAuthorityPhase := by
    intro before ev after step
    simp only [LTS.mapHom_tr, labels, Language.Hom.lift_eq_flatMap]
    cases step with
    | submit => exact .stepL ⟨.request, rfl⟩ .refl
    | retry _ => exact .stepL ⟨.retry, rfl⟩ .refl
    | cut _ => exact .stepL ⟨.transportCut, rfl⟩ .refl
    | confirm _ _ heard => exact .stepL ⟨.response _ ⟨_, heard⟩, rfl⟩ .refl
    | refuse _ _ _ heard => exact .stepL ⟨.response _ ⟨_, heard⟩, rfl⟩ .refl
    | discard _ => exact .refl
  simpa only [labels, Language.Hom.lift_eq_flatMap, List.filterMap_eq_flatMap_toList] using
    LTS.mapHom_mTr.mp (sim.sim_trace trace)

end Laws

end Hydra.Protocol.AsyncAuthorityCall
