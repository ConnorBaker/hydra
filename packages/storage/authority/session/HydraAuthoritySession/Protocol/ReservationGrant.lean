module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraAuthority.GrantProposal
public import HydraAuthority.Protocol.ReservationGrant
public import HydraSessions.AuthorityCall
public import HydraSessions.RequestReplyChoreo
import all HydraSessions.AuthorityCall

/-!
A planner sends one immutable proposal to reservation authority. A reservation
refusal reports the current capacity or policy decision. An observed grant reply
reports a comparison receipt or a conflict in recovering one. A transport cut
leaves the result uncertain. Retrying either an uncertain call or a refused
reservation uses the same proposal within this session.

The session assumes the proposal is available on retry. Retaining it before a
send, authenticating the caller, and starting and settling physical work are
separate obligations.
-/

namespace Hydra.Protocol.ReservationGrant

open Cslib Cslib.StatefulProcesses
open Hydra.Completion (Key)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.ReservedGrant (Placement Result State)



/-- The typed planner transitions. An authoritative response has the supplied
observation evidence. A transport cut has no response evidence. -/
public inductive Message (Observed : Input → Result → Prop) : Phase Input → Phase Input → Type where
  /-- Submit the original proposal. -/
  | request (proposal : Input) : Message Observed (.ready proposal) (.awaiting proposal)
  /-- Submit exactly the uncertain proposal again. -/
  | retryUncertain (proposal : Input) : Message Observed (.uncertain proposal) (.awaiting proposal)
  /-- Repeat the same proposal after its reservation was refused. -/
  | retryReservation (proposal : Input) :
      Message Observed (.reservationRefused proposal) (.awaiting proposal)
  /-- The planner received no authoritative response to the attempted call. -/
  | transportCut (proposal : Input) : Message Observed (.awaiting proposal) (.uncertain proposal)
  /-- Observe a reservation refusal for this call. -/
  | refused (proposal : Input) (observed : Observed proposal .reservationRefused) :
      Message Observed (.awaiting proposal) (.reservationRefused proposal)
  /-- Observe the authority's exact grant result. -/
  | reply (proposal : Input) (answer : Hydra.Completion.GrantRecovery.Result)
      (observed : Observed proposal (.grant answer)) :
      Message Observed (.awaiting proposal) (.answered proposal answer)

variable {Observed : Input → Result → Prop}

/-- Observe the event associated with a typed message. -/
public def Message.event {before after : Phase Input} : Message Observed before after → Event Input
  | .request proposal | .retryUncertain proposal | .retryReservation proposal => .call proposal
  | .transportCut proposal => .transportCut proposal
  | .refused proposal _ => .response proposal .reservationRefused
  | .reply proposal answer _ => .response proposal (.grant answer)

/-- CSLib's labeled transition system for the planner's local session. -/
public def planner (Observed : Input → Result → Prop) : LTS (Phase Input) (Event Input) :=
  ⟨fun before event after => ∃ message : Message Observed before after, message.event = event⟩

private theorem Message.preserves_proposal {before after : Phase Input}
    (message : Message Observed before after) : after.proposal = before.proposal := by
  cases message <;> rfl

/-- A call and any retries within a session retain the exact original inputs. -/
public theorem trace_preserves_proposal {before after : Phase Input} {events : List (Event Input)}
    (trace : (planner Observed).MTr before events after) : after.proposal = before.proposal := by
  refine LTS.mtrInv_of_trInv (p := fun s => s.proposal = before.proposal) ?_ _ _ _ trace rfl
  rintro _ _ _ ⟨message, _⟩ old
  exact message.preserves_proposal.trans old

/-- Every request, cut, and reply in a finite trace has the original proposal. -/
public theorem trace_events_keep_proposal {before after : Phase Input} {events : List (Event Input)}
    (trace : (planner Observed).MTr before events after) :
    ∀ event ∈ events, event.proposal = before.proposal := by
  induction trace with
  | refl => simp
  | stepL first _ ih =>
    obtain ⟨message, rfl⟩ := first
    intro event occurs
    rcases List.mem_cons.mp occurs with rfl | later
    · cases message <;> rfl
    · exact (ih event later).trans message.preserves_proposal

private def Phase.justified (Observed : Input → Result → Prop) : Phase Input → Prop
  | .answered proposal answer => Observed proposal (.grant answer)
  | .reservationRefused proposal => Observed proposal .reservationRefused
  | _ => True

/-- A grant result reached from the start is an authoritative observation for
the original proposal. A transport cut by itself supplies no such result. -/
public theorem answered_observed {original current : Input} {answer} {events}
    (trace : (planner Observed).MTr (.ready original) events (.answered current answer)) :
    current = original ∧ Observed original (.grant answer) := by
  have same : current = original := trace_preserves_proposal trace
  subst current
  refine ⟨rfl, ?_⟩
  refine LTS.mtrInv_of_trInv (p := Phase.justified Observed) ?_ _ _ _ trace True.intro
  rintro _ _ _ ⟨message, _⟩ _
  cases message <;> first | assumption | trivial

section AtomicModel

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type}
variable [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]

/-- A reply computed by the atomic reference operation at the authority's
given state. Relating a runtime reply to that state is an adapter obligation. -/
public def observes (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (proposal : Proposal OperationId Claimant (Placement Allocation Claim Descriptor))
    (result : Result) : Prop :=
  (state.reserveGrant limit charge authorized eligible proposal.key proposal.operation proposal.request).1 = result

/-- When the original comparison survives a lost reply, an exact retry
recovers its recorded decision without changing the held allocations or grant
history. The corresponding planner trace distinguishes the cut from the reply. -/
public theorem replay_after_cut
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (proposal : Proposal OperationId Claimant (Placement Allocation Claim Descriptor))
    (receipt : Receipt)
    (recorded : state.completion.records (proposal.key, proposal.operation) =
      some ⟨proposal.request, receipt⟩) :
    state.reserveGrant limit charge authorized eligible proposal.key proposal.operation proposal.request =
      (.grant (.recorded receipt), state) ∧
    (planner (observes limit charge authorized eligible state)).MTr (.ready proposal)
      [.call proposal, .transportCut proposal, .call proposal, .response proposal (.grant (.recorded receipt))]
      (.answered proposal (.recorded receipt)) := by
  have replay := state.replay limit charge authorized eligible proposal.key proposal.operation
    proposal.request receipt recorded
  have reply : observes limit charge authorized eligible state proposal (.grant (.recorded receipt)) :=
    congrArg Prod.fst replay
  exact ⟨replay, .stepL ⟨.request proposal, rfl⟩ (.stepL ⟨.transportCut proposal, rfl⟩
    (.stepL ⟨.retryUncertain proposal, rfl⟩ (.stepL ⟨.reply proposal (.recorded receipt) reply, rfl⟩ .refl)))⟩

end AtomicModel

/-- The two participants in one call. -/
public inductive Role where
  /-- The caller proposing allocation and grant. -/
  | planner
  /-- The service interpreting the atomic reservation and grant operation. -/
  | authority
  deriving DecidableEq

/-- The values carried by the synchronous call. -/
public inductive Value (Input : Type) where
  /-- The exact proposal sent by the planner. -/
  | proposal (value : Input)
  /-- The authority's response. -/
  | response (result : Result)

/-- Authority reply relation lifted to `Value Input`. -/
@[expose] public def replyRel (Observed : Input → Result → Prop) :
    Value Input → Value Input → Prop
  | .proposal proposal, .response result => Observed proposal result
  | _, _ => False

/-- The global syntax of one reliable call. The authority computes its answer
from the proposal it receives. -/
public def exchange (Observed : Input → Result → Prop) :
    Languages.Mech.Choreography Role (Hydra.Sessions.RequestReplyChoreo.sig Role (Value Input)) Empty Empty :=
  Hydra.Sessions.RequestReplyChoreo.exchange .planner .authority (by decide) (replyRel Observed)

/-- A role-local program for the synchronous call. -/
public abbrev Endpoint (Input : Type) :=
  Process Role (Hydra.Sessions.RequestReplyChoreo.localSig (Value Input)) Empty Empty

/-- Project the exchange to its planner and authority roles. -/
public def endpoints (Observed : Input → Result → Prop) (role : Role) : Endpoint Input :=
  Hydra.Sessions.RequestReplyChoreo.endpoints .planner .authority (by decide) (replyRel Observed) role

/-- The synchronous network configurations for the call. -/
public abbrev Configuration (Input : Type) :=
  Cfg Role (Hydra.Sessions.RequestReplyChoreo.sig Role (Value Input)) Empty Empty

/-- Concrete network observations of exchanged proposals and replies. -/
public abbrev Label (_Input : Type) := Cfg.TrLabel.{0} Role Empty

/-- Native CSLib transitions, with the authority reply constrained by `Observed`. -/
public abbrev endpointLts {Input : Type} : LTS (Configuration Input) (Label Input) :=
  Cfg.lts

/-- Start the projected call with an arbitrary authority store and the planner's proposal. -/
public def initial (Observed : Input → Result → Prop) (proposal : Input)
    (authorityValue : Value Input) : Configuration Input :=
  ⟨endpoints Observed, fun | .planner, _ => .proposal proposal | .authority, _ => authorityValue⟩

/-- A valid authoritative reply has a synchronous trace. In this trace the
planner receives the reply computed from its actual proposal, irrespective of
the authority's initial local value. -/
public theorem exchange_trace (Observed : Input → Result → Prop) (proposal : Input)
    (authorityValue : Value Input) (answer : Result) (heard : Observed proposal answer) :
    ∃ final : Configuration Input,
      (endpointLts (Input := Input)).MTr (initial Observed proposal authorityValue)
        [.com .planner .authority (.proposal proposal : Value Input),
         .com .authority .planner (.response answer : Value Input)] final ∧
      final.store .planner () = .response answer ∧ ∀ role, final.net role = .nil :=
  let ⟨final, htrace, hplanner, _, hdone⟩ := Hydra.Sessions.RequestReplyChoreo.trace
    Role.planner Role.authority (by decide) (replyRel Observed)
    (req := .proposal proposal) (resp := .response answer) heard
    (fun | Role.planner, _ => .proposal proposal | Role.authority, _ => authorityValue) rfl
  ⟨final, htrace, hplanner, hdone⟩

/-- Generic `AuthorityCall.caller` instantiation for one reservation-grant proposal. -/
public abbrev authorityCaller (proposal : Input) (Observed : Input → Result → Prop) :=
  AuthorityCall.caller proposal (Observed proposal)

/-- Generic `AuthorityCall.exchange` instantiation for reservation-grant calls. -/
public abbrev authorityExchange (Observed : Input → Result → Prop) :=
  AuthorityCall.exchange Observed

/-- Project a reservation-grant planner phase to its `AuthorityCall.Phase`.
A retryable reservation refusal maps to `.uncertain`; only a grant reply is terminal. -/
@[expose] public def callPhase : Phase Input → AuthorityCall.Phase Result
  | .ready _ => .ready
  | .awaiting _ => .awaiting
  | .uncertain _ => .uncertain
  | .reservationRefused _ => .uncertain
  | .answered _ answer => .answered (.grant answer)

/-- Project a reservation-grant event to its `AuthorityCall.Event`, mapping
a retryable reservation refusal to `.cut`. -/
@[expose] public def callEvent : Event Input → AuthorityCall.Event Input Result
  | .call proposal => .call proposal
  | .transportCut proposal => .cut proposal
  | .response proposal .reservationRefused => .cut proposal
  | .response proposal (.grant answer) => .response proposal (.grant answer)

/-- Every finite planner trace simulates `AuthorityCall.caller` for the original proposal. -/
public theorem project_to_authorityCall {original : Input} {after : Phase Input}
    {events : List (Event Input)}
    (trace : (planner Observed).MTr (.ready original) events after) :
    (authorityCaller original Observed).MTr
      .ready (events.map callEvent) (callPhase after) := by
  have inv : ∀ {b a : Phase Input} {es : List (Event Input)},
      (planner Observed).MTr b es a → b.proposal = original →
      (authorityCaller original Observed).MTr
        (callPhase b) (es.map callEvent) (callPhase a) := by
    intro b a es tr
    induction tr with
    | refl => intro _; exact .refl
    | stepL first _ ih =>
      intro hprop
      obtain ⟨msg, rfl⟩ := first
      have hnext : _ = original := msg.preserves_proposal.trans hprop
      cases msg with
      | request p =>
        cases hprop; exact .stepL ⟨.request, rfl⟩ (ih hnext)
      | retryUncertain p =>
        cases hprop; exact .stepL ⟨.retry, rfl⟩ (ih hnext)
      | retryReservation p =>
        cases hprop; exact .stepL ⟨.retry, rfl⟩ (ih hnext)
      | transportCut p =>
        cases hprop; exact .stepL ⟨.transportCut, rfl⟩ (ih hnext)
      | refused p obs =>
        cases hprop; exact .stepL ⟨.transportCut, rfl⟩ (ih hnext)
      | reply p ans obs =>
        change p = original at hprop
        cases hprop
        exact .stepL ⟨.response (.grant ans) obs, rfl⟩ (by simpa [callPhase] using ih hnext)
  exact inv trace rfl

end Hydra.Protocol.ReservationGrant
