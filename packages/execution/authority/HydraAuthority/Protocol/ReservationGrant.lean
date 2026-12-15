module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraAuthority.GrantProposal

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

/-- Exactly the inputs of a reserved grant call in its configured authority scope. -/
public abbrev Proposal (OperationId Claimant Descriptor : Type*) :=
  Hydra.GrantProposal.Call OperationId Claimant Descriptor

/-- The planner's observations for one proposal. -/
public inductive Phase (Input : Type) where
  /-- The proposal is ready to send. -/
  | ready (proposal : Input)
  /-- The planner attempted the call and awaits an observation. -/
  | awaiting (proposal : Input)
  /-- The outcome is unknown, including whether comparison took place. -/
  | uncertain (proposal : Input)
  /-- Reservation refused this call before a comparison was recorded. -/
  | reservationRefused (proposal : Input)
  /-- The planner observed a grant result from the authority. -/
  | answered (proposal : Input) (answer : Hydra.Completion.GrantRecovery.Result)

variable {Input : Type}

/-- Every phase retains the complete proposal. -/
public def Phase.proposal : Phase Input → Input
  | .ready proposal | .awaiting proposal | .uncertain proposal | .reservationRefused proposal
  | .answered proposal _ => proposal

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

/-- The visible planner events of a typed exchange. -/
public inductive Event (Input : Type) where
  /-- The planner attempted to submit the whole proposal. -/
  | call (proposal : Input)
  /-- A transport cut left the result uncertain. -/
  | transportCut (proposal : Input)
  /-- The planner received an authoritative response. -/
  | response (proposal : Input) (result : Result)

/-- The original proposal associated with an observed event. -/
public def Event.proposal : Event Input → Input
  | .call proposal | .transportCut proposal | .response proposal _ => proposal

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
  have sound {before after : Phase Input} {labels : List (Event Input)}
      (path : (planner Observed).MTr before labels after) :
      before.justified Observed → after.justified Observed := by
    induction path with
    | refl => exact id
    | stepL first _ ih =>
      obtain ⟨message, _⟩ := first
      intro _
      apply ih
      cases message <;> first | assumption | trivial
  exact sound trace True.intro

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

/-- The authority operation in the choreography. -/
public inductive Operation where
  /-- Evaluate reservation and grant against the received proposal. -/
  | reserveGrant

/-- The global syntax of one reliable call. The authority computes its answer
from the proposal it receives. -/
public def exchange (Input : Type) : Languages.Mech.Choreography Role Unit (Value Input) Operation Empty Empty :=
  .pre (.com .planner (.var ()) .authority ())
    (.pre (.com .authority (.call .reserveGrant [.var ()]) .planner ()) .nil)

/-- A role-local program for the synchronous call. -/
public abbrev Endpoint (Input : Type) := Process Role Unit (Value Input) Operation Empty Empty

private def projectExpr : Languages.Mech.Expr Unit (Value Input) Operation → Mech.Expr Unit (Value Input) Operation
  | .var name => .var name
  | .val value => .val value
  | .call operation args => .call operation (args.map projectExpr)

private def project (role : Role) :
    Languages.Mech.Choreography Role Unit (Value Input) Operation Empty Empty → Option (Endpoint Input)
  | .nil => some .nil
  | .pre (.com sender expression receiver target) rest => do
    if sender = receiver then none else
      let next ← project role rest
      if role = sender then pure (.pre (.sendValue receiver (projectExpr expression)) next)
      else if role = receiver then pure (.pre (.recvValue sender target) next)
      else pure next
  | _ => none

/-- Project the exchange to its planner and authority roles. -/
public def endpoints (Input : Type) (role : Role) : Endpoint Input :=
  (project role (exchange Input)).get (by cases role <;> rfl)

/-- The synchronous network configurations for the call. -/
public abbrev Configuration (Input : Type) := Cfg Role Unit (Value Input) Operation Empty Empty

/-- Concrete network observations of exchanged proposals and replies. -/
public abbrev Label (Input : Type) := Cfg.TrLabel Role (Value Input) Empty

private def eval (Observed : Input → Result → Prop) : Mech.FunCallEval Operation (Value Input)
  | .reserveGrant, [.proposal proposal], .response answer => Observed proposal answer
  | _, _, _ => False

/-- Native CSLib transitions, with the authority reply constrained by `Observed`. -/
public def endpointLts (Observed : Input → Result → Prop) : LTS (Configuration Input) (Label Input) :=
  Cfg.lts (fun _ => false) (eval Observed)

/-- Start the projected call with an arbitrary authority store and the planner's proposal. -/
public def initial (proposal : Input) (authorityValue : Value Input) : Configuration Input :=
  ⟨endpoints Input, fun | .planner, _ => .proposal proposal | .authority, _ => authorityValue⟩

private def requested (proposal : Input) : Configuration Input :=
  ⟨fun | .planner => .pre (.recvValue .authority ()) .nil
       | .authority => .pre (.sendValue .planner (.call .reserveGrant [.var ()])) .nil,
    fun _ _ => .proposal proposal⟩

private theorem request_step (Observed : Input → Result → Prop) (proposal : Input) (authorityValue : Value Input) :
    (endpointLts Observed).Tr (initial proposal authorityValue) (.com .planner .authority (.proposal proposal))
      (requested proposal) := by
  refine .com (.com .pre .pre ?_) ?_ ?_
  · funext role
    cases role
    · rfl
    · change Process.pre (.sendValue Role.planner (.call Operation.reserveGrant [.var ()])) (.nil : Endpoint Input) =
        Process.pre (.sendValue Role.planner (projectExpr (.call .reserveGrant [.var ()]))) .nil
      simp [projectExpr]
  · rw [projectExpr]
    exact .var
  · funext role variableName
    cases role <;> cases variableName <;> rfl

/-- A valid authoritative reply has a synchronous trace. In this trace the
planner receives the reply computed from its actual proposal, irrespective of
the authority's initial local value. -/
public theorem exchange_trace (Observed : Input → Result → Prop) (proposal : Input)
    (authorityValue : Value Input) (answer : Result) (heard : Observed proposal answer) :
    ∃ final : Configuration Input,
      (endpointLts Observed).MTr (initial proposal authorityValue)
        [.com .planner .authority (.proposal proposal), .com .authority .planner (.response answer)] final ∧
      final.store .planner () = .response answer ∧ ∀ role, final.net role = .nil := by
  let final : Configuration Input :=
    ⟨fun _ => .nil, (requested proposal).store[(Role.planner, ()) := (Value.response answer : Value Input)]⟩
  have reply : (endpointLts Observed).Tr (requested proposal) (.com .authority .planner (.response answer)) final := by
    refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
    exact .call (.cons .var .nil) heard
  exact ⟨final, .stepL (request_step Observed proposal authorityValue) (.stepL reply .refl), rfl, fun _ => rfl⟩

end Hydra.Protocol.ReservationGrant
