module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraJobsetApi.Protocol.JobsetGateway.Core
public import HydraSessions.AuthorityCall
public import HydraSessions.RequestReplyChoreo
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraSessions.AuthorityCall
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation

/-! One logical caller request to an already selected jobset authority.
Replies depend on the operation and its key. A transport cut and a returned
unavailability observation both leave the effect of a trigger uncertain. -/

namespace Hydra.Protocol.JobsetGateway

open Cslib Cslib.StatefulProcesses
open Hydra.Jobset (Command Detail)

/-- Phases of the caller's session for one exact command. -/
public inductive Phase (command : Command) where
  /-- The caller can submit its command. -/
  | ready
  /-- The caller has submitted its command. -/
  | awaiting
  /-- A matching command result was observed. -/
  | answered (reply : Reply command)
  /-- The caller received an unavailability response. -/
  | unavailable
  /-- The call ended with no observed response. -/
  | cut

/-- Legal caller moves indexed by their exact command and phases. -/
public inductive Message (command : Command) : Phase command → Phase command → Type where
  /-- Attempt one logical command. -/
  | request : Message command .ready .awaiting
  /-- Observe the reply belonging to that command. -/
  | reply (answer : Reply command) : Message command .awaiting (.answered answer)
  /-- Receive an unavailability response. -/
  | unavailable : Message command .awaiting .unavailable
  /-- Observe a transport cut with no response. -/
  | transportCut : Message command .awaiting .cut

/-- The caller's locally observed events. -/
public inductive Event (command : Command) where
  /-- The call was attempted. -/
  | request
  /-- The call returned its reply, including unavailability. -/
  | response (result : Result command)
  /-- No response was observed. -/
  | cut

variable {command : Command}

private def Message.event {before after : Phase command} : Message command before after → Event command
  | .request => .request
  | .reply answer => .response (.observed answer)
  | .unavailable => .response .unavailable
  | .transportCut => .cut

/-- The local caller session in CSLib's labeled transition semantics. -/
public def caller (command : Command) : LTS (Phase command) (Event command) :=
  ⟨fun before event after => ∃ message : Message command before after, message.event = event⟩

/-- The terminal caller phase reached by observing a result. -/
public def Result.phase : Result command → Phase command
  | .observed answer => .answered answer
  | .unavailable => .unavailable

/-- A returned result completes the two-event local exchange. -/
public theorem response_trace (result : Result command) :
    (caller command).MTr .ready [.request, .response result] result.phase := by
  refine .stepL ⟨.request, rfl⟩ (.stepL ?_ .refl)
  cases result with
  | observed answer => exact ⟨.reply answer, rfl⟩
  | unavailable => exact ⟨.unavailable, rfl⟩

/-- After a cut the observed local exchange contains the command attempt and
no reply. A new logical invocation can have a different outcome. -/
public theorem cut_trace (command : Command) : (caller command).MTr .ready [.request, .cut] .cut :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩ .refl)

/-- The same invocation cannot produce more events after a cut. -/
public theorem cut_ends {events : List (Event command)} {after : Phase command}
    (trace : (caller command).MTr .cut events after) : events = [] ∧ after = .cut := by
  cases trace with | refl => exact ⟨rfl, rfl⟩ | stepL f _ => obtain ⟨m, _⟩ := f; cases m

/-- The participants of the application exchange. -/
public inductive Role where
  /-- The caller submitting the command. -/
  | caller
  /-- The authority answering the command. -/
  | gateway
  deriving DecidableEq

/-- The exchanged values. A result stays indexed by its received command. -/
public inductive Value where
  /-- The submitted command. -/
  | command (request : Command)
  /-- The observed result for this command. -/
  | result (request : Command) (answer : Result request)

/-- Gateway reply relation lifted to `Value`. -/
@[expose] public def anyResult : Value → Value → Prop
  | .command requested, .result returned _ => returned = requested
  | _, _ => False

/-- The gateway sends its observation of the command delivered to it. -/
public def exchange :
    Languages.Mech.Choreography Role (Hydra.Sessions.RequestReplyChoreo.sig Role Value) Empty Empty :=
  Hydra.Sessions.RequestReplyChoreo.exchange .caller .gateway (by decide) anyResult

/-- A role-local program for the request and reply. -/
public abbrev Endpoint := Process Role (Hydra.Sessions.RequestReplyChoreo.localSig Value) Empty Empty

/-- Project the two communication prefixes to the caller and gateway. -/
@[expose] public def endpoints (role : Role) : Endpoint :=
  Hydra.Sessions.RequestReplyChoreo.endpoints .caller .gateway (by decide) anyResult role

/-- A configuration of the synchronous exchange. -/
public abbrev Configuration := Cfg Role (Hydra.Sessions.RequestReplyChoreo.sig Role Value) Empty Empty

/-- Communication labels of the synchronous exchange. -/
public abbrev Label := Cfg.TrLabel.{0} Role Empty

/-- Which results the gateway can observe for a decoded command. -/
public abbrev Observes := (request : Command) → Result request → Prop

/-- The native synchronous network, with results constrained by the supplied
gateway observation relation on the command actually received. -/
@[expose] public def endpointLts (observes : Observes) : LTS Configuration Label :=
  ⟨fun cfg l cfg' => Cfg.Tr cfg l cfg' ∧
    ∀ req ans, l = .com .gateway .caller (Value.result req ans) → observes req ans⟩

/-- The caller retains the command. The gateway's local cell may carry any value. -/
@[expose] public def initial (request : Command) (gatewayValue : Value) : Configuration :=
  ⟨endpoints, fun | .caller, _ => .command request | .gateway, _ => gatewayValue⟩

/-- For a supplied gateway observation, the projected endpoints admit a
complete synchronous trace. The caller retains the response for the command
actually delivered, regardless of the gateway's old local value. -/
public theorem exchange_trace (observes : Observes) (request : Command) (gatewayValue : Value)
    (answer : Result request) (observed : observes request answer) :
    ∃ final : Configuration,
      (endpointLts observes).MTr (initial request gatewayValue)
        [.com .caller .gateway (Value.command request), .com .gateway .caller (Value.result request answer)] final ∧
      final.store .caller () = .result request answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨final, htrace, hcaller, _, hdone⟩ := Hydra.Sessions.RequestReplyChoreo.trace
    Role.caller Role.gateway (by decide) anyResult
    (req := .command request) (resp := .result request answer) rfl
    (fun | Role.caller, _ => .command request | Role.gateway, _ => gatewayValue) rfl
  rcases htrace with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩
  exact ⟨final, .stepL ⟨s1, fun _ _ h => by cases h⟩
    (.stepL ⟨s2, fun _ _ h => by cases h; exact observed⟩ .refl), hcaller, hdone⟩

/-- A successful follow-up exposes the original detail and capability. -/
public theorem RestartAcceptance.readChild_exact {p n token : String}
    {parent : Jobset.Restart} {answer : Jobset.RestartResult}
    (a : RestartAcceptance p n token parent answer) {enabled logs : Bool}
    {raw : Option Jobset.RunDetail} {child : a.Child}
    (ok : a.readChild enabled raw = .ok (some (child, logs))) :
    raw = some child.val ∧ logs = enabled := by
  cases raw with
  | none => cases ok
  | some d =>
    simp only [RestartAcceptance.readChild, checkedRun] at ok
    split_ifs at ok
    simp_all
    split at ok <;> cases ok
    exact ⟨rfl, rfl⟩

/-- The reply type imposes the read key. For durable success, additionally
require an explicit identity. Authorization and history remain separate. -/
public def admissible : Observes
  | .trigger _ _ _ identity, .observed (.registered _ _ epoch) =>
    (identity.any (fun id => !id.trimAscii.isEmpty) &&
      epoch.all (fun e => !e.trimAscii.isEmpty)) = true
  | .lookupTrigger _ _ triggerId _, .observed (some (.registered _ replayed epoch)) =>
    (!triggerId.trimAscii.isEmpty && replayed &&
      epoch.all (fun e => !e.trimAscii.isEmpty)) = true
  | .restart _ _ token r, .observed (.registered id epoch _) =>
    (!token.trimAscii.isEmpty && r.valid && r.runId < id && id < UInt64.size &&
      !epoch.trimAscii.isEmpty && epoch != r.epoch) = true
  | _, _ => True

/-- Every checked service response admits a projected exchange under
the key and trigger identity restrictions. -/
public theorem checked_exchange (capabilities : DetailCapabilities) (request : Command)
    (raw : ServiceReply request) (old : Value) :
    ∃ final : Configuration,
      (endpointLts admissible).MTr (initial request old)
        [.com .caller .gateway (Value.command request),
         .com .gateway .caller (Value.result request (checkReply capabilities request raw))] final ∧
      final.store .caller () = .result request (checkReply capabilities request raw) ∧
      ∀ role, final.net role = .nil := by
  apply exchange_trace
  cases request with
  | restart p n token r =>
    cases raw <;> try trivial
    simp only [checkReply, checkedRestart]; split <;> simp_all [admissible]
  | trigger project name force identity =>
    cases raw with
    | registered run replayed epoch => simp only [checkReply, checkedTrigger]; split <;> simp_all [admissible]
    | _ => trivial
  | lookupTrigger project name triggerId force =>
    cases raw with
    | none => trivial
    | some answer => cases answer with
      | registered run replayed epoch => simp only [checkReply, checkedLookupTrigger]; split <;> simp_all [admissible]
      | _ => trivial
  | parityQuery _ => simp only [checkReply]; split <;> trivial
  | _ => trivial

/-- Map a gateway `Phase` to its `AuthorityCall.Dep.Phase`. -/
@[expose] public def callPhase : Phase command →
    AuthorityCall.Dep.Phase (Request := Command) (Reply := Result) command
  | .ready => .ready | .awaiting => .awaiting | .cut => .uncertain
  | .answered reply => .answered (.observed reply) | .unavailable => .answered .unavailable

/-- Map a gateway `Event` to its `AuthorityCall.Dep.Event`. -/
@[expose] public def callEvent (command : Command) :
    Event command → AuthorityCall.Dep.Event Command Result
  | .request => .call command | .response result => .response command result | .cut => .cut command

/-- Every finite `JobsetGateway.caller` trace simulates `AuthorityCall.Dep.caller`. -/
public theorem project_to_authorityCall {before after : Phase command}
    {events : List (Event command)}
    (trace : (caller command).MTr before events after) :
    (AuthorityCall.Dep.caller (Request := Command) (Reply := Result) command (fun _ => True)).MTr
      (callPhase before) (events.map (callEvent command)) (callPhase after) :=
  AuthorityCall.Dep.simulate_caller callPhase (callEvent command) (by
    rintro _ _ _ ⟨msg, rfl⟩
    cases msg with
    | request => exact ⟨.request, rfl⟩
    | reply answer => exact ⟨.response (Result.observed answer) trivial, rfl⟩
    | unavailable => exact ⟨.response Result.unavailable trivial, rfl⟩
    | transportCut => exact ⟨.transportCut, rfl⟩) trace

end Hydra.Protocol.JobsetGateway
