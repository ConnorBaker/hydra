module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Hydra.Jobset.Service

/-! One logical caller request to an already selected jobset authority.
Replies depend on the operation and its key. A transport cut and a returned
unavailability observation both leave the effect of a trigger uncertain. -/

namespace Hydra.Protocol.JobsetGateway

open Cslib Cslib.StatefulProcesses
open Hydra.Jobset (Command Summary Detail TriggerResult)

/-- The result type of a successful observation. An absent detail applies to
the requested key. Any present detail identifies that exact key. -/
public abbrev Reply : Command → Type
  | .list => Array Summary
  | .read project name => Option { detail : Detail // detail.project = project ∧ detail.name = name }
  | .trigger _ _ _ _ => TriggerResult

/-- The observable result of a call when the authority sends a reply. -/
public inductive Result (command : Command) where
  /-- The authority returned an observation of the requested operation. -/
  | observed (reply : Reply command)
  /-- The authority could not return an observation of the operation. -/
  | unavailable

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
  cases trace with
  | refl => exact ⟨rfl, rfl⟩
  | stepL first _ =>
    obtain ⟨message, _⟩ := first
    cases message

/-- A returned detail cannot identify another project or jobset. -/
public theorem detail_matches {project name : String} (answer : Reply (.read project name))
    (detail : Detail) (present : answer.map Subtype.val = some detail) :
    detail.project = project ∧ detail.name = name := by
  cases answer with
  | none => cases present
  | some exactDetail =>
    have equal : exactDetail.val = detail := Option.some.inj present
    subst detail
    exact exactDetail.property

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

/-- The gateway sends its observation of the command delivered to it. -/
public def exchange : Languages.Mech.Choreography Role Unit Value Unit Empty Empty :=
  .pre (.com .caller (.var ()) .gateway ())
    (.pre (.com .gateway (.call () [.var ()]) .caller ()) .nil)

/-- A role-local program for the request and reply. -/
public abbrev Endpoint := Process Role Unit Value Unit Empty Empty

private def projectExpr : Languages.Mech.Expr Unit Value Unit → Mech.Expr Unit Value Unit
  | .var name => .var name
  | .val value => .val value
  | .call operation args => .call operation (args.map projectExpr)

private def project (role : Role) :
    Languages.Mech.Choreography Role Unit Value Unit Empty Empty → Option Endpoint
  | .nil => some .nil
  | .pre (.com sender value receiver ()) rest => do
    if sender = receiver then none else
      let next ← project role rest
      if role = sender then pure (.pre (.sendValue receiver (projectExpr value)) next)
      else if role = receiver then pure (.pre (.recvValue sender ()) next)
      else pure next
  | _ => none

/-- Project the two communication prefixes to the caller and gateway. -/
public def endpoints (role : Role) : Endpoint :=
  (project role exchange).get (by cases role <;> rfl)

/-- A configuration of the synchronous exchange. -/
public abbrev Configuration := Cfg Role Unit Value Unit Empty Empty

/-- Communication labels of the synchronous exchange. -/
public abbrev Label := Cfg.TrLabel Role Value Empty

/-- Which results the gateway can observe for a decoded command. -/
public abbrev Observes := (request : Command) → Result request → Prop

private def eval (observes : Observes) : Mech.FunCallEval Unit Value
  | (), [.command requested], .result returned answer => returned = requested ∧ observes returned answer
  | _, _, _ => False

/-- The native synchronous network, with results constrained by the supplied
gateway observation relation on the command actually received. -/
public def endpointLts (observes : Observes) : LTS Configuration Label :=
  Cfg.lts (fun _ => false) (eval observes)

/-- The caller retains the command. The gateway's local cell may carry any value. -/
public def initial (request : Command) (gatewayValue : Value) : Configuration :=
  ⟨endpoints, fun | .caller, _ => .command request | .gateway, _ => gatewayValue⟩

private def afterRequest (request : Command) : Configuration :=
  ⟨fun | .caller => .pre (.recvValue .gateway ()) .nil
        | .gateway => .pre (.sendValue .caller (.call () [.var ()])) .nil,
    fun _ _ => .command request⟩

private theorem requestStep (observes : Observes) (request : Command) (gatewayValue : Value) :
    (endpointLts observes).Tr (initial request gatewayValue) (.com .caller .gateway (.command request))
      (afterRequest request) := by
  refine .com (.com .pre .pre ?_) ?_ ?_
  · funext role
    cases role
    · rfl
    · change Process.pre (.sendValue Role.caller (.call () [.var ()])) (.nil : Endpoint) =
        Process.pre (.sendValue Role.caller (projectExpr (.call () [.var ()]))) .nil
      simp [projectExpr]
  · rw [projectExpr]
    exact .var
  · funext role variableName
    cases role <;> cases variableName <;> rfl

/-- For a supplied gateway observation, the projected endpoints admit a
complete synchronous trace. The caller retains the response for the command
actually delivered, regardless of the gateway's old local value. -/
public theorem exchange_trace (observes : Observes) (request : Command) (gatewayValue : Value)
    (answer : Result request) (observed : observes request answer) :
    ∃ final : Configuration,
      (endpointLts observes).MTr (initial request gatewayValue)
        [.com .caller .gateway (.command request), .com .gateway .caller (.result request answer)] final ∧
      final.store .caller () = .result request answer ∧ ∀ role, final.net role = .nil := by
  let final : Configuration :=
    ⟨fun _ => .nil, (afterRequest request).store[(Role.caller, ()) := Value.result request answer]⟩
  have received : (endpointLts observes).Tr (afterRequest request)
      (.com .gateway .caller (.result request answer)) final := by
    refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
    exact .call (.cons .var .nil) ⟨rfl, observed⟩
  exact ⟨final, .stepL (requestStep observes request gatewayValue) (.stepL received .refl), rfl, fun _ => rfl⟩

end Hydra.Protocol.JobsetGateway
