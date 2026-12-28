module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Logic.Relation
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation
public import HydraSessions.EndpointSteps
public import HydraSessions.RequestReplyChoreo
public import HydraProtocolApi.AuthorityCall

/-!
One retained request and a correlated reply. A service relation can permit
several answers or none. The projected endpoints communicate synchronously.
For a deterministic operation at one state the answer is fixed. A separate
connection model distinguishes a cut before application from one after it.
The caller cannot tell those cuts apart. Later retry uses the same request.
-/

namespace Hydra.Protocol.AuthorityCall

open Cslib Cslib.StatefulProcesses

section Caller

variable {Request : Type} {Reply : Request → Type}
  {answers : (q : Request) → Reply q → Prop} {request : Request}
  {retryable : (q : Request) → Option (Reply q) → Bool}

/-- Visible label in the context of one retained request. -/
@[expose] public def Message.event (request : Request) {observed : Reply request → Prop}
    {retry : Option (Reply request) → Bool} {before after : Phase (Reply request)} :
    Message observed retry before after → Event Request Reply
  | .request | .retry _ | .retryReply .. => .call request
  | .transportCut => .cut request
  | .response reply _ => .response request reply

/-- A caller retains one request. By default it can retry only a cut. -/
@[expose] public def caller (request : Request) (answers : (q : Request) → Reply q → Prop)
    (retryable : (q : Request) → Option (Reply q) → Bool := fun _ => Option.isNone) :
    LTS (Phase (Reply request)) (Event Request Reply) :=
  ⟨fun before event after => ∃ message : Message (answers request) (retryable request) before after,
    message.event request = event⟩

/-- All attempts, cuts and replies in any finite trace retain exactly the
same operation. No call may substitute a different proposal on retry. -/
public theorem trace_keeps_request {before after events}
    (trace : (caller request answers retryable).MTr before events after) :
    ∀ e ∈ events, e.request = request := by
  induction trace with
  | refl => simp
  | stepL first _ ih =>
    obtain ⟨message, rfl⟩ := first
    intro event occurs
    rcases List.mem_cons.mp occurs with rfl | later
    · cases message <;> rfl
    · exact ih event later

/-- Reaching a reply from the start requires evidence for that very request. -/
public theorem answered_observed {answer events}
    (trace : (caller request answers retryable).MTr .ready events (.answered answer)) :
    answers request answer := by
  refine LTS.mtrInv_of_trInv (p := fun
    | .answered a => answers request a
    | _ => True) ?_ _ _ _ trace True.intro
  rintro _ _ _ ⟨message, _⟩ _; cases message <;> first | assumption | trivial

/-- One completed local exchange does not require permission to retry. -/
public theorem response_trace {reply} (heard : answers request reply) :
    (caller request answers retryable).MTr .ready
      [.call request, .response request reply] (.answered reply) :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.response reply heard, rfl⟩ .refl)

/-- A lost attempt followed by the exact retry admits precisely the supported answers. -/
public theorem retry_iff {reply} (allowed : retryable request none) :
    (caller request answers retryable).MTr .ready
      [.call request, .cut request, .call request, .response request reply] (.answered reply) ↔
    answers request reply :=
  ⟨answered_observed, fun heard => .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩
    (.stepL ⟨.retry allowed, rfl⟩ (.stepL ⟨.response reply heard, rfl⟩ .refl)))⟩

/-- No response is needed to observe loss, independent of the retry policy. -/
public theorem cut_trace (request : Request) (answers : (q : Request) → Reply q → Prop)
    (retryable : (q : Request) → Option (Reply q) → Bool) :
    (caller request answers retryable).MTr .ready [.call request, .cut request] .uncertain :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩ .refl)

/-- Every observed response, even a retryable one followed by further calls,
is justified by the relation at the retained request. -/
public theorem response_mem {before events reply}
    (trace : events ∈ (caller request answers retryable).traces before)
    (seen : .response request reply ∈ events) : answers request reply := by
  obtain ⟨_, trace⟩ := trace
  induction trace with
  | refl => cases seen
  | stepL first _ ih =>
    rcases List.mem_cons.mp seen with head | tail
    · obtain ⟨m, rfl⟩ := first
      cases m <;> cases head
      assumption
    · exact ih tail

/-- A one-shot invocation cannot continue after a cut. -/
public theorem cut_ends {events after} (terminal : retryable request none = false)
    (trace : (caller request answers retryable).MTr .uncertain events after) :
    events = [] ∧ after = .uncertain := by
  cases trace with
  | refl => exact ⟨rfl, rfl⟩
  | stepL first _ =>
    obtain ⟨m, _⟩ := first
    cases m with | retry allowed => simp [terminal] at allowed

/-- The coarser retry-only-on-cut view forgets which retryable reply was seen. -/
@[expose] public def Phase.eraseRetry {R : Type} (again : Option R → Bool) : Phase R → Phase R
  | .answered r => if again (some r) then .uncertain else .answered r
  | p => p

/-- Keep the exact request even when abstracting a retryable reply to a cut. -/
@[expose] public def Event.eraseRetry (again : (q : Request) → Option (Reply q) → Bool) :
    Event Request Reply → Event Request Reply
  | .response q r => if again q (some r) then .cut q else .response q r
  | e => e

/-- The default caller simulates all retry policies after erasure. The
original trace still distinguishes an explicit response from a lost reply. -/
public theorem project_retry {before after events}
    (trace : (caller request answers retryable).MTr before events after) :
    (caller request answers).MTr (before.eraseRetry (retryable request))
      (events.map (Event.eraseRetry retryable)) (after.eraseRetry (retryable request)) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    obtain ⟨m, rfl⟩ := first
    refine .stepL ?_ ih
    cases m with
    | request => exact ⟨.request, rfl⟩
    | retry => exact ⟨.retry rfl, rfl⟩
    | transportCut => exact ⟨.transportCut, rfl⟩
    | retryReply _ allowed =>
      simp only [Phase.eraseRetry, allowed, ↓reduceIte]
      exact ⟨.retry rfl, rfl⟩
    | response reply heard =>
      simp only [Phase.eraseRetry, Message.event, Event.eraseRetry]
      split
      · exact ⟨.transportCut, rfl⟩
      · exact ⟨.response reply heard, rfl⟩

end Caller

section Network

variable {Authority Request Reply : Type}

/-- The private connection distinguishes a request still to be processed from
a computed response that may never reach the caller. -/
public inductive Connection (perform : Authority → Request → Reply × Authority) (request : Request) where
  /-- The caller has not made its first submission. -/
  | ready
  /-- An attempted call has not yet taken effect on this connection. -/
  | inFlight
  /-- The authority has executed this operation and its response is pending. -/
  | computed (reply : Reply) (supported : Supports perform request reply)
  /-- The caller observed a connection cut. -/
  | uncertain
  /-- The caller observed a response. -/
  | answered (reply : Reply)

/-- Erase whether the authority has acted from a waiting caller's view. -/
@[expose, simp, grind =] public def Connection.phase {perform : Authority → Request → Reply × Authority} {request : Request} :
    Connection perform request → Phase Reply
  | .ready => .ready
  | .inFlight | .computed .. => .awaiting
  | .uncertain => .uncertain
  | .answered reply => .answered reply

/-- A pending connection and the authority state. -/
public abbrev World (perform : Authority → Request → Reply × Authority) (request : Request) :=
  Authority × Connection perform request

/-- Authority application and covered changes while disconnected are hidden.
Both cuts supply the same observation regardless of whether the application
took effect. A deployment supplies the relation of allowed authority changes. -/
public inductive Step (perform : Authority → Request → Reply × Authority)
    (request : Request) (advance : Authority → Authority → Prop) :
    World perform request → Option (Event Request (fun _ => Reply)) → World perform request → Prop where
  /-- Attempt to submit the retained request. -/
  | send (state : Authority) : Step perform request advance (state, .ready) (some (.call request)) (state, .inFlight)
  /-- Resubmit the retained request after loss. -/
  | retry (state : Authority) :
      Step perform request advance (state, .uncertain) (some (.call request)) (state, .inFlight)
  /-- Execute the service operation while allowing the response to be lost. -/
  | apply {before after : Authority} {reply : Reply} (performed : perform before request = (reply, after)) :
      Step perform request advance (before, .inFlight) none (after, .computed reply ⟨before, after, performed⟩)
  /-- The connection cuts before the submission has taken any effect. -/
  | cutBefore (state : Authority) :
      Step perform request advance (state, .inFlight) (some (.cut request)) (state, .uncertain)
  /-- The connection cuts after the submission has taken effect. -/
  | cutAfter (state : Authority) (reply : Reply) (supported : Supports perform request reply) :
      Step perform request advance (state, .computed reply supported) (some (.cut request)) (state, .uncertain)
  /-- The service state changes while this caller is disconnected. -/
  | disconnected {before after : Authority} (covered : advance before after) :
      Step perform request advance (before, .uncertain) none (after, .uncertain)
  /-- Deliver the correlated response produced by the service operation. -/
  | deliver (state : Authority) (reply : Reply) (supported : Supports perform request reply) :
      Step perform request advance (state, .computed reply supported) (some (.response request reply))
        (state, .answered reply)

/-- CSLib trace semantics for authority effects and connection events. -/
public def network (perform : Authority → Request → Reply × Authority)
    (request : Request) (advance : Authority → Authority → Prop) :
    LTS (World perform request) (Option (Event Request (fun _ => Reply))) := ⟨Step perform request advance⟩

variable {perform : Authority → Request → Reply × Authority} {request : Request} {advance : Authority → Authority → Prop}

private theorem simulation : (network perform request advance).IsSimulationMap
    ((caller request (Supports perform)).mapHom Language.Hom.reduceOption) (fun w => w.2.phase) := by
  intro _ _ _ step
  rw [LTS.mapHom_tr]
  cases step with
  | send => exact .stepL ⟨.request, rfl⟩ .refl
  | retry => exact .stepL ⟨.retry rfl, rfl⟩ .refl
  | cutBefore | cutAfter => exact .stepL ⟨.transportCut, rfl⟩ .refl
  | apply | disconnected => exact .refl
  | deliver _ reply supported => exact .stepL ⟨.response reply supported, rfl⟩ .refl

/-- Hiding internal authority events projects every finite network trace to
a legal local session of the caller, including cuts and exact retries. -/
public theorem trace_projection {before after : World perform request} {events}
    (trace : (network perform request advance).MTr before events after) :
    (caller request (Supports perform)).MTr before.2.phase (events.filterMap id) after.2.phase :=
  LTS.mapHom_mTr.mp (simulation.sim_trace trace)

/-- `mapHom` interprets a hidden step as the empty trace and a visible
step as a singleton. The same simulation applies to infinite executions. -/
public def FollowsSession (perform : Authority → Request → Reply × Authority)
    (request : Request) (events : Nat → Option (Event Request (fun _ => Reply)))
    (phases : Nat → Phase Reply) : Prop :=
  ((caller request (Supports perform)).mapHom Language.Hom.reduceOption).OmegaExecution ⟨phases⟩ ⟨events⟩

/-- Soundness for infinite network traces, complementing `trace_projection`:
every infinite execution of `network` adheres to `caller` via `Cslib.LTS.OmegaExecution`. -/
public theorem infinite_trace_projection
    (states : Nat → World perform request)
    (events : Nat → Option (Event Request (fun _ => Reply)))
    (trace : ∀ n, (network perform request advance).Tr (states n) (events n) (states (n + 1))) :
    FollowsSession perform request events (fun n => (states n).2.phase) :=
  fun n => simulation _ _ _ (trace n)

/-- Every finite prefix of an infinite session-adherent trace projects to a
finite `caller` multitransition. -/
public theorem FollowsSession.prefix_mTr
    {events : Nat → Option (Event Request (fun _ => Reply))} {phases : Nat → Phase Reply}
    (adheres : FollowsSession perform request events phases) :
    ∀ k : Nat, (caller request (Supports perform)).MTr (phases 0)
      ((List.ofFn (fun i : Fin k => events i.1)).filterMap id) (phases k) := by
  intro k
  have prefixTrace :=
    LTS.mapHom_mTr.mp (LTS.OmegaExecution.extract_mTr adheres (Nat.zero_le k))
  rw [ωSequence.extract_eq_ofFn] at prefixTrace
  simp only [Nat.sub_zero, Nat.zero_add] at prefixTrace
  exact prefixTrace

-- A bare support witness can come from an unrelated state. Trace
-- reachability also tracks the state at which the response was computed.
private def Linked (eligible : Authority → Prop) (s : World perform request) : Prop :=
  match s.2 with
  | .computed answer _ | .answered answer =>
    ∃ prior, eligible prior ∧ perform prior request = (answer, s.1)
  | _ => True

/-- Every delivered answer was computed at a reachable authority, producing
the actual final state. Earlier attempts of this exact call and changes
while disconnected account for the prefix, in any finite interleaving. -/
public theorem delivered_at {before after : Authority} {answer : Reply}
    {start : Connection perform request} {events}
    (trace : (network perform request advance).MTr (before, start) events (after, .answered answer))
    (fresh : start = .ready ∨ start = .uncertain) :
    ∃ prior, Relation.ReflTransGen (fun a b => (perform a request).2 = b ∨ advance a b) before prior ∧
      perform prior request = (answer, after) := by
  let reaches := Relation.ReflTransGen (fun a b => (perform a request).2 = b ∨ advance a b) before
  suffices ∀ {s t : World perform request} {es},
      (network perform request advance).MTr s es t → reaches s.1 → Linked reaches s → Linked reaches t by
    exact this trace .refl (by rcases fresh with rfl | rfl <;> trivial)
  intro s t es steps
  induction steps with
  | refl => exact fun _ h => h
  | stepL step _ ih =>
    intro reach link
    cases step with
    | apply done =>
      exact ih (reach.tail (.inl (congrArg Prod.snd done))) ⟨_, reach, done⟩
    | disconnected change => exact ih (reach.tail (.inr change)) trivial
    | deliver => exact ih reach link
    | _ => exact ih reach trivial

/-- The same caller-visible call and cut can occur before any effect or after
the service acts. The two prefixes end with different authority states
whenever the executed operation changed that state. -/
public theorem cut_hides_application (before after : Authority) (reply : Reply)
    (performed : perform before request = (reply, after)) :
    let visible : List (Event Request (fun _ => Reply)) := [.call request, .cut request]
    (∃ events, events.filterMap id = visible ∧
      (network perform request advance).MTr (before, .ready) events (before, .uncertain)) ∧
    (∃ events, events.filterMap id = visible ∧
      (network perform request advance).MTr (before, .ready) events (after, .uncertain)) := by
  refine ⟨⟨[some (.call request), some (.cut request)], rfl, ?_⟩,
    ⟨[some (.call request), none, some (.cut request)], rfl, ?_⟩⟩
  · exact .stepL (.send before) (.stepL (.cutBefore before) .refl)
  · exact .stepL (.send before) (.stepL (.apply performed)
      (.stepL (.cutAfter after reply ⟨before, after, performed⟩) .refl))

/-- A pre-application cut leaves the operation open to a competing writer.
A permitted change while disconnected can determine the retry's reply. -/
public theorem interrupted_retry_trace {before recovered after : Authority} {reply : Reply}
    (covered : advance before recovered) (retried : perform recovered request = (reply, after)) :
    (network perform request advance).MTr (before, .ready)
      [some (.call request), some (.cut request), none, some (.call request), none,
        some (.response request reply)] (after, .answered reply) :=
  .stepL (.send before) (.stepL (.cutBefore before) (.stepL (.disconnected covered)
    (.stepL (.retry recovered) (.stepL (.apply retried)
    (.stepL (.deliver after reply ⟨recovered, after, retried⟩) .refl)))))

/-- Given the exact retry equation at the recovered state, a post-commit cut,
an allowed intervening authority change, and a retry can deliver the new
reply computed at replay without a further state change. Preservation of the recorded
operation belongs to the authority's persistence model. -/
public theorem recovered_reply_trace (before committed recovered : Authority) (original repeated : Reply)
    (performed : perform before request = (original, committed))
    (covered : advance committed recovered)
    (replayed : perform recovered request = (repeated, recovered)) :
    ∃ events : List (Option (Event Request (fun _ => Reply))),
      events.filterMap id = [.call request, .cut request, .call request, .response request repeated] ∧
      (network perform request advance).MTr (before, .ready) events (recovered, .answered repeated) := by
  refine ⟨[some (.call request), none, some (.cut request), none, some (.call request), none,
    some (.response request repeated)], rfl, ?_⟩
  exact .stepL (.send before) (.stepL (.apply performed)
    (.stepL (.cutAfter committed original ⟨before, committed, performed⟩)
    (.stepL (.disconnected covered) (.stepL (.retry recovered)
    (.stepL (.apply replayed) (.stepL (.deliver recovered repeated ⟨recovered, recovered, replayed⟩) .refl))))))

end Network

open _root_.Hydra.Sessions
open RequestReplyChoreo (cell localSig sig)

variable {Request : Type} {Reply : Request → Type} {request : Request}

/-- Roles in one successfully delivered synchronous exchange. -/
public inductive Role where
  /-- The client submits an exact request and receives the reply. -/
  | client
  /-- The service computes a reply to the received request. -/
  | service
  deriving DecidableEq

/-- Values exchanged in the synchronous choreography for a dependent reply type. -/
public inductive Value (Request : Type) (Reply : Request → Type) where
  /-- One complete request. -/
  | request (request : Request)
  /-- A reply indexed by its original request. -/
  | response (request : Request) (reply : Reply request)

/-- Dependent service reply relation lifted to `Value Request Reply`. -/
@[expose] public def replyRel (answers : (r : Request) → Reply r → Prop) :
    Value Request Reply → Value Request Reply → Prop
  | .request requested, .response returned answer =>
    ∃ h : returned = requested, answers requested (h ▸ answer)
  | _, _ => False

/-- Synchronous two-role exchange for a dependent reply type. -/
@[expose] public def exchange (answers : (r : Request) → Reply r → Prop) :
    Languages.Mech.Choreography Role (sig Role (Value Request Reply)) Empty Empty :=
  RequestReplyChoreo.exchange .client .service (by decide) (replyRel answers)

/-- A role-local process for the dependent synchronous exchange. -/
public abbrev Endpoint (Request : Type) (Reply : Request → Type) :=
  Process Role (localSig (Value Request Reply)) Empty Empty

/-- Project the global dependent exchange to its client and service roles. -/
@[expose] public def endpoints (answers : (r : Request) → Reply r → Prop) (role : Role) :
    Endpoint Request Reply :=
  RequestReplyChoreo.endpoints .client .service (by decide) (replyRel answers) role

/-- Configuration of the projected dependent endpoint network. -/
public abbrev Configuration (Request : Type) (Reply : Request → Type) :=
  Cfg Role (sig Role (Value Request Reply)) Empty Empty

/-- Synchronous LTS for the projected dependent endpoint network. -/
public def serviceLts {Request : Type} {Reply : Request → Type} :
    LTS (Configuration Request Reply) (Cfg.TrLabel.{0} Role Empty) :=
  Cfg.lts

/-- Load the retained request at the client and an arbitrary initial service value. -/
public def initial (answers : (r : Request) → Reply r → Prop) (request : Request)
    (serviceValue : Value Request Reply) : Configuration Request Reply :=
  ⟨endpoints answers, fun | .client, _ => .request request | .service, _ => serviceValue⟩

variable {answers : (r : Request) → Reply r → Prop}

/-- Both projected roles retain the request. Only the service can send next. -/
public def afterRequest (answers : (r : Request) → Reply r → Prop) (request : Request) :
    Configuration Request Reply :=
  ⟨fun | .client => .pre (.recvValue .service cell) .nil
       | .service => .pre (.sendValue .client (.call (replyRel answers) (.var cell))) .nil,
    fun _ _ => .request request⟩

private theorem afterRequest_eq (answers : (r : Request) → Reply r → Prop) (request : Request)
    (serviceValue : Value Request Reply) :
    afterRequest answers request =
      ⟨StraightLine.endpoint
          [.com .service (.call (replyRel answers) (.var cell)) .client cell (by decide)],
        (fun | .client, _ => .request request | .service, _ => serviceValue)[⟨.service, cell⟩ := .request request]⟩ := by
  refine EndpointSteps.cfg_eq ?_ ?_
  · funext role
    cases role <;> rfl
  · funext role x
    cases role <;> cases x <;> rfl

/-- The exact two-message projected exchange, including the caller's final
cell and termination of both roles, for a specified initial service cell. -/
@[expose] public def Exchange (answers : (r : Request) → Reply r → Prop)
    (request : Request) (reply : Reply request) (old : Value Request Reply) : Prop :=
  ∃ final : Configuration Request Reply,
    serviceLts.MTr (initial answers request old)
      [.com .client .service (.request request : Value Request Reply),
       .com .service .client (.response request reply : Value Request Reply)] final ∧
    final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil

/-- Any permitted answer admits a terminating exchange from any old service cell. -/
public theorem service_trace {reply : Reply request} (allowed : answers request reply)
    (old : Value Request Reply) : Exchange answers request reply old := by
  obtain ⟨final, run, heard, _, done⟩ :=
    RequestReplyChoreo.trace Role.client Role.service (by decide) (replyRel answers)
      (req := .request request) (resp := .response request reply) ⟨rfl, allowed⟩
      (fun | .client, _ => .request request | .service, _ => old) rfl
  exact ⟨final, run, heard, done⟩

open Hydra.Protocol.EndpointSteps

variable {old : Value Request Reply}
  {l : Cfg.TrLabel.{0} Role Empty} {next : Configuration Request Reply}

/-- The service can only reply after receiving the request. -/
public theorem no_second_request (other : Request) :
    ¬ (serviceLts (Request := Request) (Reply := Reply)).Tr (afterRequest answers request)
      (.com .client .service (.request other : Value Request Reply)) next := by
  intro step
  rw [afterRequest_eq answers request (.request request)] at step
  obtain ⟨_, _, impossible, _⟩ :=
    RequestReplyChoreo.only_response Role.client Role.service (by decide) (replyRel answers) step
  cases impossible

/-- Reading every input as a request reaches the reply phase exactly for
the retained request alone, independently of the service's answer relation. -/
public theorem request_trace_iff (messages : Array Request) :
    (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old)
      (messages.toList.map fun q => .com .client .service (.request q : Value Request Reply)) (afterRequest answers request) ↔
    messages = #[request] := by
  rw [afterRequest_eq answers request old]
  exact RequestReplyChoreo.request_trace_iff Role.client Role.service (by decide) (replyRel answers)
    Value.request (fun _ _ h => Value.request.inj h) rfl messages

/-- Every terminated exchange delivers the original request and a permitted
reply. The service cell contains the request, not a successor state. -/
public theorem service_completed_trace {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Configuration Request Reply}
    (run : (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old) events final)
    (done : ∀ r, final.net r = .nil) :
    ∃ reply : Reply request, events = [.com .client .service (.request request : Value Request Reply),
      .com .service .client (.response request reply : Value Request Reply)] ∧
      final.store .client () = .response request reply ∧ final.store .service () = .request request ∧
      answers request reply := by
  obtain ⟨resp, hrel, hev, hclient, hserv⟩ :=
    RequestReplyChoreo.completed_trace Role.client Role.service (by decide) (replyRel answers)
      (req := .request request) rfl run done
  cases resp with
  | request => contradiction
  | response original answer =>
    obtain ⟨rfl, allowed⟩ := hrel
    exact ⟨answer, hev, hclient, hserv, allowed⟩

/-- Terminating delivery with the given answer, for every initial service
cell, without presupposing the number or shape of the labels. -/
@[expose] public def Delivered (answers : (r : Request) → Reply r → Prop)
    (request : Request) (reply : Reply request) : Prop :=
  RequestReplyChoreo.DeliveredWith Role.client Role.service (by decide) (replyRel answers)
    (fun req old => fun | .client, _ => req | .service, _ => old)
    (.request request) (.response request reply)

/-- Delivery by the projected endpoints coincides with the service relation. -/
public theorem delivered_iff {reply : Reply request} :
    Delivered answers request reply ↔ answers request reply :=
  (RequestReplyChoreo.deliveredWith_iff Role.client Role.service (by decide) (replyRel answers)
    (fun req old => fun | .client, _ => req | .service, _ => old) (fun _ _ => rfl)
    (req := .request request) (resp := .response request reply)).trans
    ⟨fun ⟨rfl, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Any two communications already terminate both endpoints, with the
original request and the supported reply. This inversion does not assume
termination, the roles, or either of the two messages. -/
public theorem exchange_inv {p q r s : Role} {sent received : Value Request Reply}
    {final : Configuration Request Reply}
    (trace : serviceLts.MTr (initial answers request old) [.com p q sent, .com r s received] final) :
    p = .client ∧ q = .service ∧ r = .service ∧ s = .client ∧
    sent = .request request ∧ ∃ answer : Reply request,
      received = .response request answer ∧ answers request answer ∧
      final.store .client () = received ∧ (∀ role, final.net role = .nil) ∧
      ∀ retry, (caller request answers retry).MTr .ready
        [.call request, .response request answer] (.answered answer) := by
  have done : ∀ role, final.net role = .nil := by
    cases trace with
    | stepL first rest =>
      obtain ⟨_, rfl⟩ := RequestReplyChoreo.only_request Role.client Role.service (by decide) (replyRel answers) first
      cases rest with
      | stepL second finish =>
        obtain ⟨_, _, _, rfl⟩ := RequestReplyChoreo.only_response Role.client Role.service (by decide) (replyRel answers) second
        cases finish; exact fun _ => rfl
  obtain ⟨reply, eq, stored, _, heard⟩ := service_completed_trace trace done
  simp only [List.cons.injEq, Cfg.TrLabel.com.injEq, heq_eq_eq, true_and] at eq
  obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, _⟩ := eq
  exact ⟨rfl, rfl, rfl, rfl, rfl, reply, rfl, heard, stored, done, fun _ => response_trace heard⟩

/-- A replacement introduces no new caller trace iff each of its observations
is deliverable by the reference exchange. Pending attempts and cuts need no reply. -/
public theorem traces_subset_iff {other : (q : Request) → Reply q → Prop} :
    (caller request other retryable).traces .ready ⊆ (caller request answers retryable).traces .ready ↔
      ∀ reply, other request reply → Delivered answers request reply := by
  constructor
  · intro subset reply heard
    exact delivered_iff.mpr (response_mem (subset ⟨_, response_trace heard⟩) (by simp))
  · intro incl events trace
    obtain ⟨last, run⟩ := trace
    have sim : (caller request other retryable).IsSimulationMap (caller request answers retryable) id := by
      rintro _ _ _ ⟨msg, rfl⟩
      cases msg with
      | request => exact ⟨.request, rfl⟩
      | retry h => exact ⟨.retry h, rfl⟩
      | retryReply r h => exact ⟨.retryReply r h, rfl⟩
      | transportCut => exact ⟨.transportCut, rfl⟩
      | response r heard => exact ⟨.response r (delivered_iff.mp (incl r heard)), rfl⟩
    exact ⟨last, sim.sim_trace run⟩

section Deterministic

variable {Authority R : Type} {perform : Authority → Request → R × Authority}

/-- At a fixed authority state the delivered reply is the operation's result. -/
public theorem exchange_trace (state : Authority) (request : Request)
    (old : Value Request (fun _ => R)) :
    Exchange (fun q answer => (perform state q).1 = answer) request (perform state request).1 old :=
  service_trace (answers := fun q answer => (perform state q).1 = answer) (request := request) rfl old

variable {state : Authority} {old : Value Request (fun _ => R)}

/-- Every terminated projection exchanged exactly the retained command and
the authority's answer. The service cell stores the received command, not
the successor authority state. -/
public theorem completed_trace {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Configuration Request (fun _ => R)}
    (run : serviceLts.MTr
      (initial (fun q answer => (perform state q).1 = answer) request old) events final)
    (done : ∀ r, final.net r = .nil) :
    let response := Value.response (Reply := fun _ => R) request (perform state request).1
    events = [.com .client .service (.request request : Value Request (fun _ => R)), .com .service .client response] ∧
      final.store .client () = response ∧ final.store .service () = .request request := by
  obtain ⟨reply, labels, heard, received, eq⟩ := service_completed_trace
    (answers := fun q answer => (perform state q).1 = answer) run done
  cases eq
  exact ⟨labels, heard, received⟩

end Deterministic

end Hydra.Protocol.AuthorityCall
