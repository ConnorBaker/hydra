module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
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

variable {Authority Request Reply : Type}

private def Message.event {request : Request} {observed : Reply → Prop}
    {before after : Phase Reply} : Message request observed before after → Event Request Reply
  | .request | .retry => .call request
  | .transportCut => .cut request
  | .response reply _ => .response request reply

/-- The labeled transition system for the caller's session. -/
public def caller (request : Request) (observed : Reply → Prop) : LTS (Phase Reply) (Event Request Reply) :=
  ⟨fun before event after => ∃ message : Message request observed before after, message.event = event⟩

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
    World perform request → Option (Event Request Reply) → World perform request → Prop where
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
    LTS (World perform request) (Option (Event Request Reply)) := ⟨Step perform request advance⟩

variable {perform : Authority → Request → Reply × Authority} {request : Request} {advance : Authority → Authority → Prop}

/-- Hiding internal authority events projects every finite network trace to
a legal local session of the caller, including cuts and exact retries. -/
public theorem trace_projection {before after : World perform request} {events}
    (trace : (network perform request advance).MTr before events after) :
    (caller request (Supports perform request)).MTr before.2.phase (events.filterMap id) after.2.phase := by
  have sim : (network perform request advance).IsSimulationMap
      ((caller request (Supports perform request)).mapHom Language.Hom.reduceOption)
      (fun w => w.2.phase) := by
    intro _ _ _ step
    rw [LTS.mapHom_tr]
    cases step with
    | send => exact .stepL ⟨.request, rfl⟩ .refl
    | retry => exact .stepL ⟨.retry, rfl⟩ .refl
    | cutBefore | cutAfter => exact .stepL ⟨.transportCut, rfl⟩ .refl
    | apply | disconnected => exact .refl
    | deliver _ reply supported => exact .stepL ⟨.response reply supported, rfl⟩ .refl
  exact LTS.mapHom_mTr.mp (sim.sim_trace trace)

private theorem step_none {w w' : World perform request}
    (step : (network perform request advance).Tr w none w') :
    w.2.phase = w'.2.phase := by
  cases step <;> grind

private theorem step_some {w w' : World perform request} {ev : Event Request Reply}
    (step : (network perform request advance).Tr w (some ev) w') :
    (caller request (Supports perform request)).Tr w.2.phase ev w'.2.phase := by
  cases step with
  | send => exact ⟨.request, rfl⟩
  | retry => exact ⟨.retry, rfl⟩
  | cutBefore | cutAfter => exact ⟨.transportCut, rfl⟩
  | deliver _ reply supported => exact ⟨.response reply supported, rfl⟩

/-- Coinductive weak simulation of `network` by `caller`: internal (`none`)
steps preserve the caller's projected phase and visible (`some ev`) steps
correspond to a transition in `caller`, continuing coinductively. -/
public def SimulatesInfinite (perform : Authority → Request → Reply × Authority)
    (request : Request) (advance : Authority → Authority → Prop)
    (w : World perform request) (p : Phase Reply) : Prop :=
  p = w.2.phase ∧
  ∀ e w', (network perform request advance).Tr w e w' →
    (match e with
     | none => p = w'.2.phase
     | some ev => (caller request (Supports perform request)).Tr p ev w'.2.phase) ∧
    SimulatesInfinite perform request advance w' w'.2.phase
coinductive_fixpoint

/-- Every network world is coinductively simulated by its projected caller phase. -/
public theorem simulatesInfinite_phase (w : World perform request) :
    SimulatesInfinite perform request advance w w.2.phase := by
  refine SimulatesInfinite.coinduct perform request advance
    (fun w p => p = w.2.phase) ?_ w w.2.phase rfl
  rintro w p rfl
  refine ⟨rfl, fun e w' step => ?_⟩
  cases e with
  | none => exact ⟨step_none step, rfl⟩
  | some ev => exact ⟨step_some step, rfl⟩

/-- Coinductive infinite-trace session adherence: along a stream of optional
events and caller phases, hidden (`none`) steps preserve the phase and visible
(`some ev`) steps advance `caller`. -/
public def FollowsSession (perform : Authority → Request → Reply × Authority)
    (request : Request) (events : Nat → Option (Event Request Reply))
    (phases : Nat → Phase Reply) : Prop :=
  (match events 0 with
   | none => phases 0 = phases 1
   | some ev => (caller request (Supports perform request)).Tr (phases 0) ev (phases 1)) ∧
  FollowsSession perform request (fun n => events (n + 1)) (fun n => phases (n + 1))
coinductive_fixpoint

/-- Soundness for infinite network traces, complementing `trace_projection`:
every infinite execution of `network` coinductively adheres to `caller`. -/
public theorem infinite_trace_projection
    (states : Nat → World perform request)
    (events : Nat → Option (Event Request Reply))
    (trace : ∀ n, (network perform request advance).Tr (states n) (events n) (states (n + 1))) :
    FollowsSession perform request events (fun n => (states n).2.phase) := by
  refine FollowsSession.coinduct perform request
    (fun es ps => ∃ ss : Nat → World perform request,
      (∀ n, (network perform request advance).Tr (ss n) (es n) (ss (n + 1))) ∧
      ps = fun n => (ss n).2.phase)
    ?_ events (fun n => (states n).2.phase) ⟨states, trace, rfl⟩
  rintro es ps ⟨ss, hss, rfl⟩
  refine ⟨?_, fun n => ss (n + 1), fun n => hss (n + 1), rfl⟩
  have step := hss 0
  cases h0 : es 0 with
  | none => rw [h0] at step; exact step_none step
  | some ev => rw [h0] at step; exact step_some step

/-- Every finite prefix of an infinite session-adherent trace projects to a
finite `caller` multitransition. -/
public theorem FollowsSession.prefix_mTr
    {events : Nat → Option (Event Request Reply)} {phases : Nat → Phase Reply}
    (adheres : FollowsSession perform request events phases) :
    ∀ k : Nat, (caller request (Supports perform request)).MTr (phases 0)
      ((List.ofFn (fun i : Fin k => events i.1)).filterMap id) (phases k)
  | 0 => by simp
  | k + 1 => by
    rw [FollowsSession] at adheres
    obtain ⟨head, tail⟩ := adheres
    have rest := prefix_mTr tail k
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.filterMap_cons]
    cases h0 : events 0 with
    | none =>
      rw [h0] at head
      simpa [head] using rest
    | some ev =>
      rw [h0] at head
      exact .stepL head rest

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
    let visible : List (Event Request Reply) := [.call request, .cut request]
    (∃ events, events.filterMap id = visible ∧
      (network perform request advance).MTr (before, .ready) events (before, .uncertain)) ∧
    (∃ events, events.filterMap id = visible ∧
      (network perform request advance).MTr (before, .ready) events (after, .uncertain)) := by
  refine ⟨⟨[some (.call request), some (.cut request)], rfl, ?_⟩,
    ⟨[some (.call request), none, some (.cut request)], rfl, ?_⟩⟩
  · exact .stepL (.send before) (.stepL (.cutBefore before) .refl)
  · exact .stepL (.send before) (.stepL (.apply performed)
      (.stepL (.cutAfter after reply ⟨before, after, performed⟩) .refl))

/-- Given the exact retry equation at the recovered state, a post-commit cut,
an allowed intervening authority change, and a retry can deliver the new
reply computed at replay without a further state change. Preservation of the recorded
operation belongs to the authority's persistence model. -/
public theorem recovered_reply_trace (before committed recovered : Authority) (original repeated : Reply)
    (performed : perform before request = (original, committed))
    (covered : advance committed recovered)
    (replayed : perform recovered request = (repeated, recovered)) :
    ∃ events : List (Option (Event Request Reply)),
      events.filterMap id = [.call request, .cut request, .call request, .response request repeated] ∧
      (network perform request advance).MTr (before, .ready) events (recovered, .answered repeated) := by
  refine ⟨[some (.call request), none, some (.cut request), none, some (.call request), none,
    some (.response request repeated)], rfl, ?_⟩
  exact .stepL (.send before) (.stepL (.apply performed)
    (.stepL (.cutAfter committed original ⟨before, committed, performed⟩)
    (.stepL (.disconnected covered) (.stepL (.retry recovered)
    (.stepL (.apply replayed) (.stepL (.deliver recovered repeated ⟨recovered, recovered, replayed⟩) .refl))))))

/-- Roles in one successfully delivered synchronous exchange. -/
public inductive Role where
  /-- The client submits an exact request and receives the reply. -/
  | client
  /-- The service computes a reply to the received request. -/
  | service
  deriving DecidableEq

/-- Values carried by the global choreography. -/
public inductive Value (Request Reply : Type) where
  /-- One complete request. -/
  | request (request : Request)
  /-- A reply and its original request. -/
  | response (request : Request) (reply : Reply)

/-- Local signature for each participant in `AuthorityCall`. -/
public abbrev localSig (Request Reply : Type) : Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Unit (Value Request Reply)

/-- Network signature for `AuthorityCall`. -/
public abbrev sig (Request Reply : Type) : Mech.Sig Role :=
  EndpointSteps.uniformSig Role Unit (Value Request Reply)

/-- The single local state variable of each participant. -/
public abbrev cell {Request Reply : Type} : (localSig Request Reply).Var (Value Request Reply) :=
  EndpointSteps.uniformVar ()

/-- Service reply relation lifted to `Value Request Reply`. -/
@[expose] public def replyRel (answers : Request → Reply → Prop) :
    Value Request Reply → Value Request Reply → Prop
  | .request requested, .response returned answer =>
    returned = requested ∧ answers requested answer
  | _, _ => False

open _root_.Hydra.Sessions

/-- Send the request, then send the service response. -/
@[expose] public def exchange (answers : Request → Reply → Prop) :
    Languages.Mech.Choreography Role (sig Request Reply) Empty Empty :=
  RequestReplyChoreo.exchange .client .service (by decide) (replyRel answers)

/-- A role-local process for the successfully delivered exchange. -/
public abbrev Endpoint (Request Reply : Type) := Process Role (localSig Request Reply) Empty Empty

/-- Project the service's and caller's programs from the two prefixes. -/
@[expose] public def endpoints (answers : Request → Reply → Prop) (role : Role) : Endpoint Request Reply :=
  RequestReplyChoreo.endpoints .client .service (by decide) (replyRel answers) role

/-- Configuration of the synchronous projected endpoint network. -/
public abbrev Configuration (Request Reply : Type) := Cfg Role (sig Request Reply) Empty Empty

/-- Projected service with a possibly partial or nondeterministic reply relation. -/
public def serviceLts {Request Reply : Type} :
    LTS (Configuration Request Reply) (Cfg.TrLabel.{0} Role Empty) :=
  Cfg.lts

variable {answers : Request → Reply → Prop}

/-- Load the retained command at the client and any initial service value. -/
public def initial (answers : Request → Reply → Prop) (request : Request)
    (serviceValue : Value Request Reply) : Configuration Request Reply :=
  ⟨endpoints answers, fun | .client, _ => .request request | .service, _ => serviceValue⟩

/-- Both projected roles retain the request. Only the service can send next. -/
public def afterRequest (answers : Request → Reply → Prop) (request : Request) :
    Configuration Request Reply :=
  ⟨fun | .client => .pre (.recvValue .service cell) .nil
       | .service => .pre (.sendValue .client (.call (replyRel answers) (.var cell))) .nil,
    fun _ _ => .request request⟩

private theorem afterRequest_eq (answers : Request → Reply → Prop) (request : Request)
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

/-- Any permitted answer has a completed synchronous exchange from any
initial service cell. -/
public theorem service_trace {reply : Reply} (allowed : answers request reply)
    (old : Value Request Reply) :
    ∃ final : Configuration Request Reply,
      (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old)
        [.com .client .service (.request request : Value Request Reply),
         .com .service .client (.response request reply : Value Request Reply)] final ∧
      final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil := by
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
    ∃ reply, events = [.com .client .service (.request request : Value Request Reply),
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

/-- Fixing the authority state and transition determines its reply. -/
public def endpointLts {Request Reply : Type} :
    LTS (Configuration Request Reply) (Cfg.TrLabel.{0} Role Empty) :=
  serviceLts

/-- The projected endpoints admit a synchronous trace that returns the
result of applying the service operation to the request it received. The
service's initial local value is arbitrary. -/
public theorem exchange_trace (state : Authority) (request : Request) (serviceValue : Value Request Reply) :
    let reply := (perform state request).1
    ∃ final : Configuration Request Reply,
      (endpointLts (Request := Request) (Reply := Reply)).MTr
        (initial (fun q answer => (perform state q).1 = answer) request serviceValue)
        [.com .client .service (.request request : Value Request Reply),
         .com .service .client (.response request reply : Value Request Reply)] final ∧
      final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil := by
  exact service_trace (answers := fun q answer => (perform state q).1 = answer)
    (request := request) rfl serviceValue

variable {state : Authority}

/-- Every terminated projection exchanged exactly the retained command and
the authority's answer. The service cell stores the received command, not
the successor authority state. -/
public theorem completed_trace {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Configuration Request Reply}
    (run : (endpointLts (Request := Request) (Reply := Reply)).MTr
      (initial (fun q answer => (perform state q).1 = answer) request old) events final)
    (done : ∀ r, final.net r = .nil) :
    let response := Value.response request (perform state request).1
    events = [.com .client .service (.request request : Value Request Reply), .com .service .client response] ∧
      final.store .client () = response ∧ final.store .service () = .request request := by
  obtain ⟨reply, labels, heard, received, eq⟩ := service_completed_trace
    (answers := fun q answer => (perform state q).1 = answer) run done
  cases eq
  exact ⟨labels, heard, received⟩

/-- A completed positive exchange of the projected endpoints, independent
of the initial contents of the service's message cell. -/
public def Delivered (answers : Request → Reply → Prop) (request : Request) (reply : Reply) : Prop :=
  ∀ old : Value Request Reply, ∃ events final,
    (serviceLts (Request := Request) (Reply := Reply)).MTr
      (initial answers request old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response request reply

/-- Delivery by the projected endpoints coincides with the service relation. -/
public theorem delivered_iff {reply : Reply} :
    Delivered answers request reply ↔ answers request reply := by
  constructor
  · intro delivery
    obtain ⟨_, _, trace, done, heard⟩ := delivery (.request request)
    obtain ⟨answer, _, stored, _, ok⟩ := service_completed_trace trace done
    cases stored.symm.trans heard
    exact ok
  · intro ok old
    obtain ⟨final, trace, stored, done⟩ := service_trace ok old
    exact ⟨_, final, trace, done, stored⟩

/-- A delivered service exchange yields a legal caller session trace. -/
public theorem delivered_caller_trace {reply : Reply}
    (delivered : Delivered answers request reply) :
    (caller request (answers request)).MTr .ready [.call request, .response request reply] (.answered reply) :=
  .stepL ⟨.request, rfl⟩ (.stepL ⟨.response reply (delivered_iff.mp delivered), rfl⟩ .refl)

end Hydra.Protocol.AuthorityCall
