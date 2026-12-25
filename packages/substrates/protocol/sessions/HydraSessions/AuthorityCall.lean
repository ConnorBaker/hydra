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

/-- Caller session extended with stuttering (`none`) steps that preserve the phase. -/
private def callerOpt (request : Request) (observed : Reply → Prop) :
    LTS (Phase Reply) (Option (Event Request Reply)) :=
  ⟨fun before event after => match event with
    | none => before = after
    | some ev => (caller request observed).Tr before ev after⟩

/-- Infinite-trace session adherence expressed directly as a
`Cslib.LTS.OmegaExecution` of `callerOpt`: hidden (`none`) steps preserve
the phase and visible (`some ev`) steps advance `caller`. -/
public def FollowsSession (perform : Authority → Request → Reply × Authority)
    (request : Request) (events : Nat → Option (Event Request Reply))
    (phases : Nat → Phase Reply) : Prop :=
  (callerOpt request (Supports perform request)).OmegaExecution ⟨phases⟩ ⟨events⟩

/-- Soundness for infinite network traces, complementing `trace_projection`:
every infinite execution of `network` adheres to `caller` via `Cslib.LTS.OmegaExecution`. -/
public theorem infinite_trace_projection
    (states : Nat → World perform request)
    (events : Nat → Option (Event Request Reply))
    (trace : ∀ n, (network perform request advance).Tr (states n) (events n) (states (n + 1))) :
    FollowsSession perform request events (fun n => (states n).2.phase) := by
  intro n
  have step := trace n
  cases h : events n with
  | none =>
    rw [h] at step
    change (match events n with | none => _ | some _ => _)
    rw [h]
    exact step_none step
  | some ev =>
    rw [h] at step
    change (match events n with | none => _ | some _ => _)
    rw [h]
    exact step_some step

/-- Every finite prefix of an infinite session-adherent trace projects to a
finite `caller` multitransition. -/
public theorem FollowsSession.prefix_mTr
    {events : Nat → Option (Event Request Reply)} {phases : Nat → Phase Reply}
    (adheres : FollowsSession perform request events phases) :
    ∀ k : Nat, (caller request (Supports perform request)).MTr (phases 0)
      ((List.ofFn (fun i : Fin k => events i.1)).filterMap id) (phases k)
  | 0 => by simp
  | k + 1 => by
    have head := adheres 0
    have tail : FollowsSession perform request (fun n => events (n + 1)) (fun n => phases (n + 1)) :=
      fun n => adheres (n + 1)
    have rest := prefix_mTr tail k
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.filterMap_cons]
    cases h0 : events 0 with
    | none =>
      have hphase : phases 0 = phases 1 := by
        change (match events 0 with | none => _ | some _ => _) at head
        rw [h0] at head
        exact head
      simpa only [id_eq, hphase] using rest
    | some ev =>
      change (match events 0 with | none => _ | some _ => _) at head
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
    Delivered answers request reply ↔ answers request reply :=
  (Iff.trans (forall_congr' fun _ => exists_comm)
    (RequestReplyChoreo.deliveredWith_iff Role.client Role.service (by decide) (replyRel answers)
      (fun req old => fun | .client, _ => req | .service, _ => old) (fun _ _ => rfl)
      (req := .request request) (resp := .response request reply))).trans
    ⟨And.right, fun h => ⟨rfl, h⟩⟩

/-- Simulate any LTS whose steps preserve an invariant and map to `AuthorityCall.caller` transitions. -/
public theorem simulate_caller {S E Request Reply : Type} {L : LTS S E}
    {request : Request} {observed : Reply → Prop}
    (Inv : S → Prop) (phaseOf : S → Phase Reply) (eventOf : E → Event Request Reply)
    (step_sim : ∀ {b a e}, Inv b → L.Tr b e a →
      Inv a ∧ (caller request observed).Tr (phaseOf b) (eventOf e) (phaseOf a))
    {before after : S} {events : List E}
    (inv : Inv before) (trace : L.MTr before events after) :
    (caller request observed).MTr (phaseOf before) (events.map eventOf) (phaseOf after) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    obtain ⟨hinv, hstep⟩ := step_sim inv first
    exact .stepL hstep (ih hinv)

/-- Invariant-free corollary of `simulate_caller`. -/
public theorem simulate_caller' {S E Request Reply : Type} {L : LTS S E}
    {request : Request} {observed : Reply → Prop}
    (phaseOf : S → Phase Reply) (eventOf : E → Event Request Reply)
    (step_sim : ∀ {b a e}, L.Tr b e a →
      (caller request observed).Tr (phaseOf b) (eventOf e) (phaseOf a))
    {before after : S} {events : List E}
    (trace : L.MTr before events after) :
    (caller request observed).MTr (phaseOf before) (events.map eventOf) (phaseOf after) :=
  simulate_caller (fun _ => True) phaseOf eventOf (fun _ h => ⟨trivial, step_sim h⟩) trivial trace

namespace Dep

/-! Dependent-reply authority call session and synchronous choreography,
where the reply type `Reply : Request → Type` depends on the submitted request. -/

variable {Request : Type} {Reply : Request → Type}

/-- Caller phases for one request whose reply type depends on `request`. -/
public inductive Phase (request : Request) where
  /-- The caller can submit the retained request. -/
  | ready
  /-- The caller has submitted the request and awaits a reply. -/
  | awaiting
  /-- The connection cut without an authoritative observation. -/
  | uncertain
  /-- The caller received a response indexed by `request`. -/
  | answered (reply : Reply request)

/-- Legal caller transitions for one request with a dependent reply type. -/
public inductive Message (request : Request) (observed : Reply request → Prop) :
    Phase (Reply := Reply) request → Phase (Reply := Reply) request → Type where
  /-- Submit the retained request for the first time. -/
  | request : Message request observed .ready .awaiting
  /-- Submit the same request after an uncertain outcome. -/
  | retry : Message request observed .uncertain .awaiting
  /-- Observe a transport cut without a reply. -/
  | transportCut : Message request observed .awaiting .uncertain
  /-- Receive a reply permitted for this request. -/
  | response (reply : Reply request) (heard : observed reply) :
      Message request observed .awaiting (.answered reply)

/-- Visible caller labels carrying the request and request-indexed reply. -/
public inductive Event (Request : Type) (Reply : Request → Type) where
  /-- A submission identifies the exact request. -/
  | call (request : Request)
  /-- A cut leaves the submission outcome unknown. -/
  | cut (request : Request)
  /-- A delivered response is indexed by its request. -/
  | response (request : Request) (reply : Reply request)

private def Message.event {request : Request} {observed : Reply request → Prop}
    {before after : Phase (Reply := Reply) request} :
    Message request observed before after → Event Request Reply
  | .request | .retry => .call request
  | .transportCut => .cut request
  | .response reply _ => .response request reply

/-- Caller LTS for a request-indexed reply type. -/
public def caller (request : Request) (observed : Reply request → Prop) :
    LTS (Phase (Reply := Reply) request) (Event Request Reply) :=
  ⟨fun before event after => ∃ message : Message request observed before after,
    message.event = event⟩

/-- Values exchanged in the synchronous choreography for a dependent reply type. -/
public inductive Value (Request : Type) (Reply : Request → Type) where
  /-- One complete request. -/
  | request (request : Request)
  /-- A reply indexed by its original request. -/
  | response (request : Request) (reply : Reply request)

/-- Local signature for each participant in `AuthorityCall.Dep`. -/
public abbrev localSig (Request : Type) (Reply : Request → Type) : Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Unit (Value Request Reply)

/-- Network signature for `AuthorityCall.Dep`. -/
public abbrev sig (Request : Type) (Reply : Request → Type) : Mech.Sig Role :=
  EndpointSteps.uniformSig Role Unit (Value Request Reply)

/-- The single local state variable of each participant. -/
public abbrev cell {Request : Type} {Reply : Request → Type} :
    (localSig Request Reply).Var (Value Request Reply) :=
  EndpointSteps.uniformVar ()

/-- Dependent service reply relation lifted to `Dep.Value Request Reply`. -/
@[expose] public def replyRel (answers : (r : Request) → Reply r → Prop) :
    Value Request Reply → Value Request Reply → Prop
  | .request requested, .response returned answer =>
    ∃ h : returned = requested, answers requested (h ▸ answer)
  | _, _ => False

/-- Synchronous two-role exchange for a dependent reply type. -/
@[expose] public def exchange (answers : (r : Request) → Reply r → Prop) :
    Languages.Mech.Choreography Role (sig Request Reply) Empty Empty :=
  RequestReplyChoreo.exchange .client .service (by decide) (replyRel answers)

/-- A role-local process for the dependent synchronous exchange. -/
public abbrev Endpoint (Request : Type) (Reply : Request → Type) :=
  Process Role (localSig Request Reply) Empty Empty

/-- Project the global dependent exchange to its client and service roles. -/
@[expose] public def endpoints (answers : (r : Request) → Reply r → Prop) (role : Role) :
    Endpoint Request Reply :=
  RequestReplyChoreo.endpoints .client .service (by decide) (replyRel answers) role

/-- Configuration of the projected dependent endpoint network. -/
public abbrev Configuration (Request : Type) (Reply : Request → Type) :=
  Cfg Role (sig Request Reply) Empty Empty

/-- Synchronous LTS for the projected dependent endpoint network. -/
public def serviceLts {Request : Type} {Reply : Request → Type} :
    LTS (Configuration Request Reply) (Cfg.TrLabel.{0} Role Empty) :=
  Cfg.lts

/-- Load the retained request at the client and an arbitrary initial service value. -/
public def initial (answers : (r : Request) → Reply r → Prop) (request : Request)
    (serviceValue : Value Request Reply) : Configuration Request Reply :=
  ⟨endpoints answers, fun | .client, _ => .request request | .service, _ => serviceValue⟩

/-- Any permitted dependent answer admits a completed synchronous exchange from
any initial service cell. -/
public theorem service_trace {answers : (r : Request) → Reply r → Prop}
    {request : Request} {reply : Reply request} (allowed : answers request reply)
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

/-- Every terminated dependent exchange delivers the original request and a
permitted request-indexed reply. -/
public theorem service_completed_trace {answers : (r : Request) → Reply r → Prop}
    {request : Request} {old : Value Request Reply}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Configuration Request Reply}
    (run : (serviceLts (Request := Request) (Reply := Reply)).MTr
      (initial answers request old) events final)
    (done : ∀ r, final.net r = .nil) :
    ∃ reply : Reply request,
      events = [.com .client .service (.request request : Value Request Reply),
        .com .service .client (.response request reply : Value Request Reply)] ∧
      final.store .client () = .response request reply ∧
      final.store .service () = .request request ∧
      answers request reply := by
  obtain ⟨resp, hrel, hev, hclient, hserv⟩ :=
    RequestReplyChoreo.completed_trace Role.client Role.service (by decide) (replyRel answers)
      (req := .request request) rfl run done
  cases resp with
  | request => contradiction
  | response original answer =>
    obtain ⟨rfl, allowed⟩ := hrel
    exact ⟨answer, hev, hclient, hserv, allowed⟩

/-- Completed positive delivery for a dependent-reply exchange, independent of
the initial service cell. -/
public def Delivered (answers : (r : Request) → Reply r → Prop)
    (request : Request) (reply : Reply request) : Prop :=
  ∀ old : Value Request Reply, ∃ events final,
    (serviceLts (Request := Request) (Reply := Reply)).MTr
      (initial answers request old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response request reply

/-- Delivery by the projected dependent endpoints coincides with the service relation. -/
public theorem delivered_iff {answers : (r : Request) → Reply r → Prop}
    {request : Request} {reply : Reply request} :
    Delivered answers request reply ↔ answers request reply :=
  (Iff.trans (forall_congr' fun _ => exists_comm)
    (RequestReplyChoreo.deliveredWith_iff Role.client Role.service (by decide) (replyRel answers)
      (fun req old => fun | .client, _ => req | .service, _ => old) (fun _ _ => rfl)
      (req := .request request) (resp := .response request reply))).trans
    ⟨fun ⟨rfl, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Invariant-free simulation theorem targeting `AuthorityCall.Dep.caller`. -/
public theorem simulate_caller {S E Request : Type} {Reply : Request → Type} {L : LTS S E}
    {request : Request} {observed : Reply request → Prop}
    (phaseOf : S → Phase (Reply := Reply) request) (eventOf : E → Event Request Reply)
    (step_sim : ∀ {b a e}, L.Tr b e a →
      (caller (Reply := Reply) request observed).Tr (phaseOf b) (eventOf e) (phaseOf a))
    {before after : S} {events : List E}
    (trace : L.MTr before events after) :
    (caller (Reply := Reply) request observed).MTr
      (phaseOf before) (events.map eventOf) (phaseOf after) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih => exact .stepL (step_sim first) ih

end Dep

end Hydra.Protocol.AuthorityCall
