module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Mathlib.Logic.Relation
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation
import HydraSessions.EndpointSteps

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

/-- The caller's view of one exact operation. -/
public inductive Phase (Reply : Type) where
  /-- The caller can submit the retained operation. -/
  | ready
  /-- The caller has submitted the operation and awaits a reply. -/
  | awaiting
  /-- The connection cut without an authoritative observation. -/
  | uncertain
  /-- The caller has received the authority's response. -/
  | answered (reply : Reply)

/-- A reply supported by an execution of the exact authority operation. -/
public abbrev Supports (perform : Authority → Request → Reply × Authority)
    (request : Request) (reply : Reply) : Prop :=
  ∃ before after, perform before request = (reply, after)

/-- Role-local messages refer to one retained operation throughout. -/
public inductive Message (request : Request) (observed : Reply → Prop) :
    Phase Reply → Phase Reply → Type where
  /-- Submit the retained request for the first time. -/
  | request : Message request observed .ready .awaiting
  /-- Submit the same request when the effect of the prior call is unknown. -/
  | retry : Message request observed .uncertain .awaiting
  /-- Observe a lost connection without receiving a response. -/
  | transportCut : Message request observed .awaiting .uncertain
  /-- Hear the exact reply associated with this request. -/
  | response (reply : Reply) (heard : observed reply) : Message request observed .awaiting (.answered reply)

/-- The caller's visible submission, cut, and response labels. -/
public inductive Event (Request Reply : Type) where
  /-- A submission identifies the exact request, including any proposed effects. -/
  | call (request : Request)
  /-- A cut leaves the effect of this submission unknown to the caller. -/
  | cut (request : Request)
  /-- A delivered response is correlated with the request. -/
  | response (request : Request) (reply : Reply)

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
@[expose] public def Connection.phase {perform : Authority → Request → Reply × Authority} {request : Request} :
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

/-- Send the request, then send the service response. -/
public def exchange (Request Reply : Type) :
    Languages.Mech.Choreography Role Unit (Value Request Reply) Unit Empty Empty :=
  .pre (.com .client (.var ()) .service ())
    (.pre (.com .service (.call () [.var ()]) .client ()) .nil)

/-- A role-local process for the successfully delivered exchange. -/
public abbrev Endpoint (Request Reply : Type) := Process Role Unit (Value Request Reply) Unit Empty Empty

private def projectExpr : Languages.Mech.Expr Unit (Value Request Reply) Unit → Mech.Expr Unit (Value Request Reply) Unit
  | .var name => .var name
  | .val value => .val value
  | .call op args => .call op (args.map projectExpr)

private def project (role : Role) :
    Languages.Mech.Choreography Role Unit (Value Request Reply) Unit Empty Empty → Option (Endpoint Request Reply)
  | .nil => some .nil
  | .pre (.com sender value receiver ()) rest => do
    if sender = receiver then none else
      let next ← project role rest
      if role = sender then pure (.pre (.sendValue receiver (projectExpr value)) next)
      else if role = receiver then pure (.pre (.recvValue sender ()) next)
      else pure next
  | _ => none

/-- Project the service's and caller's programs from the two prefixes. -/
public def endpoints (Request Reply : Type) (role : Role) : Endpoint Request Reply :=
  (project role (exchange Request Reply)).get (by cases role <;> rfl)

/-- Configuration of the synchronous projected endpoint network. -/
public abbrev Configuration (Request Reply : Type) := Cfg Role Unit (Value Request Reply) Unit Empty Empty

private def eval (answers : Request → Reply → Prop) :
    Mech.FunCallEval Unit (Value Request Reply)
  | (), [.request requested], .response returned answer => returned = requested ∧ answers requested answer
  | _, _, _ => False

/-- Projected service with a possibly partial or nondeterministic reply relation. -/
public def serviceLts (answers : Request → Reply → Prop) :
    LTS (Configuration Request Reply) (Cfg.TrLabel Role (Value Request Reply) Empty) :=
  Cfg.lts (fun _ => false) (eval answers)

variable {answers : Request → Reply → Prop}

/-- Load the retained command at the client and any initial service value. -/
public def initial (request : Request) (serviceValue : Value Request Reply) : Configuration Request Reply :=
  ⟨endpoints Request Reply, fun | .client, _ => .request request | .service, _ => serviceValue⟩

/-- Both projected roles retain the request. Only the service can send next. -/
public def afterRequest (request : Request) : Configuration Request Reply :=
  ⟨fun | .client => .pre (.recvValue .service ()) .nil
       | .service => .pre (.sendValue .client (.call () [.var ()])) .nil,
    fun _ _ => .request request⟩

private theorem request_step (answers : Request → Reply → Prop) (request : Request) (serviceValue : Value Request Reply) :
    (serviceLts answers).Tr (initial request serviceValue) (.com .client .service (.request request))
      (afterRequest request) := by
  refine .com (.com .pre .pre ?_) ?_ ?_
  · funext role
    cases role
    · rfl
    · change Process.pre (.sendValue Role.client (.call () [.var ()])) (.nil : Endpoint Request Reply) =
        Process.pre (.sendValue Role.client (projectExpr (.call () [.var ()]))) .nil
      simp [projectExpr]
  · rw [projectExpr]
    exact .var
  · funext role variableName
    cases role <;> cases variableName <;> rfl

/-- Any permitted answer has a completed synchronous exchange from any
initial service cell. -/
public theorem service_trace {reply : Reply} (allowed : answers request reply)
    (old : Value Request Reply) :
    ∃ final : Configuration Request Reply,
      (serviceLts answers).MTr (initial request old)
        [.com .client .service (.request request), .com .service .client (.response request reply)] final ∧
      final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil := by
  let final : Configuration Request Reply :=
    ⟨fun _ => .nil, (afterRequest request).store[(Role.client, ()) := Value.response request reply]⟩
  have received : (serviceLts answers).Tr (afterRequest request)
      (.com .service .client (.response request reply)) final := by
    refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
    exact .call (.cons .var .nil) ⟨rfl, allowed⟩
  exact ⟨final, .stepL (request_step answers request old) (.stepL received .refl),
    rfl, fun _ => rfl⟩

open Hydra.Protocol.EndpointSteps

variable {old : Value Request Reply}
  {l : Cfg.TrLabel Role (Value Request Reply) Empty} {next : Configuration Request Reply}

private theorem only_request (step : (serviceLts answers).Tr (initial request old) l next) :
    l = .com .client .service (.request request) ∧ next = afterRequest request := by
  change Cfg.Tr _ _ _ _ _ at step
  cases l with
  | «local» => exact (no_local (by intro r _ _ a; cases r <;> cases a <;> rfl) step).elim
  | sel _ _ v => cases v
  | com r _ _ =>
    cases step with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        rw [projectExpr] at ev
        cases ev
        refine ⟨rfl, cfg_eq (hn.trans ?_) (update.trans ?_)⟩
        · simp only [projectExpr, List.map_cons, List.map_nil]; funext r; cases r <;> rfl
        · funext r x; cases r <;> cases x <;> rfl

private theorem only_response (step : (serviceLts answers).Tr (afterRequest request) l next) :
    ∃ reply, l = .com .service .client (.response request reply) ∧ (∀ r, next.net r = .nil) ∧
      next.store .client () = .response request reply ∧ next.store .service () = .request request ∧
      answers request reply := by
  change Cfg.Tr _ _ _ _ _ at step
  cases l with
  | «local» => exact (no_local (by intro r _ _ a; cases r <;> cases a <;> rfl) step).elim
  | sel _ _ v => cases v
  | com r _ v =>
    cases step with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        cases ev with
        | call args result =>
          cases args with
          | cons a rest =>
            cases a
            cases rest
            cases v with
            | request => contradiction
            | response original answer =>
              change original = request ∧ answers request answer at result
              obtain ⟨rfl, allowed⟩ := result
              exact ⟨answer, rfl, by intro r; rw [hn]; cases r <;> rfl, by rw [update]; rfl,
                by rw [update]; rfl, allowed⟩

/-- The service can only reply after receiving the request. -/
public theorem no_second_request (other : Request) :
    ¬ (serviceLts answers).Tr (afterRequest request)
      (.com .client .service (.request other)) next := by
  intro step
  obtain ⟨_, impossible, _⟩ := only_response step
  cases impossible

/-- Reading every input as a request reaches the reply phase exactly for
the retained request alone, independently of the service's answer relation. -/
public theorem request_trace_iff (messages : Array Request) :
    (serviceLts answers).MTr (initial request old)
      (messages.toList.map fun q => .com .client .service (.request q)) (afterRequest request) ↔
    messages = #[request] := by
  constructor
  · intro trace
    obtain ⟨items⟩ := messages
    cases items with
    | nil =>
      generalize eq : afterRequest request = state at trace
      cases trace
      have impossible := congrArg (fun cfg => cfg.net .client) eq
      cases impossible
    | cons q tail =>
      cases trace with
      | stepL first rest =>
        obtain ⟨same, rfl⟩ := only_request first
        cases same
        cases tail with
        | nil => rfl
        | cons other _ =>
          cases rest with
          | stepL second _ => exact (no_second_request other second).elim
  · rintro rfl
    exact .stepL (request_step answers request old) .refl

/-- Every terminated exchange delivers the original request and a permitted
reply. The service cell contains the request, not a successor state. -/
public theorem service_completed_trace {events : List (Cfg.TrLabel Role (Value Request Reply) Empty)}
    {final : Configuration Request Reply}
    (run : (serviceLts answers).MTr (initial request old) events final)
    (done : ∀ r, final.net r = .nil) :
    ∃ reply, events = [.com .client .service (.request request), .com .service .client (.response request reply)] ∧
      final.store .client () = .response request reply ∧ final.store .service () = .request request ∧
      answers request reply := by
  cases run with
  | refl => cases done .client
  | stepL first more =>
    obtain ⟨rfl, rfl⟩ := only_request first
    cases more with
    | refl => cases done .client
    | stepL second tail =>
      obtain ⟨reply, rfl, halted, heard, received, allowed⟩ := only_response second
      cases tail with
      | refl => exact ⟨reply, rfl, heard, received, allowed⟩
      | stepL step _ => exact (no_step halted step).elim

/-- Fixing the authority state and transition determines its reply. -/
public def endpointLts (perform : Authority → Request → Reply × Authority) (state : Authority) :
    LTS (Configuration Request Reply) (Cfg.TrLabel Role (Value Request Reply) Empty) :=
  serviceLts (fun q reply => (perform state q).1 = reply)

/-- The projected endpoints admit a synchronous trace that returns the
result of applying the service operation to the request it received. The
service's initial local value is arbitrary. -/
public theorem exchange_trace (state : Authority) (request : Request) (serviceValue : Value Request Reply) :
    let reply := (perform state request).1
    ∃ final : Configuration Request Reply,
      (endpointLts perform state).MTr (initial request serviceValue)
        [.com .client .service (.request request), .com .service .client (.response request reply)] final ∧
      final.store .client () = .response request reply ∧ ∀ role, final.net role = .nil := by
  exact service_trace (answers := fun q answer => (perform state q).1 = answer)
    (request := request) rfl serviceValue

variable {state : Authority}

/-- Every terminated projection exchanged exactly the retained command and
the authority's answer. The service cell stores the received command, not
the successor authority state. -/
public theorem completed_trace {events : List (Cfg.TrLabel Role (Value Request Reply) Empty)}
    {final : Configuration Request Reply}
    (run : (endpointLts perform state).MTr (initial request old) events final)
    (done : ∀ r, final.net r = .nil) :
    let response := Value.response request (perform state request).1
    events = [.com .client .service (.request request), .com .service .client response] ∧
      final.store .client () = response ∧ final.store .service () = .request request := by
  obtain ⟨reply, labels, heard, received, eq⟩ := service_completed_trace
    (answers := fun q answer => (perform state q).1 = answer) run done
  cases eq
  exact ⟨labels, heard, received⟩

end Hydra.Protocol.AuthorityCall
