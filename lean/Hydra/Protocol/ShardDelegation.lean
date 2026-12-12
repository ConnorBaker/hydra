module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Hydra.Denotation.ShardAuthority
import Hydra.Protocol.EndpointSteps

/-!
One scoped settlement submitted to a parent authority. The exact operation
includes any successors that settlement would create. A worker may repeat
the operation after a connection cut. The authority's transition, the
receipt in flight, and the worker's observed receipt are distinct events.
-/

namespace Hydra.Protocol.ShardDelegation

open Cslib Cslib.StatefulProcesses

variable {Authority Request Reply : Type}

/-- The worker's view of one exact operation. -/
public inductive Phase (Reply : Type) where
  /-- The worker can submit the retained operation. -/
  | ready
  /-- The worker has submitted the operation and awaits a reply. -/
  | awaiting
  /-- The connection cut without an authoritative observation. -/
  | uncertain
  /-- The worker has received the authority's response. -/
  | answered (reply : Reply)

/-- A reply supported by an execution of the exact authority operation. -/
public abbrev Supports (perform : Authority → Request → Reply × Authority)
    (request : Request) (reply : Reply) : Prop :=
  ∃ before after, perform before request = (reply, after)

/-- Role-local messages refer to one retained operation throughout. -/
public inductive Message (request : Request) (observed : Reply → Prop) :
    Phase Reply → Phase Reply → Type where
  /-- Submit the retained settlement for the first time. -/
  | request : Message request observed .ready .awaiting
  /-- Submit the same settlement when the effect of the prior call is unknown. -/
  | retry : Message request observed .uncertain .awaiting
  /-- Observe a lost connection without receiving a response. -/
  | transportCut : Message request observed .awaiting .uncertain
  /-- Hear the exact reply associated with this settlement. -/
  | response (reply : Reply) (heard : observed reply) : Message request observed .awaiting (.answered reply)

/-- The worker's visible submission, cut, and response labels. -/
public inductive Event (Request Reply : Type) where
  /-- A submission identifies the exact request, including proposed successors. -/
  | call (request : Request)
  /-- A cut leaves the effect of this submission unknown to the worker. -/
  | cut (request : Request)
  /-- A delivered response is correlated with the request. -/
  | response (request : Request) (reply : Reply)

private def Message.event {request : Request} {observed : Reply → Prop}
    {before after : Phase Reply} : Message request observed before after → Event Request Reply
  | .request | .retry => .call request
  | .transportCut => .cut request
  | .response reply _ => .response request reply

/-- The labeled transition system for the worker's session. -/
public def worker (request : Request) (observed : Reply → Prop) : LTS (Phase Reply) (Event Request Reply) :=
  ⟨fun before event after => ∃ message : Message request observed before after, message.event = event⟩

/-- The private connection distinguishes a request still to be processed from
a computed response that may never reach the worker. -/
public inductive Connection (perform : Authority → Request → Reply × Authority) (request : Request) where
  /-- The worker has not made its first submission. -/
  | ready
  /-- An attempted call has not yet taken effect on this connection. -/
  | inFlight
  /-- The authority has executed this operation and its response is pending. -/
  | computed (reply : Reply) (supported : Supports perform request reply)
  /-- The worker observed a connection cut. -/
  | uncertain
  /-- The worker observed a response. -/
  | answered (reply : Reply)

/-- Erase whether the authority has acted from a waiting worker's view. -/
public def Connection.phase {perform : Authority → Request → Reply × Authority} {request : Request} :
    Connection perform request → Phase Reply
  | .ready => .ready
  | .inFlight | .computed .. => .awaiting
  | .uncertain => .uncertain
  | .answered reply => .answered reply

/-- A pending connection and its parent authority state. -/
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
  /-- Execute the parent operation while allowing the response to be lost. -/
  | apply {before after : Authority} {reply : Reply} (performed : perform before request = (reply, after)) :
      Step perform request advance (before, .inFlight) none (after, .computed reply ⟨before, after, performed⟩)
  /-- The connection cuts before the submission has taken any effect. -/
  | cutBefore (state : Authority) :
      Step perform request advance (state, .inFlight) (some (.cut request)) (state, .uncertain)
  /-- The connection cuts after the submission has taken effect. -/
  | cutAfter (state : Authority) (reply : Reply) (supported : Supports perform request reply) :
      Step perform request advance (state, .computed reply supported) (some (.cut request)) (state, .uncertain)
  /-- The parent state changes while this worker is disconnected. -/
  | disconnected {before after : Authority} (covered : advance before after) :
      Step perform request advance (before, .uncertain) none (after, .uncertain)
  /-- Deliver the correlated response produced by the parent operation. -/
  | deliver (state : Authority) (reply : Reply) (supported : Supports perform request reply) :
      Step perform request advance (state, .computed reply supported) (some (.response request reply))
        (state, .answered reply)

/-- CSLib trace semantics for authority effects and connection events. -/
public def network (perform : Authority → Request → Reply × Authority)
    (request : Request) (advance : Authority → Authority → Prop) :
    LTS (World perform request) (Option (Event Request Reply)) := ⟨Step perform request advance⟩

variable {perform : Authority → Request → Reply × Authority} {request : Request} {advance : Authority → Authority → Prop}

/-- Hiding internal authority events projects every finite network trace to
a legal local session of the worker, including cuts and exact retries. -/
public theorem trace_projection {before after : World perform request} {events}
    (trace : (network perform request advance).MTr before events after) :
    (worker request (Supports perform request)).MTr before.2.phase (events.filterMap id) after.2.phase := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    cases first with
    | send => exact .stepL ⟨.request, rfl⟩ ih
    | retry => exact .stepL ⟨.retry, rfl⟩ ih
    | cutBefore | cutAfter => exact .stepL ⟨.transportCut, rfl⟩ ih
    | apply | disconnected => exact ih
    | deliver _ reply supported => exact .stepL ⟨.response reply supported, rfl⟩ ih

/-- The same worker-visible call and cut can occur before any effect or after
one parent settlement. The two prefixes end with different authority states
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
an allowed intervening authority change, and a retry can deliver the retained
reply without another state change at replay. Preservation of the recorded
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
  /-- The worker submits an exact settlement and receives the reply. -/
  | worker
  /-- The parent applies its authority operation to the received settlement. -/
  | parent
  deriving DecidableEq

/-- Values carried by the global choreography. -/
public inductive Value (Request Reply : Type) where
  /-- One exact settlement request. -/
  | request (request : Request)
  /-- A reply and its original request. -/
  | response (request : Request) (reply : Reply)

/-- Send the settlement, then send the parent operation's response. -/
public def exchange (Request Reply : Type) :
    Languages.Mech.Choreography Role Unit (Value Request Reply) Unit Empty Empty :=
  .pre (.com .worker (.var ()) .parent ())
    (.pre (.com .parent (.call () [.var ()]) .worker ()) .nil)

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

/-- Project the parent's and worker's programs from the two prefixes. -/
public def endpoints (Request Reply : Type) (role : Role) : Endpoint Request Reply :=
  (project role (exchange Request Reply)).get (by cases role <;> rfl)

/-- Configuration of the synchronous projected endpoint network. -/
public abbrev Configuration (Request Reply : Type) := Cfg Role Unit (Value Request Reply) Unit Empty Empty

private def eval (perform : Authority → Request → Reply × Authority) (state : Authority) :
    Mech.FunCallEval Unit (Value Request Reply)
  | (), [.request requested], .response returned answer => returned = requested ∧ (perform state requested).1 = answer
  | _, _, _ => False

/-- The synchronous endpoint network for an authority state. -/
public def endpointLts (perform : Authority → Request → Reply × Authority) (state : Authority) :
    LTS (Configuration Request Reply) (Cfg.TrLabel Role (Value Request Reply) Empty) :=
  Cfg.lts (fun _ => false) (eval perform state)

/-- Load the retained command at the worker and any initial parent value. -/
public def initial (request : Request) (parentValue : Value Request Reply) : Configuration Request Reply :=
  ⟨endpoints Request Reply, fun | .worker, _ => .request request | .parent, _ => parentValue⟩

private def afterRequest (request : Request) : Configuration Request Reply :=
  ⟨fun | .worker => .pre (.recvValue .parent ()) .nil
       | .parent => .pre (.sendValue .worker (.call () [.var ()])) .nil,
    fun _ _ => .request request⟩

private theorem request_step (state : Authority) (request : Request) (parentValue : Value Request Reply) :
    (endpointLts perform state).Tr (initial request parentValue) (.com .worker .parent (.request request))
      (afterRequest request) := by
  refine .com (.com .pre .pre ?_) ?_ ?_
  · funext role
    cases role
    · rfl
    · change Process.pre (.sendValue Role.worker (.call () [.var ()])) (.nil : Endpoint Request Reply) =
        Process.pre (.sendValue Role.worker (projectExpr (.call () [.var ()]))) .nil
      simp [projectExpr]
  · rw [projectExpr]
    exact .var
  · funext role variableName
    cases role <;> cases variableName <;> rfl

/-- The projected endpoints admit a synchronous trace that returns the
result of applying the parent operation to the request it received. The
parent's initial local value is arbitrary. -/
public theorem exchange_trace (state : Authority) (request : Request) (parentValue : Value Request Reply) :
    let reply := (perform state request).1
    ∃ final : Configuration Request Reply,
      (endpointLts perform state).MTr (initial request parentValue)
        [.com .worker .parent (.request request), .com .parent .worker (.response request reply)] final ∧
      final.store .worker () = .response request reply ∧ ∀ role, final.net role = .nil := by
  let reply := (perform state request).1
  let final : Configuration Request Reply :=
    ⟨fun _ => .nil, (afterRequest request).store[(Role.worker, ()) := Value.response request reply]⟩
  have received : (endpointLts perform state).Tr (afterRequest request)
      (.com .parent .worker (.response request reply)) final := by
    refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
    exact .call (.cons .var .nil) ⟨rfl, rfl⟩
  exact ⟨final, .stepL (request_step state request parentValue) (.stepL received .refl),
    rfl, fun _ => rfl⟩

open Hydra.Protocol.EndpointSteps

variable {state : Authority} {old : Value Request Reply}
  {l : Cfg.TrLabel Role (Value Request Reply) Empty} {next : Configuration Request Reply}

private theorem only_request (step : (endpointLts perform state).Tr (initial request old) l next) :
    l = .com .worker .parent (.request request) ∧ next = afterRequest request := by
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

private theorem only_response (step : (endpointLts perform state).Tr (afterRequest request) l next) :
    let response := Value.response request (perform state request).1
    l = .com .parent .worker response ∧ (∀ r, next.net r = .nil) ∧
      next.store .worker () = response ∧ next.store .parent () = .request request := by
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
              change original = request ∧ (perform state request).1 = answer at result
              obtain ⟨rfl, rfl⟩ := result
              exact ⟨rfl, by intro r; rw [hn]; cases r <;> rfl, by rw [update]; rfl, by rw [update]; rfl⟩

/-- Every terminated projection exchanged exactly the retained command and
the authority's answer. The parent cell stores the received command, not
the successor authority state. -/
public theorem completed_trace {events : List (Cfg.TrLabel Role (Value Request Reply) Empty)}
    {final : Configuration Request Reply}
    (run : (endpointLts perform state).MTr (initial request old) events final)
    (done : ∀ r, final.net r = .nil) :
    let response := Value.response request (perform state request).1
    events = [.com .worker .parent (.request request), .com .parent .worker response] ∧
      final.store .worker () = response ∧ final.store .parent () = .request request := by
  cases run with
  | refl => cases done .worker
  | stepL first more =>
    obtain ⟨rfl, rfl⟩ := only_request first
    cases more with
    | refl => cases done .worker
    | stepL second tail =>
      obtain ⟨rfl, halted, heard, received⟩ := only_response second
      cases tail with
      | refl => exact ⟨rfl, heard, received⟩
      | stepL step _ => exact (no_step halted step).elim

section ShardAuthority

open Hydra.Evaluation.ShardAuthority

variable {Operation Id Worker Scope Evidence Name : Type} [DecidableEq Operation] [DecidableEq Id]

/-- The operation identity and all original command arguments from one
parent invocation. -/
public abbrev Submission (Operation Id Worker Scope Evidence : Type) :=
  Operation × Command Id Worker Scope Evidence

/-- Apply the reference shard authority operation delivered in a submission. -/
public noncomputable def applySubmission (policy : Policy Id Worker Scope Evidence Name)
    (state : State Operation Id Worker Scope Evidence Name)
    (submission : Submission Operation Id Worker Scope Evidence) :
    Hydra.Evaluation.ShardAuthority.Reply Worker × State Operation Id Worker Scope Evidence Name :=
  state.perform policy submission.1 submission.2

/-- Any finite sequence of subsequent parent operations preserves the record
for a previous submission. This supplies the retention premise when the
intervening state changes consist entirely of modeled operations. -/
public theorem record_survives_commands (policy : Policy Id Worker Scope Evidence Name)
    (before : State Operation Id Worker Scope Evidence Name)
    (commands : List (Submission Operation Id Worker Scope Evidence))
    (operation : Operation) (record : Record Id Worker Scope Evidence)
    (stored : before.records operation = some record) :
    (commands.foldl (fun state submission => (applySubmission policy state submission).2)
      before).records operation = some record := by
  induction commands generalizing before with
  | nil => exact stored
  | cons submission _ ih =>
    exact ih _ (before.perform_preserves_record policy submission.1 operation submission.2 record stored)

/-- A first parent application records the original reply even if delivery
fails. Any covered authority change that retains that record permits an
exact retry with the original receipt and no second change. This includes
recorded refusals and settlements with delegated successors. -/
public theorem exact_receipt_after_cut (policy : Policy Id Worker Scope Evidence Name)
    (submission : Submission Operation Id Worker Scope Evidence)
    (before recovered : State Operation Id Worker Scope Evidence Name)
    (advance : State Operation Id Worker Scope Evidence Name →
      State Operation Id Worker Scope Evidence Name → Prop)
    (fresh : before.records submission.1 = none)
    (cover : advance (applySubmission policy before submission).2 recovered)
    (retained : ∀ record, (applySubmission policy before submission).2.records submission.1 = some record →
      recovered.records submission.1 = some record) :
    ∃ receipt events, (applySubmission policy before submission).1 = .recorded receipt ∧
      applySubmission policy recovered submission = (.recorded receipt, recovered) ∧
      events.filterMap id = [.call submission, .cut submission, .call submission,
        .response submission (.recorded receipt)] ∧
      (network (applySubmission policy) submission advance).MTr (before, .ready) events
        (recovered, .answered (.recorded receipt)) := by
  obtain ⟨receipt, original, stored⟩ := before.perform_remembers policy submission.1 submission.2 fresh
  have performed : applySubmission policy before submission =
      (.recorded receipt, (applySubmission policy before submission).2) := Prod.ext original rfl
  have replayed : applySubmission policy recovered submission = (.recorded receipt, recovered) :=
    recovered.perform_replay policy submission.1 submission.2 receipt (retained _ stored)
  obtain ⟨events, visible, trace⟩ := recovered_reply_trace before
    (applySubmission policy before submission).2 recovered _ _ performed cover replayed
  exact ⟨receipt, events, original, replayed, visible, trace⟩

end ShardAuthority

end Hydra.Protocol.ShardDelegation
