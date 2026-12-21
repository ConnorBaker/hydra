module

public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraSystemLaws.Profiles.ManagedObservation
public import HydraRegistryLaws.Protocol.EvaluationRecovery
public import HydraEvaluationLaws.Prelaunch
public import HydraEvaluationLaws.Protocol.EvaluationStartEdit
public import HydraFoundationProof.WP
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraAdmission.RemoteEvaluationWork.Descriptor

/-! After a controller restart, a retained admission forces the next
successful retry to report replay. Call ordinals below are
relative to this two-call exchange. Delivery must distinguish the two
physical calls even after controller replacement. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart

open Hydra.Evaluator Hydra.Protocol
open Hydra.Protocol.EvaluationRecovery (Profile request)
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Evaluation.Prelaunch (Winner Extends)
open Hydra.Configuration (Edit)
open Hydra.WP

/-- The producer and a prelaunch stop both retain the attributed binding. -/
public abbrev Entry := Option (Winner ByteArray ByteArray)

/-- The public part of one journal binding. -/
@[expose] public def source : Entry → Option ByteArray
  | none => none
  | some (.producer data) | some (.stopped data _) => some data

/-- The binding visible at a given attempt, ignoring unrelated attempts. -/
@[expose] public def view (a : Journal.Attempt) (entry : Entry) (key : Journal.Attempt) :
    Option ByteArray := if key = a then source entry else none

/-- The server profile inventory at its routed authority. -/
public def inventory (id : JournalAuthority.Id) (service : Profiles.Service)
    (p : Profile) : Option ByteArray := do
  guard (p.authority == id.val)
  (service.profileBinding? p.name).toOption.join

/-- Map both confirmed admissions. -/
@[expose] public def admission : Profiles.Admission → EvaluationStart.Admission
  | .admitted => .admitted
  | .existing => .existing

/-- The service invocation and its managed owner, independently of delivery. -/
public structure Invocation where
  /-- The serving evaluator. -/
  service : Profiles.Service
  /-- Input world of the actual service call. -/
  initial : World
  /-- Returned world of that call. -/
  final : World
  /-- Prior journal entry for the submitted attempt. -/
  prior : Entry

/-- Apply the exact protected request at the selected service. Interpret
its owner's begin observation by the journal model at the supplied entry. -/
@[expose] public def Invocation.Handled (i : Invocation) (work : Descriptor)
    (reply : Profiles.Admission) : Prop :=
  i.service.managedAt work.profile ∧
  i.service.start ⟨work.attempt, work.profile⟩ (some work.profileBinding.toUTF8)
    (some work.operation) i.initial = .ok (.ok reply) i.final ∧
  ∀ (start : Profiles.ManagedStart), i.service.Managed work.profile start →
    ∀ (profile : Profiles.Profile) (executable : String), ∀ result,
      profile.binding executable = work.profileBinding.toUTF8 →
      start work.attempt profile executable work.operation i.initial = .ok result i.final →
      (Hydra.Evaluation.Prelaunch.begin i.prior
        (Profiles.journalBinding (profile.binding executable) (some work.operation))).1 = result

/-- The updated journal entry for this attempt. -/
@[expose] public def Invocation.after (i : Invocation) (work : Descriptor) : Entry :=
  (Hydra.Evaluation.Prelaunch.begin i.prior work.source).2

/-- One authority and its exact journal observation at this call. -/
public def observation (id : JournalAuthority.Id) (i : Invocation)
    (work : Descriptor) :=
  EvaluationStart.observesWith Profiles.journalBinding (inventory id i.service)
    (view work.attempt i.prior) (view work.attempt (i.after work))

variable {id : JournalAuthority.Id} {work : Descriptor} {i : Invocation} {answer : Profiles.Admission}

/-- Invert the real handler and identify the precise managed owner submission. -/
public theorem Invocation.Handled.decision (handled : i.Handled work answer) :
    Profiles.validOperation work.operation ∧
    i.service.profileBinding? work.profile = .ok (some work.profileBinding.toUTF8) ∧
    (Hydra.Evaluation.Prelaunch.begin i.prior work.source).1 = Profiles.Service.decision answer := by
  obtain ⟨start, configured⟩ := (Profiles.Service.managedAt_iff _ _).mp handled.1
  obtain ⟨valid, actual, profile, executable, binding, ran⟩ :=
    Profiles.Service.managed_admission (request := ⟨work.attempt, work.profile⟩) configured handled.2.1
  have effect := handled.2.2 start configured profile executable _ binding ran
  rw [binding] at effect
  exact ⟨valid, actual, effect⟩

private theorem recorded (handled : i.Handled work answer) :
    source (i.after work) = some work.source ∧
      source i.prior = (match answer with | .admitted => none | .existing => some work.source) := by
  have decision := handled.decision.2.2
  unfold Invocation.after
  rcases entry : i.prior with _ | ⟨original | ⟨original, terminal⟩⟩ <;> rw [entry] at decision <;>
    cases answer <;> simp [Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision, source] at decision ⊢
  all_goals first | exact decision.symm | split at decision <;> contradiction

/-- The authority model is supplied by the owner's journal transition.
The service checks the caller's exact profile bytes and operation. -/
public theorem Invocation.Handled.observed (handled : i.Handled work answer)
    (routed : work.authority = id.val) :
    observation id i work (request work) (.accepted (admission answer)) := by
  have selected : inventory id i.service (request work).profile = some work.profileBinding.toUTF8 := by
    simp [inventory, request, routed, handled.decision.2.1]; rfl
  obtain ⟨after, before⟩ := recorded handled
  cases answer <;> unfold observation <;>
    refine ⟨_, selected, fun _ eq => Option.some.inj eq, ?_, ?_⟩ <;>
    simp [view, request, after, before, Descriptor.source] at *

/-- A second exact success following a retained first success is replay,
even when the first reply never reached the controller. -/
public theorem Invocation.Handled.existing {first : Invocation} {hidden : Profiles.Admission}
    (lost : first.Handled work hidden) (again : i.Handled work answer)
    (kept : Extends (first.after work) i.prior) :
    answer = .existing := by
  obtain ⟨after, _⟩ := recorded lost
  cases h : first.after work with
  | none => rw [h] at after; cases after
  | some winner =>
    have prior := kept _ h
    cases answer
    · have missing := (recorded again).2; rw [prior] at missing; cases winner <;> cases missing
    · rfl

/-- The two client calls can use different endpoints and ledger readers.
One validated identifier indexes the route and its checked receipts. -/
public structure Call (e : Type) (id : JournalAuthority.Id) where
  /-- Named capacity interface of this controller. -/
  store : Store
  /-- Protected Start adapter. -/
  route : Protected e id
  /-- Input world of the controller call. -/
  initial : World
  /-- Returned world. -/
  final : World

variable {e : Type}

/-- Read the winning grant under the original proposal. -/
@[expose] public def Call.receipt (client : Call e id) (call : GrantCall)
    (result : Hydra.Completion.GrantRecovery.Result) : Prop :=
  ∃ u, client.store.authority.lookupGrantReceipt call.key call.operation call.request client.initial =
    .ok (some result) u

/-- Each dispatch observation belongs to an actual invocation of the
protected Start adapter. -/
@[expose] public def Call.current (client : Call e id) (call : GrantCall)
    (work : Descriptor) (n : Nat) : Prop :=
  ∃ response, Sent client.store client.route call work n response client.initial client.final

/-- The observations grounding the recorded grant, the two attempts
and the single confirmation. The first call is retired without a reply. -/
@[expose] public def observations (one two : Call e id) (i : Invocation) (work : Descriptor) :
    EvaluationRecovery.Observation where
  grant := fun call r => ∃ result, r = .grant result ∧ one.receipt call result
  current := fun call n k =>
    (k = 0 ∧ one.current call work n) ∨ (k = 1 ∧ two.current call work n)
  begin := fun k req answer => k = 1 ∧ observation id i work req answer

/-- Placement history must assign precisely the designated successor
number on a winning comparison. Receipt lookup alone cannot establish it. -/
@[expose] public def WinnerNumber (p : EvaluationRecovery.Plan) (client : Call e p.authority) : Prop :=
  ∀ n, client.receipt p.proposal (.recorded (.granted n)) → n = p.predecessor + 1

/-- A synchronized exchange for one heard admission. -/
public def Exchange (id : JournalAuthority.Id) (i : Invocation) (work : Descriptor)
    (answer : Profiles.Admission) : Prop :=
  let req := request work
  let reply := EvaluationStart.Reply.accepted (admission answer)
  ∃ final, EvaluationStart.endpointLts.MTr
    (EvaluationStart.initial (observation id i work) req (.request req))
    [.com .caller .evaluator (.request req : EvaluationStart.Value Profile ByteArray),
     .com .evaluator .caller (.reply reply : EvaluationStart.Value Profile ByteArray)] final ∧
    final.store .caller () = .reply reply ∧ ∀ role, final.net role = .nil

/-- A successful protected submission has a synchronized explanation when
the transport associates its exact indexed receipt with the managed handler.
An authority index on its own supplies no such delivery law. -/
public theorem accepted {call : GrantCall} {client : Call e id}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin client.store (.bound client.route) call client.initial = .ok (.ok answer) client.final)
    (paired : ∀ n receipt, Sent client.store client.route call work n (.ok receipt)
      client.initial client.final → i.Handled work receipt.value) :
    ∃ n receipt, Sent client.store client.route call work n (.ok receipt) client.initial client.final ∧
      receipt.value = answer ∧ i.Handled work answer ∧
      observation id i work (request work) (.accepted (admission answer)) ∧
      Exchange id i work answer := by
  obtain ⟨n, response, sent, same⟩ := begin_sent (result := .ok answer) decoded ran
  cases response with
  | error => cases same
  | ok receipt =>
    have matched := paired n receipt sent; cases same
    have obs := matched.observed sent.1
    exact ⟨n, receipt, sent, rfl, matched, obs, EvaluationStart.exchange_trace _ _ (.request _) _ obs⟩

/-- Rechecking the designated successor after a lost successful begin.
The transport must distinguish fresh physical calls. A failure returned
by an adapter does not by itself establish a remote begin. -/
public theorem recovered {p : EvaluationRecovery.Plan} {one two : Call e p.authority} {first last : Invocation} {failure : e}
    (original : begin one.store (.bound one.route) p.proposal one.initial = .ok (.error (.start failure)) one.final)
    (retry : begin two.store (.bound two.route) p.proposal two.initial = .ok (.ok answer) two.final)
    (winner : WinnerNumber p one) (stable : WinnerNumber p two)
    (lost : ∀ n, Sent one.store one.route p.proposal p.next n (.error failure) one.initial one.final → ∃ hidden, first.Handled p.next hidden)
    (paired : ∀ n receipt, Sent two.store two.route p.proposal p.next n (.ok receipt) two.initial two.final → last.Handled p.next receipt.value)
    (retained : Extends (first.after p.next) last.prior) :
    answer = .existing ∧ Exchange p.authority last p.next answer ∧
    (EvaluationRecovery.session p (observations one two last p.next)).MTr .ready
      [.inl (.call p.proposal), .inl (.response p.proposal (.grant p.answer)),
       .inr (.submit 0), .inr (.cut 0), .inr (.submit 1),
       .inr (.confirm (.forStart (request p.next) 1 .existing))] (.confirmed 1 .existing) := by
  obtain ⟨n, response, sent, same⟩ := begin_sent (result := .error failure) p.replacement original
  cases response with
  | ok => cases same
  | error reason =>
    cases Except.error.inj same
    obtain ⟨_, hidden⟩ := lost n sent
    obtain ⟨m, receipt, again, visible, seen, obs, exchange⟩ :=
      accepted (client := two) p.replacement retry paired
    obtain ⟨u, _, lookup, _⟩ := sent.2.2
    obtain ⟨v, _, lookup', _⟩ := again.2.2
    have old : one.receipt p.proposal (.recorded (.granted n)) := ⟨u, lookup⟩
    have current : two.receipt p.proposal (.recorded (.granted m)) := ⟨v, lookup'⟩
    cases winner n old; cases stable m current
    have replay := Invocation.Handled.existing hidden seen retained
    clear visible; subst answer
    exact ⟨rfl, exchange, .stepL ⟨.submit, rfl⟩ (.stepL ⟨.granted ⟨_, rfl, old⟩, rfl⟩
      (.stepL ⟨.start (.inl ⟨rfl, _, sent⟩), rfl⟩ (.stepL ⟨.cut 0, rfl⟩
        (.stepL ⟨.retry 0 (.inr ⟨rfl, _, again⟩), rfl⟩
          (.stepL ⟨.confirm 1 (.forStart (request p.next) 1 .existing)
            ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, obs⟩, rfl⟩ .refl)))))⟩

/-- Compare the same interpreted Start against another service for this authority.
The observation fixes one attempt. Delivery requires separate evidence. -/
public theorem edit_after_queued_start {id : JournalAuthority.Id} {work : Descriptor} {e : Type} {call : GrantCall}
    {client : Call e id} {i : Invocation} {answer : Profiles.Admission} (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin client.store (.bound client.route) call client.initial = .ok (.ok answer) client.final)
    (paired : ∀ n receipt, Sent client.store client.route call work n (.ok receipt) client.initial client.final → i.Handled work receipt.value)
    (changed : Profiles.Service) :
    let old := inventory id i.service; let current := inventory id changed
    let before := view work.attempt i.prior; let after := view work.attempt (i.after work)
    let replace : Edit ((EvaluationRecovery.Profile → Option ByteArray) × (Journal.Attempt → Option ByteArray)) :=
      ⟨fun _ => True, fun x => (current, x.2)⟩
    let confirm : Edit ((EvaluationRecovery.Profile → Option ByteArray) × (Journal.Attempt → Option ByteArray)) :=
      ⟨fun x => EvaluationStart.observesWith Profiles.journalBinding x.1 x.2 after (request work) (.accepted (admission answer)),
       fun x => (x.1, after)⟩
    Configuration.apply [replace, confirm] (old, before) = Configuration.apply [confirm, replace] (old, before) ↔
      changed.profileBinding? work.profile = .ok (some work.profileBinding.toUTF8) := by
  obtain ⟨_, _, sent, _, _, obs, _⟩ := accepted decoded ran paired
  refine (EvaluationStart.change_commutes_iff Profiles.journalBinding
      (inventory id i.service) (inventory id changed) _ _ (request work)
      (expected := work.profileBinding.toUTF8) rfl _ obs).trans ?_
  simp [inventory, request, sent.1]
  cases changed.profileBinding? work.profile <;> simp [Except.toOption, Option.join]

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart