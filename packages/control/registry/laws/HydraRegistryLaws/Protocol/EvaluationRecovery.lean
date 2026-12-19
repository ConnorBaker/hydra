module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
public import HydraEvaluationApi.JournalAuthority
public import HydraAuthoritySession.Protocol.ReservationGrant
public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import all HydraAuthoritySession.Protocol.ReservationGrant

/-!
The positive recovery path at one protected grant authority and one evaluator
authority. The operator proposes a replacement and the consumer can discover its receipt
independently. The planner is a single logical observer. After a grant cut,
a new call can mean looking up the same receipt. The operator need never
receive a response. This serial view omits concurrent calls and refusals.
A historical grant alone never enables Start.

The two observations can be separated by arbitrary delay. In particular the
dispatch observation does not exclude later supersession. Neither a cut nor
an admission proves physical quiescence of either producer.
-/

namespace Hydra.Protocol.EvaluationRecovery

open Cslib
open Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork (Descriptor GrantCall)
open Hydra.Controller.RemoteEvaluationWork.NamedCapacity (interpret)
open Hydra.Controller.NamedEvaluationConsumer (validReplacement)
open Hydra.Completion.Authorized (Assignment)
open Hydra.Completion.ResourceReservation (Binding)

/-- The complete profile key echoed by an authority-qualified Start. -/
public structure Profile where
  /-- Logical authority, independent of the transport address. -/
  authority : String
  /-- Provisioned profile name. -/
  name : String
  /-- Exact bytes of the retained binding. -/
  binding : ByteArray

/-- The protected Start inputs carried by a retained evaluator descriptor. -/
@[expose] public def request (work : Descriptor) : EvaluationStart.Request Profile ByteArray :=
  ⟨work.attempt, ⟨work.authority, work.profile, work.profileBinding.toUTF8⟩,
    some work.profileBinding.toUTF8, some work.operation⟩

/-- Even an explicitly redirected attempt preserves the invocation and
profile inputs. The Start names exactly the designated authority. Freshness
across unrelated grants remains an allocator obligation. -/
public theorem validReplacement_at {old next : Descriptor} {operation nextOperation : UInt64}
    {authority : String} (valid : validReplacement old next operation nextOperation authority = true) :
    (request next).profile = { (request old).profile with authority } ∧
    next.attempt.invocation = old.attempt.invocation ∧
    old.attempt.number < next.attempt.number ∧
    next.operation ≠ old.operation ∧ nextOperation ≠ operation ∧ next.requiresAuthority = true := by
  simp only [validReplacement, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨inv, higher⟩, token⟩, op⟩, name⟩, binding⟩, target⟩, protectedRoute⟩ := valid
  refine ⟨?_, inv.symm, higher, token.symm, op.symm, protectedRoute⟩
  simp only [request, target, name, binding]

/-- The command's comparison and identity checks. Permission to replace,
capacity, globally fresh identities and journal reads are separate premises. -/
public structure Plan where
  /-- The predecessor grant. -/
  previous : GrantCall
  /-- The designated assignment. -/
  predecessor : Assignment
  /-- The new proposal, retained verbatim across retries. -/
  proposal : GrantCall
  /-- The interrupted evaluator identity. -/
  old : Descriptor
  /-- The successor identity. -/
  next : Descriptor
  /-- Provisioned journal identity of the protected endpoint. -/
  authority : JournalAuthority.Id
  /-- The route check on the predecessor. -/
  routed : old.authority = authority.val
  /-- Both grants concern one completion key. -/
  sameKey : proposal.key = previous.key
  /-- Replacement preserves the claimant. -/
  sameClaimant : proposal.request.claimant = previous.request.claimant
  /-- Compare against the designated predecessor. -/
  compares : proposal.request.expected = some predecessor
  /-- Interpret the original named placement. -/
  prior : interpret previous.request.descriptor = .ok old
  /-- Interpret the actual replacement proposal. -/
  replacement : interpret proposal.request.descriptor = .ok next
  /-- Require the charged envelope to preserve the original demand. -/
  sameDemand : ∃ before after, Binding.decode previous.request.descriptor = .ok before ∧
    Binding.decode proposal.request.descriptor = .ok after ∧ before.demand = after.demand
  /-- Use the same check as the operator command. -/
  valid : validReplacement old next previous.operation proposal.operation = true

/-- External evidence supplied at the respective observation points. -/
public structure Observation where
  /-- Includes recovery of a historical receipt after a cut. -/
  grant : GrantCall → Hydra.ReservedGrant.Result → Prop
  /-- The consumer observed the exact assignment dispatched before this call. -/
  current : GrantCall → Assignment → Nat → Prop
  /-- The authority supplied a begin observation on this physical call. -/
  begin : AsyncEvaluationStart.Observation Profile ByteArray

/-- The controller hands off from the operator to the evaluator consumer. -/
public inductive Phase where
  /-- Ready to propose replacement. -/
  | ready
  /-- The grant response is outstanding. -/
  | awaiting
  /-- The comparison may already have committed. -/
  | uncertain
  /-- The receipt was recovered, possibly after supersession. -/
  | granted
  /-- An authority-qualified Start is outstanding. -/
  | pending (call : Nat)
  /-- The producer may already have started. -/
  | retrying (retired : Nat)
  /-- A correlated Start response was consumed. -/
  | confirmed (call : Nat) (admission : EvaluationStart.Admission)

/-- The command accepts only the next assignment after the designated one. -/
@[expose] public def Plan.answer (p : Plan) : Hydra.Completion.GrantRecovery.Result :=
  .recorded (.granted (p.predecessor + 1))

/-- Both recovery loops retain the successor descriptor. -/
public inductive Message (p : Plan) (o : Observation) : Phase → Phase → Type where
  /-- Submit the comparison. -/
  | submit : Message p o .ready .awaiting
  /-- Lose the grant response. -/
  | grantCut : Message p o .awaiting .uncertain
  /-- Revisit the comparison, possibly by an exact receipt lookup. -/
  | retryGrant : Message p o .uncertain .awaiting
  /-- Recover the winning receipt. -/
  | granted (heard : o.grant p.proposal (.grant p.answer)) : Message p o .awaiting .granted
  /-- Submit Start after observing the new dispatch. -/
  | start (live : o.current p.proposal (p.predecessor + 1) 0) : Message p o .granted (.pending 0)
  /-- Lose the Start response. -/
  | cut (call : Nat) : Message p o (.pending call) (.retrying call)
  /-- Recheck the dispatch and retry on a new call. -/
  | retry (call : Nat) (live : o.current p.proposal (p.predecessor + 1) (call + 1)) :
      Message p o (.retrying call) (.pending (call + 1))
  /-- Ignore a stale or mismatched echo. -/
  | discard (call : Nat) (reply : AsyncEvaluationStart.Envelope Profile)
      (wrong : ¬ reply.matches call (request p.next)) : Message p o (.pending call) (.pending call)
  /-- Accept an admission from the matching call. -/
  | confirm (call : Nat) (reply : AsyncEvaluationStart.Envelope Profile)
      (matchesCall : reply.matches call (request p.next))
      (heard : o.begin call (request p.next) (.accepted reply.admission)) :
      Message p o (.pending call) (.confirmed call reply.admission)

/-- Keep the labels of the two existing sessions disjoint. -/
public abbrev Event := ReservationGrant.Event GrantCall ⊕ AsyncEvaluationStart.TransportEvent Profile

variable {p : Plan} {o : Observation} {s t : Phase} {events : List Event}

/-- The observable action of a controller transition. -/
@[expose] public def Message.event : Message p o s t → Event
  | .submit | .retryGrant => .inl (.call p.proposal)
  | .grantCut => .inl (.transportCut p.proposal)
  | .granted _ => .inl (.response p.proposal (.grant p.answer))
  | .start _ => .inr (.submit 0)
  | .cut call => .inr (.cut call)
  | .retry call _ => .inr (.submit (call + 1))
  | .discard _ reply _ => .inr (.discard reply)
  | .confirm _ reply .. => .inr (.confirm reply)

/-- Finite traces of the handoff and both retry loops. -/
@[expose] public def session (p : Plan) (o : Observation) : LTS Phase Event :=
  ⟨fun before event after => ∃ message : Message p o before after, message.event = event⟩

/-- The operator stops changing state once the receipt has arrived. -/
@[expose] public def Phase.planner (p : Plan) : Phase → ReservationGrant.Phase GrantCall
  | .ready => .ready p.proposal
  | .awaiting => .awaiting p.proposal
  | .uncertain => .uncertain p.proposal
  | _ => .answered p.proposal p.answer

/-- The consumer remains ready until the first dispatch check. -/
@[expose] public def Phase.consumer : Phase → AsyncEvaluationStart.State
  | .pending call => .pending call
  | .retrying call => .uncertain call
  | .confirmed call admission => .complete call admission
  | _ => .ready

/-- Erasing the other participant gives genuine planner and asynchronous
Start traces, including the respective cuts and retries. -/
public theorem project_trace (trace : (session p o).MTr s events t) :
    (ReservationGrant.planner o.grant).MTr (s.planner p) (events.filterMap Sum.getLeft?) (t.planner p) ∧
    (AsyncEvaluationStart.transport (request p.next) o.begin).MTr
      s.consumer (events.filterMap Sum.getRight?) t.consumer := by
  induction trace with
  | refl => exact ⟨.refl, .refl⟩
  | stepL first _ ih =>
    obtain ⟨m, rfl⟩ := first
    cases m with
    | submit => exact ⟨.stepL ⟨.request _, rfl⟩ ih.1, ih.2⟩
    | grantCut => exact ⟨.stepL ⟨.transportCut _, rfl⟩ ih.1, ih.2⟩
    | retryGrant => exact ⟨.stepL ⟨.retryUncertain _, rfl⟩ ih.1, ih.2⟩
    | granted heard => exact ⟨.stepL ⟨.reply _ _ heard, rfl⟩ ih.1, ih.2⟩
    | start _ => exact ⟨ih.1, .stepL AsyncEvaluationStart.Step.submit ih.2⟩
    | cut call => exact ⟨ih.1, .stepL (AsyncEvaluationStart.Step.cut call) ih.2⟩
    | retry call _ => exact ⟨ih.1, .stepL (AsyncEvaluationStart.Step.retry call) ih.2⟩
    | discard _ _ wrong => exact ⟨ih.1, .stepL (AsyncEvaluationStart.Step.discard (fun h => wrong h.1)) ih.2⟩
    | confirm _ _ corr heard => exact ⟨ih.1, .stepL (AsyncEvaluationStart.Step.confirm corr heard) ih.2⟩

/-- Every Start, including a retry, has a strictly earlier grant observation
in the controller prefix and an independent dispatch check for this call.
Receipt observation may be by a recovering consumer even if the original
operator never heard the result. -/
public theorem submission_requires_grant {before after : List Event} {call : Nat}
    (trace : (session p o).MTr .ready (before ++ .inr (.submit call) :: after) t) :
    (ReservationGrant.planner o.grant).MTr (.ready p.proposal) (before.filterMap Sum.getLeft?)
      (.answered p.proposal p.answer) ∧
    o.grant p.proposal (.grant p.answer) ∧ o.current p.proposal (p.predecessor + 1) call := by
  obtain ⟨phase, prior, rest⟩ := (LTS.MTr.append_iff _).mp trace
  obtain ⟨_, ⟨message, label⟩, _⟩ := LTS.MTr.cons_iff.mp rest
  have projected := (project_trace prior).1
  cases message <;> simp [Message.event] at label
  · subst call
    exact ⟨projected, (ReservationGrant.answered_observed projected).2, by assumption⟩
  · subst call
    exact ⟨projected, (ReservationGrant.answered_observed projected).2, by assumption⟩

/-- A confirmed response in the handoff echoes the authorized predecessor's
authority and profile, yet names the higher attempt and the new operation.
Both distinctions use the command's actual replacement predicate. -/
public theorem confirmed_successor (trace : (session p o).MTr s events t)
    {reply : AsyncEvaluationStart.Envelope Profile} (confirmed : .inr (.confirm reply) ∈ events) :
    reply.profile = (request p.old).profile ∧
    reply.attempt.invocation = p.old.attempt.invocation ∧
    p.old.attempt.number < reply.attempt.number ∧
    reply.operation ≠ some p.old.operation ∧
    reply.matches reply.call (request p.next) ∧
    o.begin reply.call (request p.next) (.accepted reply.admission) := by
  have heard := AsyncEvaluationStart.trace_confirmation_matches (project_trace trace).2
    (envelope := reply) (List.mem_filterMap.mpr ⟨_, confirmed, rfl⟩)
  obtain ⟨profile, inv, higher, token, _⟩ := validReplacement_at p.valid
  refine ⟨?_, ?_, ?_, ?_, heard⟩
  · rw [heard.1.2.2.2.1]
    exact profile
  · rw [heard.1.2.2.1]
    exact inv
  · rw [heard.1.2.2.1]
    exact higher
  · rw [heard.1.2.2.2.2]
    exact fun same => token (Option.some.inj same)

/-- A protected adapter attributing a confirmed echo to a validated identity
must name exactly the original journal. Physical attribution remains trusted. -/
public theorem confirmed_route (trace : (session p o).MTr s events t)
    {reply : AsyncEvaluationStart.Envelope Profile} (confirmed : .inr (.confirm reply) ∈ events)
    (id : JournalAuthority.Id) (attributed : reply.profile.authority = id.val) :
    id = p.authority := by
  have same := congrArg Profile.authority (confirmed_successor trace confirmed).1
  exact Subtype.ext (attributed.symm.trans (same.trans p.routed))

/-- If the profile key forgot the logical authority, the wrong responder
could pass every remaining correlation check on a live call. In the protected
session this envelope can be discarded and can never be confirmed. -/
public theorem wrong_authority (p : Plan) (o : Observation) (call : Nat)
    (other : String) (different : other ≠ p.next.authority) :
    let target := request p.next
    let wrong := { target.profile with authority := other }
    let reply := AsyncEvaluationStart.Envelope.forStart
      { target with profile := wrong } call .existing
    let erase := fun key : Profile => (key.name, key.binding)
    { reply with profile := erase reply.profile }.matches call
      { target with profile := erase target.profile } ∧
    (session p o).Tr (.pending call) (.inr (.discard reply)) (.pending call) ∧
    ∀ {s t events}, (session p o).MTr s events t → .inr (.confirm reply) ∉ events := by
  intro target wrong reply erase
  have mismatch : reply.profile ≠ target.profile :=
    fun same => different (congrArg Profile.authority same)
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨.discard call reply (fun corr => mismatch corr.2.2.2.1), rfl⟩, ?_⟩
  intro s t events trace seen
  obtain ⟨_, _, _, _, correlated, _⟩ := confirmed_successor trace seen
  exact mismatch correlated.2.2.2.1

/-- Both responses may be lost. A retired admission cannot confirm the retry,
which can instead discover that the successor was already bound. -/
public theorem recover_after_cuts (grant : o.grant p.proposal (.grant p.answer))
    (first : o.current p.proposal (p.predecessor + 1) 0)
    (again : o.current p.proposal (p.predecessor + 1) 1)
    (existing : o.begin 1 (request p.next) (.accepted .existing)) :
    (session p o).MTr .ready
      [.inl (.call p.proposal), .inl (.transportCut p.proposal), .inl (.call p.proposal),
       .inl (.response p.proposal (.grant p.answer)), .inr (.submit 0), .inr (.cut 0),
       .inr (.submit 1), .inr (.discard (.forStart (request p.next) 0 .admitted)),
       .inr (.confirm (.forStart (request p.next) 1 .existing))]
      (.confirmed 1 .existing) := by
  refine .stepL ⟨.submit, rfl⟩ (.stepL ⟨.grantCut, rfl⟩ (.stepL ⟨.retryGrant, rfl⟩ ?_))
  refine .stepL ⟨.granted grant, rfl⟩ (.stepL ⟨.start first, rfl⟩ (.stepL ⟨.cut 0, rfl⟩ ?_))
  refine .stepL ⟨.retry 0 again, rfl⟩ ?_
  refine .stepL ⟨.discard 1 (.forStart (request p.next) 0 .admitted) (fun h => Nat.zero_ne_one h.1), rfl⟩ ?_
  exact .stepL ⟨.confirm 1 (.forStart (request p.next) 1 .existing)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ existing, rfl⟩ .refl

end Hydra.Protocol.EvaluationRecovery
