module

public import HydraTransportLaws.Grpc.Reply
public import HydraTransportLaws.Grpc.Unary
public import HydraEvaluationRpc.Grpc.Start
public import HydraFoundationProof.WP
public import HydraEvaluationLaws.Prelaunch
public import HydraEvaluationApi.Prelaunch
public import HydraSystemLaws.Profiles.ManagedObservation
public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
public import HydraAdmissionRpc.Shard.Calls
public import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationLaws.Prelaunch
import all HydraEvaluationRpc.Grpc.Endpoint
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraIngestion.Remote
import all HydraEvaluationLaws.Remote.Poll
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmissionRpc.Shard.Calls
import all HydraAdmissionRpc.RemoteEvaluationWork.Grpc

/-! The legacy and authority-qualified methods share the logical Start exchange,
and parallel evaluation routes project onto the same Start and page-poll laws.
Attributed clients check request decoding before transport. Physical call
attribution is still required. For the qualified method, the canonical reply
check determines the reported admission. Logical begin and recovery require
provider evidence. -/

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Evaluator.Profiles (Admission Request Service)
open Hydra.WP Std.WP

variable {s t : World} {endpoint : Endpoint}

private theorem of_lift {α : Type} {x : IO α} {a : Except IO.Error α} (seen : (liftM x.toBaseIO : IO _) s = .ok a t) :
    x s = (match a with | .ok b => .ok b t | .error e => .error e t) := by
  cases a <;> [exact EIO.toBaseIO_eq_error.mp (EIO.lift_BaseIO_ok seen); exact EIO.lift_toBaseIO_ok seen]

private theorem endpoint_callCheckedBefore_framed {spec : Hydra.Transport.Grpc.UnaryEndpoint} {deadline : Nat}
    {request : ByteArray} {resolve : Hydra.Transport.Grpc.AddressResolver} {result : _root_.Grpc.CallResult}
    (ok : endpoint.callCheckedBefore spec deadline request resolve s = .ok (.ok result) t) :
    Hydra.Transport.Grpc.Framed spec.maxReplyBytes result := by
  unfold Endpoint.callCheckedBefore at ok; obtain ⟨_, _, _, sent⟩ := EIO.bind_ok ok
  exact Hydra.Transport.Grpc.UnaryEndpoint.callCheckedBefore_framed sent

private theorem checked_call_ok {call : Endpoint → Nat → ByteArray → IO (Except String _root_.Grpc.CallResult)}
    {deadline : Nat} {bytes : ByteArray} {result : _root_.Grpc.CallResult} (ok : call endpoint deadline bytes s = .ok (.ok result) t) :
    (fun x => call endpoint deadline x >>= IO.ofExcept) bytes s = .ok result t := by
  dsimp only; rw [EIO.bind_of_ok _ ok, IO.ofExcept_ok_eq, EIO.pure_eq]

/-- A key-only request can select a binding larger than the request itself.
If even the initial empty page cannot carry that source, the callback rejects
it without invoking the worker or changing the IO state. -/
public theorem unbound_too_large {worker : Service} {bytes binding : ByteArray} {request : Request}
    (decoded : decodeRequest bytes = .ok (request, none, none))
    (configured : worker.profileBinding? request.profile = .ok (some binding))
    (tooBig : maxPageBytes < PageWire.sourcePageBytes request.attempt 0 binding.size) :
    handle worker #[bytes] s = .ok
      (ByteArray.empty, .resourceExhausted "evaluation binding exceeds the page budget") s := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton]; unfold handleOne
  simp only [decoded, configured, tooBig, Option.isNone_none, ↓reduceIte]; exact EIO.pure_eq _ s

/-- A single attributed submission, shared by both attempts when a caller retries. -/
public structure Submission where
  /-- Attempt and configured profile name. -/
  request : Request
  /-- Profile precondition. The legacy reply does not echo it. -/
  binding : ByteArray
  /-- Registration token echoed by the reply. -/
  operation : ByteArray

/-- Serialized payload submitted by the attributed client. -/
public def Submission.bytes (q : Submission) :=
  encode q.request (some q.binding) (some q.operation)

/-- The request and successful replies survive the protobuf round trip for this input. -/
public def Submission.Codec (q : Submission) : Prop :=
  decodeRequest q.bytes = .ok (q.request, some q.binding, some q.operation) ∧
  ∀ a, decodeReply q.request (some q.operation) (encodeReply q.request a (some q.operation)) = .ok a

private theorem of_some {α : Type} {x : Except String α} {a : α}
    (ok : x.toOption = some a) : x = .ok a := by
  cases x <;> cases ok; rfl

/-- A successful local check covers the submitted request and every
admission the original handler can encode for this operation. -/
public theorem Submission.checked {q : Submission}
    (checked : checkAttributed q.request q.binding q.operation q.bytes = true) : q.Codec := by
  simp only [checkAttributed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact ⟨of_some checked.1, fun a => of_some (checked.2 a (by cases a <;> simp))⟩

/-- Either this client rejected its own input or this particular request
and both possible replies round trip through the pinned codecs. -/
public theorem submission_codec {q : Submission} {result}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    q.Codec ∨ ∃ message, result = .error (.invalidRequest message) := by
  apply Triple.of_ok run; unfold startAttributedOn
  set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals first | (subst_vars; exact .inr ⟨_, rfl⟩) | exact .inl (Submission.checked ‹_›)

/-- One complete server invocation, associated externally with its corresponding caller. -/
public structure Invocation where
  /-- The routed service. -/
  worker : Service
  /-- Service input token, independent of the client's tokens. -/
  initial : World
  /-- Service output token. -/
  final : World

/-- The actual service invocation for the submitted command. -/
public def Invocation.applied (i : Invocation) (q : Submission) (result : Except Profiles.Refusal Admission) :=
  i.worker.start q.request (some q.binding) (some q.operation) i.initial = .ok result i.final

/-- The response consumed on this attempt, independently of its origin. -/
public def Received {α : Type} (endpoint : Endpoint) (call : Nat → IO (Except String _root_.Grpc.CallResult))
    (limit : Nat) (decode : ByteArray → Except String α) (s t : World) : Except Error α → Prop
  | .ok value => ∃ deadline u result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok (.ok result) t ∧ Hydra.Transport.Grpc.Framed limit result ∧
      result.status.code = .ok ∧ decode result.message = .ok value
  | .error (.status status) => ∃ deadline u result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok (.ok result) t ∧ Hydra.Transport.Grpc.Framed limit result ∧
      result.status = status ∧ status.code ≠ .ok
  | .error (.invalidReply message) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      (call deadline u = .ok (.error message) t ∨ ∃ result, call deadline u = .ok (.ok result) t ∧
        Hydra.Transport.Grpc.Framed limit result ∧ result.status.code = .ok ∧ decode result.message = .error message)
  | _ => True

/-- Match the checked response to this invocation externally. -/
public def Delivered (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnary (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker) q.bytes u t i.initial i.final

variable {i : Invocation} {q : Submission}

/-- The registered callback can issue a successful reply only for a positive
service observation, and unknown-profile status only for that refusal. -/
private theorem beginReply_inv {worker : Service} {request : Request}
    {expectedBinding operation : Option ByteArray} {encode : Admission → ByteArray}
    {bytes : ByteArray} {status : _root_.Grpc.Status}
    (ok : beginReply worker request expectedBinding operation encode s = .ok (bytes, status) t) :
    (status.code = .ok → ∃ a, worker.start request expectedBinding operation s = .ok (.ok a) t ∧ encode a = bytes) ∧
    (status.code = .notFound → worker.start request expectedBinding operation s = .ok (.error .unknownProfile) t) ∧
    (status.code = .failedPrecondition →
      worker.start request expectedBinding operation s = .ok (.error .bindingMismatch) t ∨
      worker.start request expectedBinding operation s = .ok (.error .bindingConflict) t) ∧
    (status.code = .unavailable → ∃ cause, worker.start request expectedBinding operation s = .error cause t) := by
  unfold beginReply at ok; obtain ⟨res, _, seen, rest⟩ := EIO.bind_ok ok; have effect := of_lift seen
  rcases res with cause | (reason | a)
  · obtain ⟨h1, h2⟩ := EIO.pure_ok rest; cases h1; cases h2; refine ⟨?_, ?_, ?_, fun _ => ⟨_, effect⟩⟩ <;> intro h <;> cases h
  · cases reason <;> obtain ⟨h1, h2⟩ := EIO.pure_ok rest <;> cases h1 <;> cases h2 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
    · exact effect
    · exact .inl effect
    · exact .inr effect
  · obtain ⟨h1, h2⟩ := EIO.pure_ok rest; cases h1; cases h2; refine ⟨fun _ => ⟨_, effect, rfl⟩, ?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem handled {bytes : ByteArray} {status : _root_.Grpc.Status} (codec : q.Codec)
    (run : handleOne i.worker q.bytes i.initial = .ok (bytes, status) i.final) :
    (status.code = .ok → ∃ a, i.applied q (.ok a) ∧ encodeReply q.request a (some q.operation) = bytes) ∧
    (status.code = .notFound → i.applied q (.error .unknownProfile)) := by
  unfold handleOne at run; simp only [codec.1] at run
  have h := beginReply_inv run; exact ⟨h.1, h.2.1⟩

/-- Attribute an admission issued by the handler even if no caller heard it. -/
public theorem issued {bytes : ByteArray} (codec : q.Codec)
    (run : handle i.worker #[q.bytes] i.initial = .ok (bytes, .ok) i.final) : ∃ a, i.applied q (.ok a) := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at run
  obtain ⟨a, effect, _⟩ := (handled codec run).1 rfl; exact ⟨a, effect⟩

/-- Attribution of a checked admission, a routed unknown-profile refusal,
or the unsuccessful physical call itself. Other errors remain unclassified. -/
public def Result (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : World) :
    Except Error Admission → Prop
  | .ok a => Delivered i q endpoint s t → i.applied q (.ok a)
  | .error (.status status) => status.code = .notFound → Delivered i q endpoint s t → i.applied q (.error .unknownProfile)
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline q.bytes u = .error cause t
  | _ => True

private theorem receiveChecked_observed {α : Type} {limit : Nat}
    {call : Nat → IO (Except String _root_.Grpc.CallResult)}
    (framed_of : ∀ {d result u v}, call d u = .ok (.ok result) v → Hydra.Transport.Grpc.Framed limit result)
    {decode : ByteArray → Except String α} {answer : Except Error α} {deadline : Nat} {u t : World}
    {R : Except Error α → Prop} (clock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u)
    (rest : receiveChecked (call deadline) decode u = .ok answer t)
    (onOk : ∀ {a result}, answer = .ok a → call deadline u = .ok (.ok result) t →
      result.status.code = .ok → decode result.message = .ok a → R answer)
    (onStatus : ∀ {status result}, answer = .error (.status status) →
      call deadline u = .ok (.ok result) t → result.status = status → status.code ≠ .ok →
      Received endpoint call limit decode s t answer → R answer)
    (onTransport : ∀ {cause}, answer = .error (.transport cause) → call deadline u = .error cause t → R answer)
    (onOther : ∀ {msg}, (answer = .error (.invalidRequest msg) ∨ answer = .error (.invalidReply msg)) → R answer) :
    Received endpoint call limit decode s t answer ∧ R answer := by
  dsimp only [receiveChecked] at rest; obtain ⟨view, _, seen, last⟩ := EIO.bind_ok rest
  rcases view with _ | (_ | result)
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok last; exact ⟨trivial, onTransport rfl (of_lift seen)⟩
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok last; exact ⟨⟨deadline, u, clock, .inl (of_lift seen)⟩, onOther (.inr rfl)⟩
  · have received := of_lift seen; have framed := framed_of received; dsimp only at last
    split at last
    · rename_i good
      have code : result.status.code = .ok := by cases hc : result.status.code <;> first | rfl | (rw [hc] at good; cases good)
      cases ok : decode result.message <;> rw [ok] at last <;> obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
      · exact ⟨⟨deadline, u, clock, .inr ⟨result, received, framed, code, ok⟩⟩, onOther (.inr rfl)⟩
      · exact ⟨⟨deadline, u, result, clock, received, framed, code, ok⟩, onOk rfl received code ok⟩
    · rename_i bad; obtain ⟨rfl, rfl⟩ := EIO.pure_ok last
      have codeNe : result.status.code ≠ .ok := fun h => bad (by rw [h]; decide)
      have recv : Received endpoint call limit decode s _ (.error (.status result.status)) :=
        ⟨deadline, u, result, clock, received, framed, rfl, codeNe⟩
      exact ⟨recv, onStatus rfl received rfl codeNe recv⟩

private theorem startAttributed_send {result : Except Error Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    (∃ msg, result = .error (.invalidRequest msg)) ∨
    q.Codec ∧ ∃ deadline u, endpoint.deadline s = .mk deadline u ∧
      receiveChecked (receive endpoint deadline q.bytes) (decodeReply q.request (some q.operation)) u = .ok result t := by
  apply Triple.of_ok run; unfold startAttributedOn send; set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨Submission.checked ‹_›, _, _, ‹_›, ‹_›⟩

/-- A transport error witnesses the attempted call without certifying any effect.
A matched checked response traces back to the service on the original input. -/
public theorem observed {result : Except Error Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Received endpoint (fun d => receive endpoint d q.bytes) 512 (decodeReply q.request (some q.operation)) s t result ∧
    Result i q endpoint s t result := by
  rcases startAttributed_send run with ⟨_, rfl⟩ | ⟨codec, deadline, u, clock, rest⟩
  · exact ⟨trivial, trivial⟩
  have hclock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u := BaseIO.toEIO_eq_ok.mpr clock
  simpa [Received, legacySpec, maxReplyBytes] using
    receiveChecked_observed (call := fun d => receive endpoint d q.bytes)
      endpoint_callCheckedBefore_framed hclock rest (R := Result i q endpoint s t)
      (onOk := by
        rintro a result rfl received code ok paired
        obtain ⟨_, run, good'⟩ := (paired _ _ hclock).handler_ok (checked_call_ok received) code
        obtain ⟨a', effect, eq⟩ := (handled codec run).1 good'; rw [← eq, codec.2] at ok; cases ok; exact effect)
      (onStatus := by
        rintro status result rfl received rfl codeNe _ statusCode paired
        obtain ⟨_, run, same, _⟩ := (paired _ _ hclock).refusal (checked_call_ok received) codeNe
        exact (handled codec run).2 (same.trans statusCode))
      (onTransport := by rintro cause rfl err; exact ⟨_, _, hclock, err⟩)
      (onOther := by rintro msg (rfl | rfl) <;> trivial)

public theorem attributed {result : Except Error Admission} (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Result i q endpoint s t result := (observed (i := i) run).2

end Hydra.Evaluator.Grpc.Start.Legacy

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Protocol
open Hydra.Evaluator.Profiles (Admission)
open Hydra.Evaluation.Prelaunch (Winner)
open Hydra.Protocol.AsyncEvaluationStart (transport Step Envelope)
open Hydra.WP Std.WP

/-- Full attributed request, including the binding absent from legacy reply bytes. -/
public def Submission.logical (q : Submission) : EvaluationStart.Request String ByteArray :=
  ⟨q.request.attempt, q.request.profile, some q.binding, some q.operation⟩

/-- The journal binds the configured bytes together with the registration token. -/
public def Submission.source (q : Submission) := Profiles.journalBinding q.binding (some q.operation)

/-- A checked legacy admission requires a nonempty precondition and a valid token
even before attributing the reply to a server invocation. -/
public theorem accepted_input {q : Submission} {endpoint : Endpoint} {s t : World} {answer : Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok answer) t) :
    q.binding.isEmpty = false ∧ Profiles.validOperation q.operation := by
  unfold startAttributedOn at run
  split at run
  · rename_i valid; simpa using valid
  · cases (EIO.pure_ok run).1

/-- No attributed replay can reuse a source under a different valid token,
even if the second submission changes the profile bytes as well. -/
public theorem Submission.source_ne_of_operation_ne {first next : Submission}
    (one : Profiles.validOperation first.operation) (two : Profiles.validOperation next.operation)
    (different : first.operation ≠ next.operation) : first.source ≠ next.source :=
  fun same => different (Profiles.journalBinding_attributed_eq one two same).2

/-- The first decision at the requested attempt, if any. -/
public abbrev Entry := Option (Winner ByteArray ByteArray)

/-- View of a single journal cell, including a prelaunch seal. -/
public def Submission.view (q : Submission) (entry : Entry) (a : Journal.Attempt) : Option ByteArray :=
  if a = q.request.attempt then
    match entry with
    | none => none
    | some (.producer b) | some (.stopped b _) => some b
  else none

/-- A provider assumption about returned decisions on this one request. -/
public def Invocation.Faithful (i : Invocation) (q : Submission) (prior : Entry) :=
  ∀ a, i.applied q (.ok a) →
    (Hydra.Evaluation.Prelaunch.begin prior q.source).1 = Profiles.Service.decision a

/-- Profile and journal observations at one application of Start. -/
public def Invocation.heard (i : Invocation) (q : Submission) (before after : Entry) :=
  EvaluationStart.observesWith Profiles.journalBinding
    (fun name => (i.worker.profileBinding? name).toOption.join) (q.view before) (q.view after)

/-- Admission reported by the evaluator. -/
public def admission : Admission → EvaluationStart.Admission
  | .existing => .existing
  | .admitted => .admitted

/-- Observable exchange between the projected caller and evaluator. -/
public def Exchange (i : Invocation) (q : Submission) (before after : Entry) (answer : EvaluationStart.Reply) :=
  ∃ final : EvaluationStart.Configuration String ByteArray,
    EvaluationStart.endpointLts.MTr
      (EvaluationStart.initial (i.heard q before after) q.logical (.request q.logical))
      [.com .caller .evaluator (.request q.logical : EvaluationStart.Value String ByteArray),
       .com .evaluator .caller (.reply answer : EvaluationStart.Value String ByteArray)] final ∧
    final.store .caller () = .reply answer ∧ ∀ role, final.net role = .nil

variable {i : Invocation} {q : Submission} {prior : Entry}
variable {endpoint : Endpoint} {s t : World} {a : Admission}

private theorem unknownProfile_heard {prior : Entry}
    (absent : (i.worker.profileBinding? q.request.profile).toOption.join = none) :
    i.heard q prior prior q.logical (.refused .unknownProfile) :=
  ⟨by simp [Submission.logical, absent], rfl⟩

/-- Matched unknown-profile status identifies a refusal before any service
effect. This does not classify an unpaired status or an intermediate proxy. -/
public theorem refused {status : _root_.Grpc.Status}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (missing : status.code = .notFound) (paired : Delivered i q endpoint s t) :
    i.worker.profileBinding? q.request.profile = .ok none ∧ i.initial = i.final ∧
    ∀ initial, Exchange i q initial initial (.refused .unknownProfile) := by
  obtain ⟨absent, same⟩ := (Profiles.Service.attributed ((attributed (i := i) run) missing paired)).2 rfl
  exact ⟨absent, same, fun _ => EvaluationStart.exchange_trace _ _ _ _ (unknownProfile_heard (by simp [absent, Except.toOption]))⟩

/-- Project one applied Start to the logical exchange, independently of
the method used to deliver it. -/
public theorem Invocation.exchange (exactCall : i.applied q (.ok a)) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) := by
  have configured := (Profiles.Service.attributed exactCall).1 _ rfl
  have decision := faithful a exactCall
  have selected : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
    rw [show q.logical.profile = q.request.profile from rfl, configured]; rfl
  have heard : i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 q.logical (.accepted (admission a)) := by
    cases a <;> refine ⟨_, selected, fun _ eq => Option.some.inj eq, ?_⟩ <;>
      rcases prior with _ | ⟨original | ⟨original, terminal⟩⟩ <;>
      simp [Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision, Submission.view, Submission.logical] at decision ⊢ <;>
      first | rfl | exact decision.symm | split at decision <;> contradiction
  exact ⟨exactCall, configured, heard, EvaluationStart.exchange_trace _ _ _ _ heard⟩

/-- A checked positive reply identifies the exact service application and
configured binding. Its journal interpretation belongs to the provider. -/
public theorem accepted (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧ Exchange i q prior after (.accepted (admission a)) :=
  Invocation.exchange ((attributed (i := i) run) paired) faithful

/-- The callback law for the selected managed owner suffices for the
journal interpretation. No law about unrelated requests is needed. -/
public theorem faithful_of_managed (managed : i.worker.managedAt q.request.profile)
    (owner : ∀ start, i.worker.Managed q.request.profile start → ∀ (profile : Profiles.Profile) exe result,
      profile.binding exe = q.binding → start q.request.attempt profile exe q.operation i.initial = .ok result i.final →
      (Hydra.Evaluation.Prelaunch.begin prior q.source).1 = result) : i.Faithful q prior := by
  intro a effect; obtain ⟨start, selected⟩ := (Profiles.Service.managedAt_iff _ _).mp managed
  obtain ⟨_, _, profile, exe, same, ran⟩ := Profiles.Service.managed_admission selected effect
  exact owner start selected profile exe _ same ran

/-- This two-call explanation attributes the observed admission only to
the retry. The first physical call yields no caller observation. -/
public def retryObservation (i : Invocation) (q : Submission) (prior : Entry) :
    AsyncEvaluationStart.Observation String ByteArray :=
  fun call request reply => call = 1 ∧ i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 request reply

/-- A retained decision precludes fresh admission on the exact retry.
The physical order and delivery of the calls remain external. -/
public theorem Invocation.retry {initial : Entry} (applied : i.applied q (.ok a)) (faithful : i.Faithful q prior)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior) :
    a = .existing ∧ (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have occupied : prior ≠ none := by
    rcases initial with _ | ⟨source | ⟨source, terminal⟩⟩ <;> · rw [kept _ rfl]; intro h; cases h
  obtain ⟨_, _, observed, _⟩ := Invocation.exchange applied faithful
  cases a with
  | admitted => exact (occupied ((Hydra.Evaluation.Prelaunch.begin_created_iff _ _).mp (faithful _ applied))).elim
  | existing => exact ⟨rfl, .stepL Step.submit (.stepL (Step.cut 0) (.stepL (Step.retry 0)
      (.stepL (Step.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, observed⟩) .refl)))⟩

/-- A transport error, followed by an exact retry. If the first handler
actually succeeded and its journal entry survived, a matched second success
must be replay. The physical attribution of the hidden callback and the order
of the two attempts are external. -/
public theorem retry {old : Endpoint} {x y : World} {cause : IO.Error} {bytes : ByteArray}
    {first : Invocation} {initial : Entry}
    (cut : startAttributedOn old q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker #[q.bytes] first.initial = .ok (bytes, .ok) first.final) (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧ receive old deadline q.bytes u = .error cause y) ∧
    (∃ hidden, first.applied q (.ok hidden) ∧
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision hidden) ∧
    a = .existing ∧ (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨original, effect⟩ := issued codec hidden
  exact ⟨attributed (i := first) cut, ⟨original, effect, start original effect⟩,
    Invocation.retry ((attributed (i := i) run) paired) faithful kept⟩

end Hydra.Evaluator.Grpc.Start.Legacy

namespace Hydra.Evaluator.Grpc.Start.Authority

open Hydra.Protocol Hydra.Evaluator.JournalAuthority
open Profiles (Admission)
open Legacy (Invocation Submission Entry)
open hydra_evaluator_v1 (StartAtAuthorityReply)
open Hydra.WP Std.WP

/-- Immutable input shared by StartAtAuthority and Prelaunch. -/
public def identity (q : Submission) : Prelaunch.Request :=
  ⟨q.request.attempt, q.request.profile, q.binding, q.operation⟩

variable {id server : Id} {q : Submission} {i : Invocation} {bytes : ByteArray}
  {receipt : Receipt id Admission} {s t : World} {endpoint : Endpoint}

/-- Before a qualified call can receive any response or encounter
transport failure, the exact encoded request has decoded locally. -/
public theorem submission_codec {result}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok result t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∨
      ∃ message, result = .error (.invalidRequest message) := by
  apply Triple.of_ok run; unfold startAtAuthorityOn
  set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals first | exact .inl (Legacy.of_some ‹_›) | exact .inr ⟨_, ‹Except.error _ = result›.symm⟩

/-- Every nonlocal response or transport failure passed the client validation shared with
Prelaunch, including the token width and the profile key in the binding. -/
public theorem submitted_input {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t)
    (sent : ∀ message, answer ≠ .error (.invalidRequest message)) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation := by
  apply Triple.of_ok run; unfold startAtAuthorityOn callMutation
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals first
    | exact absurd rfl (sent _)
    | (have checked : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl | error cause => exact (‹∀ cause, identity.validate = .error cause → False› cause eq).elim
       first | exact checked | (unfold Prelaunch.Request.validate at checked; split at checked; { rename_i f; simp only [Bool.and_eq_true] at f; exact f.1.2 }; contradiction))

/-- A checked qualified admission passed the client validation shared with
Prelaunch, including the token width and the profile key in the binding. -/
public theorem accepted_input
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation :=
  submitted_input run (by intro _ h; cases h)

private theorem handleOne_inv {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handleOne i.worker server (encode id (identity q)) i.initial = .ok (bytes, status) i.final) :
    (status.code = .ok → server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes) ∧
    (status.code = .notFound → server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
      i.initial = i.final) ∧
    (status.code = .failedPrecondition → (server ≠ id ∧ i.initial = i.final) ∨
      (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
        actual ≠ q.binding ∧ i.initial = i.final) ∨
        (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧ i.applied q (.error .bindingConflict))))) ∧
    (status.code = .unavailable → server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      ∃ cause, i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final) := by
  obtain ⟨worker, initial, final⟩ := i
  apply Triple.of_ok ok; unfold handleOne handleMutationOne; erw [codec]
  set_option experimental.vcgen true in vcgen
  all_goals (subst_vars; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(_, _) = (bytes, status)›; simp only [beq_iff_eq] at *)
  all_goals first
    | exact absurd ‹_ = Grpc.StatusCode.ok› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.notFound› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.failedPrecondition› (by intro h; cases h)
    | exact absurd ‹_ = Grpc.StatusCode.unavailable› (by intro h; cases h)
    | exact Subtype.ext (show id.val = server.val from ‹_›).symm
    | (have hprof : ∀ b, worker.profileBinding? q.request.profile = .ok (some b) → False := ‹_›
       cases hp : worker.profileBinding? q.request.profile with
       | error => rfl | ok f => cases f with | none => rfl | some b => exact (hprof b hp).elim)
    | (have hb := Legacy.beginReply_inv ‹beginReply _ _ _ _ _ _ = _›
       have heq : server = id := Subtype.ext (show id.val = server.val from ‹_›).symm; subst heq
       have hbind : _ = q.binding := ‹_ = (Authority.identity q).profileBinding›
       have selected : worker.profileBinding? q.request.profile = .ok (some q.binding) := by
         rw [← hbind]; exact ‹worker.profileBinding? _ = _›
       first
       | exact selected | exact hb.1 ‹_ = Grpc.StatusCode.ok›
       | (have unavail := ((Profiles.Service.attributed (hb.2.1 ‹_ = Grpc.StatusCode.notFound›)).2 rfl).1
          change worker.profileBinding? q.request.profile = .ok none at unavail; rw [selected] at unavail; cases unavail)
       | (rcases hb.2.2.1 ‹_ = Grpc.StatusCode.failedPrecondition› with mismatch | conflict
          · exact (Profiles.Service.mismatch mismatch selected).elim
          · exact .inr ⟨rfl, .inr ⟨selected, conflict⟩⟩)
       | exact hb.2.2.2 ‹_ = Grpc.StatusCode.unavailable›)
    | exact .inr ⟨Subtype.ext (show id.val = server.val from ‹_›).symm,
        .inl ⟨_, ‹worker.profileBinding? _ = .ok (some _)›, fun heq => absurd heq ‹¬_ = _›, trivial⟩⟩
    | exact .inl ⟨fun hs => ‹¬id.val = server.val› (congrArg Subtype.val hs.symm), trivial⟩

private theorem issued_of_ok {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handleOne i.worker server (encode id (identity q)) i.initial = .ok (bytes, status) i.final)
    (good : status.code = .ok) : server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes :=
  (handleOne_inv codec ok).1 good

/-- Invert the actual registered callback. The request decoder assumption
concerns only this submission. The server identity is an output. -/
public theorem issued (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, .ok) i.final) :
    server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at ok; exact issued_of_ok codec ok rfl

/-- An accepted receipt fixes the complete canonical response body. -/
public theorem decoded {request : Prelaunch.Request} (ok : decodeReply id request bytes = .ok receipt) :
    encodeReply id.val request receipt.value = bytes := by
  unfold decodeReply at ok
  cases d : StartAtAuthorityReply.decode bytes with
  | error => simp [d, Bind.bind, Except.bind] at ok
  | ok wire =>
    simp only [d, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok; all_goals repeat' first | split at ok | cases ok
    all_goals try contradiction
    all_goals rw [(Wire.checked_value ok).2]; exact beq_iff_eq.mp (by assumption)

private theorem last (answer : Admission) (name request) :
    (encodeReply name request answer).data.back? = some (match answer with | .admitted => 1 | .existing => 2) := by
  have push (n : UInt32) (small : n.toUInt64 < 128) (x : ByteArray) :
      (Proto.Wire.encodeUInt32 x 9 n).data.back? = some n.toUInt8 := by
    rw [Proto.Wire.encodeUInt32, Proto.Wire.encodeVarint]; split <;> [simp [ByteArray.push]; contradiction]
  cases answer <;> unfold encodeReply StartAtAuthorityReply.encode <;>
    simp [apply_ite (fun x : _root_.Id ByteArray => x.run.data.back?), push]

private theorem unique {a b : Admission} {name request} (same : encodeReply name request a = encodeReply name request b) :
    a = b := by
  have eq := congrArg (·.data.back?) same; simp only [last] at eq
  cases a <;> cases b <;> first | rfl | cases eq

/-- The exact request routed to this endpoint under the caller's deadline. -/
public def receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) :=
  endpoint.callCheckedBefore (mutationSpec Wire.authorityMethod) deadline bytes

/-- Match the received body to the designated handler on this physical call.
This premise needs independent evidence even for a canonical response. -/
public def Delivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnary (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

/-- A status has no canonical echo. Match its code to the designated handler
on this physical call independently of successful body delivery. -/
public def StatusDelivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnaryStatus (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

/-- The authority check precedes profile lookup. Missing profiles and failed
binding computations both refuse before the service's journal action. -/
public theorem missing {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (run : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (absent : status.code = .notFound) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧ i.initial = i.final := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at run; exact (handleOne_inv codec run).2.1 absent

/-- Match admissions to the worker and expose the transport observation for
status replies and failed attempts. Neither alone establishes a service effect. -/
public def Result (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint)
    (s t : World) : Except Error (Receipt id Admission) → Prop
  | .ok r => Delivered i server id q endpoint s t → server = id ∧ i.applied q (.ok r.value)
  | .error (.status status) => Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q)))
      maxAuthorityReplyBytes (decodeReply id (identity q)) s t (.error (.status status))
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline (encode id (identity q)) u = .error cause t
  | _ => True

private theorem startAtAuthority_send {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    (∃ msg, answer = .error (.invalidRequest msg)) ∨
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∧
      ∃ deadline u, endpoint.deadline s = .mk deadline u ∧
        receiveChecked (receive endpoint deadline (encode id (identity q))) (decodeReply id (identity q)) u = .ok answer t := by
  apply Triple.of_ok run; unfold startAtAuthorityOn callMutation receive; set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨Legacy.of_some ‹_›, _, _, ‹_›, ‹_›⟩

/-- Invert the qualified client. No round-trip law for reply bytes is needed. -/
public theorem observed {answer} (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q))) maxAuthorityReplyBytes (decodeReply id (identity q)) s t answer ∧
    Result i server id q endpoint s t answer := by
  rcases startAtAuthority_send run with ⟨_, rfl⟩ | ⟨codec, deadline, u, clock, rest⟩
  · exact ⟨trivial, trivial⟩
  have hclock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u := BaseIO.toEIO_eq_ok.mpr clock
  simpa [Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using
    Legacy.receiveChecked_observed (call := fun d => receive endpoint d (encode id (identity q)))
      Legacy.endpoint_callCheckedBefore_framed hclock rest (R := Result i server id q endpoint s t)
      (onOk := by
        rintro r result rfl received code ok paired
        obtain ⟨_, call, good'⟩ := (paired _ _ hclock).handler_ok (Legacy.checked_call_ok received) code
        obtain ⟨same, _, effect, encoded⟩ := issued_of_ok codec call good'
        exact ⟨same, unique (encoded.trans (decoded ok).symm) ▸ effect⟩)
      (onStatus := by rintro status result rfl received rfl codeNe recv; simpa [Result, Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using recv)
      (onTransport := by rintro cause rfl err; exact ⟨_, _, hclock, err⟩) (onOther := by rintro msg (rfl | rfl) <;> trivial)

public theorem attributed {answer} (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Result i server id q endpoint s t answer := (observed (i := i) (server := server) run).2

variable {prior : Entry}

private theorem refusal_call {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (paired : StatusDelivered i server id q endpoint s t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∧
    ∃ bytes actual, handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, actual) i.final ∧
      actual.code = status.code := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨deadline, u, result, clock, response, _, rfl, failedCode⟩ := attributed (i := i) (server := server) run
  obtain ⟨bytes, actual, call, same⟩ := (paired deadline u clock).refusal (Legacy.checked_call_ok response) failedCode
  rw [← Hydra.Transport.Grpc.oneRequest_singleton (handleOne i.worker server), ← handle] at call
  exact ⟨codec, bytes, actual, call, same⟩

/-- The protocol erases authority labels. Only a refusal from the selected
authority may be projected onto this caller and evaluator. -/
public def RefusalTrace (i : Invocation) (q : Submission) (entry : Entry) (reason : EvaluationStart.Refusal) :=
  Legacy.Exchange i q entry entry (.refused reason) ∧
    (EvaluationStart.caller q.logical (i.heard q entry entry)).MTr .ready [.submit q.logical, .response (.refused reason)] (.refused reason)

private theorem refusal_trace {reason : EvaluationStart.Refusal} (heard : i.heard q prior prior q.logical (.refused reason)) :
    RefusalTrace i q prior reason :=
  ⟨EvaluationStart.exchange_trace _ _ _ _ heard, .stepL ⟨.request, rfl⟩ (.stepL ⟨.refused reason heard, rfl⟩ .refl)⟩

/-- A matched unknown-profile status projects to refusal at any prior journal
state. This identifies no usable binding, without implying the key is absent. -/
public theorem refused {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (absent : status.code = .notFound) (paired : StatusDelivered i server id q endpoint s t) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
    i.initial = i.final ∧ ∀ initial, Legacy.Exchange i q initial initial (.refused .unknownProfile) ∧
      (EvaluationStart.caller q.logical (i.heard q initial initial)).MTr .ready
        [.submit q.logical, .response (.refused .unknownProfile)] (.refused .unknownProfile) := by
  obtain ⟨codec, _, _, call, same⟩ := refusal_call run paired
  obtain ⟨matched, unavailable, unchanged⟩ := missing codec call (same.trans absent)
  exact ⟨matched, unavailable, unchanged, fun _ => refusal_trace (Legacy.unknownProfile_heard unavailable)⟩

/-- One status code covers two checks before the service call and a
conflict reported by the service. The precheck and the service use the
same immutable profile inventory. -/
public theorem precondition {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (call : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (failed : status.code = .failedPrecondition) :
    (server ≠ id ∧ i.initial = i.final) ∨
    (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
      actual ≠ q.binding ∧ i.initial = i.final) ∨
      (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧ i.applied q (.error .bindingConflict)))) := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at call; exact (handleOne_inv codec call).2.2.1 failed

/-- Matching the handler and authority allows a refusal trace for profile
drift at every journal state. A service conflict requires evidence for
the negative begin decision on the actual journal history. -/
public theorem failed_precondition {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .failedPrecondition) (paired : StatusDelivered i server id q endpoint s t) :
    (server ≠ id ∧ i.initial = i.final) ∨
    (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
      actual ≠ q.binding ∧ i.initial = i.final ∧ ∀ initial, RefusalTrace i q initial .bindingMismatch) ∨
    (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      i.applied q (.error .bindingConflict) ∧ ∀ initial,
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = .conflict → RefusalTrace i q initial .bindingConflict))) := by
  obtain ⟨codec, _, _, call, same⟩ := refusal_call run paired
  rcases precondition codec call (same.trans failed) with wrong | ⟨matched, reason⟩
  · exact .inl wrong
  refine .inr ⟨matched, ?_⟩
  rcases reason with ⟨actual, configured, different, unchanged⟩ | ⟨selected, applied⟩
  · exact .inl ⟨actual, configured, different, unchanged, fun _ => refusal_trace
      ⟨actual, by simp [Submission.logical, configured]; rfl, fun p => different (p _ rfl), rfl⟩⟩
  · refine .inr ⟨selected, applied, fun initial decision => refusal_trace ?_⟩
    have configured : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
      rw [show q.logical.profile = q.request.profile from rfl, selected]; rfl
    rcases initial with _ | ⟨original | ⟨original, _⟩⟩
    · cases decision
    all_goals exact ⟨q.binding, original, configured, fun _ eq => Option.some.inj eq,
      by simp [Submission.view, Submission.logical], by simp [Hydra.Evaluation.Prelaunch.begin] at decision; exact Ne.symm decision,
      by simp [Submission.view, Submission.logical]⟩

/-- A correlated unavailable status identifies the qualified worker's
IO error. On a managed profile the exact callback failed. Nothing in the
status distinguishes failure before begin from failure after commit. -/
public theorem unavailable {status : _root_.Grpc.Status} {start : Profiles.ManagedStart}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .unavailable) (paired : StatusDelivered i server id q endpoint s t)
    (managed : i.worker.Managed q.request.profile start) :
    server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      ∃ (profile : Profiles.Profile) (executable : String) (cause : IO.Error),
        profile.binding executable = q.binding ∧
        i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final ∧
        start q.request.attempt profile executable q.operation i.initial = .error cause i.final := by
  have valid := (submitted_input run (by intro _ h; cases h)).2
  obtain ⟨codec, _, _, call, linked⟩ := refusal_call run paired
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at call
  obtain ⟨same, configured, cause, effect⟩ := (handleOne_inv codec call).2.2.2 (linked.trans failed)
  obtain ⟨profile, exe, binding, _, error⟩ := Profiles.Service.managed_failure (request := q.request) (s := i.initial) (t := i.final) managed configured valid
  exact ⟨same, configured, profile, exe, cause, binding, effect, error cause effect⟩

/-- A provider promise restricted to positive admissions holds vacuously
for a service conflict, even against an empty history where the protocol
cannot justify that refusal. -/
public theorem conflict_needs_history (applied : i.applied q (.error .bindingConflict)) :
    i.Faithful q none ∧ ¬ i.heard q none none q.logical (.refused .bindingConflict) :=
  ⟨fun _ admitted => (by unfold Invocation.applied at admitted applied; rw [applied] at admitted; cases admitted),
   by simp [Invocation.heard, EvaluationStart.observesWith, Submission.logical, Submission.view]⟩

/-- Project the checked admission at the selected journal. The logical
exchange retains the binding and operation but erases the authority. -/
public theorem accepted (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    server = id ∧ i.applied q (.ok receipt.value) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (Legacy.admission receipt.value)) ∧
    Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value)) := by
  obtain ⟨same, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨same, Invocation.exchange effect faithful⟩

/-- An earlier matched admission can justify a later conflict without
assuming the refusal decision. Preserve the actual winner at that attempt.
A change to the operation or profile binding rules out replay. -/
public theorem retained_conflict {old : Endpoint} {previous : Submission} {first : Invocation}
    {x y : World} {initial : Entry} {entries : Journal.Attempt → Entry} {start : Profiles.ManagedStart} {status : _root_.Grpc.Status}
    (admission : startAtAuthorityOn old id previous.request previous.binding previous.operation x = .ok (.ok receipt) y)
    (delivered : Delivered first id id previous old x y) (faithful : first.Faithful previous initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial previous.source).2 (entries previous.request.attempt))
    (attempt : previous.request.attempt = q.request.attempt) (different : previous.operation ≠ q.operation ∨ previous.binding ≠ q.binding)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .failedPrecondition) (paired : StatusDelivered i id id q endpoint s t)
    (selected : i.worker.profileBinding? q.request.profile = .ok (some q.binding)) (managed : i.worker.Managed q.request.profile start) :
    let prior := entries q.request.attempt
    (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
      start q.request.attempt profile exe q.operation i.initial = .ok .conflict i.final) ∧
    Hydra.Evaluation.Prelaunch.begin prior q.source = (.conflict, prior) ∧ RefusalTrace i q prior .bindingConflict := by
  have valid := (submitted_input run (by intro _ h; cases h)).2
  have distinct : previous.source ≠ q.source := fun eq =>
    have ⟨b, t⟩ := Profiles.journalBinding_attributed_eq (accepted_input admission).2 valid eq; different.elim (· t) (· b)
  have decision := faithful _ (accepted admission delivered faithful).2.1
  have conflict : Hydra.Evaluation.Prelaunch.begin (entries q.request.attempt) q.source = (.conflict, entries q.request.attempt) := by
    rw [← attempt]; rcases initial with _ | ⟨original | ⟨original, marker⟩⟩ <;> rw [kept _ rfl]
    · simp [Hydra.Evaluation.Prelaunch.begin, Ne.symm distinct]
    all_goals
      have same : previous.source = original := by
        by_contra h; cases a : receipt.value <;> simp [a, Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision, h] at decision
      simp [Hydra.Evaluation.Prelaunch.begin, ← same, Ne.symm distinct]
  rcases failed_precondition run failed paired with wrong | ⟨_, ⟨_, binding, ne, _⟩ | ⟨_, applied, trace⟩⟩
  · exact (wrong.1 rfl).elim
  · exact (ne (Option.some.inj (Except.ok.inj (binding.symm.trans selected)))).elim
  · obtain ⟨profile, exe, binding, call, _⟩ := Profiles.Service.managed_failure (request := q.request) (s := i.initial) (t := i.final) managed selected valid
    exact ⟨⟨profile, exe, binding, call applied⟩, conflict, trace _ (congrArg Prod.fst conflict)⟩

open AsyncEvaluationStart (transport Envelope)

/-- A qualified retry can use a different endpoint. The successful hidden
handler and retention of its decision must be established separately from
the client's transport failure and the two matching authority labels. -/
public theorem retry {old : Endpoint} {x y : World} {cause : IO.Error} {first : Invocation} {original : Id} {initial : Entry}
    (cut : startAtAuthorityOn old id q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker original #[encode id (identity q)] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial) (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧ receive old deadline (encode id (identity q)) u = .error cause y) ∧
    original = id ∧ server = id ∧
    (∃ a, first.applied q (.ok a) ∧ (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision a) ∧
    receipt.value = .existing ∧
    (transport q.logical (Legacy.retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨oldId, a, applied, _⟩ := issued codec hidden
  obtain ⟨newId, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨attributed (i := first) (server := original) cut, oldId, newId, ⟨a, applied, start a applied⟩, Invocation.retry effect faithful kept⟩

/-- Both winner kinds permit replay. The source is scoped to the
attempt, including the invocation number, in the chosen prior history. -/
public def Retained (entries : Journal.Attempt → Entry) (request : Prelaunch.Request) : Prop :=
  entries request.attempt = some (.producer request.source) ∨ ∃ outcome, entries request.attempt = some (.stopped request.source outcome)

/-- At one attempt, the retained winner determines every validated
request field, including the profile key and operation token. -/
public theorem Retained.unique {entries : Journal.Attempt → Entry} {first next : Prelaunch.Request}
    (old : Retained entries first) (replay : Retained entries next)
    (checked : first.validate = .ok ()) (valid : next.validate = .ok ()) (same : first.attempt = next.attempt) : first = next := by
  apply Prelaunch.Request.eq_of_source checked valid same; unfold Retained at old replay; rw [same] at old
  rcases old with ordinary | ⟨_, ordinary⟩ <;> rcases replay with current | ⟨_, current⟩ <;>
    have eq := Option.some.inj (ordinary.symm.trans current) <;>
    first | exact Hydra.Evaluation.Prelaunch.Winner.producer.inj eq
          | exact (Hydra.Evaluation.Prelaunch.Winner.stopped.inj eq).1 | contradiction

/-- Apply the managed admission inversion to the same invocation as the
checked reply. Interpret the decision against the pre-call entry only.
The winner may be a prelaunch seal with no producer. -/
public theorem existing_origin {start : Profiles.ManagedStart} {entries : Journal.Attempt → Entry}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (existing : receipt.value = .existing) (paired : Delivered i server id q endpoint s t)
    (managed : i.worker.Managed q.request.profile start) (faithful : i.Faithful q (entries q.request.attempt)) :
    server = id ∧ (identity q).validate = .ok () ∧
    (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
      start q.request.attempt profile exe q.operation i.initial = .ok .replayed i.final) ∧
    Retained entries (identity q) ∧
    (∀ earlier : Prelaunch.Request, earlier.validate = .ok () → earlier.attempt = q.request.attempt →
      Retained entries earlier → earlier = identity q) := by
  obtain ⟨same, applied⟩ := (attributed (i := i) (server := server) run) paired; rw [existing] at applied
  obtain ⟨_, _, profile, exe, binding, called⟩ := Profiles.Service.managed_admission managed applied
  have retained : Retained entries (identity q) := by
    have decision := faithful _ applied
    rcases prior : entries q.request.attempt with _ | ⟨original | ⟨original, value⟩⟩ <;>
      simp [prior, Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision] at decision
    · exact .inl (by change entries q.request.attempt = some (.producer q.source); rw [prior, decision])
    · exact .inr ⟨value, by change entries q.request.attempt = some (.stopped q.source value); rw [prior, decision]⟩
  exact ⟨same, (accepted_input run).1, ⟨profile, exe, binding, called⟩, retained,
    fun _ checked attempt old => old.unique retained checked (accepted_input run).1 attempt⟩

/-- An unused entry at a replacement listener rules out the claimed
delivery there, even when the client checked the replay bytes. -/
public theorem existing_unpaired {start : Profiles.ManagedStart} {entries : Journal.Attempt → Entry}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (existing : receipt.value = .existing) (managed : i.worker.Managed q.request.profile start)
    (faithful : i.Faithful q (entries q.request.attempt)) (fresh : entries q.request.attempt = none) :
    ¬ Delivered i server id q endpoint s t := by
  intro paired; have winner := (existing_origin run existing paired managed faithful).2.2.2.1; simp [Retained, identity, fresh] at winner

end Hydra.Evaluator.Grpc.Start.Authority

namespace Hydra.Controller.ParallelEvaluation

open Hydra.Evaluator Hydra.Evaluator.Grpc.Start.Legacy Hydra.Protocol
open Hydra.WP Std.WP

private theorem first_page (input : Input) {geometry : ShardPlanner.Geometry} (chunk : Fin geometry.count)
    (origin : Attribution) (q : Submission) (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt) (profile : input.profileBindingFrom origin.binding = some q.binding)
    (reader : Journal.Reader ByteArray ByteArray ByteArray) {u v : World} {limit : Nat}
    {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome} :
    let initial : Cursor := Remote.Cursor.initial origin.attempt origin.binding
    Remote.poll (readerFor input chunk origin reader) initial limit u = .ok (.ok progress) v →
    ∃ page, (readerFor input chunk origin reader).readPage q.request.attempt 0 limit u = .ok (.page page) v ∧
      page.attempt = q.request.attempt ∧ page.source = q.source ∧ progress.reports = page.reports ∧
      ∃ reply : EvaluationPages.Message Row (.awaiting (Remote.Poll.position initial) limit)
          (Remote.Poll.phase progress.cursor), reply.response = some (.page page) := by
  intro initial poll; obtain ⟨_, page, read, valid, rows, _⟩ := Remote.Poll.observed (by rfl) poll
  obtain ⟨_, other, seen, reply⟩ := Remote.Poll.response (by rfl) poll; rw [read] at seen; cases seen
  have source := input.profileBindingFrom_sound profile; rw [operation] at source
  refine ⟨page, ?_, valid.sameAttempt.trans attempt, valid.sameSource.trans source, rows, reply⟩
  rw [← attempt]; exact read

/-- An attributed Start on the ordinary route and a successful initial poll
agree on the attempt and the operation-bound journal source. The typed reply
carries exactly the rows made available for scope checking, even while open.
The observations need not be adjacent. Pairing Start with the worker and
establishing the journal's history are separate transport and provider duties. -/
public theorem Calls.attributed_first_page (input : Input) {geometry : ShardPlanner.Geometry}
    (chunk : Fin geometry.count) (origin : Attribution) (q : Submission) (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt) (profile : input.profileBindingFrom origin.binding = some q.binding)
    (endpoint : Grpc.Endpoint) (claimant : UInt64)
    (ordinary : origin.authority.startsWith JournalAuthority.marker = false)
    {i : Invocation} {prior : Entry} {a : Profiles.Admission} {s t u v : World}
    {limit : Nat} {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome}
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    let calls := Calls.attributed (.grpc origin.authority claimant endpoint) q.operation
    let initial : Cursor := Remote.Cursor.initial origin.attempt origin.binding
    calls.openJournal q.request q.binding s = .ok (.ok (.admission a)) t →
    Remote.poll (readerFor input chunk origin calls.reader) initial limit u = .ok (.ok progress) v →
    Exchange i q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 (.accepted (admission a)) ∧
      ∃ page, (readerFor input chunk origin (Grpc.reader endpoint)).readPage q.request.attempt 0 limit u = .ok (.page page) v ∧
        page.attempt = q.request.attempt ∧ page.source = q.source ∧ progress.reports = page.reports ∧
        ∃ reply : EvaluationPages.Message Row (.awaiting (Remote.Poll.position initial) limit)
            (Remote.Poll.phase progress.cursor), reply.response = some (.page page) := by
  intro calls initial start poll
  simp only [calls, RemoteEvaluationWork.Endpoint.grpc, ordinary, Bool.false_eq_true, ↓reduceIte] at start poll
  have sent : Grpc.Start.startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t := by
    apply Triple.of_ok start; simp only [Calls.attributed, RemoteEvaluationWork.Endpoint.start]
    set_option experimental.vcgen true in vcgen
    cases ‹Except _ _› <;> simp_all [Except.map]
  exact ⟨(Grpc.Start.Legacy.accepted sent paired faithful).2.2.2,
    first_page input chunk origin q operation attempt profile (Grpc.reader endpoint) poll⟩

open Grpc.Start
open Hydra.Evaluation.Prelaunch (begin)

/-- What a matched protected Start establishes about the selected handler.
This includes the actual qualified call before the shard adapter forgets
the receipt index. The provider supplies the begin rule for that invocation. -/
public structure ProtectedAdmission (id : JournalAuthority.Id) (endpoint : Grpc.Endpoint)
    (q : Submission) (i : Invocation) (prior : Entry) (a : Profiles.Admission) (s t : World) : Prop where
  received : ∃ receipt : JournalAuthority.Receipt id Profiles.Admission,
    Grpc.Start.startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t ∧
    receipt.value = a
  validated : (Authority.identity q).validate = .ok ()
  applied : i.applied q (.ok a)
  decision : (begin prior q.source).1 = Profiles.Service.decision a
  exchange : Exchange i q prior (begin prior q.source).2 (.accepted (admission a))

variable {id server : JournalAuthority.Id} {endpoint : Grpc.Endpoint}
    {q : Submission} {i : Invocation} {prior : Entry} {a : Profiles.Admission} {s t : World}

/-- Invert the actual protected shard opening. A successful reply went
through StartAtAuthority, with no legacy or read-only success branch. -/
public theorem Calls.protected_admission (claimant : UInt64)
    (paired : Authority.Delivered i server id q endpoint s t)
    (faithful : i.Faithful q prior)
    (start : (Calls.attributed (.grpcProtected id claimant endpoint) q.operation).openJournal
      q.request q.binding s = .ok (.ok (.admission a)) t) :
    server = id ∧ ProtectedAdmission id endpoint q i prior a s t := by
  obtain ⟨receipt, call, ha⟩ : ∃ receipt : JournalAuthority.Receipt id Profiles.Admission,
      Grpc.Start.startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t ∧ receipt.value = a := by
    apply Triple.of_ok start
    simp only [Calls.attributed, RemoteEvaluationWork.Endpoint.grpcProtected, RemoteEvaluationWork.Endpoint.start]
    set_option experimental.vcgen true in vcgen; cases ‹Except _ _› <;> simp_all [Except.map]; exact ⟨_, ‹_›, ‹_›⟩
  subst ha; obtain ⟨same, effect, _, _, exchange⟩ := Authority.accepted call paired faithful
  exact ⟨same, ⟨receipt, call, rfl⟩, (Authority.accepted_input call).1, effect, faithful _ effect, exchange⟩

/-- An existing journal may be the prelaunch winner. Neither answer
certifies that a producer is running. -/
public theorem ProtectedAdmission.classify (accepted : ProtectedAdmission id endpoint q i prior a s t) :
    (a = .admitted ↔ prior = none) ∧
    (a = .existing ↔ prior = some (.producer q.source) ∨ ∃ outcome, prior = some (.stopped q.source outcome)) := by
  have decision := accepted.decision
  cases a <;> rcases prior with _ | ⟨original | ⟨original, outcome⟩⟩ <;>
    simp [begin, Profiles.Service.decision] at decision ⊢ <;> first | exact decision.symm | split at decision <;> contradiction

/-- Given retention of the first decision, another accepted request
for the same attempt must be an exact replay, even on another listener.
Both submissions agree on every field. -/
public theorem ProtectedAdmission.replay {other : Grpc.Endpoint} {later : Submission} {j : Invocation} {u v : World}
    (first : ProtectedAdmission id endpoint q i prior .admitted s t)
    (next : ProtectedAdmission id other later j (begin prior q.source).2 a u v)
    (attempt : q.request.attempt = later.request.attempt) : a = .existing ∧ q = later := by
  have empty := first.classify.1.mp rfl; subst prior; have decision := next.decision
  cases a <;> simp [begin, Profiles.Service.decision] at decision
  · split at decision <;> contradiction
  have same := Prelaunch.Request.eq_of_source first.validated next.validated attempt decision.symm
  rcases q with ⟨⟨_, _⟩, _, _⟩; rcases later with ⟨⟨_, _⟩, _, _⟩
  simp [Authority.identity, Prelaunch.Request.mk.injEq] at same; simp [same]

/-- On the protected shard route, both the Start receipt and the typed
page reader use the retained authority. The first poll reports the exact
operation source and physical rows for scope checking. Delivery, the begin
decision and history continuity have separate evidence. -/
public theorem Calls.protected_first_page (input : Input) {geometry : ShardPlanner.Geometry}
    (chunk : Fin geometry.count) (origin : Attribution) (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt) (profile : input.profileBindingFrom origin.binding = some q.binding)
    (authority : origin.authority = id.val) (claimant : UInt64)
    {u v : World} {limit : Nat} {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome}
    (paired : Authority.Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    let calls := Calls.attributed (.grpcProtected id claimant endpoint) q.operation
    let initial : Cursor := Remote.Cursor.initial origin.attempt origin.binding
    calls.openJournal q.request q.binding s = .ok (.ok (.admission a)) t →
    Remote.poll (readerFor input chunk origin calls.reader) initial limit u = .ok (.ok progress) v →
    server.val = origin.authority ∧ ProtectedAdmission id endpoint q i prior a s t ∧
      ∃ page, (readerFor input chunk origin (Grpc.readerAtAuthority endpoint id).reader).readPage
          q.request.attempt 0 limit u = .ok (.page page) v ∧
        page.attempt = q.request.attempt ∧ page.source = q.source ∧ progress.reports = page.reports ∧
        ∃ reply : EvaluationPages.Message Row (.awaiting (Remote.Poll.position initial) limit)
            (Remote.Poll.phase progress.cursor), reply.response = some (.page page) := by
  intro calls initial start poll; obtain ⟨rfl, accepted⟩ := Calls.protected_admission claimant paired faithful start
  exact ⟨authority.symm, accepted, first_page input chunk origin q operation attempt profile
    (Grpc.readerAtAuthority endpoint _).reader poll⟩

end Hydra.Controller.ParallelEvaluation