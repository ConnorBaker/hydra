module

public import HydraTransportLaws.Grpc.Reply
public import HydraEvaluationRpc.Grpc.Start
import HydraFoundationProof.WP
public import HydraSystemLaws.Profiles.Attribution
public import HydraEvaluationLaws.Prelaunch
public import HydraSystemLaws.Profiles.ManagedObservation
public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client
import all HydraEvaluationSession.Protocol.EvaluationStart

/-! The legacy and authority-qualified methods share the logical Start exchange.
Attributed clients check request decoding before transport. Physical call
attribution is still required. For the qualified
method, the canonical reply check determines the reported admission. Logical
begin and recovery require provider evidence. -/

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Evaluator.Profiles (Admission Request Service)
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {s t : Token} {endpoint : Endpoint}

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro
  apply Exists.intro
  constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem of_lift {α : Type} {x : IO α} {a : Except IO.Error α}
    (seen : (liftM x.toBaseIO : IO _) s = .ok a t) :
    x s = (match a with | .ok b => .ok b t | .error e => .error e t) := by
  apply Triple.of_ok seen
  set_option experimental.vcgen true in vcgen
  · rename_i b u hx heq ht; subst heq ht; exact hx
  · rename_i e u hx heq ht; subst heq ht; exact hx

/-- A key-only request can select a binding larger than the request itself.
If even the initial empty page cannot carry that source, the callback rejects
it without invoking the worker or changing the IO state. -/
public theorem unbound_too_large {worker : Service} {bytes binding : ByteArray} {request : Request}
    (decoded : decodeRequest bytes = .ok (request, none, none))
    (configured : worker.profileBinding? request.profile = .ok (some binding))
    (tooBig : maxPageBytes < PageWire.sourcePageBytes request.attempt 0 binding.size) :
    handle worker #[bytes] s = .ok
      (ByteArray.empty, .resourceExhausted "evaluation binding exceeds the page budget") s := by
  change handleOne worker bytes s = _
  unfold handleOne
  simp only [decoded, configured, tooBig, Option.isNone_none, ↓reduceIte]
  refine Triple.ok_of ?_
  set_option experimental.vcgen true in vcgen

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
  cases x <;> cases ok
  rfl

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
  unfold startAttributedOn at run
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact .inr ⟨_, rfl⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact .inr ⟨_, rfl⟩
  dsimp only at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact .inr ⟨_, rfl⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact .inr ⟨_, rfl⟩
  exact .inl (Submission.checked (by assumption))

/-- One complete server invocation, associated externally with its corresponding caller. -/
public structure Invocation where
  /-- The routed service. -/
  worker : Service
  /-- Service input token, independent of the client's tokens. -/
  initial : Token
  /-- Service output token. -/
  final : Token

/-- The actual service invocation for the submitted command. -/
public def Invocation.applied (i : Invocation) (q : Submission) (result : Except Profiles.Refusal Admission) :=
  i.worker.start q.request (some q.binding) (some q.operation) i.initial = .ok result i.final

/-- The response consumed on this attempt, independently of its origin. -/
public def Received {α : Type} (endpoint : Endpoint) (call : Nat → IO H2.Response)
    (limit : Nat) (decode : ByteArray → Except String α) (s t : Token) :
    Except Error α → Prop
  | .ok value => ∃ deadline u response v result,
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok response v ∧
      Hydra.Transport.Grpc.unaryResult limit response v = .ok result t ∧
      result.status.code = .ok ∧ Hydra.Transport.Grpc.Decoded limit response result.message v t ∧
      decode result.message = .ok value
  | .error (.status status) => ∃ deadline u response v result,
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok response v ∧
      Hydra.Transport.Grpc.unaryResult limit response v = .ok result t ∧
      result.status = status ∧ status.code ≠ .ok ∧ response.data.isEmpty = true
  | .error (.invalidReply message) => ∃ deadline u response v,
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      call deadline u = .ok response v ∧
      ((∃ cause, Hydra.Transport.Grpc.unaryResult limit response v = .error cause t ∧
        cause.toString = message) ∨
       ∃ result, Hydra.Transport.Grpc.unaryResult limit response v = .ok result t ∧
        result.status.code = .ok ∧ decode result.message = .error message)
  | _ => True

/-- Match the checked response to this invocation externally. -/
public def Delivered (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : Token) : Prop :=
  ∀ deadline u response v result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    receive endpoint deadline q.bytes u = .ok response v →
    Hydra.Transport.Grpc.unaryResult 512 response v = .ok result t →
    (result.status.code = .ok →
      handle i.worker #[q.bytes] i.initial = .ok (result.message, .ok) i.final) ∧
    (result.status.code = .notFound →
      ∃ bytes status, handle i.worker #[q.bytes] i.initial = .ok (bytes, status) i.final ∧
        status.code = .notFound)

variable {i : Invocation} {q : Submission}

/-- The registered callback can issue a successful reply only for a positive
service observation, and unknown-profile status only for that refusal. -/
private theorem handled {bytes : ByteArray} {status : _root_.Grpc.Status} (codec : q.Codec)
    (run : handle i.worker #[q.bytes] i.initial = .ok (bytes, status) i.final) :
    (status.code = .ok → ∃ a, i.applied q (.ok a) ∧ encodeReply q.request a (some q.operation) = bytes) ∧
    (status.code = .notFound → i.applied q (.error .unknownProfile)) := by
  change handleOne i.worker q.bytes i.initial = _ at run
  unfold handleOne at run
  simp only [codec.1] at run
  obtain ⟨result, u, seen, rest⟩ := eio_bind_ok run
  have eq := of_lift seen
  cases result with
  | error => obtain ⟨h1, _⟩ := eio_pure_ok rest; cases h1; constructor <;> intro h <;> cases h
  | ok outcome =>
    dsimp only at eq
    cases outcome with
    | error reason =>
      cases reason with
      | unknownProfile =>
        obtain ⟨h1, h2⟩ := eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        exact ⟨fun h => (by cases h), fun _ => by cases h2; exact eq⟩
      | _ =>
        obtain ⟨h1, _⟩ := eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        constructor <;> intro h <;> cases h
    | ok observed =>
      obtain ⟨h1, h2⟩ := eio_pure_ok rest
      cases h1; cases h2
      exact ⟨fun _ => ⟨observed, eq, rfl⟩, fun h => by cases h⟩

/-- Attribute an admission issued by the handler even if no caller heard it. -/
public theorem issued {bytes : ByteArray} (codec : q.Codec)
    (run : handle i.worker #[q.bytes] i.initial = .ok (bytes, .ok) i.final) :
    ∃ a, i.applied q (.ok a) := by
  obtain ⟨a, effect, _⟩ := (handled codec run).1 rfl
  exact ⟨a, effect⟩

/-- Attribution of a checked admission, a routed unknown-profile refusal,
or the unsuccessful physical call itself. Other errors remain unclassified. -/
public def Result (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : Token) :
    Except Error Admission → Prop
  | .ok a => Delivered i q endpoint s t → i.applied q (.ok a)
  | .error (.status status) => status.code = .notFound →
      Delivered i q endpoint s t → i.applied q (.error .unknownProfile)
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline q.bytes u = .error cause t
  | _ => True

/-- A transport error witnesses the attempted call without certifying any effect.
A matched checked response traces back to the service on the original input. -/
public theorem observed {result : Except Error Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Received endpoint (fun d => receive endpoint d q.bytes) 512
      (decodeReply q.request (some q.operation)) s t result ∧
    Result i q endpoint s t result := by
  unfold startAttributedOn at run
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact ⟨trivial, trivial⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact ⟨trivial, trivial⟩
  dsimp only at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact ⟨trivial, trivial⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := eio_pure_ok run; exact ⟨trivial, trivial⟩
  rename_i valid
  have codec := Submission.checked (q := q) valid
  obtain ⟨deadline, u, clock, rest⟩ := eio_bind_ok run
  obtain ⟨view, v, seen, last⟩ := eio_bind_ok rest
  cases view with
  | error cause =>
    obtain ⟨rfl, rfl⟩ := eio_pure_ok last
    exact ⟨trivial, deadline, u, clock, of_lift seen⟩
  | ok response =>
    obtain ⟨payload, w, body, reply⟩ := eio_bind_ok last
    cases payload with
    | error cause =>
      obtain ⟨rfl, rfl⟩ := eio_pure_ok reply
      exact ⟨⟨_, _, _, _, clock, of_lift seen, .inl ⟨cause, of_lift body, rfl⟩⟩, trivial⟩
    | ok result =>
      have checked := of_lift body
      have received := of_lift seen
      have classified := Hydra.Transport.Grpc.unaryResult_session checked
      dsimp only at reply
      split at reply
      case isFalse bad =>
        obtain ⟨rfl, rfl⟩ := eio_pure_ok reply
        have failed := classified.resolve_left (fun h => bad ((Hydra.Transport.Grpc.status_ok_iff _).mpr h.1))
        refine ⟨⟨_, _, _, _, _, clock, received, checked, rfl, failed.1, failed.2.1⟩, ?_⟩
        intro status paired
        obtain ⟨bytes, code, run, eq⟩ := (paired _ _ _ _ _ clock received checked).2 status
        exact (handled codec run).2 eq
      rename_i good
      have code := (Hydra.Transport.Grpc.status_ok_iff _).mp good
      have single := (classified.resolve_right (fun h => h.1 code)).2
      cases ok : decodeReply q.request (some q.operation) result.message <;>
        rw [ok] at reply <;> obtain ⟨rfl, rfl⟩ := eio_pure_ok reply
      · exact ⟨⟨_, _, _, _, clock, received, .inr ⟨_, checked, code, ok⟩⟩, trivial⟩
      refine ⟨⟨_, _, _, _, _, clock, received, checked, code, single, ok⟩, ?_⟩
      intro paired
      have run := (paired _ _ _ _ _ clock received checked).1 code
      obtain ⟨a, effect, eq⟩ := (handled codec run).1 rfl
      rw [← eq, codec.2] at ok
      cases ok
      exact effect

public theorem attributed {result : Except Error Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Result i q endpoint s t result :=
  (observed (i := i) run).2

end Hydra.Evaluator.Grpc.Start.Legacy

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Protocol
open Hydra.Evaluator.Profiles (Admission)
open Hydra.Evaluation.Prelaunch (Winner)
open Hydra.Protocol.AsyncEvaluationStart (transport Step Envelope)
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Full attributed request, including the binding absent from legacy reply bytes. -/
public def Submission.logical (q : Submission) : EvaluationStart.Request String ByteArray :=
  ⟨q.request.attempt, q.request.profile, some q.binding, some q.operation⟩

/-- The journal binds the configured bytes together with the registration token. -/
public def Submission.source (q : Submission) := Profiles.journalBinding q.binding (some q.operation)

/-- A checked legacy admission requires a nonempty precondition and a valid token
even before attributing the reply to a server invocation. -/
public theorem accepted_input {q : Submission} {endpoint : Endpoint} {s t : Token} {answer : Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok answer) t) :
    q.binding.isEmpty = false ∧ Profiles.validOperation q.operation := by
  unfold startAttributedOn at run
  split at run
  case isFalse => cases (eio_pure_ok run).1
  rename_i valid
  simpa using valid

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
variable {endpoint : Endpoint} {s t : Token} {a : Admission}

/-- Matched unknown-profile status identifies a refusal before any service
effect. This does not classify an unpaired status or an intermediate proxy. -/
public theorem refused {status : _root_.Grpc.Status}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (missing : status.code = .notFound) (paired : Delivered i q endpoint s t) :
    i.worker.profileBinding? q.request.profile = .ok none ∧ i.initial = i.final ∧
    ∀ initial, Exchange i q initial initial (.refused .unknownProfile) := by
  have refusal := (attributed (i := i) run) missing paired
  obtain ⟨absent, same⟩ := (Profiles.Service.attributed refusal).2 rfl
  refine ⟨absent, same, fun initial => EvaluationStart.exchange_trace _ _ _ _ ?_⟩
  unfold Invocation.heard
  exact ⟨by simp [Submission.logical, absent]; rfl, rfl⟩

/-- Project one applied Start to the logical exchange, independently of
the method used to deliver it. -/
public theorem Invocation.exchange (exactCall : i.applied q (.ok a)) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) := by
  have configured := (Profiles.Service.attributed exactCall).1 _ rfl
  have decision := faithful a exactCall
  refine ⟨exactCall, configured, ?_⟩
  suffices h : i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2
      q.logical (.accepted (admission a)) from ⟨h, EvaluationStart.exchange_trace _ _ _ _ h⟩
  have allowed : q.logical.permits q.binding := fun _ eq => Option.some.inj eq
  have selected : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
    rw [show q.logical.profile = q.request.profile from rfl, configured]
    rfl
  cases a <;> unfold Invocation.heard <;> refine ⟨_, selected, allowed, ?_⟩ <;>
    rcases prior with _ | ⟨original | ⟨original, terminal⟩⟩ <;>
    simp [Hydra.Evaluation.Prelaunch.begin, Profiles.Service.decision, Submission.view,
      Submission.logical] at decision ⊢
  all_goals first | rfl | exact decision.symm | split at decision <;> contradiction

/-- A checked positive reply identifies the exact service application and
configured binding. Its journal interpretation belongs to the provider. -/
public theorem accepted
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) := by
  exact Invocation.exchange ((attributed (i := i) run) paired) faithful

/-- The callback law for the selected managed owner suffices for the
journal interpretation. No law about unrelated requests is needed. -/
public theorem faithful_of_managed (managed : i.worker.managedAt q.request.profile)
    (owner : ∀ start, i.worker.Managed q.request.profile start →
      ∀ (profile : Profiles.Profile) exe result, profile.binding exe = q.binding →
        start q.request.attempt profile exe q.operation i.initial = .ok result i.final →
        (Hydra.Evaluation.Prelaunch.begin prior q.source).1 = result) :
    i.Faithful q prior := by
  intro a effect
  obtain ⟨start, selected⟩ := (Profiles.Service.managedAt_iff _ _).mp managed
  obtain ⟨_, _, profile, exe, same, ran⟩ := Profiles.Service.managed_admission selected effect
  exact owner start selected profile exe _ same ran

/-- This two-call explanation attributes the observed admission only to
the retry. The first physical call yields no caller observation. -/
public def retryObservation (i : Invocation) (q : Submission) (prior : Entry) :
    AsyncEvaluationStart.Observation String ByteArray :=
  fun call request reply => call = 1 ∧
    i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 request reply

/-- A retained decision precludes fresh admission on the exact retry.
The physical order and delivery of the calls remain external. -/
public theorem Invocation.retry {initial : Entry}
    (applied : i.applied q (.ok a)) (faithful : i.Faithful q prior)
    (kept : Hydra.Evaluation.Prelaunch.Extends
      (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior) :
    a = .existing ∧
    (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)]
      (.complete 1 .existing) := by
  have occupied : prior ≠ none := by
    rcases initial with _ | ⟨source | ⟨source, terminal⟩⟩
    · rw [kept (.producer q.source) rfl]; intro h; cases h
    · rw [kept (.producer source) rfl]; intro h; cases h
    · rw [kept (.stopped source terminal) rfl]; intro h; cases h
  obtain ⟨_, _, observed, _⟩ := Invocation.exchange applied faithful
  have replay : a = .existing := by
    cases a with
    | existing => rfl
    | admitted => exact (occupied ((Hydra.Evaluation.Prelaunch.begin_created_iff _ _).mp
        (faithful _ applied))).elim
  subst a
  refine ⟨rfl, .stepL Step.submit (.stepL (Step.cut 0)
    (.stepL (Step.retry 0) (.stepL (Step.confirm ?_ ⟨rfl, observed⟩) .refl)))⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A transport error, followed by an exact retry. If the first handler
actually succeeded and its journal entry survived, a matched second success
must be replay. The physical attribution of the hidden callback and the order
of the two attempts are external. -/
public theorem retry {old : Endpoint} {x y : Token} {cause : IO.Error} {bytes : ByteArray}
    {first : Invocation} {initial : Entry}
    (cut : startAttributedOn old q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker #[q.bytes] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends
      (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧
      receive old deadline q.bytes u = .error cause y) ∧
    (∃ hidden, first.applied q (.ok hidden) ∧
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision hidden) ∧
    a = .existing ∧
    (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)]
      (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨original, effect⟩ := issued codec hidden
  have decision := start original effect
  exact ⟨attributed (i := first) cut, ⟨original, effect, decision⟩,
    Invocation.retry ((attributed (i := i) run) paired) faithful kept⟩

end Hydra.Evaluator.Grpc.Start.Legacy

namespace Hydra.Evaluator.Grpc.Start.Authority

open Hydra.Protocol Hydra.Evaluator.JournalAuthority
open Profiles (Admission)
open Legacy (Invocation Submission Entry)
open hydra_evaluator_v1 (StartAtAuthorityReply)
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Immutable input shared by StartAtAuthority and Prelaunch. -/
public def identity (q : Submission) : Prelaunch.Request :=
  ⟨q.request.attempt, q.request.profile, q.binding, q.operation⟩

variable {id server : Id} {q : Submission} {i : Invocation} {bytes : ByteArray}
  {receipt : Receipt id Admission} {s t : Token} {endpoint : Endpoint}

/-- Before a qualified call can receive any response or encounter
transport failure, the exact encoded request has decoded locally. -/
public theorem submission_codec {result}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok result t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∨
      ∃ message, result = .error (.invalidRequest message) := by
  unfold startAtAuthorityOn at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact .inr ⟨_, rfl⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact .inr ⟨_, rfl⟩
  exact .inl (Legacy.of_some (by assumption))

/-- Every nonlocal response or transport failure passed the client validation shared with
Prelaunch, including the token width and the profile key in the binding. -/
public theorem submitted_input {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t)
    (sent : ∀ message, answer ≠ .error (.invalidRequest message)) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation := by
  unfold startAtAuthorityOn at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact absurd rfl (sent _)
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact absurd rfl (sent _)
  change ((if _ then _ else _) : IO (Except Error (Receipt id Admission))) s = _ at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact absurd rfl (sent _)
  split at run
  case h_1 => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact absurd rfl (sent _)
  rename_i valid
  have checked : (identity q).validate = .ok () := by
    cases eq : (identity q).validate with
    | ok => rfl
    | error cause => exact (valid cause eq).elim
  refine ⟨checked, ?_⟩
  unfold Prelaunch.Request.validate at checked
  split at checked
  · rename_i fields
    simp only [Bool.and_eq_true] at fields
    exact fields.1.2
  · contradiction

/-- A checked qualified admission passed the client validation shared with
Prelaunch, including the token width and the profile key in the binding. -/
public theorem accepted_input
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation :=
  submitted_input run (by intro _ h; cases h)

/-- Invert the actual registered callback. The request decoder assumption
concerns only this submission. The server identity is an output. -/
public theorem issued (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (ok : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, .ok) i.final) :
    server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes := by
  unfold handle handleMutation at ok
  change ((if _ then _ else _) : IO _) i.initial = _ at ok
  split at ok
  case isFalse => cases (Legacy.eio_pure_ok ok).1
  dsimp only at ok
  erw [codec] at ok
  dsimp only at ok
  split at ok
  case isFalse => cases (Legacy.eio_pure_ok ok).1
  split at ok
  case isFalse => cases (Legacy.eio_pure_ok ok).1
  rename_i same
  have eq : server = id := Subtype.ext (beq_iff_eq.mp same).symm
  subst server
  refine ⟨rfl, ?_⟩
  split at ok
  case h_2 => cases (Legacy.eio_pure_ok ok).1
  split at ok
  case isFalse => cases (Legacy.eio_pure_ok ok).1
  obtain ⟨res, _, seen, rest⟩ := Legacy.eio_bind_ok ok
  have effect := Legacy.of_lift seen
  cases res with
  | error => cases (Legacy.eio_pure_ok rest).1
  | ok outcome =>
    cases outcome with
    | error reason => cases reason <;> cases (Legacy.eio_pure_ok rest).1
    | ok observed =>
      obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest
      cases h1; cases h2
      exact ⟨observed, effect, rfl⟩

/-- An accepted receipt fixes the complete canonical response body. -/
public theorem decoded {request : Prelaunch.Request}
    (ok : decodeReply id request bytes = .ok receipt) :
    encodeReply id.val request receipt.value = bytes := by
  unfold decodeReply at ok
  cases d : StartAtAuthorityReply.decode bytes with
  | error => simp [d, Bind.bind, Except.bind] at ok
  | ok wire =>
    simp only [d, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    all_goals repeat' first | split at ok | cases ok
    all_goals try contradiction
    all_goals rw [(Wire.checked_value ok).2]; exact beq_iff_eq.mp (by assumption)

-- The canonical StartAtAuthority reply ends with field 9. The two
-- admission tags differ independently of the preceding echoed fields.
private def finalByte (x : _root_.Id ByteArray) := x.run.data.back?

private theorem last (answer : Admission) (name request) :
    (encodeReply name request answer).data.back? = some
      (match answer with | .admitted => 1 | .existing => 2) := by
  have one (x : ByteArray) : finalByte (pure (Proto.Wire.encodeUInt32 x 9 1)) = some 1 := by
    change (Proto.Wire.encodeUInt32 x 9 1).data.back? = _
    simp [Proto.Wire.encodeUInt32, Proto.Wire.encodeVarint, ByteArray.push]
  have two (x : ByteArray) : finalByte (pure (Proto.Wire.encodeUInt32 x 9 2)) = some 2 := by
    change (Proto.Wire.encodeUInt32 x 9 2).data.back? = _
    simp [Proto.Wire.encodeUInt32, Proto.Wire.encodeVarint, ByteArray.push]
  cases answer <;> unfold encodeReply StartAtAuthorityReply.encode <;> change finalByte _ = _
  all_goals simp [apply_ite finalByte, one, two]

private theorem unique {a b : Admission} {name request}
    (same : encodeReply name request a = encodeReply name request b) : a = b := by
  have eq := congrArg (fun b => b.data.back?) same
  simp only [last] at eq
  cases a <;> cases b <;> first | rfl | cases eq

/-- The exact request routed to this endpoint under the caller's deadline. -/
public def receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :=
  endpoint.responseBefore deadline "hydra.evaluator.v1.JobsetEvaluation" "StartAtAuthority"
    bytes (2 * maxAuthorityReplyBytes)

/-- Match the received body to the designated handler on this physical call.
This premise needs independent evidence even for a canonical response. -/
public def Delivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint)
    (s t : Token) : Prop :=
  ∀ deadline u response v result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    receive endpoint deadline (encode id (identity q)) u = .ok response v →
    Hydra.Transport.Grpc.unaryResult maxAuthorityReplyBytes response v = .ok result t →
    result.status.code = .ok →
    handle i.worker server #[encode id (identity q)] i.initial = .ok (result.message, .ok) i.final

/-- A status has no canonical echo. Match its code to the designated handler
on this physical call independently of successful body delivery. -/
public def StatusDelivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint)
    (s t : Token) : Prop :=
  ∀ deadline u response v result, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    receive endpoint deadline (encode id (identity q)) u = .ok response v →
    Hydra.Transport.Grpc.unaryResult maxAuthorityReplyBytes response v = .ok result t →
    result.status.code ≠ .ok →
    ∃ bytes status, handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final ∧
      status.code = result.status.code

/-- The authority check precedes profile lookup. Missing profiles and failed
binding computations both refuse before the service's journal action. -/
public theorem missing {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (run : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (absent : status.code = .notFound) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
    i.initial = i.final := by
  obtain ⟨worker, initial, final⟩ := i
  dsimp only at run ⊢
  unfold handle handleMutation at run
  change ((if _ then _ else _) : IO _) initial = _ at run
  split at run
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok run).1).2; cases absent
  dsimp only at run
  erw [codec] at run
  dsimp only at run
  split at run
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok run).1).2; cases absent
  split at run
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok run).1).2; cases absent
  rename_i same
  refine ⟨Subtype.ext (beq_iff_eq.mp same).symm, ?_⟩
  split at run
  case h_2 =>
    obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok run
    cases h1; cases h2
    refine ⟨?_, rfl⟩
    rename_i missing
    change (worker.profileBinding? (identity q).profile).toOption.join = none
    cases h : worker.profileBinding? (identity q).profile with
    | error => rfl
    | ok found => cases found with
      | none => rfl
      | some binding => exact (missing binding h).elim
  rename_i configured
  split at run
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok run).1).2; cases absent
  obtain ⟨res, _, seen, rest⟩ := Legacy.eio_bind_ok run
  have effect := Legacy.of_lift seen
  cases res with
  | error => obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest; cases h1; cases absent
  | ok outcome =>
    cases outcome with
    | ok => obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest; cases h1; cases absent
    | error reason =>
      cases reason with
      | unknownProfile =>
        obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        cases absent
        have unavailable := ((Profiles.Service.attributed effect).2 rfl).1
        change worker.profileBinding? (identity q).profile = .ok none at unavailable
        rw [configured] at unavailable
        cases unavailable
      | _ =>
        obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        cases absent

/-- Match admissions to the worker and expose the transport observation for
status replies and failed attempts. Neither alone establishes a service effect. -/
public def Result (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint)
    (s t : Token) : Except Error (Receipt id Admission) → Prop
  | .ok r => Delivered i server id q endpoint s t →
      server = id ∧ i.applied q (.ok r.value)
  | .error (.status status) => Legacy.Received endpoint
      (fun d => receive endpoint d (encode id (identity q)))
      maxAuthorityReplyBytes (decodeReply id (identity q)) s t (.error (.status status))
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline (encode id (identity q)) u = .error cause t
  | _ => True

/-- Invert the qualified client. No round-trip law for reply bytes is needed. -/
public theorem observed {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q)))
      maxAuthorityReplyBytes (decodeReply id (identity q)) s t answer ∧
    Result i server id q endpoint s t answer := by
  unfold startAtAuthorityOn at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact ⟨trivial, trivial⟩
  split at run
  case isFalse => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact ⟨trivial, trivial⟩
  rename_i checked
  have codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q) := Legacy.of_some checked
  change ((if _ then _ else _) : IO (Except Error (Receipt id Admission))) s = _ at run
  split at run
  case isTrue => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact ⟨trivial, trivial⟩
  split at run
  case h_1 => obtain ⟨rfl, _⟩ := Legacy.eio_pure_ok run; exact ⟨trivial, trivial⟩
  obtain ⟨deadline, u, clock, rest⟩ := Legacy.eio_bind_ok run
  obtain ⟨view, v, seen, last⟩ := Legacy.eio_bind_ok rest
  cases view with
  | error => obtain ⟨rfl, rfl⟩ := Legacy.eio_pure_ok last; exact ⟨trivial, _, _, clock, Legacy.of_lift seen⟩
  | ok response =>
    obtain ⟨reply, u, eq, last⟩ := Legacy.eio_bind_ok last
    obtain ⟨rfl, rfl⟩ := Legacy.eio_pure_ok eq
    obtain ⟨payload, w, body, reply⟩ := Legacy.eio_bind_ok last
    cases payload with
    | error cause =>
      obtain ⟨rfl, rfl⟩ := Legacy.eio_pure_ok reply
      exact ⟨⟨_, _, _, _, clock, Legacy.of_lift seen, .inl ⟨cause, Legacy.of_lift body, rfl⟩⟩, trivial⟩
    | ok result =>
      have checked := Legacy.of_lift body
      have received := Legacy.of_lift seen
      have classified := Hydra.Transport.Grpc.unaryResult_session checked
      dsimp only at reply
      split at reply
      case isFalse bad =>
        obtain ⟨rfl, rfl⟩ := Legacy.eio_pure_ok reply
        have failed := classified.resolve_left (fun h => bad ((Hydra.Transport.Grpc.status_ok_iff _).mpr h.1))
        apply and_self_iff.mpr
        exact ⟨_, _, _, _, _, clock, received, checked, rfl, failed.1, failed.2.1⟩
      rename_i good
      have code := (Hydra.Transport.Grpc.status_ok_iff _).mp good
      have single := (classified.resolve_right (fun h => h.1 code)).2
      cases ok : decodeReply id (identity q) result.message <;>
        simp only [identity] at ok <;>
        rw [ok] at reply <;> obtain ⟨rfl, rfl⟩ := Legacy.eio_pure_ok reply
      · exact ⟨⟨_, _, _, _, clock, received, .inr ⟨_, checked, code, ok⟩⟩, trivial⟩
      refine ⟨⟨_, _, _, _, _, clock, received, checked, code, single, ok⟩, ?_⟩
      intro paired
      have call := paired _ _ _ _ _ clock received checked code
      obtain ⟨same, answer, effect, encoded⟩ := issued codec call
      have eq := unique (encoded.trans (decoded ok).symm)
      exact ⟨same, eq ▸ effect⟩

public theorem attributed {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Result i server id q endpoint s t answer :=
  (observed (i := i) (server := server) run).2

variable {prior : Entry}

/-- A matched unknown-profile status projects to refusal at any prior journal
state. This identifies no usable binding, without implying the key is absent. -/
public theorem refused {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (absent : status.code = .notFound) (paired : StatusDelivered i server id q endpoint s t) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
    i.initial = i.final ∧ ∀ initial, Legacy.Exchange i q initial initial (.refused .unknownProfile) ∧
      (EvaluationStart.caller q.logical (i.heard q initial initial)).MTr .ready
        [.submit q.logical, .response (.refused .unknownProfile)] (.refused .unknownProfile) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨_, _, _, _, _, clock, response, checked, rfl, failedCode, _⟩ := attributed (i := i) (server := server) run
  obtain ⟨_, _, call, same⟩ := paired _ _ _ _ _ clock response checked failedCode
  obtain ⟨matched, unavailable, unchanged⟩ := missing codec call (same.trans absent)
  refine ⟨matched, unavailable, unchanged, fun initial => ?_⟩
  have heard : i.heard q initial initial q.logical (.refused .unknownProfile) := by
    unfold Invocation.heard
    exact ⟨by simp [Submission.logical, unavailable], rfl⟩
  exact ⟨EvaluationStart.exchange_trace _ _ _ _ heard,
    .stepL ⟨.request, rfl⟩ (.stepL ⟨.refused .unknownProfile heard, rfl⟩ .refl)⟩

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
      (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
        i.applied q (.error .bindingConflict)))) := by
  obtain ⟨worker, initial, final⟩ := i
  dsimp only at call ⊢
  unfold handle handleMutation at call
  change ((if _ then _ else _) : IO _) initial = _ at call
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases failed
  dsimp only at call
  erw [codec] at call
  dsimp only at call
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases failed
  split at call
  case isFalse =>
    rename_i wrong
    obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok call
    cases h1; cases h2
    exact .inl ⟨by rintro rfl; exact wrong (by simp), rfl⟩
  rename_i matched
  refine .inr ⟨Subtype.ext (beq_iff_eq.mp matched).symm, ?_⟩
  split at call
  case h_2 => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases failed
  rename_i actual configured
  split at call
  case isFalse =>
    rename_i different
    obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok call
    cases h1; cases h2
    exact .inl ⟨actual, configured, fun h => different (beq_iff_eq.mpr h), rfl⟩
  rename_i exactBinding
  have selected : worker.profileBinding? q.request.profile = .ok (some q.binding) := by
    rw [beq_iff_eq.mp exactBinding] at configured
    exact configured
  refine .inr ⟨selected, ?_⟩
  obtain ⟨res, _, seen, rest⟩ := Legacy.eio_bind_ok call
  have effect := Legacy.of_lift seen
  cases res with
  | error => obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest; cases h1; cases failed
  | ok outcome =>
    cases outcome with
    | ok => obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest; cases h1; cases failed
    | error reason =>
      cases reason with
      | bindingMismatch =>
        obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        cases failed
        exact (Profiles.Service.mismatch effect selected).elim
      | bindingConflict =>
        obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        cases failed
        exact h2 ▸ effect
      | _ =>
        obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest
        cases (Prod.mk.inj h1).2
        cases failed

/-- The protocol erases authority labels. Only a refusal from the selected
authority may be projected onto this caller and evaluator. -/
public def RefusalTrace (i : Invocation) (q : Submission) (entry : Entry) (reason : EvaluationStart.Refusal) :=
  Legacy.Exchange i q entry entry (.refused reason) ∧
    (EvaluationStart.caller q.logical (i.heard q entry entry)).MTr .ready
      [.submit q.logical, .response (.refused reason)] (.refused reason)

private theorem refusal_trace {reason : EvaluationStart.Refusal}
    (heard : i.heard q prior prior q.logical (.refused reason)) : RefusalTrace i q prior reason :=
  ⟨EvaluationStart.exchange_trace _ _ _ _ heard,
    .stepL ⟨.request, rfl⟩ (.stepL ⟨.refused reason heard, rfl⟩ .refl)⟩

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
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = .conflict →
        RefusalTrace i q initial .bindingConflict))) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨_, _, _, _, _, clock, response, checked, rfl, failedCode, _⟩ := attributed (i := i) (server := server) run
  obtain ⟨_, _, call, same⟩ := paired _ _ _ _ _ clock response checked failedCode
  rcases precondition codec call (same.trans failed) with wrong | ⟨matched, reason⟩
  · exact .inl wrong
  refine .inr ⟨matched, ?_⟩
  rcases reason with mismatch | conflict
  · obtain ⟨actual, configured, different, unchanged⟩ := mismatch
    refine .inl ⟨actual, configured, different, unchanged, fun initial => refusal_trace ?_⟩
    unfold Invocation.heard
    exact ⟨actual, by simp [Submission.logical, configured]; rfl,
      fun permits => different (permits _ rfl), rfl⟩
  · obtain ⟨selected, applied⟩ := conflict
    refine .inr ⟨selected, applied, fun initial decision => refusal_trace ?_⟩
    unfold Invocation.heard
    have permits : q.logical.permits q.binding := fun _ eq => Option.some.inj eq
    have configured : (i.worker.profileBinding? q.logical.profile).toOption.join = some q.binding := by
      rw [show q.logical.profile = q.request.profile from rfl, selected]
      rfl
    rcases initial with _ | ⟨original | ⟨original, terminal⟩⟩
    · cases decision
    all_goals
      refine ⟨q.binding, original, configured, permits, ?_, ?_, ?_⟩
      · simp [Submission.view, Submission.logical]
      · simp [Hydra.Evaluation.Prelaunch.begin] at decision
        exact Ne.symm decision
      · simp [Submission.view, Submission.logical]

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
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨_, _, _, _, _, clock, response, checked, rfl, failedCode, _⟩ := attributed (i := i) (server := server) run
  obtain ⟨_, _, call, linked⟩ := paired _ _ _ _ _ clock response checked failedCode
  have code := linked.trans failed
  obtain ⟨worker, initial, final⟩ := i
  dsimp only at call ⊢
  unfold handle handleMutation at call
  change ((if _ then _ else _) : IO _) initial = _ at call
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases code
  dsimp only at call
  erw [codec] at call
  dsimp only at call
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases code
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases code
  rename_i matched
  split at call
  case h_2 => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases code
  rename_i actual configured
  split at call
  case isFalse => cases (Prod.mk.inj (Legacy.eio_pure_ok call).1).2; cases code
  rename_i exactBinding
  rw [beq_iff_eq.mp exactBinding] at configured
  refine ⟨Subtype.ext (beq_iff_eq.mp matched).symm, configured, ?_⟩
  obtain ⟨res, _, seen, rest⟩ := Legacy.eio_bind_ok call
  have effect := Legacy.of_lift seen
  cases res with
  | error cause =>
    obtain ⟨h1, h2⟩ := Legacy.eio_pure_ok rest
    cases h1; cases h2
    obtain ⟨profile, exe, binding, _, error⟩ := Profiles.Service.managed_failure
      (request := q.request) (s := initial) (t := _) managed configured valid
    exact ⟨profile, exe, cause, binding, effect, error cause effect⟩
  | ok outcome =>
    cases outcome with
    | ok => obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest; cases h1; cases code
    | error reason => cases reason <;> (obtain ⟨h1, _⟩ := Legacy.eio_pure_ok rest; cases h1; cases code)

/-- A provider promise restricted to positive admissions holds vacuously
for a service conflict, even against an empty history where the protocol
cannot justify that refusal. -/
public theorem conflict_needs_history (applied : i.applied q (.error .bindingConflict)) :
    i.Faithful q none ∧ ¬ i.heard q none none q.logical (.refused .bindingConflict) := by
  refine ⟨fun a admitted => ?_, ?_⟩
  · unfold Invocation.applied at admitted applied
    rw [applied] at admitted
    cases admitted
  · simp [Invocation.heard, EvaluationStart.observesWith, Submission.logical, Submission.view]

/-- Project the checked admission at the selected journal. The logical
exchange retains the binding and operation but erases the authority. -/
public theorem accepted
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t)
    (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    server = id ∧ i.applied q (.ok receipt.value) ∧
    i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (Legacy.admission receipt.value)) ∧
    Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value)) := by
  obtain ⟨same, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨same, Invocation.exchange effect faithful⟩

/-- An earlier matched admission can justify a later conflict without
assuming the refusal decision. Preserve the actual winner at that attempt.
A change to the operation or profile binding rules out replay. -/
public theorem retained_conflict {old : Endpoint} {previous : Submission} {first : Invocation}
    {x y : Token} {initial : Entry} {entries : Journal.Attempt → Entry}
    {start : Profiles.ManagedStart} {status : _root_.Grpc.Status}
    (admission : startAtAuthorityOn old id previous.request previous.binding previous.operation x =
      .ok (.ok receipt) y)
    (delivered : Delivered first id id previous old x y)
    (faithful : first.Faithful previous initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends
      (Hydra.Evaluation.Prelaunch.begin initial previous.source).2 (entries previous.request.attempt))
    (attempt : previous.request.attempt = q.request.attempt)
    (different : previous.operation ≠ q.operation ∨ previous.binding ≠ q.binding)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (failed : status.code = .failedPrecondition) (paired : StatusDelivered i id id q endpoint s t)
    (selected : i.worker.profileBinding? q.request.profile = .ok (some q.binding))
    (managed : i.worker.Managed q.request.profile start) :
    let prior := entries q.request.attempt
    (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
      start q.request.attempt profile exe q.operation i.initial = .ok .conflict i.final) ∧
    Hydra.Evaluation.Prelaunch.begin prior q.source = (.conflict, prior) ∧
    RefusalTrace i q prior .bindingConflict := by
  have valid := (submitted_input run (by intro _ h; cases h)).2
  have distinct : previous.source ≠ q.source := by
    intro eq
    obtain ⟨binding, token⟩ := Profiles.journalBinding_attributed_eq (accepted_input admission).2 valid eq
    exact different.elim (· token) (· binding)
  have decision := faithful _ (accepted admission delivered faithful).2.1
  have conflict : Hydra.Evaluation.Prelaunch.begin (entries q.request.attempt) q.source =
      (.conflict, entries q.request.attempt) := by
    rw [← attempt]
    rcases initial with _ | ⟨original | ⟨original, marker⟩⟩
    · rw [kept _ rfl]
      simp [Hydra.Evaluation.Prelaunch.begin, Ne.symm distinct]
    all_goals
      rw [kept _ rfl]
      have same : previous.source = original := by
        by_contra h
        cases a : receipt.value <;> simp [a, Hydra.Evaluation.Prelaunch.begin,
          Profiles.Service.decision, h] at decision
      simp [Hydra.Evaluation.Prelaunch.begin, ← same, Ne.symm distinct]
  rcases failed_precondition run failed paired with wrong | ⟨_, mismatch | ⟨_, applied, trace⟩⟩
  · exact (wrong.1 rfl).elim
  · obtain ⟨_, binding, ne, _⟩ := mismatch
    exact (ne (Option.some.inj (Except.ok.inj (binding.symm.trans selected)))).elim
  · obtain ⟨profile, exe, binding, call, _⟩ := Profiles.Service.managed_failure
      (request := q.request) (s := i.initial) (t := i.final) managed selected valid
    exact ⟨⟨profile, exe, binding, call applied⟩, conflict, trace _ (congrArg Prod.fst conflict)⟩

open AsyncEvaluationStart (transport Envelope)

/-- A qualified retry can use a different endpoint. The successful hidden
handler and retention of its decision must be established separately from
the client's transport failure and the two matching authority labels. -/
public theorem retry {old : Endpoint} {x y : Token} {cause : IO.Error}
    {first : Invocation} {original : Id} {initial : Entry}
    (cut : startAtAuthorityOn old id q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker original #[encode id (identity q)] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends
      (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t)
    (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧
      receive old deadline (encode id (identity q)) u = .error cause y) ∧
    original = id ∧ server = id ∧
    (∃ a, first.applied q (.ok a) ∧
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision a) ∧
    receipt.value = .existing ∧
    (transport q.logical (Legacy.retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)]
      (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨oldId, a, applied, _⟩ := issued codec hidden
  obtain ⟨newId, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨attributed (i := first) (server := original) cut, oldId, newId,
    ⟨a, applied, start a applied⟩, Invocation.retry effect faithful kept⟩

end Hydra.Evaluator.Grpc.Start.Authority
