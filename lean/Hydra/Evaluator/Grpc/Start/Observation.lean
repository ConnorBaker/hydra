import Hydra.Evaluator.Grpc.Start
import Hydra.EST
import Hydra.Evaluator.Profiles.Attribution
import Hydra.Denotation.Prelaunch
import Hydra.Evaluator.Profiles.ManagedObservation
import Hydra.Protocol.AsyncEvaluationStart

/-! A checked legacy Start traces back to the service under explicit transport
and codec premises. Logical begin and recovery require provider evidence. -/

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Evaluator.Profiles (Admission Request Service)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {s t : Token} {endpoint : Endpoint}

private theorem of_lift {α : Type} {x : IO α} {a : Except IO.Error α}
    (seen : (liftM x.toBaseIO : IO _) s = .ok a t) :
    x s = (match a with | .ok b => .ok b t | .error e => .error e t) := by
  change EST.Out.ok (x.toBaseIO s).val (x.toBaseIO s).state = _ at seen
  unfold EIO.toBaseIO at seen
  cases h : x s <;> rw [h] at seen <;> cases seen <;> rfl

/-- A single attributed submission, shared by both attempts when a caller retries. -/
structure Submission where
  /-- Attempt and configured profile name. -/
  request : Request
  /-- Profile precondition. The legacy reply does not echo it. -/
  binding : ByteArray
  /-- Registration token echoed by the reply. -/
  operation : ByteArray

/-- Serialized payload submitted by the attributed client. -/
def Submission.bytes (q : Submission) :=
  encode q.request (some q.binding) (some q.operation)

/-- The request and successful replies survive the protobuf round trip for this input. -/
def Submission.Codec (q : Submission) : Prop :=
  decodeRequest q.bytes = .ok (q.request, some q.binding, some q.operation) ∧
  ∀ a, decodeReply q.request (some q.operation) (encodeReply q.request a (some q.operation)) = .ok a

/-- One complete server invocation, associated externally with its corresponding caller. -/
structure Invocation where
  /-- The routed service. -/
  worker : Service
  /-- Service input token, independent of the client's tokens. -/
  initial : Token
  /-- Service output token. -/
  final : Token

/-- The actual service invocation for the submitted command. -/
def Invocation.applied (i : Invocation) (q : Submission) (result : Except Profiles.Refusal Admission) :=
  i.worker.start q.request (some q.binding) (some q.operation) i.initial = .ok result i.final

/-- The received payload or status came from the registered callback on this
exact request. Delivery and physical call identity must be established externally. -/
def Delivered (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : Token) : Prop :=
  ∀ deadline u response v, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    receive endpoint deadline q.bytes u = .ok response v →
    (∀ bytes, Hydra.Transport.Grpc.unaryBody "Start" 512 response v = .ok bytes t →
      handle i.worker #[q.bytes] i.initial = .ok (bytes, .ok) i.final) ∧
    ((_root_.Grpc.Client.statusFromHeaders response.headers response.trailers).code = .notFound →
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
  obtain ⟨result, u, seen, rest⟩ := Hydra.EST.bind_ok.mp run
  have eq := of_lift seen
  cases result with
  | error => cases rest; constructor <;> intro h <;> cases h
  | ok outcome =>
    cases outcome with
    | error reason =>
      cases reason <;> cases rest <;> constructor <;> intro h <;> cases h
      exact eq
    | ok observed =>
      cases rest
      exact ⟨fun _ => ⟨observed, eq, rfl⟩, fun h => by cases h⟩

/-- Attribute an admission issued by the handler even if no caller heard it. -/
theorem issued {bytes : ByteArray} (codec : q.Codec)
    (run : handle i.worker #[q.bytes] i.initial = .ok (bytes, .ok) i.final) :
    ∃ a, i.applied q (.ok a) := by
  obtain ⟨a, effect, _⟩ := (handled codec run).1 rfl
  exact ⟨a, effect⟩

/-- Attribution of a checked admission, a routed unknown-profile refusal,
or the unsuccessful physical call itself. Other errors remain unclassified. -/
def Result (i : Invocation) (q : Submission) (endpoint : Endpoint) (s t : Token) :
    Except Error Admission → Prop
  | .ok a => Delivered i q endpoint s t → q.Codec → i.applied q (.ok a)
  | .error (.status status) => status.code = .notFound →
      Delivered i q endpoint s t → q.Codec → i.applied q (.error .unknownProfile)
  | .error (.transport cause) => ∃ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      receive endpoint deadline q.bytes u = .error cause t
  | _ => True

/-- A transport error witnesses the attempted call without certifying any effect.
A matched checked response traces back to the service on the original input. -/
theorem attributed {result : Except Error Admission}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok result t) :
    Result i q endpoint s t result := by
  unfold startAttributedOn at run
  split at run
  case isFalse => cases run; trivial
  change ((if Profiles.validKey q.request.profile then _ else _) : IO (Except Error Admission)) s = _ at run
  split at run
  case isFalse => cases run; trivial
  dsimp only at run
  split at run
  case isTrue => cases run; trivial
  obtain ⟨deadline, u, clock, rest⟩ := Hydra.EST.bind_ok.mp run
  obtain ⟨view, v, seen, last⟩ := Hydra.EST.bind_ok.mp rest
  cases view with
  | error cause =>
    cases last
    exact ⟨deadline, u, clock, of_lift seen⟩
  | ok response =>
    dsimp only at last
    split at last
    case isFalse =>
      cases last
      intro status paired codec
      obtain ⟨bytes, code, run, eq⟩ := (paired _ _ _ _ clock (of_lift seen)).2 status
      exact (handled codec run).2 eq
    obtain ⟨payload, w, body, decoded⟩ := Hydra.EST.bind_ok.mp last
    cases payload with
    | error => cases decoded; trivial
    | ok bytes =>
      dsimp only at decoded
      cases ok : decodeReply q.request (some q.operation) bytes <;> rw [ok] at decoded <;> cases decoded
      · trivial
      intro paired codec
      have run := (paired _ _ _ _ clock (of_lift seen)).1 _ (of_lift body)
      obtain ⟨a, effect, eq⟩ := (handled codec run).1 rfl
      rw [← eq, codec.2] at ok
      cases ok
      exact effect
end Hydra.Evaluator.Grpc.Start.Legacy

namespace Hydra.Evaluator.Grpc.Start.Legacy

open Hydra.Protocol
open Hydra.Evaluator.Profiles (Admission)
open Hydra.Evaluation.Prelaunch (Winner)
open Hydra.Protocol.AsyncEvaluationStart (transport Step Envelope)
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Full attributed request, including the binding absent from legacy reply bytes. -/
def Submission.logical (q : Submission) : EvaluationStart.Request String ByteArray :=
  ⟨q.request.attempt, q.request.profile, some q.binding, some q.operation⟩

/-- The journal binds the configured bytes together with the registration token. -/
def Submission.source (q : Submission) := Profiles.journalBinding q.binding (some q.operation)

/-- The first decision at the requested attempt, if any. -/
abbrev Entry := Option (Winner ByteArray ByteArray)

/-- View of a single journal cell, including a prelaunch seal. -/
def Submission.view (q : Submission) (entry : Entry) (a : Journal.Attempt) : Option ByteArray :=
  if a = q.request.attempt then
    match entry with
    | none => none
    | some (.producer b) | some (.stopped b _) => some b
  else none

/-- A provider assumption about returned decisions on this one request. -/
def Invocation.Faithful (i : Invocation) (q : Submission) (prior : Entry) :=
  ∀ a, i.applied q (.ok a) →
    (Hydra.Evaluation.Prelaunch.begin prior q.source).1 = Profiles.Service.decision a

/-- Profile and journal observations at one application of Start. -/
def Invocation.heard (i : Invocation) (q : Submission) (before after : Entry) :=
  EvaluationStart.observesWith Profiles.journalBinding
    (fun name => (i.worker.profileBinding? name).toOption.join) (q.view before) (q.view after)

/-- Admission reported by the evaluator. -/
def admission : Admission → EvaluationStart.Admission
  | .existing => .existing
  | .admitted => .admitted

/-- Observable exchange between the projected caller and evaluator. -/
def Exchange (i : Invocation) (q : Submission) (before after : Entry) (answer : EvaluationStart.Reply) :=
  ∃ final : EvaluationStart.Configuration String ByteArray,
    (EvaluationStart.endpointLts (i.heard q before after)).MTr
      (EvaluationStart.initial q.logical (.request q.logical))
      [.com .caller .evaluator (.request q.logical), .com .evaluator .caller (.reply answer)] final ∧
    final.store .caller () = .reply answer ∧ ∀ role, final.net role = .nil

variable {i : Invocation} {q : Submission} {prior : Entry}
variable {endpoint : Endpoint} {s t : Token} {a : Admission}

/-- Matched unknown-profile status identifies a refusal before any service
effect. This does not classify an unpaired status or an intermediate proxy. -/
theorem refused {status : _root_.Grpc.Status}
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (missing : status.code = .notFound) (paired : Delivered i q endpoint s t) (codec : q.Codec) :
    i.worker.profileBinding? q.request.profile = .ok none ∧ i.initial = i.final ∧
    ∀ initial, Exchange i q initial initial (.refused .unknownProfile) := by
  have refusal := (attributed (i := i) run) missing paired codec
  obtain ⟨absent, same⟩ := (Profiles.Service.attributed refusal).2 rfl
  refine ⟨absent, same, fun initial => EvaluationStart.exchange_trace _ _ _ _ ?_⟩
  unfold Invocation.heard
  exact ⟨by simp [Submission.logical, absent]; rfl, rfl⟩

/-- A checked positive reply identifies the exact service application and
configured binding. Its journal interpretation belongs to the provider. -/
theorem accepted
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (codec : q.Codec) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    i.applied q (.ok a) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (admission a)) ∧
    Exchange i q prior after (.accepted (admission a)) := by
  have exactCall := (attributed (i := i) run) paired codec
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

/-- The callback law for the selected managed owner suffices for the
journal interpretation. No law about unrelated requests is needed. -/
theorem faithful_of_managed (managed : i.worker.managedAt q.request.profile)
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
def retryObservation (i : Invocation) (q : Submission) (prior : Entry) :
    AsyncEvaluationStart.Observation String ByteArray :=
  fun call request reply => call = 1 ∧
    i.heard q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 request reply

/-- A transport error, followed by an exact retry. If the first handler
actually succeeded and its journal entry survived, a matched second success
must be replay. The physical attribution of the hidden callback and the order
of the two attempts are external. -/
theorem retry {old : Endpoint} {x y : Token} {cause : IO.Error} {bytes : ByteArray}
    {first : Invocation} {initial : Entry}
    (cut : startAttributedOn old q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker #[q.bytes] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends
      (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAttributedOn endpoint q.request q.binding q.operation s = .ok (.ok a) t)
    (paired : Delivered i q endpoint s t) (codec : q.Codec) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧
      receive old deadline q.bytes u = .error cause y) ∧
    (∃ hidden, first.applied q (.ok hidden) ∧
      (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision hidden) ∧
    a = .existing ∧
    (transport q.logical (retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)]
      (.complete 1 .existing) := by
  obtain ⟨original, effect⟩ := issued codec hidden
  have decision := start original effect
  have occupied : prior ≠ none := by
    rcases initial with _ | ⟨source | ⟨source, terminal⟩⟩
    · rw [kept (.producer q.source) rfl]; intro h; cases h
    · rw [kept (.producer source) rfl]; intro h; cases h
    · rw [kept (.stopped source terminal) rfl]; intro h; cases h
  obtain ⟨applied, _, observed, _⟩ := accepted run paired codec faithful
  have replay : a = .existing := by
    cases a with
    | existing => rfl
    | admitted => exact (occupied ((Hydra.Evaluation.Prelaunch.begin_created_iff _ _).mp
        (faithful _ applied))).elim
  subst a
  refine ⟨attributed (i := first) cut, ⟨original, effect, decision⟩, rfl, .stepL Step.submit (.stepL (Step.cut 0)
    (.stepL (Step.retry 0) (.stepL (Step.confirm ?_ ⟨rfl, observed⟩) .refl)))⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end Hydra.Evaluator.Grpc.Start.Legacy
