module

public import HydraSystemLaws.EvaluationRpc.Start.Observation.Core
public import HydraSystemLaws.EvaluationRpc.Start.Observation.Legacy
import all HydraSystemLaws.EvaluationRpc.Start.Observation.Core
import all HydraSystemLaws.EvaluationRpc.Start.Observation.Legacy
import all HydraEvaluationRpc.Grpc.Start
import all HydraEvaluationRpc.Grpc.Start.Client

/-! Authority-qualified `StartAtAuthority` transport observation laws,
specialized from `Observation.Core`. -/

namespace Hydra.Evaluator.Grpc.Start.Authority

open Hydra.Protocol Hydra.Evaluator.JournalAuthority
open Profiles (Admission)
open Legacy (Invocation Submission Entry)
open hydra_evaluator_v1 (StartAtAuthorityReply)
open Hydra.Evaluator.Grpc.Start.Core
open Hydra.WP Std.WP

/-- Immutable input shared by StartAtAuthority and Prelaunch. -/
public def identity (q : Submission) : Prelaunch.Request :=
  ⟨q.request.attempt, q.request.profile, q.binding, q.operation⟩

variable {id server : Id} {q : Submission} {i : Invocation} {bytes : ByteArray}
  {receipt : Receipt id Admission} {s t : World} {endpoint : Endpoint}

/-- Before a qualified call can receive any response or encounter
transport failure, the exact encoded request satisfies canonical decoding. -/
public theorem submission_codec {result}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok result t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∨
      ∃ message, result = .error (.invalidRequest message) := by
  apply Triple.of_ok run; unfold startAtAuthorityOn startModeOn startAtAuthorityImpl callMutation
  set_option experimental.vcgen true in vcgen
  all_goals first
    | (subst_vars; exact .inr ⟨_, rfl⟩)
    | (have hle : (encode id (Authority.identity q)).size ≤ Wire.maxAuthorityRequestBytes := Nat.le_of_not_lt ‹_›
       have hval : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl
         | error cause => dsimp only [identity] at *; simp_all [Authority.identity]
       exact .inl (decodeAuthorityRequest_encode_of_valid hval hle))

private theorem submitted_input {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t)
    (sent : ∀ message, answer ≠ .error (.invalidRequest message)) :
    (identity q).validate = .ok () ∧ Profiles.validOperation q.operation := by
  apply Triple.of_ok run; unfold startAtAuthorityOn startModeOn startAtAuthorityImpl callMutation
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals first
    | exact absurd rfl (sent _)
    | (have checked : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl | error cause => exact (‹∀ cause, identity.validate = .error cause → False› cause eq).elim
       first | exact checked
             | (unfold Prelaunch.Request.validate at checked; split at checked
                · rename_i f; simp only [Bool.and_eq_true] at f; exact f.1.2
                · contradiction))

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
    (good : status.code = .ok) :
    server = id ∧ ∃ a, i.applied q (.ok a) ∧ encodeReply id.val (identity q) a = bytes :=
  (handleOne_inv codec ok).1 good

/-- Invert the actual registered callback. -/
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

private theorem unique {a b : Admission} {name request}
    (same : encodeReply name request a = encodeReply name request b) : a = b := by
  have eq := congrArg (·.data.back?) same; simp only [last] at eq
  cases a <;> cases b <;> first | rfl | cases eq

/-- The exact request routed to this endpoint under the caller's deadline. -/
public def receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) :=
  endpoint.callCheckedBefore (mutationSpec Wire.authorityMethod) deadline bytes

/-- Match the received body to the designated handler on this physical call. -/
public def Delivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnary (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

/-- Match a non-OK status code to the designated handler on this physical call. -/
public def StatusDelivered (i : Invocation) (server id : Id) (q : Submission) (endpoint : Endpoint) (s t : World) : Prop :=
  ∀ deadline u, (liftM endpoint.deadline : IO Nat) s = .ok deadline u →
    Hydra.Transport.Grpc.PairedUnaryStatus (fun bytes => receive endpoint deadline bytes >>= IO.ofExcept)
      (handleOne i.worker server) (encode id (identity q)) u t i.initial i.final

private theorem missing {status : _root_.Grpc.Status}
    (codec : decodeRequest (encode id (identity q)) = .ok (id.val, identity q))
    (run : handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, status) i.final)
    (absent : status.code = .notFound) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧ i.initial = i.final := by
  rw [handle, Hydra.Transport.Grpc.oneRequest_singleton] at run; exact (handleOne_inv codec run).2.1 absent

/-- Match admissions to the worker and expose the transport observation for
status replies and failed attempts. -/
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
        Hydra.Transport.Grpc.receiveChecked (receive endpoint deadline (encode id (identity q)))
          (decodeReply id (identity q)) u = .ok answer t := by
  apply Triple.of_ok run; unfold startAtAuthorityOn startModeOn startAtAuthorityImpl callMutation receive
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | (have hle : (encode id (Authority.identity q)).size ≤ Wire.maxAuthorityRequestBytes := Nat.le_of_not_lt ‹_›
       have hval : (Authority.identity q).validate = .ok () := by
         cases eq : (Authority.identity q).validate with
         | ok => rfl
         | error cause => exact (‹∀ cause, identity.validate = Except.error cause → False› cause eq).elim
       exact .inr ⟨decodeAuthorityRequest_encode_of_valid hval hle, _, _, ‹_›, ‹_›⟩)

/-- Invert the qualified client. No round-trip law for reply bytes is needed. -/
public theorem observed {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Legacy.Received endpoint (fun d => receive endpoint d (encode id (identity q)))
      maxAuthorityReplyBytes (decodeReply id (identity q)) s t answer ∧
    Result i server id q endpoint s t answer := by
  rcases startAtAuthority_send run with ⟨_, rfl⟩ | ⟨codec, deadline, u, clock, rest⟩
  · exact ⟨trivial, trivial⟩
  have hclock : (liftM endpoint.deadline : IO Nat) s = .ok deadline u := BaseIO.toEIO_eq_ok.mpr clock
  simpa [Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using
    Core.receiveChecked_observed (call := fun d => receive endpoint d (encode id (identity q)))
      Legacy.endpoint_callCheckedBefore_framed hclock rest (R := Result i server id q endpoint s t)
      (onOk := by
        rintro r result rfl received code ok paired
        obtain ⟨_, call, good'⟩ := (paired _ _ hclock).handler_ok (Legacy.checked_call_ok received) code
        obtain ⟨same, _, effect, encoded⟩ := issued_of_ok codec call good'
        exact ⟨same, unique (encoded.trans (decoded ok).symm) ▸ effect⟩)
      (onStatus := by
        rintro status result rfl received rfl codeNe recv
        simpa [Result, Legacy.Received, mutationSpec, maxAuthorityReplyBytes] using recv)
      (onTransport := by rintro cause rfl err; exact ⟨_, _, hclock, err⟩)
      (onOther := by rintro msg (rfl | rfl) <;> trivial)

public theorem attributed {answer}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok answer t) :
    Result i server id q endpoint s t answer := (observed (i := i) (server := server) run).2

variable {prior : Entry}

private theorem refusal_call {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (paired : StatusDelivered i server id q endpoint s t) :
    decodeRequest (encode id (identity q)) = .ok (id.val, identity q) ∧
    ∃ bytes actual, handle i.worker server #[encode id (identity q)] i.initial = .ok (bytes, actual) i.final ∧
      actual.code = status.code := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨deadline, u, result, clock, response, _, rfl, failedCode⟩ :=
    attributed (i := i) (server := server) run
  obtain ⟨bytes, actual, call, same⟩ :=
    (paired deadline u clock).refusal (Legacy.checked_call_ok response) failedCode
  rw [← Hydra.Transport.Grpc.oneRequest_singleton (handleOne i.worker server), ← handle] at call
  exact ⟨codec, bytes, actual, call, same⟩

/-- Refusal trace projected onto the caller and evaluator. -/
public def RefusalTrace (i : Invocation) (q : Submission) (entry : Entry) (reason : EvaluationStart.Refusal) :=
  Legacy.Exchange i q entry entry (.refused reason) ∧
    (EvaluationStart.caller q.logical (i.heard q entry entry)).MTr .ready
      [.submit q.logical, .response (.refused reason)] (.refused reason)

private theorem refusal_trace {reason : EvaluationStart.Refusal}
    (heard : i.heard q prior prior q.logical (.refused reason)) : RefusalTrace i q prior reason :=
  ⟨EvaluationStart.exchange_trace _ _ _ _ heard, .stepL ⟨.request, rfl⟩ (.stepL ⟨.refused reason heard, rfl⟩ .refl)⟩

private theorem refused {status : _root_.Grpc.Status}
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t)
    (absent : status.code = .notFound) (paired : StatusDelivered i server id q endpoint s t) :
    server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
    i.initial = i.final ∧ ∀ initial, Legacy.Exchange i q initial initial (.refused .unknownProfile) ∧
      (EvaluationStart.caller q.logical (i.heard q initial initial)).MTr .ready
        [.submit q.logical, .response (.refused .unknownProfile)] (.refused .unknownProfile) := by
  obtain ⟨codec, _, _, call, same⟩ := refusal_call run paired
  obtain ⟨matched, unavailable, unchanged⟩ := missing codec call (same.trans absent)
  exact ⟨matched, unavailable, unchanged, fun _ => refusal_trace (Legacy.unknownProfile_heard unavailable)⟩

private theorem precondition {status : _root_.Grpc.Status}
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

/-- A correlated unavailable status identifies the qualified worker's IO error. -/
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
  obtain ⟨profile, exe, binding, _, error⟩ :=
    Profiles.Service.managed_failure (request := q.request) (s := i.initial) (t := i.final) managed configured valid
  exact ⟨same, configured, profile, exe, cause, binding, effect, error cause effect⟩

/-- Project the checked admission at the selected journal. -/
public theorem accepted
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
    server = id ∧ i.applied q (.ok receipt.value) ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
    i.heard q prior after q.logical (.accepted (Legacy.admission receipt.value)) ∧
    Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value)) := by
  obtain ⟨same, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨same, Invocation.exchange effect faithful⟩

open AsyncEvaluationStart (transport Envelope)

/-- Qualified retry across endpoints. -/
public theorem retry {old : Endpoint} {x y : World} {cause : IO.Error} {first : Invocation}
    {original : Id} {initial : Entry}
    (cut : startAtAuthorityOn old id q.request q.binding q.operation x = .ok (.error (.transport cause)) y)
    (hidden : handle first.worker original #[encode id (identity q)] first.initial = .ok (bytes, .ok) first.final)
    (start : first.Faithful q initial)
    (kept : Hydra.Evaluation.Prelaunch.Extends (Hydra.Evaluation.Prelaunch.begin initial q.source).2 prior)
    (run : startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t)
    (paired : Delivered i server id q endpoint s t) (faithful : i.Faithful q prior) :
    (∃ deadline u, (liftM old.deadline : IO Nat) x = .ok deadline u ∧
      receive old deadline (encode id (identity q)) u = .error cause y) ∧
    original = id ∧ server = id ∧
    (∃ a, first.applied q (.ok a) ∧ (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = Profiles.Service.decision a) ∧
    receipt.value = .existing ∧
    (transport q.logical (Legacy.retryObservation i q prior)).MTr .ready
      [.submit 0, .cut 0, .submit 1, .confirm (Envelope.forStart q.logical 1 .existing)] (.complete 1 .existing) := by
  have codec := (submission_codec run).resolve_right (by rintro ⟨_, h⟩; cases h)
  obtain ⟨oldId, a, applied, _⟩ := issued codec hidden
  obtain ⟨newId, effect⟩ := (attributed (i := i) (server := server) run) paired
  exact ⟨attributed (i := first) (server := original) cut, oldId, newId, ⟨a, applied, start a applied⟩,
    Invocation.retry effect faithful kept⟩

/-- Both winner kinds permit replay. -/
public def Retained (entries : Journal.Attempt → Entry) (request : Prelaunch.Request) : Prop :=
  entries request.attempt = some (.producer request.source) ∨
  ∃ outcome, entries request.attempt = some (.stopped request.source outcome)

/-- Unified transport refinement for `StartAtAuthority` against an immutable
managed `Profiles.Service`. -/
public theorem transport_refinement
    {id server : Id} {endpoint : Endpoint} {q : Submission} {i : Invocation}
    {prior : Entry} {start : Profiles.ManagedStart} {s t : World}
    (managed : i.worker.Managed q.request.profile start)
    (faithful : i.Faithful q prior) :
    (∀ receipt : Receipt id Profiles.Admission,
      startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t →
      Delivered i server id q endpoint s t →
      let after := (Hydra.Evaluation.Prelaunch.begin prior q.source).2
      server = id ∧ Profiles.validOperation q.operation ∧
      i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
      (∃ (profile : Profiles.Profile) (exe : String), profile.binding exe = q.binding ∧
        start q.request.attempt profile exe q.operation i.initial =
          .ok (Profiles.Service.decision receipt.value) i.final) ∧
      (receipt.value = .existing → prior ≠ none) ∧
      Legacy.Exchange i q prior after (.accepted (Legacy.admission receipt.value))) ∧
    (∀ status : _root_.Grpc.Status,
      startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.error (.status status)) t →
      StatusDelivered i server id q endpoint s t →
      (status.code = .failedPrecondition →
        (server ≠ id ∧ i.initial = i.final) ∨
        (server = id ∧ ((∃ actual, i.worker.profileBinding? q.request.profile = .ok (some actual) ∧
          actual ≠ q.binding ∧ i.initial = i.final ∧ ∀ initial, RefusalTrace i q initial .bindingMismatch) ∨
        (i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
          i.applied q (.error .bindingConflict) ∧ ∀ initial,
          (Hydra.Evaluation.Prelaunch.begin initial q.source).1 = .conflict →
            RefusalTrace i q initial .bindingConflict)))) ∧
      (status.code = .notFound →
        server = id ∧ (i.worker.profileBinding? q.request.profile).toOption.join = none ∧
        i.initial = i.final) ∧
      (status.code = .unavailable →
        server = id ∧ i.worker.profileBinding? q.request.profile = .ok (some q.binding) ∧
        ∃ (profile : Profiles.Profile) (exe : String) (cause : IO.Error),
          profile.binding exe = q.binding ∧
          i.worker.start q.request (some q.binding) (some q.operation) i.initial = .error cause i.final ∧
          start q.request.attempt profile exe q.operation i.initial = .error cause i.final)) := by
  refine ⟨?_, ?_⟩
  · intro receipt run paired
    obtain ⟨hserver, happ, hbind, _, hexch⟩ := accepted run paired faithful
    obtain ⟨hvalid, _, profile, exe, hprofBind, hcall⟩ := Profiles.Service.managed_admission managed happ
    refine ⟨hserver, hvalid, hbind, ⟨profile, exe, hprofBind, hcall⟩, ?_, hexch⟩
    intro hexist hnone
    have hdec := faithful receipt.value happ
    rw [hexist, hnone] at hdec
    cases hdec
  · intro status run paired
    refine ⟨fun hfp => failed_precondition run hfp paired,
      fun hnf => let ⟨hs, hu, hsame, _⟩ := refused run hnf paired; ⟨hs, hu, hsame⟩,
      fun hun => unavailable run hun paired managed⟩

end Hydra.Evaluator.Grpc.Start.Authority
