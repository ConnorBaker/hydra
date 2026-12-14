import HydraEvaluationShards.ParallelEvaluation.Grpc
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationLaws.Grpc.Start.Observation
import HydraEvaluationLaws.Remote.Poll

namespace Hydra.Controller.ParallelEvaluation

open Hydra.Evaluator Hydra.Evaluator.Grpc.Start.Legacy Hydra.Protocol
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem first_page (input : Input) {geometry : ShardPlanner.Geometry}
    (chunk : Fin geometry.count) (origin : Attribution) (q : Submission)
    (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt)
    (profile : input.profileBindingFrom origin.binding = some q.binding)
    (reader : Journal.Reader ByteArray ByteArray ByteArray)
    {u v : Token} {limit : Nat} {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome} :
    let initial : Cursor := Remote.Cursor.initial origin.attempt origin.binding
    Remote.poll (readerFor input chunk origin reader) initial limit u = .ok (.ok progress) v →
    ∃ page, (readerFor input chunk origin reader).readPage q.request.attempt 0 limit u =
        .ok (.page page) v ∧
      page.attempt = q.request.attempt ∧ page.source = q.source ∧ progress.reports = page.reports ∧
      ∃ reply : EvaluationPages.Message Row (.awaiting (Remote.Poll.position initial) limit)
          (Remote.Poll.phase progress.cursor), reply.response = some (.page page) := by
  intro initial poll
  obtain ⟨_, page, read, valid, rows, _⟩ := Remote.Poll.observed (by rfl) poll
  obtain ⟨_, other, seen, reply⟩ := Remote.Poll.response (by rfl) poll
  rw [read] at seen
  cases seen
  have source := input.profileBindingFrom_sound profile
  rw [operation] at source
  refine ⟨page, ?_, valid.sameAttempt.trans attempt, valid.sameSource.trans source, rows, reply⟩
  rw [← attempt]
  exact read

/-- An attributed Start on the ordinary route and a successful initial poll
agree on the attempt and the operation-bound journal source. The typed reply
carries exactly the rows made available for scope checking, even while open.
The observations need not be adjacent. Pairing Start with the worker and
establishing the journal's history are separate transport and provider duties. -/
theorem Calls.attributed_first_page (input : Input) {geometry : ShardPlanner.Geometry}
    (chunk : Fin geometry.count) (origin : Attribution) (q : Submission)
    (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt)
    (profile : input.profileBindingFrom origin.binding = some q.binding)
    (endpoint : Grpc.Endpoint) (claimant : UInt64)
    (ordinary : origin.authority.startsWith JournalAuthority.marker = false)
    {i : Invocation} {prior : Entry} {a : Profiles.Admission} {s t u v : Token}
    {limit : Nat} {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome}
    (paired : Delivered i q endpoint s t) (codec : q.Codec) (faithful : i.Faithful q prior) :
    let calls := Calls.attributed (.grpc origin.authority claimant endpoint) q.operation
    let initial : Cursor := Remote.Cursor.initial origin.attempt origin.binding
    calls.openJournal q.request q.binding s = .ok (.ok (.admission a)) t →
    Remote.poll (readerFor input chunk origin calls.reader) initial limit u = .ok (.ok progress) v →
    Exchange i q prior (Hydra.Evaluation.Prelaunch.begin prior q.source).2 (.accepted (admission a)) ∧
      ∃ page, (readerFor input chunk origin (Grpc.reader endpoint)).readPage q.request.attempt 0 limit u =
          .ok (.page page) v ∧
        page.attempt = q.request.attempt ∧ page.source = q.source ∧ progress.reports = page.reports ∧
        ∃ reply : EvaluationPages.Message Row (.awaiting (Remote.Poll.position initial) limit)
            (Remote.Poll.phase progress.cursor), reply.response = some (.page page) := by
  intro calls initial start poll
  simp only [calls, RemoteEvaluationWork.Endpoint.grpc, ordinary, Bool.false_eq_true, ↓reduceIte] at start poll
  obtain ⟨reply, _, sent, returned⟩ := EST.bind_ok.mp start
  cases reply <;> cases returned
  have accepted := Grpc.Start.Legacy.accepted sent paired codec faithful
  exact ⟨accepted.2.2.2, first_page input chunk origin q operation attempt profile (Grpc.reader endpoint) poll⟩

open Grpc.Start
open Hydra.Evaluation.Prelaunch (begin)

/-- What a matched protected Start establishes about the selected handler.
This includes the actual qualified call before the shard adapter forgets
the receipt index. The provider supplies the begin rule for that invocation. -/
structure ProtectedAdmission (id : JournalAuthority.Id) (endpoint : Grpc.Endpoint)
    (q : Submission) (i : Invocation) (prior : Entry) (a : Profiles.Admission) (s t : Token) : Prop where
  received : ∃ receipt : JournalAuthority.Receipt id Profiles.Admission,
    Grpc.Start.startAtAuthorityOn endpoint id q.request q.binding q.operation s = .ok (.ok receipt) t ∧
    receipt.value = a
  validated : (Authority.identity q).validate = .ok ()
  applied : i.applied q (.ok a)
  decision : (begin prior q.source).1 = Profiles.Service.decision a
  exchange : Exchange i q prior (begin prior q.source).2 (.accepted (admission a))

variable {id server : JournalAuthority.Id} {endpoint : Grpc.Endpoint}
    {q : Submission} {i : Invocation} {prior : Entry} {a : Profiles.Admission} {s t : Token}

/-- Invert the actual protected shard opening. A successful reply went
through StartAtAuthority, with no legacy or read-only success branch. -/
theorem Calls.protected_admission (claimant : UInt64)
    (paired : Authority.Delivered i server id q endpoint s t)
    (codec : Authority.decodeRequest (Authority.encode id (Authority.identity q)) =
      .ok (id.val, Authority.identity q))
    (faithful : i.Faithful q prior)
    (start : (Calls.attributed (.grpcProtected id claimant endpoint) q.operation).openJournal
      q.request q.binding s = .ok (.ok (.admission a)) t) :
    server = id ∧ ProtectedAdmission id endpoint q i prior a s t := by
  obtain ⟨reply, _, sent, returned⟩ := EST.bind_ok.mp start
  cases reply <;> cases returned
  obtain ⟨result, _, call, done⟩ := EST.bind_ok.mp sent
  cases result with
  | error => cases done
  | ok receipt =>
    cases done
    have valid := Authority.accepted_input (q := q) (endpoint := endpoint) (id := id) call
    obtain ⟨same, effect, _, _, exchange⟩ := Authority.accepted call paired codec faithful
    exact ⟨same, ⟨receipt, call, rfl⟩, valid.1, effect, faithful _ effect, exchange⟩

/-- An existing journal may be the prelaunch winner. Neither answer
certifies that a producer is running. -/
theorem ProtectedAdmission.classify (accepted : ProtectedAdmission id endpoint q i prior a s t) :
    (a = .admitted ↔ prior = none) ∧
    (a = .existing ↔ prior = some (.producer q.source) ∨ ∃ outcome, prior = some (.stopped q.source outcome)) := by
  have decision := accepted.decision
  cases a <;> rcases prior with _ | ⟨original | ⟨original, outcome⟩⟩ <;>
    simp [begin, Profiles.Service.decision] at decision ⊢
  all_goals first | exact decision.symm | split at decision <;> contradiction

/-- Given retention of the first decision, another accepted request
for the same attempt must be an exact replay, even on another listener.
Both submissions agree on every field. -/
theorem ProtectedAdmission.replay {other : Grpc.Endpoint} {later : Submission}
    {j : Invocation} {u v : Token}
    (first : ProtectedAdmission id endpoint q i prior .admitted s t)
    (next : ProtectedAdmission id other later j (begin prior q.source).2 a u v)
    (attempt : q.request.attempt = later.request.attempt) :
    a = .existing ∧ q = later := by
  have empty := first.classify.1.mp rfl
  subst prior
  have decision := next.decision
  cases a <;> simp [begin, Profiles.Service.decision] at decision
  · split at decision <;> contradiction
  have same := Prelaunch.Request.eq_of_source first.validated next.validated attempt decision.symm
  rcases q with ⟨⟨_, _⟩, _, _⟩
  rcases later with ⟨⟨_, _⟩, _, _⟩
  simp [Authority.identity, Prelaunch.Request.mk.injEq] at same
  simp [same]

/-- On the protected shard route, both the Start receipt and the typed
page reader use the retained authority. The first poll reports the exact
operation source and physical rows for scope checking. Delivery, the begin
decision and history continuity have separate evidence. -/
theorem Calls.protected_first_page (input : Input) {geometry : ShardPlanner.Geometry}
    (chunk : Fin geometry.count) (origin : Attribution)
    (operation : input.operation = some q.operation)
    (attempt : origin.attempt = q.request.attempt)
    (profile : input.profileBindingFrom origin.binding = some q.binding)
    (authority : origin.authority = id.val) (claimant : UInt64)
    {u v : Token} {limit : Nat} {progress : Remote.Progress ByteArray Row IetsJournal.TerminalOutcome}
    (paired : Authority.Delivered i server id q endpoint s t)
    (codec : Authority.decodeRequest (Authority.encode id (Authority.identity q)) =
      .ok (id.val, Authority.identity q))
    (faithful : i.Faithful q prior) :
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
  intro calls initial start poll
  obtain ⟨rfl, accepted⟩ := Calls.protected_admission claimant paired codec faithful start
  exact ⟨authority.symm, accepted, first_page input chunk origin q operation attempt profile
    (Grpc.readerAtAuthority endpoint _).reader poll⟩

end Hydra.Controller.ParallelEvaluation
