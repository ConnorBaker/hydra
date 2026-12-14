import HydraEvaluationShards.ParallelEvaluation.Grpc
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationLaws.Grpc.Start.Observation
import HydraEvaluationLaws.Remote.Poll

namespace Hydra.Controller.ParallelEvaluation

open Hydra.Evaluator Hydra.Evaluator.Grpc.Start.Legacy Hydra.Protocol
local notation "Token" => ST.Internal.Void IO.RealWorld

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
  obtain ⟨_, page, read, valid, rows, _⟩ := Remote.Poll.observed (by rfl) poll
  obtain ⟨_, other, seen, reply⟩ := Remote.Poll.response (by rfl) poll
  rw [read] at seen
  cases seen
  have source := input.profileBindingFrom_sound profile
  rw [operation] at source
  refine ⟨accepted.2.2.2, page, ?_, valid.sameAttempt.trans attempt, valid.sameSource.trans source, rows, reply⟩
  rw [← attempt]
  exact read

end Hydra.Controller.ParallelEvaluation
