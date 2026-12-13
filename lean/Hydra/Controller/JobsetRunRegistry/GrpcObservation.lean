import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Protocol.JobsetRegistration.Promotion
import Hydra.Protocol.JobsetRegistryRead.Projection
import Grpc.Health

/-!
# Register invocations at a native listener

The deployment supplies the occurrences at the logical authority, including
the ones whose caller got no answer. Link the actual handler to the exact
registry operation at these IO boundaries. The backend must still justify
the serialization, fencing and replication in the promotion history.
-/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation

open Hydra.Protocol.JobsetRegistration
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry Admitted registerHandler registrationResponse)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Receipt" => Registration ByteArray ByteArray

/-- The service table constructed by the native registry executable. -/
theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    (Grpc.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) authority registry).methods[1]? =
      some ⟨"hydra.registry.v1.JobsetRunRegistry", "Register",
        .clientStream (Hydra.Transport.Grpc.oneRequest (registerHandler authority registry))⟩ := by rfl

/-- One invocation at a physical listener serving the given authority. The
input history is supplied independently of both the rows and any reply. -/
structure Invocation where
  registry : ByteRegistry
  bytes : ByteArray
  start : Token

/-- An append must cite an admitted Register occurrence for this command.
A definitive port answer must accept the very same allocation. An IO error
does not constrain the attempt or by itself witness a commit. -/
def Issued (authority : ByteArray) (calls : List Invocation) (cmd : Input)
    (attempt : Hydra.Evaluator.Journal.Attempt) : Prop :=
  ∃ i ∈ calls, Admitted authority i.bytes cmd.call.address.1 cmd.call.address.2
    cmd.call.submission cmd.candidate ∧
    ∀ answer finish, i.registry.ensure cmd.call.address.1 cmd.call.address.2
      cmd.call.submission cmd.candidate i.start = .ok answer finish →
      answer = .accepted ⟨cmd.call.submission, cmd.candidate, attempt⟩

variable {authority scope trigger submission candidate : ByteArray}

/-- A conflict, exhaustion, replay or a different accepted attempt cannot
justify an append when this is the only supplied invocation. -/
theorem incompatible {i : Invocation} {cmd : Input} {attempt answer finish}
    (returned : i.registry.ensure cmd.call.address.1 cmd.call.address.2
      cmd.call.submission cmd.candidate i.start = .ok answer finish)
    (mismatch : answer ≠ .accepted ⟨cmd.call.submission, cmd.candidate, attempt⟩) :
    ¬Issued authority [i] cmd attempt := by
  rintro ⟨j, mem, _, valid⟩
  obtain rfl := List.mem_singleton.mp mem
  exact mismatch (valid answer finish returned)

/-- The same port action accounts for the result before encoding and for
the server response, with the same IO boundaries. -/
theorem invoked {i : Invocation} (request : Admitted authority i.bytes scope trigger submission candidate) :
    ∃ (answer : Except IO.Error Receipt) (finish : Token),
      (i.registry.ensure scope trigger submission candidate).toBaseIO i.start = ⟨answer, finish⟩ ∧
      registerHandler authority i.registry i.bytes i.start =
        .ok (registrationResponse authority scope trigger answer) finish := by
  rw [Grpc.registerHandler_eq _ _ _ _ _ _ _ request]
  exact ⟨_, _, rfl, rfl⟩

/-- An unavailable response from this admitted handler witnesses a failure
of the exact port action. The error does not decide whether it committed. -/
theorem unavailable {i : Invocation} {finish : Token} {bytes : ByteArray} {status : _root_.Grpc.Status}
    (request : Admitted authority i.bytes scope trigger submission candidate)
    (reply : registerHandler authority i.registry i.bytes i.start = .ok (bytes, status) finish)
    (failure : status.code = .unavailable) :
    ∃ e, i.registry.ensure scope trigger submission candidate i.start = .error e finish := by
  obtain ⟨answer, last, port, response⟩ := invoked (i := i) request
  unfold EIO.toBaseIO at port
  cases action : i.registry.ensure scope trigger submission candidate i.start with
  | error e t =>
    rw [action] at port
    cases port
    rw [response] at reply
    cases reply
    exact ⟨e, rfl⟩
  | ok r t =>
    rw [action] at port
    cases port
    rw [response] at reply
    simp only [registrationResponse] at reply
    split at reply <;> cases reply <;> cases failure

/-- Every row served by such a promotion history comes from an admitted
Register invocation for the original binding, even beyond the watermark.
The backend must justify any append after an IO error, the prior timing of
each cited occurrence and the use of distinct occurrences for distinct commits. -/
theorem origin {calls : List Invocation}
    (cut : Promotion.Cut (Issued authority calls) scope) {run : Run ByteArray ByteArray}
    (member : (trigger, run) ∈ cut.rows) :
    ∃ i ∈ calls, Admitted authority i.bytes scope trigger run.request run.binding ∧
      ∃ (answer : Except IO.Error Receipt) (finish : Token),
        (i.registry.ensure scope trigger run.request run.binding).toBaseIO i.start = ⟨answer, finish⟩ ∧
        (answer = .ok (.accepted run) ∨ ∃ e, answer = .error e) ∧
        registerHandler authority i.registry i.bytes i.start =
          .ok (registrationResponse authority scope trigger answer) finish := by
  obtain ⟨i, hi, admitted, valid⟩ := cut.origin member
  obtain ⟨answer, finish, port, response⟩ := invoked (i := i) admitted
  refine ⟨i, hi, admitted, answer, finish, port, ?_, response⟩
  unfold EIO.toBaseIO at port
  cases action : i.registry.ensure scope trigger run.request run.binding i.start with
  | error e t =>
    rw [action] at port
    cases port
    exact .inr ⟨e, rfl⟩
  | ok r t =>
    rw [action] at port
    cases port
    exact .inl (congrArg Except.ok (valid r finish action))

/-- A definitive result from this port action agrees with the backend's
linearization at the supplied registry. The IO error case makes no claim
about the commit. -/
def Corresponds (registry : ByteRegistry) (start : Token)
    (state : Service.State (ByteArray × ByteArray) ByteArray ByteArray Hydra.Evaluator.Journal.Attempt)
    (cmd : Input) : Prop :=
  ∀ answer finish,
    registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate start =
      .ok answer finish → (Service.perform state cmd).1 = answer

/-- Once the append is protected, a confirmed port result on a replacement
serving the represented writer state can only replay the original run.
The native response encodes that run or reports a size refusal. -/
theorem replayed {calls : List Invocation} {before epoch} {run : Run ByteArray ByteArray}
    (commit : Promotion.Commit (Issued authority calls) scope before epoch (trigger, run))
    (cuts : ∀ sc, Promotion.Cut (Issued authority calls) sc)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope)
      commit.protectedState (cuts scope).active)
    (replacement : Service.State (ByteArray × ByteArray) ByteArray ByteArray Hydra.Evaluator.Journal.Attempt)
    (active : Promotion.Represents replacement scope (cuts scope).active.writer.observation)
    (i : Invocation) (request : Admitted authority i.bytes scope trigger run.request candidate)
    (adapter : Corresponds i.registry i.start replacement ⟨⟨(scope, trigger), run.request⟩, candidate⟩)
    {answer finish} (confirmed : i.registry.ensure scope trigger run.request candidate i.start =
      .ok answer finish) :
    answer = .replayed run ∧ registerHandler authority i.registry i.bytes i.start =
      .ok (registrationResponse authority scope trigger (.ok (.replayed run))) finish := by
  have performed := (Promotion.protected_replay commit cuts steps replacement active candidate).2.2.2.1
  have eq : answer = .replayed run :=
    (adapter answer finish confirmed).symm.trans (congrArg Prod.fst performed)
  subst answer
  obtain ⟨result, last, port, response⟩ := invoked (i := i) request
  unfold EIO.toBaseIO at port
  rw [confirmed] at port
  cases port
  exact ⟨rfl, response⟩

open Hydra.Protocol.JobsetRegistryRead

/-- Both observations preserve uniqueness. Inventory can permute the
registrations and paging can select only a sublist of the snapshot. -/
theorem snapshot_distinct (view : Snapshot ByteArray ByteArray ByteArray ByteArray)
    (scope : ByteArray) (after : UInt64) (limit : Nat) :
    Grpc.distinct (observe view (.inventory scope)) = true ∧
      Grpc.distinct (observe view (.page scope after limit)) = true := by
  have triggers : ((view.rows scope).map Prod.fst).Nodup :=
    List.pairwise_map.mpr (view.unique scope)
  have invocations : ((view.rows scope).map (·.2.attempt.invocation)).Nodup := by
    apply List.pairwise_map.mpr
    exact (view.ordered scope).imp fun h eq => (Nat.ne_of_lt h) (congrArg UInt64.toNat eq)
  constructor
  · exact (Grpc.distinct_iff _).mpr
      ⟨triggers.perm ((view.complete scope).symm.map _), invocations.perm ((view.complete scope).symm.map _)⟩
  · rw [Grpc.distinct_iff]
    simp only [observe, Recovery.page, Recovery.pending, List.toList_toArray]
    have sub := (List.take_sublist (min limit maxPageSize)
      ((view.rows scope).filter fun row => decide (after.toNat < invocation row))).trans
      (List.filter_sublist ..)
    exact ⟨triggers.sublist (sub.map _), invocations.sublist (sub.map _)⟩

/-- For any proposed snapshot, projection holds exactly when the body
received by this native page call decodes to its prescribed rows.
The original query supplies the cursor and the uncapped limit. -/
theorem page_projection {endpoint : IO Grpc.Endpoint} {resolve : Hydra.Transport.Grpc.AddressResolver}
    {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : Token} (returned : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    ∃ body, Grpc.PageBody authority endpoint resolve scope after limit s body ∧
      ∀ (view : Snapshot ByteArray ByteArray ByteArray ByteArray) old,
        let q := Hydra.Protocol.JobsetRegistryRead.Command.page scope after limit
        Hydra.Protocol.AuthorityCall.Projected (Accepts view) q old
          [.request q, .response ⟨q, rows⟩] ↔
            Grpc.ObservedRows authority scope body (observe view q) := by
  obtain ⟨_, _, body, consumed, decoded⟩ := Grpc.client_page returned
  refine ⟨body, consumed, ?_⟩
  intro view old q
  rw [Hydra.Protocol.AuthorityCall.projected_iff, decoded]
  simp [accepted_iff]

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
