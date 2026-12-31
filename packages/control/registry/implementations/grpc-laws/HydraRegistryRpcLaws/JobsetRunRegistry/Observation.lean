module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
public import Grpc.Health
public import HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import HydraSemantics.KeysetScan
import all Grpc.Health
import all Grpc.Server
import all HydraTransport.Grpc
public import HydraFoundationProof.WP

/-!
# Register invocations at a native listener

The deployment supplies the occurrences at the logical authority, including
the ones whose caller got no answer. Link the actual handler to the exact
registry operation at these IO boundaries. The backend must still justify
the serialization, fencing and replication in the promotion history.
-/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation

open Hydra.Protocol.JobsetRegistration
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry Admitted registerHandler)
open Hydra.WP

local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Receipt" => Registration ByteArray ByteArray

/-- The service table constructed by the native registry executable. -/
public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    (Grpc.register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) authority registry).methods[1]? =
      some ⟨"hydra.registry.v1.JobsetRunRegistry", "Register",
        .clientStream (Hydra.Transport.Grpc.oneRequest (registerHandler authority registry))⟩ := by rfl

/-- One invocation at a physical listener serving the given authority. The
input history is supplied independently of both the rows and any reply. -/
public structure Invocation where
  /-- Registry port backing this listener invocation. -/
  registry : ByteRegistry
  /-- Raw request bytes supplied to the handler. -/
  bytes : ByteArray
  /-- IO state at entry to the invocation. -/
  start : World

/-- An append must cite an admitted Register occurrence for this command.
A definitive port answer must accept the very same allocation. An IO error
does not constrain the attempt or by itself witness a commit. -/
public def Issued (authority : ByteArray) (calls : List Invocation) (cmd : Input)
    (attempt : Hydra.Evaluator.Journal.Attempt) : Prop :=
  ∃ i ∈ calls, Admitted authority i.bytes cmd.call.address.1 cmd.call.address.2
    cmd.call.submission cmd.candidate ∧
    ∀ answer finish, i.registry.ensure cmd.call.address.1 cmd.call.address.2
      cmd.call.submission cmd.candidate i.start = .ok answer finish →
      answer = .accepted ⟨cmd.call.submission, cmd.candidate, attempt⟩

variable {authority scope trigger submission candidate : ByteArray}

/-- A Register body addressed to one admission policy cannot be admitted
by a listener for a different policy on the same checked allocation.
This holds even when there is no reply from storage or transport. -/
public theorem admitted_policy {a : Allocation} {gateway listener bytes : ByteArray}
    (requested : Admitted (Assignment.mk a (some gateway)).binding bytes scope trigger submission candidate)
    (accepted : Admitted (Assignment.mk a (some listener)).binding bytes scope trigger submission candidate) :
    gateway = listener := by
  have same := Except.ok.inj (requested.2.2.symm.trans accepted.2.2)
  exact Assignment.policy_eq (Prod.mk.inj same).1

/-- The same port action accounts for the result before encoding and for
the server response, with the same IO boundaries. -/
public theorem invoked {i : Invocation} (request : Admitted authority i.bytes scope trigger submission candidate) :
    ∃ (answer : Except IO.Error Receipt) (finish : World),
      (i.registry.ensure scope trigger submission candidate).toBaseIO i.start = ⟨answer, finish⟩ ∧
      registerHandler authority i.registry i.bytes i.start =
        .ok (Grpc.response authority scope (.register trigger submission candidate) answer) finish := by
  rw [registerHandler, Grpc.handle_admitted request]; refine ⟨_, _, rfl, ?_⟩
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _)]; exact EIO.pure_eq _ _

/-- Extract the underlying `ensure` outcome and handler reply from an admitted invocation. -/
public theorem ensure_outcome {i : Invocation}
    (request : Admitted authority i.bytes scope trigger submission candidate) :
    ∃ (answer : Except IO.Error Receipt) (finish : World),
      (match answer with
       | .ok r => i.registry.ensure scope trigger submission candidate i.start = .ok r finish
       | .error e => i.registry.ensure scope trigger submission candidate i.start = .error e finish) ∧
      registerHandler authority i.registry i.bytes i.start =
        .ok (Grpc.response authority scope (.register trigger submission candidate) answer) finish := by
  obtain ⟨answer, finish, port, response⟩ := invoked (i := i) request; refine ⟨answer, finish, ?_, response⟩
  cases answer with
  | error => exact EIO.toBaseIO_eq_error.mp port
  | ok => exact EIO.toBaseIO_eq_ok.mp port

/-- An unavailable response from this admitted handler witnesses a failure
of the exact port action. The error does not decide whether it committed. -/
public theorem unavailable {i : Invocation} {finish : World} {bytes : ByteArray} {status : _root_.Grpc.Status}
    (request : Admitted authority i.bytes scope trigger submission candidate)
    (reply : registerHandler authority i.registry i.bytes i.start = .ok (bytes, status) finish) (failure : status.code = .unavailable) :
    ∃ e, i.registry.ensure scope trigger submission candidate i.start = .error e finish := by
  obtain ⟨answer, _, port, response⟩ := ensure_outcome (i := i) request; rw [response] at reply
  cases answer with
  | error e => cases reply; exact ⟨e, port⟩
  | ok r => simp only [Grpc.response] at reply; split at reply <;> cases reply <;> cases failure

/-- A history can select a committed answer even after a port error. In
that case, retain the error and its world rather than assuming success. -/
public theorem selected_outcome {i : Invocation} {expected : Receipt}
    (request : Admitted authority i.bytes scope trigger submission candidate)
    (compared : ∀ reply finish, i.registry.ensure scope trigger submission candidate i.start = .ok reply finish →
      reply = expected) :
    ∃ (answer : Except IO.Error Receipt) (finish : World),
      (i.registry.ensure scope trigger submission candidate).toBaseIO i.start = ⟨answer, finish⟩ ∧
      (answer = .ok expected ∨ ∃ e, answer = .error e) ∧
      registerHandler authority i.registry i.bytes i.start =
        .ok (Grpc.response authority scope (.register trigger submission candidate) answer) finish := by
  obtain ⟨answer, finish, port, response⟩ := invoked (i := i) request
  refine ⟨answer, finish, port, ?_, response⟩
  cases answer with
  | error err => exact .inr ⟨err, rfl⟩
  | ok r => exact .inl (congrArg Except.ok (compared r finish (EIO.toBaseIO_eq_ok.mp port)))

/-- Every row served by such a promotion history comes from an admitted
Register invocation for the original binding, even beyond the watermark.
The backend must justify any append after an IO error, the prior timing of
each cited occurrence and the use of distinct occurrences for distinct commits. -/
public theorem origin {calls : List Invocation} (cut : Promotion.Cut (Issued authority calls) scope) {run : Run ByteArray ByteArray}
    (member : (trigger, run) ∈ cut.rows) :
    ∃ i ∈ calls, Admitted authority i.bytes scope trigger run.request run.binding ∧
      ∃ (answer : Except IO.Error Receipt) (finish : World),
        (i.registry.ensure scope trigger run.request run.binding).toBaseIO i.start = ⟨answer, finish⟩ ∧
        (answer = .ok (.accepted run) ∨ ∃ e, answer = .error e) ∧
        registerHandler authority i.registry i.bytes i.start =
          .ok (Grpc.response authority scope (.register trigger run.request run.binding) answer) finish := by
  obtain ⟨i, hi, admitted, valid⟩ := cut.origin member
  exact ⟨i, hi, admitted, selected_outcome (i := i) admitted valid⟩

/-- A definitive result from this port action agrees with the backend's
linearization at the supplied registry. The IO error case makes no claim
about the commit. -/
public def Corresponds (registry : ByteRegistry) (start : World)
    (state : Service.State (ByteArray × ByteArray) ByteArray ByteArray Hydra.Evaluator.Journal.Attempt)
    (cmd : Input) : Prop :=
  ∀ answer finish,
    registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate start =
      .ok answer finish → (Service.perform state cmd).1 = answer

/-- Once the append is protected, a confirmed port result on a replacement
serving the represented writer state can only replay the original run.
The native response encodes that run or reports a size refusal. -/
public theorem replayed {calls : List Invocation} {before epoch} {run : Run ByteArray ByteArray}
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
      .ok (Grpc.response authority scope (.register trigger run.request candidate) (.ok (.replayed run))) finish := by
  have performed := (Promotion.protected_replay commit cuts steps replacement active candidate).2.2.2.1
  have eq : answer = .replayed run :=
    (adapter answer finish confirmed).symm.trans (congrArg Prod.fst performed)
  subst answer
  obtain ⟨result, last, port, response⟩ := ensure_outcome (i := i) request
  cases result with
  | error e => rw [port] at confirmed; cases confirmed
  | ok r => rw [port] at confirmed; cases confirmed; exact ⟨rfl, response⟩

open Hydra.Protocol.JobsetRegistryRead
open Hydra.Semantics

/-- Both observations preserve uniqueness. Inventory can permute the
registrations and paging can select only a sublist of the snapshot. -/
public theorem snapshot_distinct (view : Snapshot ByteArray ByteArray ByteArray ByteArray)
    (scope : ByteArray) (after : UInt64) (limit : Nat) :
    Grpc.distinct (observe view (.inventory scope)) = true ∧
      Grpc.distinct (observe view (.page scope after limit)) = true := by
  have triggers : ((view.rows scope).map Prod.fst).Nodup := List.pairwise_map.mpr (view.unique scope)
  have invocations : ((view.rows scope).map (·.2.attempt.invocation)).Nodup :=
    List.pairwise_map.mpr ((view.ordered scope).imp fun h eq => (Nat.ne_of_lt h) (congrArg UInt64.toNat eq))
  refine ⟨(Grpc.distinct_iff _).mpr ⟨triggers.perm ((view.complete scope).symm.map _), invocations.perm ((view.complete scope).symm.map _)⟩, ?_⟩
  rw [Grpc.distinct_iff]; simp only [observe, KeysetScan.page, KeysetScan.pending, List.toList_toArray]
  have sub := (List.take_sublist limit ((view.rows scope).filter fun row => decide (after.toNat < invocation row))).trans (List.filter_sublist ..)
  exact ⟨triggers.sublist (sub.map _), invocations.sublist (sub.map _)⟩

/-- One successful Register transfer. The handler's raw bytes need only
be admitted; its final IO world is independent of the caller's. -/
@[expose] public def RegisterExchange (authority : ByteArray) (cmd : Input) (i : Invocation)
    (endpoint : IO Grpc.Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver) (s t : World) : Prop :=
  ∃ finish, Grpc.Exchange authority cmd.call.address.1 (.register cmd.call.address.2 cmd.call.submission cmd.candidate)
    i.registry endpoint resolve i.start finish s t i.bytes

variable {i : Invocation} {endpoint : IO Grpc.Endpoint}
  {resolve : Hydra.Transport.Grpc.AddressResolver} {s t : World}

/-- With a paired transfer and codec agreement, a confirmed client receipt
is the exact answer of the listener's port, even before identifying a
serial cut for the backend. -/
public theorem RegisterExchange.provider {cmd : Input} {answer : Receipt}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (got : (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok answer t) :
    ∃ finish, i.registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate i.start = .ok answer finish := by
  obtain ⟨finish, paired⟩ := exchange
  exact ⟨finish, paired.provider got⟩

/-- For every registration outcome, the native client returns the
registration prescribed at the handler's linearization point. The two
world tokens here belong to the client, independently of listener IO. -/
public theorem RegisterExchange.client {cmd : Input} {state}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (adapter : Corresponds i.registry i.start state cmd) :
    (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok (Service.perform state cmd).1 t := by
  obtain ⟨_, paired⟩ := exchange
  have valid : Grpc.Valid (.register cmd.call.address.2 cmd.call.submission cmd.candidate) (Service.perform state cmd).1 := by
    simp only [Service.perform, Authority.perform]
    split
    · split
      · assumption
      · trivial
    · cases state.allocate state.history cmd.call <;> simp [Grpc.Valid]
  obtain ⟨reply, act, got⟩ := paired.client fun value h => (adapter value _ h) ▸ valid
  rw [adapter reply _ act]; exact got

open Hydra.Protocol.JobsetRegistration.AllocationHistory

/-- A fresh client receipt fixes the stored run at the extended cut,
including its submission and first binding. -/
public theorem RegisterExchange.accepted {a : Allocation} {log : List Input} {cmd : Input} {run : Run ByteArray ByteArray}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (adapter : Corresponds i.registry i.start (registry a (recover a log)) cmd)
    (returned : (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok (.accepted run) t) :
    (recover a (log ++ [cmd])).history cmd.call.address = some run ∧ run.request = cmd.call.submission ∧ run.binding = cmd.candidate := by
  have answer : (AllocationHistory.register a (recover a log) cmd).1 = .accepted run := (EST.Out.ok.inj ((exchange.client adapter).symm.trans returned)).1
  rw [show recover a (log ++ [cmd]) = (AllocationHistory.register a (recover a log) cmd).2 by simp [recover, List.foldl_append]]
  generalize recover a log = s at answer ⊢; simp [AllocationHistory.register, Service.perform, Authority.perform, registry] at answer ⊢
  split at answer <;> split at answer <;> simp_all; subst run; simp

/-- Across replacement, retrying a protected run on the same allocation
recovers its invocation and binding even with a new candidate. -/
public theorem RegisterExchange.protected_retry {a : Allocation} {log : List Input}
    {before after : Hydra.AuthorityPromotion.State Input} {epoch : Nat} {view : List Input} {run : Run ByteArray ByteArray}
    (stored : (recover a log).history (scope, trigger) = some run) (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after) (served : after.CanServe epoch view)
    (exchange : RegisterExchange authority ⟨⟨(scope, trigger), run.request⟩, candidate⟩ i endpoint resolve s t)
    (adapter : Corresponds i.registry i.start (registry a (recover a after.writer.observation)) ⟨⟨(scope, trigger), run.request⟩, candidate⟩) :
    run.attempt.invocation.toNat ∈ Set.Icc a.first a.last ∧ (recover a view).history (scope, trigger) = some run ∧
    (Grpc.client authority endpoint resolve).ensure scope trigger run.request candidate s = .ok (.replayed run) t := by
  obtain ⟨visible, replay⟩ := AllocationHistory.protected_retry stored protectedCalls steps served candidate
  exact ⟨in_assignment stored, visible, (exchange.client adapter).trans (congrArg (fun pair => EST.Out.ok pair.1 t) replay)⟩

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
