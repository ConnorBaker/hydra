module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
public import HydraRegistryLaws.Protocol.JobsetRegistryRead.Projection
public import Grpc.Health
public import HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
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
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry Admitted registerHandler registrationResponse)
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

/-- A conflict, exhaustion, replay or a different accepted attempt cannot
justify an append when this is the only supplied invocation. -/
public theorem incompatible {i : Invocation} {cmd : Input} {attempt answer finish}
    (returned : i.registry.ensure cmd.call.address.1 cmd.call.address.2
      cmd.call.submission cmd.candidate i.start = .ok answer finish)
    (mismatch : answer ≠ .accepted ⟨cmd.call.submission, cmd.candidate, attempt⟩) :
    ¬Issued authority [i] cmd attempt := by
  rintro ⟨j, mem, _, valid⟩
  obtain rfl := List.mem_singleton.mp mem
  exact mismatch (valid answer finish returned)

/-- The same port action accounts for the result before encoding and for
the server response, with the same IO boundaries. -/
public theorem invoked {i : Invocation} (request : Admitted authority i.bytes scope trigger submission candidate) :
    ∃ (answer : Except IO.Error Receipt) (finish : World),
      (i.registry.ensure scope trigger submission candidate).toBaseIO i.start = ⟨answer, finish⟩ ∧
      registerHandler authority i.registry i.bytes i.start = .ok (registrationResponse authority scope trigger answer) finish := by
  rw [Grpc.registerHandler_eq _ _ _ _ _ _ _ request]; refine ⟨_, _, rfl, ?_⟩
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq]
  cases i.registry.ensure scope trigger submission candidate i.start <;> exact EIO.pure_eq _ _

/-- Extract the underlying `ensure` outcome and handler reply from an admitted invocation. -/
public theorem ensure_outcome {i : Invocation}
    (request : Admitted authority i.bytes scope trigger submission candidate) :
    ∃ (answer : Except IO.Error Receipt) (finish : World),
      (match answer with
       | .ok r => i.registry.ensure scope trigger submission candidate i.start = .ok r finish
       | .error e => i.registry.ensure scope trigger submission candidate i.start = .error e finish) ∧
      registerHandler authority i.registry i.bytes i.start = .ok (registrationResponse authority scope trigger answer) finish := by
  obtain ⟨answer, finish, port, response⟩ := invoked (i := i) request; refine ⟨answer, finish, ?_, response⟩
  cases action : i.registry.ensure scope trigger submission candidate i.start with
  | error e t => rw [EIO.toBaseIO_eq_error.mpr action] at port; cases port; rfl
  | ok r t => rw [EIO.toBaseIO_eq_ok.mpr action] at port; cases port; rfl

/-- An unavailable response from this admitted handler witnesses a failure
of the exact port action. The error does not decide whether it committed. -/
public theorem unavailable {i : Invocation} {finish : World} {bytes : ByteArray} {status : _root_.Grpc.Status}
    (request : Admitted authority i.bytes scope trigger submission candidate)
    (reply : registerHandler authority i.registry i.bytes i.start = .ok (bytes, status) finish) (failure : status.code = .unavailable) :
    ∃ e, i.registry.ensure scope trigger submission candidate i.start = .error e finish := by
  obtain ⟨answer, _, port, response⟩ := ensure_outcome (i := i) request; rw [response] at reply
  cases answer with
  | error e => cases reply; exact ⟨e, port⟩
  | ok r => simp only [registrationResponse] at reply; split at reply <;> cases reply <;> cases failure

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
        registerHandler authority i.registry i.bytes i.start = .ok (registrationResponse authority scope trigger answer) finish := by
  obtain ⟨i, hi, admitted, valid⟩ := cut.origin member; obtain ⟨answer, finish, port, response⟩ := invoked (i := i) admitted
  refine ⟨i, hi, admitted, answer, finish, port, ?_, response⟩
  cases action : i.registry.ensure scope trigger run.request run.binding i.start with
  | error e t => rw [EIO.toBaseIO_eq_error.mpr action] at port; cases port; exact .inr ⟨e, rfl⟩
  | ok r t => rw [EIO.toBaseIO_eq_ok.mpr action] at port; cases port; exact .inl (congrArg Except.ok (valid r finish action))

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
      .ok (registrationResponse authority scope trigger (.ok (.replayed run))) finish := by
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
  have triggers : ((view.rows scope).map Prod.fst).Nodup :=
    List.pairwise_map.mpr (view.unique scope)
  have invocations : ((view.rows scope).map (·.2.attempt.invocation)).Nodup := by
    apply List.pairwise_map.mpr
    exact (view.ordered scope).imp fun h eq => (Nat.ne_of_lt h) (congrArg UInt64.toNat eq)
  constructor
  · exact (Grpc.distinct_iff _).mpr
      ⟨triggers.perm ((view.complete scope).symm.map _), invocations.perm ((view.complete scope).symm.map _)⟩
  · rw [Grpc.distinct_iff]
    simp only [observe, KeysetScan.page, KeysetScan.pending, List.toList_toArray]
    have sub := (List.take_sublist limit
      ((view.rows scope).filter fun row => decide (after.toNat < invocation row))).trans
      (List.filter_sublist ..)
    exact ⟨triggers.sublist (sub.map _), invocations.sublist (sub.map _)⟩

/-- The caller retains the original query, even when the v1 listener
receives a smaller row limit. Only the response uses that effective width. -/
public def AcceptsNative (view : Snapshot ByteArray ByteArray ByteArray ByteArray)
    (query : Command ByteArray ByteArray)
    (response : Σ q : Command ByteArray ByteArray, Reply ByteArray ByteArray q) : Prop :=
  match query with
  | .page scope after limit =>
    response = ⟨.page scope after limit, observe view (.page scope after (min limit Grpc.maxPageSize))⟩
  | _ => Accepts view query response

/-- Every width supported by this route keeps the exact generic page contract. -/
public theorem page_fits (view : Snapshot ByteArray ByteArray ByteArray ByteArray)
    (scope : ByteArray) (after : UInt64) {limit : Nat} (fits : limit ≤ Grpc.maxPageSize) :
    AcceptsNative view (.page scope after limit) = Accepts view (.page scope after limit) := by
  funext response
  exact congrArg (fun n => response = ⟨.page scope after limit, observe view (.page scope after n)⟩)
    (Nat.min_eq_left fits)

public theorem projected_page (view : Snapshot ByteArray ByteArray ByteArray ByteArray)
    (scope : ByteArray) (after : UInt64) (limit : Nat) old (rows : Array (ByteArray × Run ByteArray ByteArray)) :
    let q := Command.page (Trigger := ByteArray) scope after limit
    Hydra.Protocol.AuthorityCall.Projected (AcceptsNative view) q old
      [.request q, .response ⟨q, rows⟩] ↔
        rows = observe view (.page scope after (min limit Grpc.maxPageSize)) := by
  intro q
  rw [Hydra.Protocol.AuthorityCall.projected_iff]
  constructor
  · rintro ⟨reply, trace⟩
    obtain ⟨same, accepted⟩ := Hydra.Protocol.RequestReply.accepted_trace trace
    cases same
    exact eq_of_heq (Sigma.mk.inj accepted).2
  · rintro rfl
    exact ⟨_, Hydra.Protocol.RequestReply.response_trace rfl⟩

/-- For any proposed snapshot, projection holds exactly when the body
received by this native page call decodes to its prescribed rows.
The original query supplies the cursor and the uncapped limit. -/
public theorem page_projection {endpoint : IO Grpc.Endpoint} {resolve : Hydra.Transport.Grpc.AddressResolver}
    {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : World} (returned : (Grpc.client authority endpoint resolve).page scope after limit s = .ok rows t) :
    ∃ body, Grpc.PageBody authority endpoint resolve scope after limit s body ∧
      ∀ (view : Snapshot ByteArray ByteArray ByteArray ByteArray) old,
        let q := Hydra.Protocol.JobsetRegistryRead.Command.page scope after limit
        Hydra.Protocol.AuthorityCall.Projected (AcceptsNative view) q old
          [.request q, .response ⟨q, rows⟩] ↔
            Grpc.ObservedRows authority scope body (observe view (.page scope after (min limit Grpc.maxPageSize))) := by
  obtain ⟨_, _, body, consumed, decoded⟩ := Grpc.client_page returned
  refine ⟨body, consumed, ?_⟩
  intro view old
  exact (projected_page ..).trans (decoded _).symm

/-- One successful Register transfer. The caller consumed the exact
body sent for this admitted request. Only the actual successful encoding
at this port must decode faithfully. The client result is not assumed. -/
public structure RegisterExchange (authority : ByteArray) (cmd : Input) (i : Invocation)
    (endpoint : IO Grpc.Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver) (s t : World) : Prop where
  /-- The handler accepts the invocation bytes as this exact registration command. -/
  admitted : Admitted authority i.bytes cmd.call.address.1 cmd.call.address.2
    cmd.call.submission cmd.candidate
  /-- The handler and caller share one successful reply body. Decoding must
  recover the answer produced at this invocation. -/
  transferred : ∃ body finish,
    registerHandler authority i.registry i.bytes i.start = .ok (body, .ok) finish ∧
    Grpc.RegisterBody authority endpoint resolve cmd.call.address.1 cmd.call.address.2
      cmd.call.submission cmd.candidate body s t ∧
    ∀ answer, i.registry.ensure cmd.call.address.1 cmd.call.address.2
        cmd.call.submission cmd.candidate i.start = .ok answer finish →
      Grpc.encodeRegistration authority cmd.call.address.1 cmd.call.address.2 answer = .ok body →
      Grpc.DecodesRegistration authority cmd.call.address.1 cmd.call.address.2 body answer

variable {i : Invocation} {endpoint : IO Grpc.Endpoint}
  {resolve : Hydra.Transport.Grpc.AddressResolver} {s t : World}

private theorem RegisterExchange.receipt {cmd : Input}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t) :
    ∃ reply finish body,
      i.registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate i.start = .ok reply finish ∧
      Grpc.RegisterBody authority endpoint resolve cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate body s t ∧
      Grpc.DecodesRegistration authority cmd.call.address.1 cmd.call.address.2 body reply := by
  obtain ⟨body, finish, sent, received, codec⟩ := exchange.transferred
  obtain ⟨answer, _, port, response⟩ := ensure_outcome (i := i) exchange.admitted; rw [response] at sent
  cases answer with
  | error => cases sent
  | ok reply => simp only [registrationResponse] at sent; split at sent <;> cases sent; exact ⟨reply, _, _, port, received, codec reply port ‹_›⟩

/-- With a paired transfer and codec agreement, a confirmed client receipt
is the exact answer of the listener's port, even before identifying a
serial cut for the backend. -/
public theorem RegisterExchange.provider {cmd : Input} {answer : Receipt}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (got : (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok answer t) :
    ∃ finish, i.registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate i.start = .ok answer finish := by
  obtain ⟨_, finish, _, port, received, decoded⟩ := exchange.receipt; rw [Grpc.registration_of_client received decoded got]; exact ⟨finish, port⟩

/-- A replay cannot supply the original append witness, even if the client
offered exactly the original candidate. Nor can the same invocation be
attributed to a different command. -/
public theorem RegisterExchange.replay_not_issued {cmd : Input} {run : Run ByteArray ByteArray}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (got : (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok (.replayed run) t)
    (other : Input) (attempt : Hydra.Evaluator.Journal.Attempt) : ¬Issued authority [i] other attempt := by
  obtain ⟨finish, port⟩ := exchange.provider got; rintro ⟨j, mem, admitted, valid⟩; obtain rfl := List.mem_singleton.mp mem
  obtain ⟨scope, trigger, submission, candidate⟩ := exchange.admitted.unique admitted; rw [scope, trigger, submission, candidate] at port; cases valid _ finish port

/-- For every registration outcome, the native client returns the
registration prescribed at the handler's linearization point. The two
world tokens here belong to the client, independently of listener IO. -/
public theorem RegisterExchange.client {cmd : Input} {state}
    (exchange : RegisterExchange authority cmd i endpoint resolve s t)
    (adapter : Corresponds i.registry i.start state cmd) :
    (Grpc.client authority endpoint resolve).ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate s = .ok (Service.perform state cmd).1 t := by
  obtain ⟨reply, _, _, result, received, decoded⟩ := exchange.receipt; rw [← adapter reply _ result] at decoded
  generalize h : (Service.perform state cmd).1 = answer at decoded ⊢; apply Grpc.client_registration received decoded
  simp [Service.perform, Authority.perform] at h
  split at h; · split at h <;> subst answer <;> simp_all
  · cases fresh : state.allocate state.history cmd.call <;> simp [fresh] at h <;> subst answer <;> simp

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

/-- Shared read-method exchange pairing an admitted callback invocation with the
client's received body and faithful decoding of the provider's answer. -/
public structure ReadExchange {α : Type} (authority scope : ByteArray) (method : Grpc.Method)
    (command : Grpc.Command) (reqBytes : ByteArray) (portAct : IO α)
    (f : α → Array (ByteArray × Run ByteArray ByteArray))
    (registry : ByteRegistry) (clientBody : ByteArray → Prop) (u v : World) : Prop where
  /-- The encoded request is admitted on this method, authority, scope, and command. -/
  admitted : Grpc.AdmittedCommand authority reqBytes scope method command
  /-- The callback and client receive share one body with faithful reply decoding. -/
  transferred : ∃ body,
    Grpc.methodCallback authority registry method #[reqBytes] u = .ok (body, .ok) v ∧
    clientBody body ∧
    ∀ answer, portAct u = .ok answer v →
      Grpc.encodeReply authority scope Grpc.Result.observed (f answer) = .ok body →
      Grpc.ObservedRows authority scope body (f answer)

/-- Extract the provider result, received body, and decoded observation from a `ReadExchange`. -/
public theorem ReadExchange.read {α : Type} {authority scope : ByteArray} {method : Grpc.Method}
    {command : Grpc.Command} {reqBytes : ByteArray} {portAct : IO α}
    {f : α → Array (ByteArray × Run ByteArray ByteArray)}
    {registry : ByteRegistry} {clientBody : ByteArray → Prop} {u v : World}
    (heq : Grpc.execute registry scope command = (do return (.observed, f (← portAct))))
    (exchange : ReadExchange authority scope method command reqBytes portAct f registry clientBody u v) :
    ∃ result body, portAct u = .ok result v ∧ clientBody body ∧
      Grpc.ObservedRows authority scope body (f result) := by
  obtain ⟨body, sent, received, codec⟩ := exchange.transferred
  obtain ⟨result, port, encoded⟩ := Grpc.callback_read_ok exchange.admitted heq sent
  exact ⟨result, body, port, received, codec result port encoded⟩

/-- Recover the exact single-row provider answer on `single (call ...)`. -/
public theorem ReadExchange.single_client {α : Type} {authority scope : ByteArray} {method : Grpc.Method}
    {command : Grpc.Command} {reqBytes : ByteArray} {portAct : IO α}
    {g : α → Array (ByteArray × Run ByteArray ByteArray)}
    {f : α → Option (ByteArray × Run ByteArray ByteArray)}
    {registry : ByteRegistry} {endpoint : IO Grpc.Endpoint} {resolve : Hydra.Transport.Grpc.AddressResolver} {u v s t : World}
    (heq : Grpc.execute registry scope command = (do return (.observed, g (← portAct))))
    (hg : ∀ x, g x = (f x).toArray)
    (exchange : ReadExchange authority scope method command reqBytes portAct g registry (fun body => Grpc.receive authority endpoint resolve scope command s = .ok body t) u v) :
    ∃ result, portAct u = .ok result v ∧ Grpc.single (Grpc.call authority endpoint resolve scope command) s = .ok (f result) t := by
  obtain ⟨result, _, port, received, decoded⟩ := exchange.read heq
  rw [hg] at decoded; exact ⟨result, port, Grpc.single_of_receive received decoded⟩

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
