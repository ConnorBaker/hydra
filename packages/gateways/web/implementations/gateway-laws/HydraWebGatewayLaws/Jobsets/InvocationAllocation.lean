module

public import HydraWeb.Jobsets.Sharded
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraAdmission.EvaluationEnrollment.Selection
import all HydraEvaluation.ShardAuthority.Replacement
import all HydraEvaluationApi.JournalAuthority
import all HydraWeb.Jobsets.Sharded
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraWebGatewayLaws.Jobsets.ReadObservation

/-! Sharded child slot attribution and direct evaluator admission grants. -/

namespace Hydra.Web.Jobsets.Sharded

open Hydra.Evaluator Hydra.Evaluator.Journal Hydra.Controller.ShardAuthority Hydra.Controller.JobsetRunRegistry
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory DurableService Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray

/-- The checked web child uses the initial replacement slot, leaving zero
for the parent. Its wire number agrees with the previous natural conversion. -/
public theorem initial_slot (receipt : DurableReceipt) (geometry : ShardPlanner.Geometry)
    (chunk : Fin geometry.count) :
    let child := producerAttempt receipt geometry chunk
    Replacement.attempt receipt.attempt chunk 0 = some child ∧
      child = ⟨receipt.attempt.invocation, (chunk.val + 1).toUInt64⟩ ∧
      child.number.toNat = chunk.val + 1 ∧ child.number ≠ 0 := by
  have fits : chunk.val + 1 < UInt64.size :=
    lt_trans (lt_of_le_of_lt chunk.isLt geometry.fitsUInt32) (by decide : UInt32.size < UInt64.size)
  have number : (producerAttempt receipt geometry chunk).number.toNat = chunk.val + 1 := UInt64.toNat_ofNatLT
  exact ⟨by simp [Replacement.attempt, Replacement.initial_attemptNumber, fits, producerAttempt],
    by simp [producerAttempt, UInt64.ofNatLT_eq_ofNat, Nat.toUInt64_eq],
    number, fun zero => by simp [zero] at number⟩

variable {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {run : Run ByteArray ByteArray} {receipt : DurableReceipt}

/-- A shared web child key identifies its owner, encoded registry address,
immutable run and chunk index. Equal indices alone say nothing about the plan.
Each owner must have one ordered history under the common range assignment. -/
public theorem same_child {b : Allocation} {later : List Command} {scope' : Scope} {token' : String}
    {run' : Run ByteArray ByteArray} {receipt' : DurableReceipt}
    {left right : ShardPlanner.Geometry} {i : Fin left.count} {j : Fin right.count}
    {ranges : Array InvocationRange} {owner other : String}
    (reserved : Allocation.reserve owner ranges = .ok a) (reserved' : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → history <+: later ∨ later <+: history)
    (one : (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (two : (recover b later).history (scopeBytes scope', token'.toUTF8) = some run')
    (decoded : Decodes scope token run receipt) (decoded' : Decodes scope' token' run' receipt')
    (equal : producerAttempt receipt left i = producerAttempt receipt' right j) :
    owner = other ∧ scopeBytes scope = scopeBytes scope' ∧ token = token' ∧ run = run' ∧ i.val = j.val := by
  have invocation : run.attempt.invocation = run'.attempt.invocation := by
    rw [← decoded.attempt, ← decoded'.attempt]; have same := congrArg Attempt.invocation equal; exact same
  obtain ⟨same, address, registration⟩ := same_invocation reserved reserved' lineage one two invocation
  obtain ⟨scopes, tokens⟩ := Prod.mk.inj address
  have matching : token = token' := by cases token; cases token'; cases tokens; rfl
  have slot := (initial_slot receipt left i).2.2.1; rw [equal, (initial_slot receipt' right j).2.2.1] at slot
  exact ⟨same, scopes, matching, registration, Nat.succ.inj slot.symm⟩

/-- A new service reading a protected registration replays the original
receipt, including the plan, operation and logical attempt. No current resolver
or launch observation enters the successful lookup branch. -/
public theorem recover_registration
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : World} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view) (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v) :
    replacement.register scope token force u = .ok (.accepted receipt true) v := by
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses accepted
  rw [(protected_retry (stored run recorded) protectedCalls steps served run.binding).1] at lookup
  exact register_retained valid (retained_of_lookup attached lookup recorded.1 decoded)

end Hydra.Web.Jobsets.Sharded

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.RemoteEvaluationWork (GrantCall Descriptor)
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory DurableService Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray

/-- The request shared by opening a journal and checking an existing grant. -/
@[expose] public def Producer.grant (p : Producer) : GrantCall := Producer.call p

public theorem forRun_spec {pool : Pool} {authority endpoint run budget} {p : Producer} {s t : World}
    (prepared : pool.forRun authority endpoint run budget s = .ok p t) :
    run.binding.producer.authority = some authority ∧
    ∃ operation descriptor ep,
      run.binding.producer.operation = some operation ∧
      Descriptor.create run.attempt authority run.binding.producer.profile
        run.binding.producer.journalSource operation = .ok descriptor ∧
      endpointFor authority endpoint budget s = .ok ep t ∧
      Producer.store p = pool.store ∧ Producer.endpoint p = ep ∧
      p.grant = ⟨⟨run.attempt.invocation, run.attempt.number⟩, 0, ⟨0, none, descriptor.encode⟩⟩ := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok prepared; unfold Pool.forRun Pool.producer
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all
  · exact ‹_ = some authority›
  · exact ⟨_, ‹_›, _, ‹_›, rfl⟩

/-- Construction must match the stored authority and use the exact retained
attempt, profile binding and operation. A replacement transport can change. -/
public theorem forRun_exact {pool : Pool} {authority endpoint run budget} {p : Producer} {s t : World}
    (prepared : pool.forRun authority endpoint run budget s = .ok p t) :
    run.binding.producer.authority = some authority ∧
    ∃ operation descriptor,
      run.binding.producer.operation = some operation ∧
      Descriptor.create run.attempt authority run.binding.producer.profile
        run.binding.producer.journalSource operation = .ok descriptor ∧
      p.grant = ⟨⟨run.attempt.invocation, run.attempt.number⟩, 0, ⟨0, none, descriptor.encode⟩⟩ := by
  obtain ⟨auth, op, d, _, hop, made, _, _, _, grant⟩ := forRun_spec prepared
  exact ⟨auth, op, d, hop, made, grant⟩

private theorem same_request {left right : DurableReceipt} {pool pool' : Pool}
    {authority authority' endpoint endpoint' budget budget'} {p q : Producer} {s t u v : World}
    (prepared : pool.forRun authority endpoint left budget s = .ok p t)
    (prepared' : pool'.forRun authority' endpoint' right budget' u = .ok q v)
    (binding : left.binding = right.binding) (attempt : left.attempt = right.attempt) :
    authority = authority' ∧ p.grant = q.grant := by
  obtain ⟨auth, _, _, operation, made, grant⟩ := forRun_exact prepared
  obtain ⟨auth', _, _, operation', made', grant'⟩ := forRun_exact prepared'
  rw [binding] at auth operation; obtain rfl := Option.some.inj (auth.symm.trans auth')
  obtain rfl := Option.some.inj (operation.symm.trans operation')
  rw [attempt, binding] at made; obtain rfl := Except.ok.inj (made.symm.trans made')
  exact ⟨rfl, by rw [grant, grant', attempt]⟩

private theorem same_binding {run scope token left scope' token' right}
    (first : Decodes scope token run left) (second : Decodes scope' token' run right) (s : World) :
    left.binding = right.binding := by
  have a := first.2 s; have b := second.2 s; unfold receipt at a b
  obtain ⟨_, _, submitted, after⟩ := EIO.bind_ok a; obtain ⟨_, _, decoded, done⟩ := EIO.bind_ok after
  erw [EIO.bind_of_ok _ submitted, EIO.bind_of_ok _ decoded] at b
  rw [← (EIO.pure_ok done).1, ← (EIO.pure_ok b).1]

/-- In a common range plan with one history per owner, equal admission
keys identify the original scoped registration and grant parameters, even
across a change of pool handle or endpoint. This identifies the encoded
scope. It does not assert that two stores share a grant history. -/
public theorem same_grant
    {a b : Allocation} {history later : List Command} {owner other : String}
    {ranges : Array InvocationRange} {scope scope' : Scope} {token token' : String}
    {run run' : Run ByteArray ByteArray} {left right : DurableReceipt}
    {pool pool' : Pool} {authority authority' endpoint endpoint' budget budget'}
    {p q : Producer} {s t u v : World}
    (reserved : Allocation.reserve owner ranges = .ok a) (reserved' : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → history <+: later ∨ later <+: history)
    (one : (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (two : (recover b later).history (scopeBytes scope', token'.toUTF8) = some run')
    (decoded : Decodes scope token run left) (decoded' : Decodes scope' token' run' right)
    (prepared : pool.forRun authority endpoint left budget s = .ok p t)
    (prepared' : pool'.forRun authority' endpoint' right budget' u = .ok q v) (equal : p.grant.key = q.grant.key) :
    owner = other ∧ scopeBytes scope = scopeBytes scope' ∧ token = token' ∧ run = run' ∧
      left.binding = right.binding ∧ authority = authority' ∧ p.grant = q.grant := by
  obtain ⟨_, _, _, _, _, grant⟩ := forRun_exact prepared; obtain ⟨_, _, _, _, _, grant'⟩ := forRun_exact prepared'
  have invocation : run.attempt.invocation = run'.attempt.invocation := by
    rw [← decoded.attempt, ← decoded'.attempt]; rw [grant, grant'] at equal; exact congrArg (·.request) equal
  obtain ⟨same, address, rfl⟩ := same_invocation reserved reserved' lineage one two invocation
  obtain ⟨scopes, tokens⟩ := Prod.mk.inj address
  have matching : token = token' := by cases token; cases token'; cases tokens; rfl
  have binding := same_binding decoded decoded' s
  exact ⟨same, scopes, matching, rfl, binding, same_request prepared prepared' binding (decoded.attempt.trans decoded'.attempt.symm)⟩

/-- A protected registration and a faithful lookup recover the original
receipt. Preparing that receipt again yields the same grant request,
without assuming equal keys or assuming either grant was issued. -/
public theorem recover_request
    {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool : Pool} {authority endpoint budget} {p : Producer} {i j : World}
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : World} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view) (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j) :
    replacement.register scope token force u = .ok (.accepted receipt true) v ∧
    ∀ (other : Pool) authority' endpoint' budget' (q : Producer) k l,
      other.forRun authority' endpoint' receipt budget' k = .ok q l → authority = authority' ∧ p.grant = q.grant :=
  ⟨Sharded.recover_registration valid uses accepted stored protectedCalls steps served attached lookup,
    fun _ _ _ _ _ _ _ retry => same_request prepared retry rfl rfl⟩

open Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork (Protected)
open Hydra.Completion.GrantRecovery (State)

/-- Opening a direct evaluator journal, including terminal replay, passes
through the exact pool reservation and a recorded successful grant. -/
public theorem journal_grant {p : Producer} {s t : World} {result}
    (opened : p.openJournal s = .ok result t) :
    ∃ assignment u v, (Producer.store p).reserve p.grant.key s = .ok () u ∧
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request u =
        .ok (.grant (.recorded (.granted assignment))) v := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok opened; unfold Producer.openJournal
  set_option experimental.vcgen true in vcgen <;> subst_vars; all_goals exact ⟨_, _, _, ‹_›, ‹_›⟩

/-- The registration and grant progress through separate histories. A
replacement serving the pinned owner recovers the original receipt. If its
pool reads the advanced ledger, the open-journal check recovers the exact
grant that passed admission. Its current hold is a separate observation. -/
public theorem independent_reopen
    {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool other : Pool} {authority endpoint budget} {p q : Producer} {i j : World}
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : World} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    {original gateway listener pin : ByteArray} {authority' endpoint' budget' result}
    {k l x y z w : World} {first later : State UInt64 UInt64 String}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (authorized : Authorized a gateway listener pin) (served : after.CanServe epoch view)
    (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j)
    (started : p.start x = .ok result y)
    (recorded : ∀ assignment m n,
      (Producer.store p).reserve p.grant.key x = .ok () m →
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n →
      first.lookupGrantReceipt p.grant.key p.grant.operation p.grant.request =
        some (.recorded (.granted assignment)))
    (advanced : Relation.ReflTransGen State.Step first later)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok q l)
    (read : (Producer.store q).lookupGrantReceipt q.grant.key q.grant.operation q.grant.request z =
      .ok (later.lookupGrantReceipt q.grant.key q.grant.operation q.grant.request) w) :
    gateway = original ∧ listener = original ∧
    replacement.register scope token force u = .ok (.accepted receipt true) v ∧
    authority = authority' ∧ p.grant = q.grant ∧ q.checkOpen z = .ok () w ∧
    ∃ assignment m n, (Producer.store p).reserve p.grant.key x = .ok () m ∧
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n ∧
      (Producer.store q).lookupGrantReceipt p.grant.key p.grant.operation p.grant.request z =
        .ok (some (.recorded (.granted assignment))) w := by
  obtain ⟨run, seen, decoded⟩ := register_recorded uses accepted
  obtain ⟨caller, writer, visible, _⟩ := authorized_retry (stored run seen) protectedCalls steps served authorized run.binding
  rw [visible] at lookup
  have replay := register_retained valid (retained_of_lookup attached lookup seen.1 decoded)
  obtain ⟨same, grant⟩ := same_request prepared resumed rfl rfl
  obtain ⟨_, _, opened, _⟩ := EIO.bind_ok (by unfold Producer.start at started; exact started)
  obtain ⟨assignment, m, n, reserved, issued⟩ := journal_grant opened
  rw [← grant, State.lookupGrantReceipt_survives_steps advanced _ _ _ (recorded assignment m n reserved issued)] at read
  refine ⟨caller, writer, replay, same, grant, ?_, assignment, m, n, reserved, issued, read⟩
  rw [grant] at read; dsimp only [Producer.grant] at read
  unfold Producer.checkOpen; rw [EIO.bind_of_ok _ read]; exact EIO.pure_eq _ _

private theorem protected_route {pool : Pool} {id : JournalAuthority.Id} {endpoint run budget}
    {p : Producer} {s t : World} (prepared : pool.forRun id.val endpoint run budget s = .ok p t) :
    Producer.endpoint p = .bound (Protected.grpc id 0 endpoint budget) ∧ Producer.store p = Pool.store pool := by
  obtain ⟨_, _, _, ep, _, _, epOk, store, endpoint, _⟩ := forRun_spec prepared
  have valid := id.property
  have marker : id.val.startsWith JournalAuthority.marker = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp valid).1).1
  open Hydra.WP Std.WP in
  apply Triple.of_ok epOk
  simp only [endpointFor, marker, ↓reduceIte, JournalAuthority.parse, valid, ↓reduceDIte]
  set_option experimental.vcgen true in vcgen
  all_goals simp_all [Controller.RemoteEvaluationWork.Endpoint.grpcProtected, claimant]
  grind

private theorem opened {p : Producer} {s t : World} {result : Except Grpc.Start.Error Profiles.Admission}
    (ran : p.openJournal s = .ok (result.map Profiles.Opening.admission) t) :
    ∃ u, Hydra.Controller.RemoteEvaluationWork.begin (Producer.store p) (Producer.endpoint p) p.grant u =
      .ok (result.mapError Hydra.Controller.RemoteEvaluationWork.Error.start) t := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ran; unfold Producer.openJournal
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    (cases result <;> simp_all [Except.map, Except.mapError]) <;> exact ⟨_, ‹_›⟩

/-- The Start client uses the registered arguments after exact
grant and dispatch checks, including when the Start answer is lost. -/
public theorem protected_start {pool : Pool} {id : JournalAuthority.Id} {endpoint run budget}
    {p : Producer} {s t i j : World} {result : Except Grpc.Start.Error Profiles.Admission}
    (prepared : pool.forRun id.val endpoint run budget s = .ok p t)
    (codec : ∀ token d, run.binding.producer.operation = some token →
      Descriptor.create run.attempt id.val run.binding.producer.profile
        run.binding.producer.journalSource token = .ok d → Descriptor.decode d.encode = .ok d)
    (ran : p.openJournal i = .ok (result.map Profiles.Opening.admission) j) :
    run.binding.producer.authority = some id.val ∧
    p.grant.key = ⟨run.attempt.invocation, run.attempt.number⟩ ∧
    ∃ token work assignment answer u v,
      run.binding.producer.operation = some token ∧
      Hydra.Controller.RemoteEvaluationWork.Sent (Pool.store pool) (Protected.grpc id 0 endpoint budget)
        p.grant work assignment answer u j ∧
      Grpc.Start.startAtAuthorityOn endpoint id ⟨run.attempt, run.binding.producer.profile⟩
        run.binding.producer.journalSource token v = .ok answer j ∧
      answer.map JournalAuthority.Receipt.value = result := by
  obtain ⟨auth, token, d, op, created, grant⟩ := forRun_exact prepared
  obtain ⟨route, store⟩ := protected_route prepared; obtain ⟨u, began⟩ := opened ran; rw [route, store] at began
  obtain ⟨n, answer, sent, mapped⟩ := Hydra.Controller.RemoteEvaluationWork.begin_sent
    (result := result) (by rw [grant]; exact codec token d op created) began
  obtain ⟨attempt, _, profile, binding, operation, _⟩ := Hydra.Controller.EvaluationEnrollment.created created
  obtain ⟨_, v, _, _, start⟩ := sent.2.2; rw [attempt, profile, binding, operation] at start
  exact ⟨auth, by rw [grant], token, d, n, answer, u, v, op, sent, start, mapped⟩

end Hydra.Web.Jobsets.EvaluationAdmission
