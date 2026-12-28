module

public import HydraWeb.Jobsets.Sharded
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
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

variable {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {run : Run ByteArray ByteArray} {receipt : DurableReceipt}

end Hydra.Web.Jobsets.Sharded

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.RemoteEvaluationWork (GrantCall Descriptor)
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory DurableService Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray

/-- The request shared by opening a journal and checking an existing grant. -/
@[expose] public def Producer.grant (p : Producer) : GrantCall := Producer.call p

private theorem forRun_spec {pool : Pool} {authority endpoint run budget} {p : Producer} {s t : World}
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

private theorem opened {p : Producer} {s t : World} {result : Except Hydra.Transport.Grpc.CallError Profiles.Admission}
    (ran : p.openJournal s = .ok (result.map Profiles.Opening.admission) t) :
    ∃ u, Hydra.Controller.RemoteEvaluationWork.begin (Producer.store p) (Producer.endpoint p) p.grant u =
      .ok (result.mapError Hydra.Controller.RemoteEvaluationWork.Error.start) t := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ran; unfold Producer.openJournal
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    (cases result <;> simp_all [Except.map, Except.mapError]) <;> exact ⟨_, ‹_›⟩

end Hydra.Web.Jobsets.EvaluationAdmission
