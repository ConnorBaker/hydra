module

public import HydraWebGatewayLaws.Jobsets.InvocationAllocation

/-! System-level durable journal invocation-allocation laws composing exact
pool-request construction, journal grant admission, independent registration
and grant reopenings across listener replacement, and policy-authorized
provision replay. -/

namespace Hydra.SystemLaws.Web.Jobsets.InvocationAllocation

open Hydra.Controller.JobsetRunRegistry
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Web.Jobsets (Scope DurableReceipt DurableService)
open Hydra.Web.Jobsets.DurableService (scopeBytes Recorded)
open Hydra.Web.Jobsets.EvaluationAdmission
open Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray

/-- Preparing a producer from a stored run binds the configured authority,
operation, descriptor, and exact grant call; opening its journal passes
through reservation and a recorded successful grant. -/
public theorem forRun_and_open_journal_bind_grant
    {pool : Pool} {authority endpoint run budget} {p : Producer}
    {s t u v : World} {result}
    (prepared : pool.forRun authority endpoint run budget s = .ok p t)
    (opened : p.openJournal u = .ok result v) :
    run.binding.producer.authority = some authority ∧
      (∃ operation descriptor,
        run.binding.producer.operation = some operation ∧
        Hydra.Controller.RemoteEvaluationWork.Descriptor.create run.attempt authority
          run.binding.producer.profile run.binding.producer.journalSource operation = .ok descriptor ∧
        p.grant = ⟨⟨run.attempt.invocation, run.attempt.number⟩, 0, ⟨0, none, descriptor.encode⟩⟩) ∧
      ∃ assignment m n,
        (Producer.store p).reserve p.grant.key u = .ok () m ∧
        (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
          .ok (.grant (.recorded (.granted assignment))) n := by
  obtain ⟨auth, op, d, hop, made, grant⟩ := forRun_exact prepared
  exact ⟨auth, ⟨op, d, hop, made, grant⟩, journal_grant opened⟩

/-- Independent registration and grant histories survive writer replacement:
the replacement replays the original receipt, matches the exact grant call,
and recovers the recorded grant receipt on reopening. -/
public theorem independent_reopen_preserves_allocation
    {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool other : Pool}
    {authority endpoint budget} {p q : Producer} {i j : World}
    {service replacement : Hydra.Web.Jobsets.DurableService}
    {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : World} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    {original gateway listener pin : ByteArray} {authority' endpoint' budget' result}
    {k l x y z w : World}
    {first later : Hydra.Completion.GrantRecovery.State UInt64 UInt64 String}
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
    (advanced : Relation.ReflTransGen Hydra.Completion.GrantRecovery.State.Step first later)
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
          .ok (some (.recorded (.granted assignment))) w :=
  independent_reopen valid uses accepted stored protectedCalls steps authorized served
    attached lookup prepared started recorded advanced resumed read

/-- Under policy-checked provisioning across promotion steps, both gateway and
listener policies agree with the original pin and retrying the scoped run
replays the original allocation without issuing a fresh invocation. -/
public theorem authorized_provision_replays_invocation
    {Scope Trigger Request Binding : Type}
    [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]
    {a : Allocation} {log view : List (Service.Command (Scope × Trigger) Request Binding)}
    {address : Scope × Trigger} {run : Run Request Binding}
    {before after : Hydra.AuthorityPromotion.State (Service.Command (Scope × Trigger) Request Binding)}
    {epoch : Nat} {original gateway listener pin : ByteArray}
    (stored : (recover a log).history address = some run)
    (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (served : after.CanServe epoch view)
    (authorized : Authorized a gateway listener pin)
    (candidate : Binding) :
    let cmd : Service.Command (Scope × Trigger) Request Binding := ⟨⟨address, run.request⟩, candidate⟩
    gateway = original ∧ listener = original ∧
      (recover a view).history address = some run ∧
      AllocationHistory.register a (recover a after.writer.observation) cmd =
        (.replayed run, recover a after.writer.observation) :=
  authorized_retry stored covered steps served authorized candidate

end Hydra.SystemLaws.Web.Jobsets.InvocationAllocation
