module

public import HydraRegistryRpcLaws.JobsetRunRegistry.History

/-! System-level separate trigger-registry authority laws composing scope
ownership delegation/refusal guards, native handler delegation checks,
listener policy pin equality, and policy-authorized replay across promotion. -/

namespace Hydra.SystemLaws.Registry.SeparateAuthority

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry)
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.WP

local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray

/-- A scope-owner guard delegates every operation transparently on owned scopes
and rejects every operation without advancing IO state on foreign scopes. -/
public theorem scope_owner_delegation_or_refusal
    {plan : ScopeOwners} {scope : ByteArray} (backend : ByteRegistry)
    (key submission candidate : ByteArray) (after : UInt64) (limit : Nat) (u : World) :
    let port := Grpc.restrictScopes plan.allows backend
    (plan.allows scope = true →
      port.ensure scope = backend.ensure scope ∧ port.lookup scope = backend.lookup scope ∧
      port.latest scope = backend.latest scope ∧ port.inventory scope = backend.inventory scope ∧
      port.page scope = backend.page scope ∧ port.pageCeiling = backend.pageCeiling) ∧
    (plan.allows scope = false →
      Scoped.Refused u (port.ensure scope key submission candidate) ∧
      Scoped.Refused u (port.lookup scope key) ∧
      Scoped.Refused u (port.latest scope) ∧
      Scoped.Refused u (port.inventory scope) ∧
      Scoped.Refused u (port.page scope after limit)) :=
  ⟨fun h => Scoped.delegated h backend,
   fun h => Scoped.refused h backend key submission candidate after limit u⟩

/-- Any successful native `Register` handler behind a scope-owner guard must
have checked ownership and delegated that exact `ensure` call to the backend. -/
public theorem scoped_register_delegates_exact_call
    {plan : ScopeOwners} {backend : ByteRegistry}
    {authority scope trigger bytes body submission candidate : ByteArray} {u v : World}
    (valid : Grpc.Admitted authority bytes scope trigger submission candidate)
    (sent : Grpc.registerHandler authority (Grpc.restrictScopes plan.allows backend) bytes u =
      .ok (body, .ok) v) :
    plan.allows scope = true ∧ ∃ answer,
      backend.ensure scope trigger submission candidate u = .ok answer v ∧
      Grpc.encodeRegistration authority scope trigger answer = .ok body :=
  Scoped.register valid sent

/-- A listener pinned to one policy binding rejects admitted requests carrying
any different policy pin, even if the caller never observes a reply. -/
public theorem listener_policy_matches_admitted_request
    {a : Allocation} {gateway listener : ByteArray}
    (history : History (Assignment.mk a (some listener)).binding a)
    {e : Hydra.ConcurrentGrants.Invocation Input (Registration ByteArray ByteArray)}
    (selected : e ∈ history.order)
    (requested : Grpc.Admitted (Assignment.mk a (some gateway)).binding
      (history.site e.start).handler.bytes e.call.call.address.1 e.call.call.address.2
      e.call.call.submission e.call.candidate) :
    gateway = listener :=
  history.policy selected requested

/-- Authorized provision across promotion binds both gateway and listener to
the original policy pin and preserves replay of the stored run for that owner. -/
public theorem authorized_owner_replay_across_promotion
    {a : Allocation} {log view : List Input} {address : ByteArray × ByteArray}
    {run : Run ByteArray ByteArray}
    {before after : Hydra.AuthorityPromotion.State Input} {epoch : Nat}
    {original gateway listener pin : ByteArray}
    (stored : (recover a log).history address = some run)
    (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (served : after.CanServe epoch view)
    (authorized : Authorized a gateway listener pin)
    (candidate : ByteArray) :
    let cmd : Input := ⟨⟨address, run.request⟩, candidate⟩
    gateway = original ∧ listener = original ∧
      (recover a view).history address = some run ∧
      register a (recover a after.writer.observation) cmd =
        (.replayed run, recover a after.writer.observation) :=
  authorized_retry stored covered steps served authorized candidate

end Hydra.SystemLaws.Registry.SeparateAuthority
