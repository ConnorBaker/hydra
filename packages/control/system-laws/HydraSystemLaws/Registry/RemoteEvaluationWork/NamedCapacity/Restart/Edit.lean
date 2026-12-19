module
public import HydraEvaluationLaws.Protocol.EvaluationStartEdit
public import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import all HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart
open Hydra.Evaluator Hydra.Protocol
open Hydra.Protocol.EvaluationRecovery (request)
open Hydra.Configuration (Edit)

/-- Compare the same interpreted Start against another service for this authority.
The observation fixes one attempt. Delivery requires separate evidence. -/
public theorem edit_after_queued_start {id : JournalAuthority.Id} {work : Descriptor}
    {e : Type} {call : GrantCall} {client : Call e id} {i : Invocation}
    {answer : Profiles.Admission}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin client.store (.bound client.route) call client.initial = .ok (.ok answer) client.final)
    (paired : ∀ n receipt, Sent client.store client.route call work n (.ok receipt)
      client.initial client.final → i.Handled work receipt.value)
    (changed : Profiles.Service) :
    let old := inventory id i.service
    let current := inventory id changed
    let before := view work.attempt i.prior
    let after := view work.attempt (i.after work)
    let replace : Edit ((EvaluationRecovery.Profile → Option ByteArray) × (Journal.Attempt → Option ByteArray)) :=
      ⟨fun _ => True, fun x => (current, x.2)⟩
    let confirm : Edit ((EvaluationRecovery.Profile → Option ByteArray) × (Journal.Attempt → Option ByteArray)) :=
      ⟨fun x => EvaluationStart.observesWith Profiles.journalBinding x.1 x.2 after
        (request work) (.accepted (admission answer)), fun x => (x.1, after)⟩
    Configuration.apply [replace, confirm] (old, before) =
      Configuration.apply [confirm, replace] (old, before) ↔
        changed.profileBinding? work.profile = .ok (some work.profileBinding.toUTF8) := by
  obtain ⟨_, _, sent, _, _, obs, _⟩ := accepted decoded ran paired
  refine (EvaluationStart.change_commutes_iff Profiles.journalBinding
      (inventory id i.service) (inventory id changed) _ _ (request work)
      (expected := work.profileBinding.toUTF8) rfl _ obs).trans ?_
  simp [inventory, request, sent.1]
  cases changed.profileBinding? work.profile <;> simp [Except.toOption, Option.join]
end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart
