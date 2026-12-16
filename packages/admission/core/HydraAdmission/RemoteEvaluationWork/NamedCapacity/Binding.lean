module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraAdmission.RemoteEvaluationWork.Descriptor

/-! Shared checks on the charged evaluator payload and the proposed
successor. The authority separately guards capacity and assignment. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Completion.ResourceReservation (Binding)

/-- Interpret the work inside a canonical resource binding. The binding
remains the identifier accepted by the reservation and dispatch authority. -/
public def interpret : DescriptorInterpreter :=
  fun encoded => Binding.decode encoded >>= (Descriptor.decode ∘ Binding.work)

/-- Recover the report classification from the work retained inside the demand. -/
public theorem interpreted_reports {encoded : String} {work : Descriptor}
    (ok : interpret encoded = .ok work) :
    Descriptor.classifyReports work.profileBinding = .ok work.reportKind := by
  unfold interpret at ok
  cases parsed : Binding.decode encoded with
  | error => rw [parsed] at ok; cases ok
  | ok binding =>
    rw [parsed] at ok
    have decoded : Descriptor.decode binding.work = .ok work := ok
    exact (Descriptor.decoded_reports decoded).2

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity

namespace Hydra.Controller.NamedEvaluationConsumer

open Hydra.Controller.RemoteEvaluationWork (Descriptor)

/-- A replacement preserves the provisioned inputs and moves to a higher
attempt in the same invocation, with distinct token and grant operation.
The original journal remains mandatory unless the operator designates a
specific replacement authority. -/
@[expose] public def validReplacement (old next : Descriptor) (operation nextOperation : UInt64)
    (authority : String := old.authority) : Bool :=
  old.attempt.invocation == next.attempt.invocation && old.attempt.number < next.attempt.number &&
  old.operation != next.operation && operation != nextOperation && old.profile == next.profile &&
  old.profileBinding == next.profileBinding && authority == next.authority && next.requiresAuthority

end Hydra.Controller.NamedEvaluationConsumer
