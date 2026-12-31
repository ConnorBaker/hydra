module

public import HydraWorker.LaunchDescriptor.Core
public import HydraCompletionApi.ResourceReservation.Json

/-! Interpret a named reservation's work at the execution adapter. The
outer descriptor stays unchanged in grants and worker control messages. -/

namespace Hydra.Agent.LaunchDescriptor.NamedCapacity

open Hydra.Completion.ResourceReservation (Binding)

/-- Recover the original launch descriptor and its required exact selection. -/
@[expose] public def interpret (descriptor : String) : Except String (String × Expected) := do
  let binding ← Binding.decode descriptor
  let expected ← decode binding.work
  return (binding.work, expected)

/-- What the named request selected. Keep the original charged descriptor,
not a caller-provided path or a second copy of its inner work. -/
public structure Selection where
  descriptor : String
  expected : Expected
  decoded : ∃ work, interpret descriptor = .ok (work, expected)

public def select (descriptor : String) : Except String Selection :=
  match h : interpret descriptor with
  | .error reason => .error reason
  | .ok (work, expected) => .ok ⟨descriptor, expected, work, h⟩

end Hydra.Agent.LaunchDescriptor.NamedCapacity
