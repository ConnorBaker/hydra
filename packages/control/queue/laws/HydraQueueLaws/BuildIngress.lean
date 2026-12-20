module

public import HydraFoundationProof.WP

public import HydraQueue.BuildIngress
public import HydraCompletionApi.Completion
public import Init.System.IO
import all HydraQueue.BuildIngress

namespace Hydra.Controller.BuildIngress

open Hydra.Completion

public theorem replay_registered_iff (saved requested : Build) (key found : Key) :
    replay saved requested key = .registered found ↔ saved = requested ∧ key = found := by
  unfold replay
  split <;> simp_all

/-- One successful application invocation in the configured scope. The
worlds delimit the operation itself, before any reply encoding. Matching
the scope does not establish the caller's authorization. -/
@[expose] public def Invoked {Command Reply : Type} (scope : Scope)
    (operation : Identity → Command → IO Reply) (id : Identity) (command : Command)
    (result : Reply) (before after : Hydra.WP.World) : Prop :=
  id.toScope = scope ∧ operation id command before = .ok result after

end Hydra.Controller.BuildIngress
