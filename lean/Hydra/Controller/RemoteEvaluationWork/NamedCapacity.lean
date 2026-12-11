module

public import Hydra.Completion.ResourceReservation
public import Hydra.Controller.RemoteEvaluationWork

/-! A caller of the named-capacity authority can run an evaluator using the
same exact prepared call. Only the evaluator-facing interpreter strips the
resource envelope. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Completion.ResourceReservation (Binding Store)

/-- Interpret the work inside a canonical resource binding. The binding
remains the identifier accepted by the reservation and dispatch authority. -/
public def interpret : DescriptorInterpreter :=
  fun encoded => Binding.decode encoded >>= (Descriptor.decode ∘ Binding.work)

/-- Start named-capacity work with the original charged dispatch. -/
public def begin (store : Store) (endpoint : Endpoint StartFailure) (call : GrantCall) :
    IO (Except (Error StartFailure) Hydra.Evaluator.Profiles.Admission) :=
  beginUsing interpret store.authority endpoint call

/-- Settle the charged attempt using the same exact grant descriptor and a
positive whole-attempt quiescence observation. -/
public def settle (store : Store) (endpoint : Endpoint StartFailure) (call : GrantCall)
    (quiescent : Seal → IO Bool) : IO (Except (Error StartFailure) Settlement) :=
  settleUsing interpret store.authority endpoint call quiescent

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
