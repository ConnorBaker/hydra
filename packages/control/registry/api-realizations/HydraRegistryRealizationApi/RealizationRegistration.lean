module

public import HydraRegistryRealizationApi.Types
public import HydraEvaluationApi.Journal
public import Init.System.IO

namespace Hydra.Controller.RealizationHandoff

/-- Durable bindings in a configured identity and key allocation scope. The
caller supplies the canonical accepted report and an immutable selection.
The registry retains logical intents independently of current scheduling. -/
public structure Registry (Attempt Name Selection Evidence : Type) where
  /-- Bind a fresh origin or replay its exact recorded binding atomically.
  A different ordinal or evidence conflicts. An I/O error leaves the effect
  uncertain, and exact replay can recover the committed generation. -/
  ensure : Hydra.Realization.Registration.Intent Attempt Name Selection Evidence →
    IO Hydra.Realization.Registration.Result
  /-- Optional batched enrollment of multiple intents in one transaction / lock
  acquisition. Results correspond positionally to the input array. -/
  ensureBatch? : Option (Array (Hydra.Realization.Registration.Intent Attempt Name Selection Evidence) →
    IO (Array Hydra.Realization.Registration.Result)) := none
  /-- Observe the finite scope's committed bindings once each in one committed
  view, including intents that have yet to receive any grant. Current demand
  and assignment authority are checked through separate operations. -/
  observe : IO (Array (Hydra.Realization.Registration.Intent Attempt Name Selection Evidence ×
    Hydra.Completion.Key))

/-- Enroll a batch of intents, using the registry's native batch transaction
when available and falling back to sequential `ensure` calls otherwise. -/
public def Registry.ensureBatch {Attempt Name Selection Evidence : Type}
    (registry : Registry Attempt Name Selection Evidence)
    (intents : Array (Hydra.Realization.Registration.Intent Attempt Name Selection Evidence)) :
    IO (Array Hydra.Realization.Registration.Result) := do
  if intents.isEmpty then return #[]
  match registry.ensureBatch? with
  | some batch => batch intents
  | none => intents.mapM registry.ensure

/-- The accepted evaluation attempt, job path, output selection and opaque evidence
that identify a realization enrollment across registry implementations. -/
public abbrev SelectedIntent :=
  Hydra.Realization.Registration.Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

end Hydra.Controller.RealizationHandoff
