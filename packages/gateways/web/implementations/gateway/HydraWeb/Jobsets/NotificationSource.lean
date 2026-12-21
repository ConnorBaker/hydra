module

public import HydraJobsetApi.Service
public import HydraRegistryRealizationApi.RealizationRegistration

namespace Hydra.Web.Jobsets

/-- A project and jobset in one configured control scope. -/
public abbrev Scope := String × String

namespace BuildNotifications

open Hydra.Controller

/-- The scope belongs to the original invocation. Inspect its retained
selections only after the scope filter accepts the registration. -/
public structure Registration where
  scope : Scope
  attempt : Hydra.Evaluator.Journal.Attempt
  selections : Unit → Except String (Array Hydra.Jobset.Selection)

/-- A terminal decision for one registered selection. -/
public structure Decision where
  history : String
  scope : Scope
  origin : Hydra.Realization.Registration.Origin Hydra.Evaluator.Journal.Attempt (List String) String
  key : Hydra.Completion.Key
  outcome : Hydra.Completion.Outcome

/-- Each read must check the same retained history. Original registrations,
selected intents and positive terminal observations are immutable, so a scan
need not hold one snapshot across all requests. -/
public structure Source where
  history : String
  lastRequest : IO (Option UInt64)
  page : Option UInt64 → Nat → IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key))
  completion : Hydra.Completion.Key → IO Hydra.Completion.Observation
  byInvocation : UInt64 → IO (Option Registration)

/-- Project a selected intent from this source's page. A missing original
registration is an error even if a newer trigger exists for its jobset. -/
public def Source.project (source : Source) (scopes : Array Scope)
    (intent : RealizationHandoff.SelectedIntent) (key : Hydra.Completion.Key) :
    IO (Option Decision) := do
  let .terminal outcome ← source.completion key | return none
  let attempt := intent.origin.attempt
  let some run ← source.byInvocation attempt.invocation
    | throw (IO.userError "missing original jobset registration")
  unless scopes.contains run.scope do return none
  let selections ← IO.ofExcept (run.selections ())
  let job := intent.origin.name
  let output := intent.origin.selection
  unless run.attempt == attempt && selections.any (fun s => s.name == job && s.output == output) do
    throw (IO.userError "build decision does not match original jobset attempt and selection")
  return some ⟨source.history, run.scope, intent.origin, key, outcome⟩

end BuildNotifications
end Hydra.Web.Jobsets
