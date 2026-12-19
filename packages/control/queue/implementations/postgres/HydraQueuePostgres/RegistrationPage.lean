module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.Distinct

namespace Hydra.Controller.DurableQueue.PostgresRegistration

open Hydra.Completion

/-- Read from a dedicated invocation namespace and the scheduler's fixed
realization interval. The supplied reader must pin the authorized histories
in each transaction, including high-water and empty-page observations. -/
public def reader (read : String → IO String)
    (allocation : Option JobsetRunRegistry.Assignment := none) : RegistrationReader :=
  let selections := PostgresRealizationRegistration.inRange read firstRealization lastRealization
  { latestInvocation := fun scope => PostgresJobsetRunRegistry.latestInvocationUsing read scope allocation
    evaluationPage := fun scope after through limit =>
      PostgresJobsetRunRegistry.pageThroughUsing read scope after through limit allocation
    lastRequest := PostgresRealizationRegistration.lastRequestUsing selections
    realizationPage := PostgresRealizationRegistration.pageThroughUsing selections }

/-- Read one turn, then recheck both sides of the registration binding.
The caller owns a revision cursor for this exact roster and authorization.
Reading neither advances that cursor nor authorizes a submission. -/
public def page (read : String → IO String) (binding : RegistrationBinding)
    (limits : Array ResourceReservation.Limit) (scopes : Array String)
    (limit : Nat) (observe : IO WindowCursor)
    (allocation : Option JobsetRunRegistry.Assignment := none) : IO RegistrationPage := do
  unless scopes.allDistinct && 0 < limit && limit ≤ 256 do
    throw (IO.userError "invalid registration scope roster or page size")
  let found ← registrationPage observe ((reader read allocation).sources (.named limits) scopes limit)
  binding.verify
  return found

end Hydra.Controller.DurableQueue.PostgresRegistration
