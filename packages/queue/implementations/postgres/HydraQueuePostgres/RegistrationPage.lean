module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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
  unless scopes.toList.eraseDups.length == scopes.size && 0 < limit && limit ≤ 256 do
    throw (IO.userError "invalid registration scope roster or page size")
  let found ← registrationPage observe ((reader read allocation).sources (.named limits) scopes limit)
  binding.verify
  return found

/-- The returned page is exactly the shared scheduler read at this turn,
followed by the source and ledger checks at their actual IO states. -/
public theorem checked {read binding limits scopes limit observe allocation found u v}
    (ok : page read binding limits scopes limit observe allocation u = .ok found v) :
    0 < limit ∧ limit ≤ 256 ∧ scopes.toList.eraseDups.length = scopes.size ∧
    ∃ a b source,
      registrationPage observe ((reader read allocation).sources (.named limits) scopes limit) u = .ok found a ∧
      binding.observe a = .ok source b ∧ binding.permitted source ∧
      binding.authorize b = .ok binding.expected v := by
  unfold page at ok
  split at ok
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨rows, a, got, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨⟨⟩, _, verified, done⟩ := EST.bind_ok.mp ok
    cases done
    obtain ⟨source, b, seen, allowed, authorized⟩ := RegistrationBinding.verified verified
    exact ⟨valid.1.2, valid.2, valid.1.1, a, b, source, got, seen, allowed, authorized⟩
  · contradiction

end Hydra.Controller.DurableQueue.PostgresRegistration
