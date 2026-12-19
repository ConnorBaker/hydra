module

public import HydraQueuePostgres.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import all HydraQueuePostgres.RegistrationPage
public import HydraQueueLaws.DurableQueue.RegistrationBinding
public import HydraQueueLaws.DurableQueue.RegistrationPage

namespace Hydra.Controller.DurableQueue.PostgresRegistration

open Hydra.Completion Hydra.WP Std.WP

/-- The returned page is exactly the shared scheduler read at this turn,
followed by the source and ledger checks at their actual IO states. -/
public theorem checked {read binding limits scopes limit observe allocation found u v}
    (ok : page read binding limits scopes limit observe allocation u = .ok found v) :
    0 < limit ∧ limit ≤ 256 ∧ scopes.toList.Nodup ∧
    ∃ a b source,
      registrationPage observe ((reader read allocation).sources (.named limits) scopes limit) u = .ok found a ∧
      binding.observe a = .ok source b ∧ binding.permitted source ∧
      binding.authorize b = .ok binding.expected v := by
  apply Triple.of_ok ok
  unfold page
  set_option experimental.vcgen true in vcgen
  · grind
  · grind
  · exact (Array.allDistinct_eq_true_iff_nodup _).mp (by grind)
  · subst_vars
    obtain ⟨source, b, seen, allowed, authorized⟩ := RegistrationBinding.verified (by assumption)
    exact ⟨_, _, _, by assumption, seen, allowed, authorized⟩

end Hydra.Controller.DurableQueue.PostgresRegistration
