module

public import HydraNixExecution.LaunchScope.InputRetention.Managed

/-!
# Universal local worker input retention laws

Proves that every launch profile whose origin and target share a local store
(`localRetentionEligible`) retains its derivation receipt through physical
quiescence, whether configured with `.direct`, `.managed`, or `.none` cache
policy.
-/

namespace Hydra.Agent.LaunchScope.Preparation.InputRetention

/-- Every `.direct` profile retains local inputs unconditionally. -/
public theorem retainsLocalInputs_direct (route : Scope) (cache : Store.Nix.Client) :
    retainsLocalInputs ⟨route, .direct cache⟩ = true := rfl

/-- Any `.managed` or `.none` profile on a single local store retains local
inputs through physical quiescence, closing the pre-build GC race. -/
public theorem retainsLocalInputs_of_localStore (profile : ProvisionedScope)
    (hlocal : localRetentionEligible profile.launch = true) :
    retainsLocalInputs profile = true := by
  cases profile with
  | mk launch cache =>
    cases cache <;> simp [retainsLocalInputs] at hlocal ⊢ <;> exact hlocal

end Hydra.Agent.LaunchScope.Preparation.InputRetention
