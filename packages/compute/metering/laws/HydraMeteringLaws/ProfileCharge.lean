module

public import HydraMetering.PhaseAccounting
public import HydraMeteringLaws.PhaseAccounting

/-! Read one CPU increment for a provider operation from a retained profile.
The policy requires an exact metadata match. Attribution and population
coverage still depend on evidence from the provider. -/

namespace Hydra.Usage.PhaseProfile

open PhaseAccounting PhaseSampler

/-- A single retained segment supplies a CPU charge only under the requested
scope, clock, occurrence, worker and operation. A delivery key must also
distinguish separate segments of the same occurrence. -/
public def RetainedProfile.cpuFor (profile : RetainedProfile) (scope : Scope) (clock : Clock)
    (execution : Execution) (kind : Kind) (worker workKey : String) : Option Nat :=
  match profile.validate with
  | .error _ => none
  | .ok _ =>
    if profile.scope = some scope ∧ profile.clock = some clock ∧
        profile.execution = execution ∧ profile.kind = kind ∧
        profile.citation.worker = worker ∧ profile.citation.key = workKey then
      cpuTotal profile.points.toList
    else none

/-- For points produced by consecutive sampler readings, the accepted CPU
charge equals the endpoint increase in a nonempty, unbroken counter chain.
Checking metadata cannot establish physical attribution or a shared epoch. -/
public theorem RetainedProfile.cpuFor_eq_some_iff (profile : RetainedProfile)
    (scope : Scope) (clock : Clock) (execution : Execution) (kind : Kind) (worker workKey : String)
    {first last : Reading} {tail : List Reading}
    (chain : Chain first tail profile.points.toList last) (used : Nat) :
    profile.cpuFor scope clock execution kind worker workKey = some used ↔
      profile.validate = .ok () ∧ profile.scope = some scope ∧ profile.clock = some clock ∧
      profile.execution = execution ∧ profile.kind = kind ∧
      profile.citation.worker = worker ∧ profile.citation.key = workKey ∧
      profile.points.toList ≠ [] ∧ (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) := by
  cases valid : profile.validate with
  | error => simp [cpuFor, valid]
  | ok =>
    simp only [cpuFor, valid]
    split <;> simp_all [chain.cpu_exact]

/-- A recording for the original physical occurrence cannot pay for
its retry, even under the same work key, attempt name and clock. -/
public theorem RetainedProfile.retry_mismatch (profile : RetainedProfile)
    (scope : Scope) (clock : Clock) (retry : Execution) (kind : Kind) (worker workKey : String)
    (fresh : retry.occurrence ≠ profile.execution.occurrence) :
    profile.cpuFor scope clock retry kind worker workKey = none := by
  have different : profile.execution ≠ retry := fun h => fresh (congrArg Execution.occurrence h.symm)
  cases valid : profile.validate <;> simp [cpuFor, valid, different]

end Hydra.Usage.PhaseProfile
