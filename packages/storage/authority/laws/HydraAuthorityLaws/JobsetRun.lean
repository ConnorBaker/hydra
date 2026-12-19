module

public import HydraAuthorityLaws.StandingDemand
public import Mathlib.Order.Defs.PartialOrder
import all HydraAuthorityLaws.StandingDemand
import Mathlib.Order.Basic

/-!
One evaluation can supply evidence for several accepted requests in a
configured jobset. An existing invocation can serve a later request when
its evidence satisfies that request's policy. The age and effective inputs
of a fixed source restrict the requests its results can discharge.
-/

namespace Hydra.JobsetRun

open Hydra.Evaluation (Result)
open Hydra.StandingDemand (discharged outstanding)

variable {Request Id Key Provenance Name Job Diagnostic : Type*}

/-- Reusing every admitted discharge of one request for another is valid
exactly when every possible result that qualifies for the first also qualifies
for the second. The implication can hold even if no result yet exists. -/
public theorem discharge_implication_iff (permitted : Request → Set (Id × Key))
    (possible : Set (Result Id Key Provenance Name Job Diagnostic)) (current incoming : Request) :
    (∀ observed ⊆ possible, current ∈ discharged permitted observed →
      incoming ∈ discharged permitted observed) ↔
    (∀ result ∈ possible, (result.source.id, result.source.effectiveInputs) ∈ permitted current →
      (result.source.id, result.source.effectiveInputs) ∈ permitted incoming) := by
  constructor
  · intro implication result admissible qualifies
    obtain ⟨witness, only, nextQualifies⟩ := implication {result} (Set.singleton_subset_iff.mpr admissible)
      ⟨result, Set.mem_singleton result, qualifies⟩
    rw [Set.mem_singleton_iff.mp only] at nextQualifies
    exact nextQualifies
  · rintro implication observed subset ⟨result, seen, qualifies⟩
    exact ⟨result, seen, implication result (subset seen) qualifies⟩

/-- A qualifying evidence batch for one fixed source discharges exactly the
requests permitting that source when the batch is nonempty. -/
public theorem outstanding_at_fixed_source (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (results : Set (Result Id Key Provenance Name Job Diagnostic)) (source : Id × Key)
    (fixed : ∀ result ∈ results, (result.source.id, result.source.effectiveInputs) = source) :
    outstanding permitted accepted results =
      accepted \ {request | results.Nonempty ∧ source ∈ permitted request} := by
  have dischargedAtSource :
      discharged permitted results = {request | results.Nonempty ∧ source ∈ permitted request} := by
    ext request
    constructor
    · rintro ⟨result, seen, qualifies⟩
      exact ⟨⟨result, seen⟩, fixed result seen ▸ qualifies⟩
    · rintro ⟨⟨result, seen⟩, permittedSource⟩
      exact ⟨result, seen, (fixed result seen).symm ▸ permittedSource⟩
  exact congrArg (accepted \ ·) dischargedAtSource

/-- Evidence from a run at a fixed source can meet an earlier recheck covered
by that source and still leave a later accepted recheck outstanding. This
holds even when the effective revision is permitted by both requests. -/
public theorem earlier_run_leaves_recheck_outstanding [Preorder Id]
    (cutoff : Request → Id) (inputs : Request → Set Key) (accepted : Set Request)
    (results : Set (Result Id Key Provenance Name Job Diagnostic)) (source : Id × Key)
    (fixed : ∀ result ∈ results, (result.source.id, result.source.effectiveInputs) = source)
    (evidence : results.Nonempty) (current incoming : Request)
    (currentAccepted : current ∈ accepted) (incomingAccepted : incoming ∈ accepted)
    (meetsCurrent : cutoff current ≤ source.1) (currentInput : source.2 ∈ inputs current)
    (beforeIncoming : source.1 < cutoff incoming) :
    let permitted := fun request => {pair : Id × Key | cutoff request ≤ pair.1 ∧ pair.2 ∈ inputs request}
    let remaining := outstanding permitted accepted results
    current ∈ accepted \ remaining ∧ incoming ∈ remaining := by
  intro permitted remaining
  change current ∈ accepted \ outstanding permitted accepted results ∧
    incoming ∈ outstanding permitted accepted results
  rw [outstanding_at_fixed_source permitted accepted results source fixed]
  exact ⟨⟨currentAccepted, fun still => still.2 ⟨evidence, meetsCurrent, currentInput⟩⟩,
    ⟨incomingAccepted, fun allowed => (not_le_of_gt beforeIncoming) allowed.2.1⟩⟩

end Hydra.JobsetRun
