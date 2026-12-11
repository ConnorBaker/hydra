module

public import Hydra.Denotation.Demand
public import Hydra.Denotation.Evaluation
import Mathlib.Data.Set.Insert

/-! Standing evaluation obligations at a fixed jobset. -/

namespace Hydra.StandingDemand

variable {Request Id Key Provenance Name Job Diagnostic : Type*}

/-- A policy specifies the permitted pairs of evaluation source occurrence and
effective inputs for each accepted request identity. Evidence is supplied as a
set of evaluation results that qualify for this contract. A citation keeps the
source occurrence of the result it cites. -/
public def discharged (permitted : Request → Set (Id × Key)) :
    Demand (Evaluation.Result Id Key Provenance Name Job Diagnostic) Request :=
  fun results => {request | ∃ result ∈ results,
    (result.source.id, result.source.effectiveInputs) ∈ permitted request}

/-- The accepted requests for which no qualifying result is known. -/
public def outstanding (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (results : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) : Set Request :=
  accepted \ discharged permitted results

/-- Combining evidence batches leaves outstanding exactly the requests neither
batch discharges. Each result retains the correlation between its occurrence
and its effective inputs. -/
public theorem outstanding_union (permitted : Request → Set (Id × Key))
    (accepted : Set Request)
    (left right : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) :
    outstanding permitted accepted (left ∪ right) =
      outstanding permitted accepted left ∩ outstanding permitted accepted right := by
  ext request
  simp only [outstanding, discharged, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_inter_iff, or_and_right, exists_or, not_or]
  constructor
  · rintro ⟨accepted, noLeft, noRight⟩
    exact ⟨⟨accepted, noLeft⟩, ⟨accepted, noRight⟩⟩
  · rintro ⟨⟨accepted, noLeft⟩, _, noRight⟩
    exact ⟨accepted, noLeft, noRight⟩

/-- A result for the later revision meets both recheck cutoffs. Requiring the
same cutoffs and each request's pinned revision leaves the earlier request
outstanding. Here `false` names the first trigger and its revision, and `true`
names the second trigger and its revision. -/
public theorem one_observation_distinguishes_standing_policies :
    let laterResult : Evaluation.Result Nat Bool Unit Unit Unit Unit :=
      ⟨⟨1, true, ()⟩, ⟨fun _ => some (.ok ()), Set.univ⟩⟩
    outstanding (fun trigger : Bool => {source : Nat × Bool |
      (if trigger then 1 else 0) ≤ source.1}) Set.univ {laterResult} = ∅ ∧
    outstanding (fun trigger : Bool => {source : Nat × Bool |
      (if trigger then 1 else 0) ≤ source.1 ∧ source.2 = trigger})
      Set.univ {laterResult} = {false} := by
  dsimp only
  constructor <;> ext trigger <;> cases trigger <;>
    simp [outstanding, discharged, Set.mem_singleton_iff]

end Hydra.StandingDemand
