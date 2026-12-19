module

public import HydraAuthorityLaws.StandingDemand
public import HydraEvaluationLaws.Execution.PublishedRelease
import all HydraAuthorityLaws.StandingDemand
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreApi.Realization
import all HydraStoreApi.Evaluation

/-! Standing requests that require a successful publication. -/

namespace Hydra.StandingDemand

open Evaluation JobPublication Release

variable {Request Invocation Id Key Provenance Name Job Diagnostic : Type*}
    {Fact Derivation Output Artifact Address : Type*} [DecidableEq Name]
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (inventory : Set Name) (fatal : Name → Diagnostic → Prop)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation)
    (chain : Name → List Output) (names : Name → Set Output)
    (destination : DestinationObservation Artifact Address) (facts : Set Fact)
    (required : Finset Name)

/-- Evidence for the policy that counts only successful releases in this observation. -/
public def publishedResults : Set (Result Id Key Provenance Name Job Diagnostic) :=
  {result | ∃ invocation, ∃ recorded : history invocation = some result,
    (published history invocation result inventory fatal allowed root asDerivation
      chain names destination facts recorded).display required = .succeeded}

/-- The invocation supplying the permitted source must itself account for the
inventory, avoid fatal diagnostics and supply jointly usable answers. -/
public theorem not_outstanding_published_iff (permitted : Request → Set (Id × Key))
    {accepted : Set Request} {request : Request} (live : request ∈ accepted) :
    request ∉ outstanding permitted accepted (publishedResults history inventory fatal
      allowed root asDerivation chain names destination facts required) ↔
    ∃ invocation result, history invocation = some result ∧
      (result.source.id, result.source.effectiveInputs) ∈ permitted request ∧
      (↑required : Set Name) = inventory ∧
      (∀ n d, result.discovery.report n = some (.error d) → ¬ fatal n d) ∧
      ∃ chosen : (n : required) → (names n.val) → Artifact,
        (∀ n : required, ∃ job, result.discovery.lookup n.val = .present job ∧
          chosen n ∈ Realization.admissibleResults (allowed result.source job) asDerivation
            (root job) (chain n.val) (names n.val) facts) ∧
        AddressedClosure.usable destination.references destination.resolve destination.accepted
          (⋃ n : required, Set.range (chosen n)) := by
  simp only [outstanding, Set.mem_sdiff, live, true_and, not_not, discharged,
    Set.mem_ofPred_eq, publishedResults, View.display_succeeded_iff, Set.Nonempty,
    mem_published_iff]
  constructor
  · rintro ⟨r, ⟨i, recorded, chosen, exactInventory, good, members, usable⟩, source⟩
    exact ⟨i, r, recorded, source, exactInventory, good, chosen, members, usable⟩
  · rintro ⟨i, r, recorded, source, exactInventory, good, chosen, members, usable⟩
    exact ⟨r, ⟨i, recorded, chosen, exactInventory, good, members, usable⟩, source⟩

/-- Only the run with an earlier source publishes. The later source meets the cutoff
with the same effective inputs but has yet to report the required job. -/
public theorem publication_from_earlier_source :
    let early : Result Nat Unit Unit Unit Unit Unit :=
      ⟨⟨0, (), ()⟩, ⟨fun _ => some (.ok ()), Set.univ⟩⟩
    let late : Result Nat Unit Unit Unit Unit Unit :=
      ⟨⟨1, (), ()⟩, ⟨fun _ => none, ∅⟩⟩
    let runs := fun i : Bool => some (if i then late else early)
    let permits := fun _ : Unit => {p : Nat × Unit | 1 ≤ p.1}
    let dest : DestinationObservation Unit Unit := ⟨fun _ => ∅, fun _ => none, Set.univ⟩
    let evidence := publishedResults runs {()} (fun _ _ => False)
      (fun _ _ _ => Set.univ) (fun _ => ()) (fun _ => none) (fun _ => [])
      (fun _ => (Set.univ : Set Unit)) dest (∅ : Set Unit) ({()} : Finset Unit)
    early.source.effectiveInputs = late.source.effectiveInputs ∧
      late.discovery.lookup () = .unknown ∧
      () ∉ outstanding permits Set.univ {late} ∧ evidence = {early} ∧
      () ∈ outstanding permits Set.univ evidence := by
  intro early late runs permits dest evidence
  have only : evidence = {early} := by
    ext r
    constructor
    · rintro ⟨i, recorded, success⟩
      obtain ⟨chosen, eligible⟩ := (View.display_succeeded_iff _ _).mp success
      obtain ⟨_, _, members, _⟩ := (mem_published_iff ..).mp eligible
      obtain ⟨job, present, _⟩ := members ⟨(), by simp⟩
      cases i
      · exact (Option.some.inj recorded).symm
      · have eq : late = r := Option.some.inj recorded
        subst r
        simp [late, Discovery.lookup] at present
    · rintro (rfl : r = early)
      refine ⟨false, rfl, (View.display_succeeded_iff _ _).mpr ⟨fun _ _ => (), ?_⟩⟩
      apply (mem_published_iff ..).mpr
      refine ⟨by simp, fun _ _ _ h => h, ?_, ?_⟩
      · intro n
        exact ⟨(), rfl, fun _ => some (fun _ => some ()), Set.mem_univ _, (), rfl, fun _ => rfl⟩
      · apply (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
        exact ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, fun _ _ _ h => False.elim h⟩
  rw [only]
  simp [early, late, Discovery.lookup, outstanding, discharged, permits]

end Hydra.StandingDemand
