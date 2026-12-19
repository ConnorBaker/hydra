module

public import HydraEvaluationLaws.Execution.PublishedRelease
import all HydraEvaluationLaws.MembershipHistory
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreApi.Realization

/-! Eligibility of a fixed selection across discovery and destination observations. -/

namespace Hydra.Release

open Evaluation JobPublication

variable {Name Job Diagnostic Invocation Id Key Provenance : Type*}
variable {Fact Derivation Output Artifact Address : Type*}

/-- After any finite sequence of proposed records, a previously eligible
selection whose answers remain admissible requires just two further checks.
A fatal report anywhere blocks release, and the roots must be usable together. -/
public theorem mem_published_foldl_record_iff
    {history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic}
    {invocation : Invocation} {prior current : Result Id Key Provenance Name Job Diagnostic}
    {inventory : Set Name} {fatal : Name → Diagnostic → Prop}
    {allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact)}
    {root : Job → Derivation} {asDerivation : Artifact → Option Derivation}
    {chain : Name → List Output} {names : Name → Set Output}
    {before : DestinationObservation Artifact Address} {facts laterFacts : Set Fact}
    {required : Finset Name} {chosen : (n : required) → (names n.val) → Artifact}
    {recorded : history invocation = some prior}
    (eligible : chosen ∈ (published history invocation prior inventory fatal allowed root
      asDerivation chain names before facts recorded).eligible required)
    (records : List (Invocation × Result Id Key Provenance Name Job Diagnostic))
    (updated : records.foldl (fun h (i, r) => h.record i r) history invocation = some current)
    (preserved : ∀ (n : required) job, prior.discovery.lookup n.val = .present job →
      chosen n ∈ Realization.admissibleResults (allowed prior.source job) asDerivation
        (root job) (chain n.val) (names n.val) facts →
      chosen n ∈ Realization.admissibleResults (allowed prior.source job) asDerivation
        (root job) (chain n.val) (names n.val) laterFacts)
    (destination : DestinationObservation Artifact Address) :
    chosen ∈ (published _ invocation current inventory fatal allowed root
      asDerivation chain names destination laterFacts updated).eligible required ↔
    (∀ n d, current.discovery.report n = some (.error d) → ¬ fatal n d) ∧
    AddressedClosure.usable destination.references destination.resolve destination.accepted
      (⋃ n : required, Set.range (chosen n)) := by
  rw [mem_published_iff] at eligible ⊢
  refine ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun ⟨clean, usable⟩ =>
    ⟨eligible.1, clean, ?_, usable⟩⟩
  intro n
  obtain ⟨job, present, admitted⟩ := eligible.2.2.1 n
  have old : history.lookup invocation n.val = some (prior.source, job) := by
    simp [MembershipHistory.lookup, recorded, Result.membership_iff_lookup, present]
  have kept := history.lookup_foldl_record_preserved records old
  simp only [MembershipHistory.lookup, updated, Option.bind_some,
    Result.membership_iff_lookup] at kept
  exact ⟨job, kept.2, kept.1 ▸ preserved n job present admitted⟩

/-- A fatal report at the other name can invalidate a one-job release
without changing the requested job, its evidence or the destination. -/
public theorem late_fatal_report :
    let result (extra : Option (Except Unit Unit)) : Result Unit Unit Unit Bool Unit Unit :=
      ⟨⟨(), (), ()⟩, ⟨fun n => if n then extra else some (.ok ()), ∅⟩⟩
    let history : MembershipHistory Unit Unit Unit Unit Bool Unit Unit :=
      fun _ => some (result none)
    let later := result (some (.error ()))
    let destination : DestinationObservation Unit Unit := ⟨fun _ => ∅, fun _ => none, {()}⟩
    let release := fun h r recorded =>
      published h () r {false} (fun _ _ => True) (fun _ _ => fun _ => Set.univ)
        (fun _ => ()) (fun _ => none) (fun _ => []) (fun _ => (Set.univ : Set Unit))
        destination (∅ : Set Unit) recorded
    let required : Finset Bool := {false}
    let chosen := fun (_ : required) (_ : (Set.univ : Set Unit)) => ()
    chosen ∈ (release history (result none) rfl).eligible required ∧
      ∃ updated : history.record () later () = some later,
        chosen ∉ (release (history.record () later) later updated).eligible required := by
  intro result history later destination release required chosen
  constructor
  · unfold release
    rw [mem_published_iff]
    refine ⟨by simp [required], ?_, ?_, ?_⟩
    · intro n d report
      cases n <;> simp [result] at report
    · intro n
      have eq : n.val = false := Finset.mem_singleton.mp n.property
      refine ⟨(), ?_, fun _ => some (fun _ => some ()),
        Set.mem_univ _, (), rfl, fun _ => rfl⟩
      rw [Discovery.lookup_present_iff, eq]
      rfl
    · apply (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
      refine ⟨{()}, ?_, Set.Subset.rfl, fun _ _ _ address => False.elim address⟩
      exact fun _ _ => Set.mem_singleton ()
  · have accepts : history.Accepts () later := by
      refine ⟨rfl, ?_⟩
      intro n answer report
      cases n
      · exact report
      · contradiction
    refine ⟨by simp [MembershipHistory.record, accepts], ?_⟩
    unfold release
    rw [mem_published_iff]
    exact fun h => h.2.1 true () rfl trivial

end Hydra.Release
