module

public import HydraAuthorityLaws.Execution.Release
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraEvaluationLaws.Execution.JobPublication
import all HydraAuthorityLaws.Execution.Release
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraEvaluationLaws.MembershipHistory
import all HydraStoreApi.AddressedClosure
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreApi.Realization
import all HydraStoreApi.Evaluation

/-! Require exactly the independently specified jobs in one invocation.
Each job may use its own admissible realization, but the complete release
must be usable in a single destination observation. -/

namespace Hydra.Release

open Evaluation JobPublication

variable {Name Job Diagnostic Invocation Id Key Provenance : Type*}
variable {Fact Derivation Output Artifact Address : Type*}

/-- In one observation the union of all requested roots is usable exactly
when each family is usable. This includes an empty family of requests. -/
public theorem usable_iUnion {Index : Type*} (destination : DestinationObservation Artifact Address)
    (roots : Index → Set Artifact) :
    AddressedClosure.usable destination.references destination.resolve destination.accepted
      (⋃ i, roots i) ↔
    ∀ i, AddressedClosure.usable destination.references destination.resolve destination.accepted
      (roots i) := by
  simp only [AddressedClosure.usable, Availability.usable_iff_subset_usableRoots,
    Set.image_iUnion, Set.iUnion_subset_iff]

variable (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (result : Result Id Key Provenance Name Job Diagnostic)
    (inventory : Set Name) (fatal : Name → Diagnostic → Prop)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation)
    (chain : Name → List Output) (names : Name → Set Output)
    (destination : DestinationObservation Artifact Address) (facts : Set Fact)

/-- Check an enumerated manifest against the policy inventory. A covered
absence or a diagnostic at a required name rules out that member. A separate
policy decides which diagnostics elsewhere invalidate discovery. -/
public def published (_recorded : history invocation = some result) :
    View (fun n : Name => (names n) → Artifact) where
  accounted required := (↑required : Set Name) = inventory
  failed := ∃ n d, result.discovery.report n = some (.error d) ∧ fatal n d
  impossible := {n | result.discovery.lookup n = .absent ∨
    ∃ d, result.discovery.lookup n = .error d}
  results n := {answer | (result.source, answer) ∈ citedResults history invocation n
    (fun source job => directResults (allowed source job) asDerivation (root job)
      (chain n) (names n) destination) facts}

/-- Eligibility asks for exactly the declared inventory, no fatal diagnostic,
one successful report and admitted realization per job, and simultaneous
destination usability. The source is the recorded invocation's input. -/
public theorem mem_published_iff (recorded : history invocation = some result)
    (required : Finset Name) (chosen : (n : required) → (names n.val) → Artifact) :
    chosen ∈ (published history invocation result inventory fatal allowed root
      asDerivation chain names destination facts recorded).eligible required ↔
    (↑required : Set Name) = inventory ∧
    (∀ n d, result.discovery.report n = some (.error d) → ¬ fatal n d) ∧
    (∀ n : required, ∃ job, result.discovery.lookup n.val = .present job ∧
      chosen n ∈ Realization.admissibleResults (allowed result.source job) asDerivation
        (root job) (chain n.val) (names n.val) facts) ∧
    AddressedClosure.usable destination.references destination.resolve destination.accepted
      (⋃ n : required, Set.range (chosen n)) := by
  rw [usable_iUnion]
  have lookup (n : Name) (job : Job) :
      history.lookup invocation n = some (result.source, job) ↔ result.discovery.lookup n = .present job := by
    simp [MembershipHistory.lookup, recorded, Result.membership_iff_lookup]
  exact ⟨fun ⟨c, co, ans⟩ => ⟨c, fun n d r b => co (.inl ⟨n, d, r, b⟩),
      fun n => ⟨(ans n).choose, (lookup _ _).mp (ans n).choose_spec.1, (ans n).choose_spec.2.1⟩, fun n => (ans n).choose_spec.2.2⟩,
    fun ⟨c, g, mem, us⟩ => ⟨c, (Or.elim · (fun ⟨n, d, r, b⟩ => g n d r b)
      (fun ⟨n, hn, m⟩ => by obtain ⟨j, p, _⟩ := mem ⟨n, hn⟩; change result.discovery.lookup n = .present j at p; simp [published, p] at m)),
      fun n => let ⟨j, m, a⟩ := mem n; ⟨j, (lookup _ _).mpr m, a, us n⟩⟩⟩

/-- The finite checks used by a release scan account for exactly the selected
names. Distinct observed rows also rule out a duplicate in the selection. -/
public theorem scan_names_iff (selected observed : List Name) :
    (observed.length = selected.length ∧ observed.Nodup ∧ observed ⊆ selected) ↔
      selected.Nodup ∧ observed.Perm selected :=
  ⟨fun ⟨c, u, inc⟩ => let p := (List.subperm_of_subset u inc).perm_of_length_le c.ge; ⟨p.nodup u, p⟩,
    fun ⟨u, p⟩ => ⟨p.length_eq, p.symm.nodup u, p.subset⟩⟩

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
  refine ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun ⟨clean, usable⟩ => ⟨eligible.1, clean, fun n => ?_, usable⟩⟩
  obtain ⟨job, present, admitted⟩ := eligible.2.2.1 n
  have kept := history.lookup_foldl_record_preserved records (show history.lookup invocation n.val = some (prior.source, job) by
    simp [MembershipHistory.lookup, recorded, Result.membership_iff_lookup, present])
  simp only [MembershipHistory.lookup, updated, Option.bind_some, Result.membership_iff_lookup] at kept
  exact ⟨job, kept.2, kept.1 ▸ preserved n job present admitted⟩

end Hydra.Release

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
  exact ⟨fun ⟨r, ⟨i, rec, c, inv, g, m, u⟩, src⟩ => ⟨i, r, rec, src, inv, g, c, m, u⟩,
    fun ⟨i, r, rec, src, inv, g, c, m, u⟩ => ⟨r, ⟨i, rec, c, inv, g, m, u⟩, src⟩⟩

end Hydra.StandingDemand
