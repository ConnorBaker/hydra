module

public import HydraExecutionLaws.Release
public import HydraExecutionLaws.JobPublication
import all HydraExecutionLaws.Release
import all HydraExecutionLaws.JobPublication
import all HydraIngestion.MembershipHistory
import all HydraStoreApi.AddressedClosure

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
      history.lookup invocation n = some (result.source, job) ↔
        result.discovery.lookup n = .present job := by
    simp [MembershipHistory.lookup, recorded, Result.membership_iff_lookup]
  constructor
  · rintro ⟨complete, consistent, answers⟩
    refine ⟨complete, fun n d report bad =>
      consistent (.inl ⟨n, d, report, bad⟩), ?_, ?_⟩
    · intro n
      obtain ⟨job, member, admissible, _⟩ := answers n
      exact ⟨job, (lookup _ _).mp member, admissible⟩
    · intro n
      obtain ⟨_, _, _, usable⟩ := answers n
      exact usable
  · rintro ⟨complete, good, members, usable⟩
    refine ⟨complete, ?_, ?_⟩
    · rintro (⟨n, d, report, bad⟩ | ⟨n, hn, missing⟩)
      · exact good n d report bad
      · obtain ⟨job, present, _⟩ := members ⟨n, hn⟩
        change result.discovery.lookup n = .present job at present
        simp [published, present] at missing
    · intro n
      obtain ⟨job, member, admissible⟩ := members n
      exact ⟨job, (lookup _ _).mpr member, admissible, usable n⟩

/-- The finite checks used by a release scan account for exactly the selected
names. Distinct observed rows also rule out a duplicate in the selection. -/
public theorem scan_names_iff (selected observed : List Name) :
    (observed.length = selected.length ∧ observed.Nodup ∧ observed ⊆ selected) ↔
      selected.Nodup ∧ observed.Perm selected := by
  constructor
  · rintro ⟨count, unique, included⟩
    have perm := (List.subperm_of_subset unique included).perm_of_length_le count.ge
    exact ⟨perm.nodup unique, perm⟩
  · rintro ⟨unique, perm⟩
    exact ⟨perm.length_eq, perm.symm.nodup unique, perm.subset⟩

/-- Check a scan against a pinned source and an independent policy inventory.
The observed names may arrive in any order. The admissible answers must be
for this recorded result and usable together at the given destination.
A reader must still justify how the scan and result were obtained. -/
public theorem scan_published_iff [DecidableEq Name] (recorded : history invocation = some result)
    (expected : Id × Key) (selected observed : List Name) :
    ((result.source.id, result.source.effectiveInputs) = expected ∧
      (observed.length = selected.length ∧ observed.Nodup ∧ observed ⊆ selected) ∧
      (published history invocation result inventory fatal allowed root asDerivation
        chain names destination facts recorded).display observed.toFinset = .succeeded) ↔
      (result.source.id, result.source.effectiveInputs) = expected ∧
      selected.Nodup ∧ observed.Perm selected ∧
      (↑selected.toFinset : Set Name) = inventory ∧
      (∀ n d, result.discovery.report n = some (.error d) → ¬ fatal n d) ∧
      ∃ chosen : (n : selected.toFinset) → (names n.val) → Artifact,
        (∀ n : selected.toFinset, ∃ job, result.discovery.lookup n.val = .present job ∧
          chosen n ∈ Realization.admissibleResults (allowed result.source job) asDerivation
            (root job) (chain n.val) (names n.val) facts) ∧
        AddressedClosure.usable destination.references destination.resolve destination.accepted
          (⋃ n : selected.toFinset, Set.range (chosen n)) := by
  rw [scan_names_iff, and_assoc, View.display_succeeded_iff]
  have same (p : observed.Perm selected) : observed.toFinset = selected.toFinset := by
    ext n
    simpa only [List.mem_toFinset] using p.mem_iff (a := n)
  constructor
  · rintro ⟨source, unique, perm, ok⟩
    rw [same perm] at ok
    obtain ⟨chosen, accepted⟩ := ok
    rw [mem_published_iff] at accepted
    exact ⟨source, unique, perm, accepted.1, accepted.2.1, chosen, accepted.2.2⟩
  · rintro ⟨source, unique, perm, complete, good, chosen, members, usable⟩
    refine ⟨source, unique, perm, ?_⟩
    rw [same perm]
    exact ⟨chosen, (mem_published_iff ..).mpr ⟨complete, good, members, usable⟩⟩

/-- If a constituent and its edge both disappear, the surviving rows can
pass against their own inventory. Keeping the same evidence and restoring
an independently required name leaves that partial manifest pending. -/
public theorem missing_constituent [DecidableEq Name] (recorded : history invocation = some result)
    (observed : Finset Name) {missing : Name} (required : missing ∈ inventory)
    (omitted : missing ∉ observed)
    (mirrored : (published history invocation result ↑observed fatal allowed root asDerivation
      chain names destination facts recorded).display observed = .succeeded) :
    (published history invocation result inventory fatal allowed root asDerivation
      chain names destination facts recorded).display observed = .pending := by
  obtain ⟨_, prior⟩ := (View.display_succeeded_iff ..).mp mirrored
  apply View.pending_of_open
  · intro complete
    change (↑observed : Set Name) = inventory at complete
    exact omitted (complete.symm ▸ required : missing ∈ (↑observed : Set Name))
  · exact prior.2.1

/-- Two cuts of a destination each supply one of the requested artifacts.
Both have empty reference lists. Neither cut can supply the pair. -/
public theorem separate_destinations :
    let usable := fun (cut : Bool) (roots : Set Bool) =>
      AddressedClosure.usable (fun _ => (∅ : Set Unit)) (fun _ => none) {cut} roots
    (∀ artifact, ∃ cut, usable cut {artifact}) ∧
      ¬ ∃ cut, usable cut {false, true} := by
  intro usable
  constructor
  · intro artifact
    refine ⟨artifact, (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
      ⟨{artifact}, Set.Subset.rfl, Set.Subset.rfl, ?_⟩⟩
    exact fun _ _ _ address => False.elim address
  · rintro ⟨cut, both⟩
    obtain ⟨_, roots, accepted, _⟩ :=
      (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mp both
    have only : ({false, true} : Set Bool) ⊆ {cut} := roots.trans accepted
    cases cut <;> simp at only

/-- A fatal diagnostic elsewhere in the tree blocks release even if every
requested job already has an accepted answer. In that case the display
exposes conflicting support instead of suppressing the earlier evidence. -/
public theorem fatal_diagnostic [DecidableEq Name] (recorded : history invocation = some result)
    (required : Finset Name) {n : Name} {d : Diagnostic}
    (report : result.discovery.report n = some (.error d)) (bad : fatal n d) :
    let v := published history invocation result inventory fatal allowed root
      asDerivation chain names destination facts recorded
    ¬ (v.eligible required).Nonempty ∧
      (v.display required = .inconsistent ↔
        (↑required : Set Name) = inventory ∧ ∀ m ∈ required, (v.results m).Nonempty) := by
  intro v
  have failure : v.failed := ⟨n, d, report, bad⟩
  refine ⟨fun ⟨_, h⟩ => h.2.1 (.inl failure), ?_⟩
  rw [View.display, JobsetObservation.allRequired_conflict_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, .inl failure⟩⟩

end Hydra.Release
