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
  exact ⟨fun ⟨s, u, p, ok⟩ => by rw [List.toFinset_eq_of_perm _ _ p] at ok; obtain ⟨c, acc⟩ := ok; rw [mem_published_iff] at acc; exact ⟨s, u, p, acc.1, acc.2.1, c, acc.2.2⟩,
    fun ⟨s, u, p, co, g, c, m, us⟩ => ⟨s, u, p, by rw [List.toFinset_eq_of_perm _ _ p]; exact ⟨c, (mem_published_iff ..).mpr ⟨co, g, m, us⟩⟩⟩⟩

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
    exact omitted ((complete : (↑observed : Set Name) = inventory).symm ▸ required :
      missing ∈ (↑observed : Set Name))
  · exact prior.2.1

/-- Two cuts of a destination each supply one of the requested artifacts.
Both have empty reference lists. Neither cut can supply the pair. -/
public theorem separate_destinations :
    let usable := fun (cut : Bool) (roots : Set Bool) =>
      AddressedClosure.usable (fun _ => (∅ : Set Unit)) (fun _ => none) {cut} roots
    (∀ artifact, ∃ cut, usable cut {artifact}) ∧
      ¬ ∃ cut, usable cut {false, true} := by
  intro usable
  refine ⟨fun a => ⟨a, (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr ⟨{a}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ _ h => False.elim h⟩⟩,
    fun ⟨cut, both⟩ => by
      obtain ⟨_, roots, acc, _⟩ := (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mp both
      have only : ({false, true} : Set Bool) ⊆ {cut} := roots.trans acc
      cases cut <;> simp at only⟩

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
  rw [View.display, JobsetObservation.allRequired_conflict_iff]
  exact ⟨fun ⟨_, h⟩ => h.2.1 (.inl failure), ⟨fun h => h.1, fun h => ⟨h, .inl failure⟩⟩⟩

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
  have accepts : history.Accepts () later := ⟨rfl, fun n _ h => by cases n <;> simp_all [result, later]⟩
  refine ⟨(mem_published_iff ..).mpr ⟨by simp [required], fun n _ r => by cases n <;> simp [result] at r,
      fun n => ⟨(), by rw [Discovery.lookup_present_iff, Finset.mem_singleton.mp n.property]; rfl,
        fun _ => some (fun _ => some ()), Set.mem_univ _, (), rfl, fun _ => rfl⟩,
      (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr ⟨{()}, fun _ _ => Set.mem_singleton (), Set.Subset.rfl, fun _ _ _ h => False.elim h⟩⟩,
    by simp [MembershipHistory.record, accepts], fun h => ((mem_published_iff ..).mp h).2.1 true () rfl trivial⟩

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
  have only : evidence = {early} := Set.ext fun r => ⟨fun ⟨i, rec, suc⟩ => by
      obtain ⟨_, elig⟩ := (View.display_succeeded_iff _ _).mp suc
      obtain ⟨_, pres, _⟩ := ((mem_published_iff ..).mp elig).2.2.1 ⟨(), by simp⟩
      cases i
      · exact (Option.some.inj rec).symm
      · cases Option.some.inj rec; simp [late, Discovery.lookup] at pres,
    fun h => h ▸ ⟨false, rfl, (View.display_succeeded_iff _ _).mpr ⟨fun _ _ => (), (mem_published_iff ..).mpr
        ⟨by simp, fun _ _ _ h => h, fun _ => ⟨(), rfl, fun _ => some (fun _ => some ()), Set.mem_univ _, (), rfl, fun _ => rfl⟩,
          (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, fun _ _ _ h => False.elim h⟩⟩⟩⟩⟩
  rw [only]; simp [early, late, Discovery.lookup, outstanding, discharged, permits]

end Hydra.StandingDemand
