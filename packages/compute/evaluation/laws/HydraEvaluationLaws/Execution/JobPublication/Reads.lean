module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraAuthorityLaws.Execution.Service
public import Mathlib.Topology.Constructions
import HydraStoreLaws.Execution.PublicationCompletion
import HydraStoreLaws.AdmissibleRealization
import HydraEvaluationLaws.Execution.PublishedRelease
import all HydraStoreApi.AdmissibleRealization
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraEvaluationLaws.MembershipHistory
import all HydraStoreApi.Realization

/-! Reading the selected outputs of one successful publication. The caller
pins the source and asks for names in order, possibly with repetitions. -/

namespace Hydra.JobPublication

variable {Source Name Artifact Address : Type*}

/-- One attributed answer supplies the entire ordered sequence of replies.
The input fixes both the expected source and the sequence of queries.
Without an answer at that source even the empty prefix is absent. -/
public def reads (results : Set (Source × (Name → Artifact))) (source : Source)
    (queries : List Name) : Set (List Artifact) :=
  Service.prefixes (Service.denotation (results ×ˢ (Set.univ : Set (List Name)))
    (fun h => (h.1.1, h.2)) (fun h => h.2.map h.1.2) (source, queries))

/-- A complete exchange needs one answer explaining every row. -/
public theorem mem_reads_iff (results : Set (Source × (Name → Artifact))) (source : Source)
    (rows : List (Name × Artifact)) :
    rows.map Prod.snd ∈ reads results source (rows.map Prod.fst) ↔
      ∃ answer, (source, answer) ∈ results ∧ ∀ row ∈ rows, answer row.1 = row.2 := by
  have take_all (xs : List Artifact) : (xs : Stream'.Seq Artifact).take xs.length = xs := by
    induction xs with | nil => simp | cons _ _ ih => simp [ih]
  have replies (answer : Name → Artifact) :
      (((rows.map Prod.fst).map answer : List Artifact) : Stream'.Seq Artifact).take
        (rows.map Prod.snd).length = rows.map Prod.snd ↔ ∀ row ∈ rows, answer row.1 = row.2 := by
    have same : (rows.map Prod.snd).length = ((rows.map Prod.fst).map answer).length := by simp
    rw [same, take_all, List.map_map, List.map_eq_map_iff]; rfl
  exact ⟨fun ⟨_, ⟨⟨⟨s, answer⟩, _⟩, ⟨⟨allowed, _⟩, same⟩, rfl⟩, obs⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same; exact ⟨answer, allowed, (replies answer).mp obs⟩,
    fun ⟨answer, allowed, seen⟩ =>
      ⟨_, ⟨((source, answer), rows.map Prod.fst), ⟨⟨allowed, trivial⟩, rfl⟩, rfl⟩, (replies answer).mpr seen⟩⟩

/-- At a single destination observation the whole answer is usable exactly
when each named output is usable, even if several names share one root. -/
public theorem usable_range_iff (view : DestinationObservation Artifact Address)
    (answer : Name → Artifact) :
    AddressedClosure.usable view.references view.resolve view.accepted (Set.range answer) ↔
      ∀ n, AddressedClosure.usable view.references view.resolve view.accepted {answer n} := by
  simpa using Release.usable_iUnion view (fun n => {answer n})

/-- Even at one receiving observation with both leaves usable, separate
allowed interpretations can disagree. Each allowed bundle assigns the
same leaf to both names. The mixed answer never belongs to one bundle. -/
public theorem incompatible_singletons :
    ∃ (allowed : Demand Unit (Hydra.Realization.Interpretation Unit Bool Bool))
      (view : DestinationObservation Bool Bool),
      (∀ i, (fun _ => i) ∈ directResults allowed (fun _ => none) () [] {i} view ∅) ∧
      AddressedClosure.usable view.references view.resolve view.accepted Set.univ ∧
      (fun i : ↥(Set.univ : Set Bool) => i.val) ∉
        directResults allowed (fun _ => none) () [] Set.univ view ∅ := by
  obtain ⟨_, each, mixed⟩ := Realization.compatible_reports_without_joint_answer
  let view : DestinationObservation Bool Bool := ⟨fun _ => ∅, some, Set.univ⟩
  have usable (roots : Set Bool) : AddressedClosure.usable view.references view.resolve view.accepted roots :=
    (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
      ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, by simp [view]⟩
  exact ⟨_, view, fun i => ⟨each i, usable _⟩, usable _, fun joint => mixed joint.1⟩

open Evaluation

variable {Fact Invocation Id Key Provenance JobName Job Diagnostic Derivation Output : Type*}

/-- After any further membership records, check a covering list of reads
against the original citation. A single interpretation and individual root
checks at one destination cut suffice. No output function or joint closure
certificate needs to be supplied. Even an empty selection needs the chain. -/
public theorem published_reads_iff
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {name : JobName} {original : InputObservation Id Key Provenance}
    {job : Job} (observed : history.lookup invocation name = some (original, job))
    (records : List (Invocation × Result Id Key Provenance JobName Job Diagnostic))
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (view : DestinationObservation Artifact Address) (facts : Set Fact)
    (source : InputObservation Id Key Provenance) (rows : List (names × Artifact))
    (covered : ∀ n : names, ∃ a, (n, a) ∈ rows) :
    rows.map Prod.snd ∈ reads (citedResults
      (records.foldl (fun h (i, r) => h.record i r) history) invocation name
      (fun input j => directResults (allowed input j) asDerivation (root j) chain names view)
      facts) source (rows.map Prod.fst) ↔
    source = original ∧
      (∃ interpretation ∈ allowed original job facts, ∃ terminal,
        interpretation.resolveChain asDerivation (root job) chain = some terminal ∧
        ∀ row ∈ rows, interpretation.output terminal row.1 = some row.2) ∧
      ∀ row ∈ rows, AddressedClosure.usable view.references view.resolve view.accepted {row.2} := by
  rw [citedResults_foldl_record history records _ facts observed, mem_reads_iff,
    citedResults_of_lookup history _ facts observed]
  refine ⟨fun ⟨_, ⟨answer, ⟨⟨r, admitted, terminal, chainOk, supplies⟩, usable⟩, eq⟩, seen⟩ => ?_,
    fun ⟨rfl, ⟨r, admitted, terminal, chainOk, supplies⟩, usable⟩ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl, ⟨r, admitted, terminal, chainOk, fun row m => (supplies row.1).trans (congrArg some (seen row m))⟩,
      fun row m => (seen row m) ▸ (usable_range_iff view answer).mp usable row.1⟩
  · choose answer valid using covered
    have values (n : names) : r.output terminal n = some (answer n) := supplies _ (valid n)
    exact ⟨answer, ⟨answer, ⟨⟨r, admitted, terminal, chainOk, values⟩,
      (usable_range_iff view answer).mpr (fun n => usable _ (valid n))⟩, rfl⟩,
      fun row m => Option.some.inj ((values row.1).symm.trans (supplies row m))⟩

/-- Holding declarations and address resolutions fixed, collection preserves
a covering exchange exactly when it misses every artifact reachable from
the replies. This is a test of usability, independent of active pins. -/
public theorem published_reads_after_collection_iff
    (history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (view : DestinationObservation Artifact Address) (facts : Set Fact)
    (source : InputObservation Id Key Provenance) (rows : List (names × Artifact))
    (covered : ∀ n : names, ∃ a, (n, a) ∈ rows) (collected : Set Artifact) :
    let permitted := fun destination => rows.map Prod.snd ∈ reads (citedResults history
      invocation name (fun input j =>
        directResults (allowed input j) asDerivation (root j) chain names destination)
      facts) source (rows.map Prod.fst)
    permitted {view with accepted := view.accepted \ collected} ↔
      permitted view ∧ Disjoint (Availability.referenceClosure view.resolved.refersTo
        {a | a ∈ rows.map Prod.snd}) collected := by
  intro permitted
  have usable (answer : names → Artifact) (seen : ∀ row ∈ rows, answer row.1 = row.2) :
      AddressedClosure.usable view.references view.resolve (view.accepted \ collected) (Set.range answer) ↔
      AddressedClosure.usable view.references view.resolve view.accepted (Set.range answer) ∧
        Disjoint (Availability.referenceClosure view.resolved.refersTo {a | a ∈ rows.map Prod.snd}) collected := by
    have roots : {a | a ∈ rows.map Prod.snd} = Set.range answer := by
      ext a; rw [Set.mem_ofPred_eq, List.mem_map]
      exact ⟨fun ⟨r, m, eq⟩ => ⟨r.1, eq ▸ seen r m⟩, fun ⟨n, eq⟩ => let ⟨a, m⟩ := covered n; ⟨(n, a), m, eq ▸ (seen _ m).symm⟩⟩
    simp only [roots, AddressedClosure.usable_iff_resolved_usable_and_total
      view.references view.resolve _ _ view.resolved.refersTo (fun _ _ => Iff.rfl),
      Availability.usable_iff, Set.subset_sdiff, and_right_comm]
  unfold permitted; rw [mem_reads_iff, mem_reads_iff]
  exact ⟨fun ⟨a, ⟨j, l, v, p⟩, s⟩ => let ⟨b, m⟩ := (usable a s).mp p; ⟨⟨a, ⟨j, l, v, b⟩, s⟩, m⟩,
    fun ⟨⟨a, ⟨j, l, v, b⟩, s⟩, m⟩ => ⟨a, ⟨j, l, v, (usable a s).mpr ⟨b, m⟩⟩, s⟩⟩

/-- The same usable output is reported twice for a two-output selection.
Both rows agree with the only permitted interpretation, but the omitted
output is unavailable in this view. -/
public theorem duplicate_hides_missing_output :
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    let history : MembershipHistory Unit Unit Unit Unit Unit Unit Unit :=
      fun _ => some ⟨source, ⟨fun _ => some (.ok ()), ∅⟩⟩
    let names : Set Bool := Set.univ
    let first : names := ⟨false, trivial⟩
    let view : DestinationObservation Bool Unit := ⟨fun _ => ∅, fun _ => none, {false}⟩
    let only : Realization.Interpretation Unit Bool Bool := fun _ => some some
    let results := citedResults history () () (fun _ _ =>
      directResults (fun _ => {only}) (fun _ => none) () [] names view) (∅ : Set Unit)
    history.lookup () () = some (source, ()) ∧
      only.resolveChain (fun _ => none) () [] = some () ∧
      only.output () first = some false ∧
      AddressedClosure.usable view.references view.resolve view.accepted {false} ∧
      [false, false] ∉ reads results source [first, first] := by
  intro source history names first view only results
  refine ⟨rfl, rfl, rfl, (AddressedClosure.usable_iff_exists_closed_subset ..).mpr
    ⟨{false}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ _ h => False.elim h⟩, fun seen => ?_⟩
  obtain ⟨_, valid, _⟩ := (mem_reads_iff results source [(first, false), (first, false)]).mp seen
  unfold results at valid; rw [mem_cited_publication_iff] at valid
  obtain ⟨_, _, ⟨_, (rfl : _ = only), _, _, sup⟩, _, rts, acc, _⟩ := valid
  exact Bool.noConfusion ((Option.some.inj (sup ⟨true, trivial⟩)).trans (acc (rts (Set.mem_range_self (⟨true, trivial⟩ : names)))))

section Substitution

/-! Compare permitted observations of one successful publication at a pinned
source. One complete order can test a finite selection, even when there are
many possible answers. The comparison quantifies over all possible replies. -/

/-- One query order tests exactly the joint restriction to the names it visits.
The original answer may depend on the replacement answer, never on the row. -/
public theorem reads_subset_iff (replacement original : Set (Source × (Name → Artifact)))
    (source : Source) (order : List Name) :
    reads replacement source order ⊆ reads original source order ↔
      ∀ answer, (source, answer) ∈ replacement →
        ∃ other, (source, other) ∈ original ∧ ∀ n ∈ order, other n = answer n := by
  refine ⟨fun sub answer permitted => ?_,
    fun preserve _ ⟨_, ⟨⟨⟨s, answer⟩, queries⟩, ⟨⟨permitted, _⟩, same⟩, rfl⟩, seen⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨other, allowed, agrees⟩ := preserve answer permitted
      dsimp only at agrees seen; rw [← List.map_eq_map_iff.mpr agrees] at seen
      exact ⟨_, ⟨((s, other), queries), ⟨⟨allowed, trivial⟩, rfl⟩, rfl⟩, seen⟩⟩
  let rows := order.map fun n => (n, answer n)
  have exchange (results : Set (Source × (Name → Artifact))) :
      rows.map Prod.snd ∈ reads results source order ↔
        ∃ other, (source, other) ∈ results ∧ ∀ n ∈ order, other n = answer n := by
    simpa [rows, Function.comp_def] using mem_reads_iff results source rows
  exact (exchange original).mp (sub ((exchange replacement).mpr ⟨answer, permitted, by simp⟩))

/-- Testing one covering order is equivalent to preserving every finite order,
including repetitions and partial replies. Even the empty order requires an original
publication whenever a replacement answer exists. -/
public theorem covering_reads_iff (replacement original : Set (Source × (Name → Artifact)))
    (source : Source) (order : List Name) (covers : ∀ n, n ∈ order) :
    reads replacement source order ⊆ reads original source order ↔
      ∀ queries, reads replacement source queries ⊆ reads original source queries :=
  ⟨fun sub _queries => (reads_subset_iff ..).mpr fun answer permitted =>
    let ⟨other, allowed, agrees⟩ := (reads_subset_iff ..).mp sub answer permitted
    ⟨other, allowed, fun n _ => agrees n (covers n)⟩, fun all => all order⟩

/-- Even every repeated read of either output alone loses the correlation.
Exactly the orders that ask for both names distinguish an unconstrained
replacement from an original requiring the two values to agree. -/
public theorem separate_reads_miss_correlation :
    let original : Set (Unit × (Bool → Bool)) := {p | p.2 false = p.2 true}
    ∀ order, reads Set.univ () order ⊆ reads original () order ↔
      false ∉ order ∨ true ∉ order := by
  intro original order; rw [reads_subset_iff]
  refine ⟨fun allows => by
      obtain ⟨_, same, agrees⟩ := allows id trivial
      by_cases f : false ∈ order
      · exact .inr fun t => Bool.noConfusion ((agrees false f).symm.trans (same.trans (agrees true t)))
      · exact .inl f,
    fun | .inl m, a, _ => ⟨fun _ => a true, rfl, fun b hb => by cases b <;> simp_all⟩
        | .inr m, a, _ => ⟨fun _ => a false, rfl, fun b hb => by cases b <;> simp_all⟩⟩

/-- Which whole output tables can a caller distinguish at a pinned source?
Give exact artifact identities the discrete topology. Every finite order of
reads is preserved exactly when each replacement answer lies in the closure
of the original answers for that source in the product topology. -/
public theorem reads_subset_iff_subset_closure [TopologicalSpace Artifact] [DiscreteTopology Artifact]
    (replacement original : Set (Source × (Name → Artifact))) (source : Source) :
    (∀ queries, reads replacement source queries ⊆ reads original source queries) ↔
      {answer | (source, answer) ∈ replacement} ⊆ closure {answer | (source, answer) ∈ original} := by
  have basis (answer : Name → Artifact) :
      (nhds answer).HasBasis Set.Finite (fun names => {other | ∀ n ∈ names, other n = answer n}) := by
    rw [nhds_pi, nhds_discrete Artifact]; exact Filter.hasBasis_pi_pure answer
  exact ⟨fun all answer allowed => (mem_closure_iff_nhds_basis (basis answer)).mpr fun names finite =>
      let ⟨other, permitted, same⟩ := (reads_subset_iff ..).mp (all finite.toFinset.toList) answer allowed
      ⟨other, permitted, fun n member => same n (by simpa using member)⟩,
    fun included queries => (reads_subset_iff ..).mpr fun answer allowed =>
      (mem_closure_iff_nhds_basis (basis answer)).mp (included allowed) _ queries.finite_toSet⟩

/-- Finite reads force one original witness for each complete replacement
answer, for every replacement, exactly when the original answer set is closed. -/
public theorem reads_determine_answers_iff [TopologicalSpace Artifact] [DiscreteTopology Artifact]
    (original : Set (Source × (Name → Artifact))) (source : Source) :
    (∀ replacement, (∀ queries, reads replacement source queries ⊆ reads original source queries) →
      ∀ answer, (source, answer) ∈ replacement → (source, answer) ∈ original) ↔
      IsClosed {answer | (source, answer) ∈ original} := by
  simp only [reads_subset_iff_subset_closure]
  exact ⟨fun sound => isClosed_of_closure_subset fun answer limit =>
      sound {(source, answer)} (by simpa using limit) answer rfl,
    fun closed replacement sub answer allowed => by rw [closed.closure_eq] at sub; exact sub allowed⟩

/-- Every finite read can miss a false output somewhere else. The table
returning true everywhere passes all those tests but has no original witness. -/
public theorem finite_reads_miss_answer :
    let original : Set (Unit × (Nat → Bool)) := {p | ∃ i, p.2 i = false}
    let replacement : Set (Unit × (Nat → Bool)) := {((), fun _ => true)}
    (∀ qs, reads replacement () qs ⊆ reads original () qs) ∧ ¬ replacement ⊆ original := by
  intro original replacement
  refine ⟨fun qs => (reads_subset_iff ..).mpr fun a ha => ?_,
    fun sub => by obtain ⟨_, bad⟩ := sub (show ((), fun _ => true) ∈ replacement from rfl); cases bad⟩
  cases (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).2
  obtain ⟨k, bound⟩ := qs.finite_toSet.bddAbove
  exact ⟨fun i => decide (i ≤ k), ⟨k + 1, by simp⟩, fun i hi => decide_eq_true (bound hi)⟩

end Substitution

end Hydra.JobPublication
