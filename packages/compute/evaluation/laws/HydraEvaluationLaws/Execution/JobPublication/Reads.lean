module

public import HydraEvaluationLaws.Execution.JobPublication
public import HydraEvaluationLaws.Execution.JobPublication.Retained
public import HydraAuthorityLaws.Execution.Service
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
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  have replies (answer : Name → Artifact) :
      (((rows.map Prod.fst).map answer : List Artifact) : Stream'.Seq Artifact).take
        (rows.map Prod.snd).length = rows.map Prod.snd ↔
      ∀ row ∈ rows, answer row.1 = row.2 := by
    have same : (rows.map Prod.snd).length = ((rows.map Prod.fst).map answer).length := by simp
    rw [same, take_all, List.map_map, List.map_eq_map_iff]
    rfl
  constructor
  · rintro ⟨_, ⟨⟨⟨s, answer⟩, queries⟩, ⟨⟨allowed, _⟩, same⟩, rfl⟩, observed⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨answer, allowed, (replies answer).mp observed⟩
  · rintro ⟨answer, allowed, seen⟩
    exact ⟨_, ⟨((source, answer), rows.map Prod.fst), ⟨⟨allowed, trivial⟩, rfl⟩, rfl⟩,
      (replies answer).mpr seen⟩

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
  have usable (roots : Set Bool) :
      AddressedClosure.usable view.references view.resolve view.accepted roots :=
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
  constructor
  · rintro ⟨_, ⟨answer, ⟨⟨r, admitted, terminal, chainOk, supplies⟩, usable⟩, eq⟩, seen⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨rfl, ⟨r, admitted, terminal, chainOk, ?_⟩, ?_⟩
    · intro row member
      exact (supplies row.1).trans (congrArg some (seen row member))
    · intro row member
      rw [← seen row member]
      exact (usable_range_iff view answer).mp usable row.1
  · rintro ⟨rfl, ⟨r, admitted, terminal, chainOk, supplies⟩, usable⟩
    choose answer valid using covered
    have values (n : names) : r.output terminal n = some (answer n) := supplies _ (valid n)
    refine ⟨answer, ⟨answer, ⟨⟨r, admitted, terminal, chainOk, values⟩,
      (usable_range_iff view answer).mpr (fun n => usable _ (valid n))⟩, rfl⟩, ?_⟩
    intro row member
    exact Option.some.inj ((values row.1).symm.trans (supplies row member))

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
      AddressedClosure.usable view.references view.resolve (view.accepted \ collected)
        (Set.range answer) ↔
      AddressedClosure.usable view.references view.resolve view.accepted (Set.range answer) ∧
        Disjoint (Availability.referenceClosure view.resolved.refersTo
          {a | a ∈ rows.map Prod.snd}) collected := by
    have roots : {a | a ∈ rows.map Prod.snd} = Set.range answer := by
      ext a
      rw [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨row, member, rfl⟩
        exact ⟨row.1, seen row member⟩
      · rintro ⟨n, rfl⟩
        obtain ⟨a, member⟩ := covered n
        exact ⟨(n, a), member, (seen _ member).symm⟩
    simp only [roots, AddressedClosure.usable_iff_resolved_usable_and_total
      view.references view.resolve _ _ view.resolved.refersTo (fun _ _ => Iff.rfl),
      Availability.usable_iff, Set.subset_sdiff, and_right_comm]
  unfold permitted
  rw [mem_reads_iff, mem_reads_iff]
  constructor
  · rintro ⟨answer, ⟨job, lookup, valid, present⟩, seen⟩
    obtain ⟨before, misses⟩ := (usable answer seen).mp present
    exact ⟨⟨answer, ⟨job, lookup, valid, before⟩, seen⟩, misses⟩
  · rintro ⟨⟨answer, ⟨job, lookup, valid, before⟩, seen⟩, misses⟩
    exact ⟨answer, ⟨job, lookup, valid, (usable answer seen).mpr ⟨before, misses⟩⟩, seen⟩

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
    ⟨{false}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ _ h => False.elim h⟩, ?_⟩
  intro seen
  obtain ⟨answer, valid, _⟩ :=
    (mem_reads_iff results source [(first, false), (first, false)]).mp seen
  unfold results at valid
  rw [mem_cited_publication_iff] at valid
  obtain ⟨_, _, ⟨_, (rfl : _ = only), _, _, supplies⟩, _, roots, accepted, _⟩ := valid
  let second : names := ⟨true, trivial⟩
  have supplied : true = answer second := Option.some.inj (supplies second)
  have present : answer second = false := accepted (roots (Set.mem_range_self second))
  exact Bool.noConfusion (supplied.trans present)

end Hydra.JobPublication
