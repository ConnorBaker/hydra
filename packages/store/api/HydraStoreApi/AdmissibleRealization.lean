module

public import HydraStoreApi.Demand
public import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Lattice
public import HydraStoreApi.Evaluation
public import HydraStoreApi.Publication

/-! Joint results for a resolved derivation and generated-output request.
The caller supplies the interpretations admitted by its resolved inputs and
acceptance policy. Each answer is supplied by one such interpretation.
-/

namespace Hydra.Realization

variable {Fact Derivation Name Artifact : Type*}

/-- A named answer resolves the generated chain and obtains all requested
outputs from one admitted interpretation. An explicitly requested chain must
resolve even when there are no terminal output names to read. -/
public def admissibleResults (allowed : Demand Fact (Interpretation Derivation Name Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (names : Set Name) : Demand Fact (names → Artifact) :=
  fun facts => {answer | ∃ interpretation ∈ allowed facts, ∃ terminal,
    interpretation.resolveChain asDerivation root chain = some terminal ∧
      ∀ name : names, interpretation.output terminal name = some (answer name)}

/-- Membership in the admissible results is witnessed by one allowed
interpretation resolving the whole chain and supplying every requested name. -/
public theorem mem_admissibleResults_iff
    (allowed : Demand Fact (Interpretation Derivation Name Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (facts : Set Fact) {names : Set Name} (answer : names → Artifact) :
    answer ∈ admissibleResults allowed asDerivation root chain names facts ↔
      ∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          ∀ name : names, interpretation.output terminal name = some (answer name) :=
  Iff.rfl

/-- An answer to a smaller selection is the restriction of a
larger answer exactly when some admitted interpretation supplies the smaller
answer and has defined outputs for all the larger selection's names. -/
public theorem mem_restrict_admissibleResults_iff
    (allowed : Demand Fact (Interpretation Derivation Name Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (facts : Set Fact) {smaller larger : Set Name} (included : smaller ⊆ larger)
    (answer : smaller → Artifact) :
    answer ∈ (fun (full : larger → Artifact) (name : smaller) => full ⟨name, included name.2⟩) ''
      admissibleResults allowed asDerivation root chain larger facts ↔
      ∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          (∀ name : smaller, interpretation.output terminal name = some (answer name)) ∧
          ∀ name ∈ larger, (interpretation.output terminal name).isSome := by
  constructor
  · rintro ⟨full, ⟨interpretation, accepted, terminal, resolved, supplies⟩, rfl⟩
    refine ⟨interpretation, accepted, terminal, resolved, ?_, ?_⟩
    · intro name
      exact supplies ⟨name, included name.2⟩
    · intro name selected
      exact Option.isSome_iff_exists.mpr ⟨_, supplies ⟨name, selected⟩⟩
  · rintro ⟨interpretation, accepted, terminal, resolved, supplies, defined⟩
    let full (name : larger) : Artifact := (interpretation.output terminal name).get
      (defined name name.2)
    have fullSupplies (name : larger) : interpretation.output terminal name = some (full name) :=
      (Option.some_get (defined name name.2)).symm
    refine ⟨full, ⟨interpretation, accepted, terminal, resolved, fullSupplies⟩, ?_⟩
    funext name
    exact Option.some.inj ((fullSupplies ⟨name, included name.2⟩).symm.trans (supplies name))

/-- Reducing the name selection preserves each joint answer's admissibility
under the same interpretation policy, facts, and generated chain. -/
public theorem restrict_admissibleResults
    (allowed : Demand Fact (Interpretation Derivation Name Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (facts : Set Fact) {smaller larger : Set Name} (included : smaller ⊆ larger) :
    (fun (full : larger → Artifact) (name : smaller) => full ⟨name, included name.2⟩) ''
      admissibleResults allowed asDerivation root chain larger facts ⊆
      admissibleResults allowed asDerivation root chain smaller facts := by
  intro answer restricted
  obtain ⟨interpretation, accepted, terminal, resolved, supplies, _⟩ :=
    (mem_restrict_admissibleResults_iff allowed asDerivation root chain facts included answer).mp
      restricted
  exact ⟨interpretation, accepted, terminal, resolved, supplies⟩

/-- The selected part of one derivation’s output graph. Unselected
outputs and observations of other derivations impose no constraints. -/
public def Interpretation.selectedGraph (drv : Derivation) (names : Set Name)
    (i : Interpretation Derivation Name Artifact) : Set (Name × Artifact) :=
  {row | row.1 ∈ names ∧ i.output drv row.1 = some row.2}

/-- Each observed row may have its own admitted interpretation. For more
than one row, require that any two admitted interpretations have an admitted
upper bound on this selection. Recover one answer in the observed order.
An individual requested output needs no such policy restriction. -/
public theorem joint_of_directed_outputs
    (catalog : Set (Interpretation Derivation Name Artifact)) (drv : Derivation)
    (names : List Name) (roots : List Artifact) (nonempty : names ≠ [])
    (each : List.Forall₂ (fun n a => ∃ i ∈ catalog, i.output drv n = some a) names roots)
    (combine : names.tail ≠ [] → DirectedOn
      (fun i j => Interpretation.selectedGraph drv {n | n ∈ names} i ⊆
        Interpretation.selectedGraph drv {n | n ∈ names} j) catalog) :
    ∃ i ∈ catalog, ∃ answer : {n // n ∈ names} → Artifact,
      (∀ n, i.output drv n.val = some (answer n)) ∧ roots = names.attach.map answer := by
  classical
  have seed : catalog.Nonempty := by
    cases each with
    | nil => contradiction
    | cons h _ => obtain ⟨i, ok, _⟩ := h; exact ⟨i, ok⟩
  have joint : ∃ i ∈ catalog, List.Forall₂ (fun n a => i.output drv n = some a) names roots := by
    by_cases one : names.tail = []
    · cases each with
      | nil => contradiction
      | cons h tail =>
        obtain ⟨i, ok, value⟩ := h
        cases tail
        · exact ⟨i, ok, .cons value .nil⟩
        · contradiction
    let pairs := (names.zip roots).toFinset
    let graph := Interpretation.selectedGraph (Artifact := Artifact) drv {n | n ∈ names}
    have cover : (pairs : Set (Name × Artifact)) ⊆ ⋃ i ∈ catalog, graph i := by
      rintro ⟨n, a⟩ member
      have present : (n, a) ∈ names.zip roots := List.mem_toFinset.mp member
      obtain ⟨i, ok, value⟩ := List.forall₂_zip each present
      refine Set.mem_iUnion₂.mpr ⟨i, ok, ?_, value⟩
      change n ∈ names
      rw [← List.map_fst_zip each.length_eq.le]
      exact List.mem_map.mpr ⟨_, present, rfl⟩
    obtain ⟨i, ok, covers⟩ :=
      DirectedOn.exists_mem_subset_of_finset_subset_biUnion seed (combine one) cover
    exact ⟨i, ok, List.forall₂_iff_zip.mpr ⟨each.length_eq, fun h =>
      (covers (List.mem_toFinset.mpr h)).2⟩⟩
  obtain ⟨i, ok, witness⟩ := joint
  have defined (n : {n // n ∈ names}) : ∃ a, i.output drv n.val = some a := by
    obtain ⟨n, found⟩ := n
    rw [← List.map_fst_zip each.length_eq.le] at found
    obtain ⟨⟨_, a⟩, member, rfl⟩ := List.mem_map.mp found
    exact ⟨a, List.forall₂_zip witness member⟩
  choose answer output using defined
  refine ⟨i, ok, answer, output, ?_⟩
  have attached : List.Forall₂ (fun n a => i.output drv n.val = some a) names.attach roots :=
    List.forall₂_map_left_iff (R := fun n a => i.output drv n = some a) (f := Subtype.val)
      (l := names.attach) (u := roots) |>.mp (by simpa using witness)
  apply List.ext_getElem
  · simp [each.length_eq]
  · intro j hj hi
    rw [List.getElem_map]
    exact Option.some.inj ((attached.get (by simpa using hi) hj).symm.trans (output _))

/-- A family of partial observations has a common extension exactly when
every two reports agree where both supply an output. Extension alone places
no acceptance requirements on the combined interpretation. -/
public theorem Interpretation.exists_extension_iff_agree {Index : Type*}
    (reports : Index → Interpretation Derivation Name Artifact) :
    (∃ combined, ∀ i, (reports i).Extends combined) ↔
      ∀ i j d, Set.EqOn ((reports i).output d) ((reports j).output d)
        {name | ((reports i).output d name).isSome ∧ ((reports j).output d name).isSome} := by
  simp only [Interpretation.extends_iff]
  classical
  constructor
  · rintro ⟨combined, extendsAll⟩ i j d name ⟨left, right⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp right
    exact ha.trans (((extendsAll i d name a ha).symm.trans (extendsAll j d name b hb)).trans hb.symm)
  · intro agree
    let merged (d : Derivation) (name : Name) :=
      if h : ∃ i, ((reports i).output d name).isSome then
        (reports h.choose).output d name
      else none
    refine ⟨fun d => some (merged d), ?_⟩
    intro i d name artifact seen
    have present := Option.isSome_iff_exists.mpr ⟨artifact, seen⟩
    have found : ∃ j, ((reports j).output d name).isSome := ⟨i, present⟩
    rw [Interpretation.output_eq]
    change merged d name = some artifact
    rw [show merged d name = (reports found.choose).output d name from dite_eq_left found]
    exact (agree found.choose i d (x := name) ⟨found.choose_spec, present⟩).trans seen

/-- Each singleton report comes from a complete admitted witness. The
reports combine consistently, but the policy allows only witnesses whose
two outputs agree, so the combined answer is inadmissible. -/
public theorem compatible_reports_without_joint_answer :
    let reports : Bool → Interpretation Unit Bool Bool :=
      fun i _ => some fun name => if name = i then some i else none
    let allowed : Demand Unit (Interpretation Unit Bool Bool) :=
      fun _ => Set.range fun i : Bool => fun _ : Unit => some fun _ : Bool => some i
    (∃ combined, ∀ i, (reports i).Extends combined) ∧
      (∀ i, (fun _ => i) ∈ admissibleResults allowed (fun _ => none) () [] {i} ∅) ∧
      (fun name => name.val) ∉ admissibleResults allowed (fun _ => none) () [] Set.univ ∅ := by
  intro reports allowed
  refine ⟨(Interpretation.exists_extension_iff_agree reports).mpr ?_, ?_, ?_⟩
  · intro i j d name both
    simp [reports, Interpretation.output_eq] at both
    rw [← both.1, ← both.2]
  · intro i
    refine ⟨_, ⟨i, rfl⟩, (), Interpretation.resolveChain_nil .., ?_⟩
    intro name
    simp [Interpretation.output_eq]
  · rintro ⟨_, ⟨i, rfl⟩, terminal, _, supplies⟩
    have impossible := supplies ⟨!i, Set.mem_univ _⟩
    cases i <;> simp [Interpretation.output_eq] at impossible

/-- Usability of an admissible answer's artifacts in one destination
observation is equivalent to publication under a witness for that answer. -/
public theorem admissibleResults_usable_iff {Destination Observation : Type*}
    (allowed : Demand Fact (Interpretation Derivation Name Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (facts : Set Fact) {names : Set Name} (answer : names → Artifact)
    (refersTo : Artifact → Artifact → Prop) (available : Destination → Observation → Set Artifact)
    (destination : Destination) (observation : Observation) :
    (answer ∈ admissibleResults allowed asDerivation root chain names facts ∧
      Availability.usable refersTo (available destination observation) (Set.range answer)) ↔
      ∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          (∀ name : names, interpretation.output terminal name = some (answer name)) ∧
          Publication.published interpretation refersTo available terminal names destination observation := by
  have publication (interpretation : Interpretation Derivation Name Artifact) (terminal : Derivation)
      (supplies : ∀ name : names, interpretation.output terminal name = some (answer name)) :
      Publication.published interpretation refersTo available terminal names destination observation ↔
        Availability.usable refersTo (available destination observation) (Set.range answer) := by
    have roots : {artifact | ∃ name ∈ names, interpretation.output terminal name = some artifact} =
        Set.range answer := by
      ext artifact
      constructor
      · rintro ⟨name, requested, selected⟩
        exact ⟨⟨name, requested⟩, Option.some.inj ((supplies ⟨name, requested⟩).symm.trans selected)⟩
      · rintro ⟨name, rfl⟩
        exact ⟨name, name.2, supplies name⟩
    rw [Publication.published_iff, roots]
    apply and_iff_right
    intro name requested
    exact Option.isSome_iff_exists.mpr ⟨_, supplies ⟨name, requested⟩⟩
  constructor
  · rintro ⟨⟨interpretation, accepted, terminal, resolved, supplies⟩, usable⟩
    exact ⟨interpretation, accepted, terminal, resolved, supplies,
      (publication interpretation terminal supplies).mpr usable⟩
  · rintro ⟨interpretation, accepted, terminal, resolved, supplies, published⟩
    exact ⟨⟨interpretation, accepted, terminal, resolved, supplies⟩,
      (publication interpretation terminal supplies).mp published⟩

variable {Id Key Provenance JobName Job Diagnostic Answer : Type*}

/-- Realize the request determined by a reported job, retaining its cited
input source and job name in the answer. The citation is a positive report
and does not require coverage of unreported names. -/
public def citedResults (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) :
    Demand Fact (Evaluation.InputObservation Id Key Provenance × JobName × Answer) :=
  fun facts => {attributed | attributed.1 = evaluation.source ∧ attributed.2.1 = name ∧
    ∃ job, evaluation.discovery.report name = some (.ok job) ∧ attributed.2.2 ∈ realize job facts}

/-- Forgetting attribution yields exactly the answers of a direct request
using the same job resolution, selection, and acceptance policy. This law
requires a positive report for the cited job. -/
public theorem image_citedResults_of_present
    (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) (facts : Set Fact) {job : Job}
    (present : evaluation.discovery.lookup name = .present job) :
    (fun attributed => attributed.2.2) '' citedResults evaluation name realize facts =
      realize job facts := by
  have reported := (Evaluation.Discovery.lookup_present_iff evaluation.discovery name job).mp present
  ext answer
  constructor
  · rintro ⟨attributed, ⟨_, _, other, bound, realized⟩, rfl⟩
    have same := Except.ok.inj (Option.some.inj (bound.symm.trans reported))
    exact same ▸ realized
  · intro realized
    exact ⟨(evaluation.source, name, answer), ⟨rfl, rfl, job, reported, realized⟩, rfl⟩

/-- A citation with no successful membership at the requested name yields
no CI realization answers. -/
public theorem citedResults_eq_empty_of_no_member
    (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) (facts : Set Fact)
    (noMembership : ∀ job, evaluation.discovery.lookup name ≠ .present job) :
    citedResults evaluation name realize facts = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro attributed ⟨_, _, job, reported, _⟩
  exact noMembership job
    ((Evaluation.Discovery.lookup_present_iff evaluation.discovery name job).mpr reported)

end Hydra.Realization
