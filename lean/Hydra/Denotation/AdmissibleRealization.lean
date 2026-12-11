module

public import Hydra.Denotation.Demand
public import Hydra.Denotation.Evaluation
public import Hydra.Denotation.Publication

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
