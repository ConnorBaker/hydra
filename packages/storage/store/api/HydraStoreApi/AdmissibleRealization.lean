module

public import HydraFoundation.Demand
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

/-- The selected part of one derivation’s output graph. Unselected
outputs and observations of other derivations impose no constraints. -/
public def Interpretation.selectedGraph (drv : Derivation) (names : Set Name)
    (i : Interpretation Derivation Name Artifact) : Set (Name × Artifact) :=
  {row | row.1 ∈ names ∧ i.output drv row.1 = some row.2}

variable {Id Key Provenance JobName Job Diagnostic Answer : Type*}

/-- Realize the request determined by a reported job, retaining its cited
input source and job name in the answer. The citation is a positive report
and does not require coverage of unreported names. -/
@[expose] public def citedResults (evaluation : Evaluation.Result Id Key Provenance JobName Job Diagnostic)
    (name : JobName) (realize : Job → Demand Fact Answer) :
    Demand Fact (Evaluation.InputObservation Id Key Provenance × JobName × Answer) :=
  fun facts => {attributed | attributed.1 = evaluation.source ∧ attributed.2.1 = name ∧
    ∃ job, evaluation.discovery.report name = some (.ok job) ∧ attributed.2.2 ∈ realize job facts}

end Hydra.Realization
