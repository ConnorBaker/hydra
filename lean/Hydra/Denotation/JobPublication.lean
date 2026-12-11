module

public import Hydra.Denotation.AddressedClosure
public import Hydra.Denotation.AdmissibleRealization
public import Hydra.Denotation.MembershipHistory
import all Hydra.Denotation.AdmissibleRealization

/-! Publication of selected outputs from a cited job. A historical lookup
fixes the input and job. One admitted realization supplies the path and the
selected outputs. A single destination observation accounts for their declared
references and availability. -/

namespace Hydra.JobPublication

variable {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
variable {Derivation Output Artifact Address Answer : Type*}

/-- A view in which the destination's address resolutions and accepted
artifacts can be used together. -/
public structure DestinationObservation (Artifact Address : Type*) where
  /-- Addresses declared by the exact artifact. -/
  references : Artifact → Set Address
  /-- The exact artifact, if any, resolved at each address in this view. -/
  resolve : Address → Option Artifact
  /-- The artifacts available together and accepted under the request's policy. -/
  accepted : Set Artifact

/-- A direct realization answer is published when its selected outputs are
jointly usable in the destination observation. The chain still has to resolve
for a request with no terminal output names. -/
public def directResults (allowed : Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Output)
    (names : Set Output) (observation : DestinationObservation Artifact Address) :
    Demand Fact (names → Artifact) :=
  fun facts => Realization.admissibleResults allowed asDerivation root chain names facts ∩
    {answer | AddressedClosure.usable observation.references observation.resolve
      observation.accepted (Set.range answer)}

/-- Publication composes a coherent generated-output lookup with an addressed
closure certificate. Every reference of every certified artifact resolves
within the certificate, so a known unresolved address cannot be erased from
the closure by discarding failed resolutions. -/
public theorem mem_directResults_iff
    (allowed : Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Output)
    {names : Set Output} (observation : DestinationObservation Artifact Address)
    (facts : Set Fact) (answer : names → Artifact) :
    answer ∈ directResults allowed asDerivation root chain names observation facts ↔
      (∃ interpretation ∈ allowed facts, ∃ terminal,
        interpretation.resolveChain asDerivation root chain = some terminal ∧
          ∀ name : names, interpretation.output terminal name = some (answer name)) ∧
      ∃ certificate : Set Artifact, Set.range answer ⊆ certificate ∧
        certificate ⊆ observation.accepted ∧
        ∀ ⦃artifact⦄, artifact ∈ certificate →
          ∀ ⦃address⦄, address ∈ observation.references artifact →
            ∃ target ∈ certificate, observation.resolve address = some target := by
  change (_ ∧ AddressedClosure.usable _ _ _ _) ↔ _
  rw [AddressedClosure.usable_iff_exists_closed_subset]
  rfl

/-- Interpret the request bound by a positive historical lookup. Invocation
and job name address the lookup. The result retains its original input
observation, which also selects the direct request's acceptance context. -/
public def citedResults
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer) :
    Demand Fact (Evaluation.InputObservation Id Key Provenance × Answer) :=
  fun facts => { result | ∃ job, history.lookup invocation name = some (result.1, job) ∧
    result.2 ∈ request result.1 job facts }

/-- At one accepted invocation and job name, CI yields the corresponding
direct request's answers with exactly the retained source attribution. This
law applies to publication as well as to realization alone. -/
public theorem citedResults_of_lookup
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    citedResults history invocation name request facts = Prod.mk source '' request source job facts := by
  ext ⟨input, answer⟩
  change (∃ other, history.lookup invocation name = some (input, other) ∧
    answer ∈ request input other facts) ↔ _
  rw [observed, Set.mem_image]
  constructor
  · rintro ⟨other, bound, authorized⟩
    cases Option.some.inj bound
    exact ⟨answer, authorized, rfl⟩
  · rintro ⟨output, authorized, bound⟩
    cases bound
    exact ⟨job, rfl, authorized⟩

/-- Dropping attribution recovers the direct observations for the same
reported job, source, and acceptance context. -/
public theorem image_citedResults_of_lookup
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    Prod.snd '' citedResults history invocation name request facts = request source job facts := by
  rw [citedResults_of_lookup history request facts observed, Set.image_image]
  exact Set.image_id _

/-- Further recording preserves an already observed citation and its demand
for any fixed request policy and supplied evidence. -/
public theorem citedResults_foldl_record
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (records : List (Invocation × Evaluation.Result Id Key Provenance JobName Job Diagnostic))
    {invocation : Invocation} {name : JobName}
    (request : Evaluation.InputObservation Id Key Provenance → Job → Demand Fact Answer)
    (facts : Set Fact) {source : Evaluation.InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    citedResults (records.foldl (fun current (key, result) => current.record key result) history)
        invocation name request facts =
      citedResults history invocation name request facts := by
  rw [citedResults_of_lookup _ request facts (history.lookup_foldl_record_preserved records observed),
    citedResults_of_lookup history request facts observed]

/-- An attributed publication has literal membership of this job in this
invocation, a coherent generated-output witness under that job's policy,
and one reference-closed set of accepted artifacts in the observed destination. -/
public theorem mem_cited_publication_iff
    (history : Evaluation.MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic)
    (invocation : Invocation) (name : JobName)
    (allowed : Evaluation.InputObservation Id Key Provenance → Job →
      Demand Fact (Realization.Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (observation : DestinationObservation Artifact Address)
    (facts : Set Fact) (source : Evaluation.InputObservation Id Key Provenance)
    (answer : names → Artifact) :
    (source, answer) ∈ citedResults history invocation name
        (fun input job => directResults (allowed input job) asDerivation (root job) chain names
          observation) facts ↔
      ∃ job, history.lookup invocation name = some (source, job) ∧
        (∃ interpretation ∈ allowed source job facts, ∃ terminal,
          interpretation.resolveChain asDerivation (root job) chain = some terminal ∧
            ∀ name : names, interpretation.output terminal name = some (answer name)) ∧
        ∃ certificate : Set Artifact, Set.range answer ⊆ certificate ∧
          certificate ⊆ observation.accepted ∧
          ∀ ⦃artifact⦄, artifact ∈ certificate →
            ∀ ⦃address⦄, address ∈ observation.references artifact →
              ∃ target ∈ certificate, observation.resolve address = some target := by
  change (∃ job, history.lookup invocation name = some (source, job) ∧
    answer ∈ directResults (allowed source job) asDerivation (root job) chain names
      observation facts) ↔ _
  simp only [mem_directResults_iff]

end Hydra.JobPublication
