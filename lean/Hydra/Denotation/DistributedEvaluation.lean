module

public import Hydra.Denotation.Evaluation
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Basic.Rel

/-!
# Distributed evaluation

An evaluation can delegate sets of names. Each fragment contributes the known
observations it can justify within its scope. A successful report uses its own
evidence, while absence requires that the fragment certify coverage of the name.

The assembly concerns fragments already admitted by the authority. It checks
their attribution to the same parent invocation and input observation. The
implementation must establish the scope and admissibility of each fragment,
including the authority of a replacement and its preservation of exposed answers.
-/

namespace Hydra.Evaluation.Distributed

variable {Invocation Id Key Provenance Name Job Diagnostic : Type*}

/-- The partial graph of known answers within a scope. -/
public def knownGraph (lookup : Name → Outcome Job Diagnostic) (scope : Set Name) :
    Set (Name × Outcome Job Diagnostic) :=
  Set.graphOn lookup (scope ∩ {name | lookup name ≠ .unknown})

public theorem mem_knownGraph_iff {lookup : Name → Outcome Job Diagnostic} {scope : Set Name}
    {name : Name} {answer : Outcome Job Diagnostic} :
    (name, answer) ∈ knownGraph lookup scope ↔
      name ∈ scope ∧ lookup name = answer ∧ answer ≠ .unknown := by
  rw [knownGraph, Set.mem_graphOn]
  change (name ∈ scope ∧ lookup name ≠ .unknown) ∧ lookup name = answer ↔ _
  constructor
  · rintro ⟨⟨inScope, known⟩, rfl⟩
    exact ⟨inScope, rfl, known⟩
  · rintro ⟨inScope, rfl, known⟩
    exact ⟨⟨inScope, known⟩, rfl⟩

/-- A fragment names the parent invocation, its assigned scope, and its
attributed discovery. The discovery may still have unknown names in that scope. -/
public structure Fragment (Invocation Id Key Provenance Name Job Diagnostic : Type*) where
  parent : Invocation
  scope : Set Name
  result : Result Id Key Provenance Name Job Diagnostic

public def Fragment.Matches (fragment : Fragment Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (source : InputObservation Id Key Provenance) : Prop :=
  fragment.parent = invocation ∧ fragment.result.source = source

private def contributes (invocation : Invocation) (source : InputObservation Id Key Provenance) :
    SetRel (Fragment Invocation Id Key Provenance Name Job Diagnostic)
      (Name × Outcome Job Diagnostic) :=
  {pair | pair.1.Matches invocation source ∧
    pair.2 ∈ knownGraph pair.1.result.discovery.lookup pair.1.scope}

/-- Union the scoped partial graphs of admitted fragments attributed to this
parent invocation and exact source. This is evidence. It denotes one observation
when the answers agree wherever their domains meet. -/
public noncomputable def assemble (invocation : Invocation)
    (source : InputObservation Id Key Provenance)
    (admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)) :
    Set (Name × Outcome Job Diagnostic) :=
  (contributes invocation source).image admitted

public theorem mem_assemble_iff {invocation : Invocation} {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {name : Name} {answer : Outcome Job Diagnostic} :
    (name, answer) ∈ assemble invocation source admitted ↔
      ∃ fragment ∈ admitted, fragment.Matches invocation source ∧ name ∈ fragment.scope ∧
        fragment.result.discovery.lookup name = answer ∧ answer ≠ .unknown := by
  simp only [assemble, SetRel.mem_image, contributes, Set.mem_ofPred_eq, mem_knownGraph_iff]

/-- Independent admitted evidence composes by set union, including duplicated
fragments and overlaps. Compatibility concerns the answers in this union. -/
public theorem assemble_union (invocation : Invocation) (source : InputObservation Id Key Provenance)
    (left right : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)) :
    assemble invocation source (left ∪ right) =
      assemble invocation source left ∪ assemble invocation source right :=
  SetRel.image_union (contributes invocation source) left right

/-- Positive reports need no certificate for unreported names. -/
public theorem assemble_present_iff {invocation : Invocation}
    {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {name : Name} {job : Job} :
    (name, .present job) ∈ assemble invocation source admitted ↔
      ∃ fragment ∈ admitted, fragment.Matches invocation source ∧ name ∈ fragment.scope ∧
        fragment.result.discovery.report name = some (.ok job) := by
  simp [mem_assemble_iff, Discovery.lookup_present_iff]

/-- An unreported name establishes absence only with in-scope coverage from
an admitted fragment of this invocation and source. -/
public theorem assemble_absent_iff {invocation : Invocation}
    {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)} {name : Name} :
    (name, .absent) ∈ assemble invocation source admitted ↔
      ∃ fragment ∈ admitted, fragment.Matches invocation source ∧ name ∈ fragment.scope ∧
        fragment.result.discovery.report name = none ∧ name ∈ fragment.result.discovery.coverage := by
  simp [mem_assemble_iff, Discovery.lookup_absent_iff]

/-- Assembled evidence gives one partial lookup exactly when each name has
one answer wherever it is known. This includes compatibility of absence
with the other fragments' answers. -/
public theorem assemble_has_lookup_iff (invocation : Invocation)
    (source : InputObservation Id Key Provenance)
    (admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)) :
    let evidence := assemble invocation source admitted
    (∃ lookup, evidence = knownGraph lookup (Prod.fst '' evidence)) ↔
      Set.InjOn Prod.fst evidence := by
  let evidence := assemble invocation source admitted
  change (∃ lookup, evidence = knownGraph lookup (Prod.fst '' evidence)) ↔
    Set.InjOn Prod.fst evidence
  constructor
  · rintro ⟨lookup, graph⟩
    rw [graph]
    exact Set.fst_injOn_graph
  · intro agrees
    let _ : Nonempty (Outcome Job Diagnostic) := ⟨.unknown⟩
    obtain ⟨lookup, graph⟩ := Set.exists_eq_graphOn_image_fst.mpr agrees
    have knownOnDomain : Prod.fst '' evidence ⊆ {name | lookup name ≠ .unknown} := by
      rintro name ⟨⟨_, answer⟩, member, rfl⟩
      obtain ⟨_, _, _, _, _, known⟩ := mem_assemble_iff.mp member
      have observed := member
      rw [graph, Set.mem_graphOn] at observed
      change lookup _ ≠ .unknown
      rw [observed.2]
      exact known
    exact ⟨lookup, by simpa [knownGraph, Set.inter_eq_left.mpr knownOnDomain] using graph⟩

/-- Refinement of one reference observation checks the known answers of each
fragment. The reference is shared across all fragments. -/
public theorem assemble_refines_iff {invocation : Invocation}
    {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {reference : Name → Outcome Job Diagnostic} {scope : Set Name} :
    assemble invocation source admitted ⊆ knownGraph reference scope ↔
      ∀ fragment ∈ admitted, fragment.Matches invocation source →
        ∀ name ∈ fragment.scope, fragment.result.discovery.lookup name ≠ .unknown →
          name ∈ scope ∧ fragment.result.discovery.lookup name = reference name := by
  constructor
  · intro refines fragment received attributed name assigned known
    have observation : (name, fragment.result.discovery.lookup name) ∈ knownGraph reference scope :=
      refines (mem_assemble_iff.mpr ⟨fragment, received, attributed, assigned, rfl, known⟩)
    exact ⟨(mem_knownGraph_iff.mp observation).1, (mem_knownGraph_iff.mp observation).2.1.symm⟩
  · intro agrees point member
    obtain ⟨name, answer⟩ := point
    obtain ⟨fragment, received, attributed, assigned, observed, known⟩ := mem_assemble_iff.mp member
    obtain ⟨inScope, agreesWithReference⟩ := agrees fragment received attributed name assigned
      (by simpa only [observed] using known)
    exact mem_knownGraph_iff.mpr ⟨inScope, agreesWithReference.symm.trans observed, known⟩

/-- Exact assembly of a scoped reference requires both per-fragment agreement
and evidence for every answer known in that reference scope. A reference may
itself have unknown names. -/
public theorem assemble_eq_knownGraph_iff {invocation : Invocation}
    {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {reference : Name → Outcome Job Diagnostic} {scope : Set Name} :
    assemble invocation source admitted = knownGraph reference scope ↔
      (∀ fragment ∈ admitted, fragment.Matches invocation source →
        ∀ name ∈ fragment.scope, fragment.result.discovery.lookup name ≠ .unknown →
          name ∈ scope ∧ fragment.result.discovery.lookup name = reference name) ∧
      ∀ name ∈ scope, reference name ≠ .unknown →
        ∃ fragment ∈ admitted, fragment.Matches invocation source ∧ name ∈ fragment.scope ∧
          fragment.result.discovery.lookup name = reference name := by
  constructor
  · intro equal
    refine ⟨assemble_refines_iff.mp equal.le, ?_⟩
    intro name inScope known
    have assembled : (name, reference name) ∈ assemble invocation source admitted :=
      equal.ge (mem_knownGraph_iff.mpr ⟨inScope, rfl, known⟩)
    obtain ⟨fragment, received, attributed, assigned, observed, _⟩ := mem_assemble_iff.mp assembled
    exact ⟨fragment, received, attributed, assigned, observed⟩
  · rintro ⟨agrees, complete⟩
    refine (assemble_refines_iff.mpr agrees).antisymm ?_
    rintro ⟨name, answer⟩ answerInReference
    obtain ⟨inScope, expected, known⟩ := mem_knownGraph_iff.mp answerInReference
    obtain ⟨fragment, received, attributed, assigned, observed⟩ :=
      complete name inScope (by simpa only [expected] using known)
    exact mem_assemble_iff.mpr ⟨fragment, received, attributed, assigned, observed.trans expected,
      known⟩

/-- If delegates implement the scoped projections of one discovery, their
assembled answers agree with that discovery throughout the union of scopes.
A delegation can change granularity or overlap another delegate's scope. -/
public theorem assemble_restrictions {Shard : Type*} (invocation : Invocation)
    (result : Result Id Key Provenance Name Job Diagnostic) (scopes : Shard → Set Name) :
    assemble invocation result.source (Set.range fun shard =>
      ⟨invocation, scopes shard, ⟨result.source, result.discovery.restrict (scopes shard)⟩⟩) =
        knownGraph result.discovery.lookup (⋃ shard, scopes shard) := by
  classical
  apply assemble_eq_knownGraph_iff.mpr
  constructor
  · rintro _ ⟨shard, rfl⟩ _ name assigned _
    exact ⟨Set.mem_iUnion.mpr ⟨shard, assigned⟩, by
      simp [Discovery.lookup_restrict, assigned]⟩
  · intro name inScope _
    obtain ⟨shard, assigned⟩ := Set.mem_iUnion.mp inScope
    refine ⟨_, Set.mem_range_self shard, ⟨rfl, rfl⟩, assigned, ?_⟩
    simp [Discovery.lookup_restrict, assigned]

/-- The union of covered positives represents exact local membership on
every scope when the observations agree on their covered overlaps. -/
public theorem scoped_membership_union {Index : Sort*} {Child : Type*}
    (scope observed : Index → Set Child)
    (agrees : ∀ first second,
      Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second))
    (index : Index) :
    Set.EqOn (· ∈ observed index) (· ∈ ⋃ other, scope other ∩ observed other) (scope index) := by
  intro child inScope
  apply propext
  constructor
  · intro present
    exact Set.mem_iUnion.mpr ⟨index, inScope, present⟩
  · intro present
    obtain ⟨other, alsoInScope, elsewhere⟩ := Set.mem_iUnion.mp present
    exact (Iff.of_eq (agrees other index ⟨alsoInScope, inScope⟩)).mp elsewhere

/-- Exact local memberships admit a common set precisely when every pair
agrees on its covered overlap. Membership outside the union of the scopes
is unconstrained by these observations. -/
public theorem scoped_membership_common_iff {Index : Sort*} {Child : Type*}
    (scope observed : Index → Set Child) :
    (∃ common : Set Child, ∀ index, Set.EqOn (· ∈ observed index) (· ∈ common) (scope index)) ↔
      ∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second) := by
  constructor
  · rintro ⟨_, common⟩ first second child overlap
    exact (common first overlap.1).trans (common second overlap.2).symm
  · intro agrees
    exact ⟨⋃ other, scope other ∩ observed other, scoped_membership_union scope observed agrees⟩

private abbrev ExampleFragment := Fragment Unit Unit Unit Unit Bool Bool Unit

private def correlatedAnswers (value : Bool) : Bool → Outcome Bool Unit :=
  fun _ => .present value

private def correlationFragment (source : InputObservation Unit Unit Unit) (name value : Bool) :
    ExampleFragment :=
  ⟨(), {name}, ⟨source, ⟨fun _ => some (.ok value), ∅⟩⟩⟩

private theorem correlation_lookup (source : InputObservation Unit Unit Unit)
    (side value name : Bool) :
    (correlationFragment source side value).result.discovery.lookup name = .present value :=
  (Discovery.lookup_present_iff _ _ _).mpr rfl

private theorem correlation_refines (source : InputObservation Unit Unit Unit) (side value : Bool) :
    knownGraph (correlationFragment source side value).result.discovery.lookup {side} ⊆
      knownGraph (correlatedAnswers value) Set.univ := by
  rintro ⟨name, answer⟩ member
  obtain ⟨_, observed, known⟩ := mem_knownGraph_iff.mp member
  rw [correlation_lookup] at observed
  exact mem_knownGraph_iff.mpr ⟨Set.mem_univ _, observed, known⟩

/-- Two disjoint fragments of the same invocation and source can each agree
with a permitted reference while their union agrees with none. Independent
admissibility would require a separate closure law for the permitted results. -/
public theorem local_admissibility_does_not_compose :
    ∃ (source : InputObservation Unit Unit Unit)
      (left right : Fragment Unit Unit Unit Unit Bool Bool Unit)
      (allowed : Set (Bool → Outcome Bool Unit)),
      left.Matches () source ∧ right.Matches () source ∧ Disjoint left.scope right.scope ∧
      (∀ fragment ∈ ({left, right} : Set _), ∃ reference ∈ allowed,
        knownGraph fragment.result.discovery.lookup fragment.scope ⊆
          knownGraph reference Set.univ) ∧
      ¬ ∃ reference ∈ allowed,
        assemble () source ({left, right} : Set _) ⊆ knownGraph reference Set.univ := by
  let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
  let left := correlationFragment source false false
  let right := correlationFragment source true true
  let admitted : Set ExampleFragment := {left, right}
  let allowed : Set (Bool → Outcome Bool Unit) := {correlatedAnswers false, correlatedAnswers true}
  refine ⟨source, left, right, allowed, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [left, right, correlationFragment]
  · intro fragment received
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using received :
        fragment = left ∨ fragment = right) with rfl | rfl
    · exact ⟨correlatedAnswers false, by simp [allowed], correlation_refines source false false⟩
    · exact ⟨correlatedAnswers true, by simp [allowed], correlation_refines source true true⟩
  · rintro ⟨reference, permitted, refines⟩
    have leftObserved : (false, .present false) ∈ assemble () source admitted :=
      mem_assemble_iff.mpr ⟨left, by simp [admitted], ⟨rfl, rfl⟩, by simp [left, correlationFragment],
        correlation_lookup source false false false, by simp⟩
    have rightObserved : (true, .present true) ∈ assemble () source admitted :=
      mem_assemble_iff.mpr ⟨right, by simp [admitted], ⟨rfl, rfl⟩, by simp [right, correlationFragment],
        correlation_lookup source true true true, by simp⟩
    rcases (by simpa only [allowed, Set.mem_insert_iff, Set.mem_singleton_iff] using permitted :
        reference = correlatedAnswers false ∨ reference = correlatedAnswers true) with rfl | rfl
    · have wrong := (mem_knownGraph_iff.mp (refines rightObserved)).2.1
      cases wrong
    · have wrong := (mem_knownGraph_iff.mp (refines leftObserved)).2.1
      cases wrong

end Hydra.Evaluation.Distributed
