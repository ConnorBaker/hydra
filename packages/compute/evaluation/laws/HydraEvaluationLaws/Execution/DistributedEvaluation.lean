module

public import HydraStoreApi.Evaluation
public import HydraEvaluationLaws.MembershipHistory
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Basic.Rel
import all HydraEvaluationLaws.MembershipHistory
import all HydraStoreApi.Evaluation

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
  exact ⟨fun ⟨⟨inScope, known⟩, eq⟩ => ⟨inScope, eq, eq ▸ known⟩,
    fun ⟨inScope, eq, known⟩ => ⟨⟨inScope, eq.symm ▸ known⟩, eq⟩⟩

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
  intro evidence
  refine ⟨fun ⟨lookup, g⟩ => g ▸ Set.fst_injOn_graph, fun agrees => ?_⟩
  let _ : Nonempty (Outcome Job Diagnostic) := ⟨.unknown⟩
  obtain ⟨lookup, graph⟩ := Set.exists_eq_graphOn_image_fst.mpr agrees
  have dom : Prod.fst '' evidence ⊆ {name | lookup name ≠ .unknown} := fun name ⟨⟨_, _⟩, m, rfl⟩ => by
    obtain ⟨_, _, _, _, _, known⟩ := mem_assemble_iff.mp m
    have obs := m; rw [graph, Set.mem_graphOn] at obs
    change lookup _ ≠ .unknown; rw [obs.2]; exact known
  exact ⟨lookup, by simpa [knownGraph, Set.inter_eq_left.mpr dom] using graph⟩

/-- Refinement of one reference observation checks the known answers of each
fragment. The reference is shared across all fragments. -/
public theorem assemble_refines_iff {invocation : Invocation}
    {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {reference : Name → Outcome Job Diagnostic} {scope : Set Name} :
    assemble invocation source admitted ⊆ knownGraph reference scope ↔
      ∀ fragment ∈ admitted, fragment.Matches invocation source →
        ∀ name ∈ fragment.scope, fragment.result.discovery.lookup name ≠ .unknown →
          name ∈ scope ∧ fragment.result.discovery.lookup name = reference name :=
  ⟨fun refines f rf mf n nf kf => let o := mem_knownGraph_iff.mp (refines (mem_assemble_iff.mpr ⟨f, rf, mf, nf, rfl, kf⟩)); ⟨o.1, o.2.1.symm⟩,
    fun agrees ⟨_, _⟩ m => by
      obtain ⟨f, rf, mf, nf, obs, kf⟩ := mem_assemble_iff.mp m
      obtain ⟨inS, eqR⟩ := agrees f rf mf _ nf (obs ▸ kf)
      exact mem_knownGraph_iff.mpr ⟨inS, eqR.symm.trans obs, kf⟩⟩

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
  refine ⟨fun eq => ⟨assemble_refines_iff.mp eq.le, fun n inS k => ?_⟩, fun ⟨ag, comp⟩ => ?_⟩
  · obtain ⟨f, rf, mf, nf, obs, _⟩ := mem_assemble_iff.mp (eq.ge (mem_knownGraph_iff.mpr ⟨inS, rfl, k⟩))
    exact ⟨f, rf, mf, nf, obs⟩
  · refine (assemble_refines_iff.mpr ag).antisymm fun ⟨n, a⟩ h => ?_
    obtain ⟨inS, exp, k⟩ := mem_knownGraph_iff.mp h
    obtain ⟨f, rf, mf, nf, obs⟩ := comp n inS (exp ▸ k)
    exact mem_assemble_iff.mpr ⟨f, rf, mf, nf, obs.trans exp, k⟩

/-- If delegates implement the scoped projections of one discovery, their
assembled answers agree with that discovery throughout the union of scopes.
A delegation can change granularity or overlap another delegate's scope. -/
public theorem assemble_restrictions {Shard : Type*} (invocation : Invocation)
    (result : Result Id Key Provenance Name Job Diagnostic) (scopes : Shard → Set Name) :
    assemble invocation result.source (Set.range fun shard =>
      ⟨invocation, scopes shard, ⟨result.source, result.discovery.restrict (scopes shard)⟩⟩) =
        knownGraph result.discovery.lookup (⋃ shard, scopes shard) := by
  classical
  refine assemble_eq_knownGraph_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨shard, rfl⟩ _ name assigned _
    exact ⟨Set.mem_iUnion.mpr ⟨shard, assigned⟩, by simp [Discovery.lookup_restrict, assigned]⟩
  · intro name inScope _
    obtain ⟨shard, assigned⟩ := Set.mem_iUnion.mp inScope
    exact ⟨_, Set.mem_range_self shard, ⟨rfl, rfl⟩, assigned, by simp [Discovery.lookup_restrict, assigned]⟩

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
  exact ⟨fun present => Set.mem_iUnion.mpr ⟨index, inScope, present⟩, fun present => by
    obtain ⟨other, alsoInScope, elsewhere⟩ := Set.mem_iUnion.mp present
    exact (Iff.of_eq (agrees other index ⟨alsoInScope, inScope⟩)).mp elsewhere⟩

/-- Exact local memberships admit a common set precisely when every pair
agrees on its covered overlap. Membership outside the union of the scopes
is unconstrained by these observations. -/
public theorem scoped_membership_common_iff {Index : Sort*} {Child : Type*}
    (scope observed : Index → Set Child) :
    (∃ common : Set Child, ∀ index, Set.EqOn (· ∈ observed index) (· ∈ common) (scope index)) ↔
      ∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second) :=
  ⟨fun ⟨_, common⟩ first second _ overlap => (common first overlap.1).trans (common second overlap.2).symm,
    fun agrees => ⟨⋃ other, scope other ∩ observed other, scoped_membership_union scope observed agrees⟩⟩

private def correlatedAnswers (value : Bool) : Bool → Outcome Bool Unit := fun _ => .present value

private def correlationFragment (source : InputObservation Unit Unit Unit) (name value : Bool) :
    Fragment Unit Unit Unit Unit Bool Bool Unit :=
  ⟨(), {name}, ⟨source, ⟨fun _ => some (.ok value), ∅⟩⟩⟩

private theorem correlation_refines (source : InputObservation Unit Unit Unit) (side value : Bool) :
    knownGraph (correlationFragment source side value).result.discovery.lookup {side} ⊆
      knownGraph (correlatedAnswers value) Set.univ := by
  rintro ⟨name, answer⟩ member
  obtain ⟨_, observed, known⟩ := mem_knownGraph_iff.mp member
  rw [(Discovery.lookup_present_iff _ _ _).mpr rfl] at observed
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
  let left := correlationFragment source false false; let right := correlationFragment source true true
  let allowed : Set (Bool → Outcome Bool Unit) := {correlatedAnswers false, correlatedAnswers true}
  refine ⟨source, left, right, allowed, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp [left, right, correlationFragment],
    fun f => (Or.elim · (fun h => h ▸ ⟨correlatedAnswers false, by simp [allowed], correlation_refines source false false⟩)
      (fun h => h ▸ ⟨correlatedAnswers true, by simp [allowed], correlation_refines source true true⟩)),
    fun ⟨_, h, refines⟩ => ?_⟩
  rcases h with rfl | rfl
  · cases (mem_knownGraph_iff.mp (refines (mem_assemble_iff.mpr ⟨right, Set.mem_insert_of_mem _ rfl, ⟨rfl, rfl⟩,
      Set.mem_singleton _, (Discovery.lookup_present_iff _ _ _).mpr rfl, by simp⟩))).2.1
  · cases (mem_knownGraph_iff.mp (refines (mem_assemble_iff.mpr ⟨left, Set.mem_insert .., ⟨rfl, rfl⟩,
      Set.mem_singleton _, (Discovery.lookup_present_iff _ _ _).mpr rfl, by simp⟩))).2.1

/-! Local, exact report inventories can justify absence across their union.
The inventories describe one admitted input interpretation. Report membership
includes diagnostics, whose presence carries information of its own. -/

namespace Coverage

variable {Index : Sort*}

/-- Combine the scopes that attest to report membership. The reports retain
their job or diagnostic values even at names outside those scopes. -/
public def discovery (reports : Name → Option (Except Diagnostic Job)) (scope : Index → Set Name) :
    Discovery Name Job Diagnostic :=
  ⟨reports, ⋃ index, scope index⟩

/-- The union of the reported names within locally certified scopes. -/
public def reported (scope observed : Index → Set Name) : Set Name :=
  ⋃ index, scope index ∩ observed index

/-- Local inventories agree with an exact report map throughout their union.
Two inventories that describe this map must agree on covered overlaps. -/
public theorem reported_eqOn_union (scope observed : Index → Set Name)
    (reports : Name → Option (Except Diagnostic Job))
    (exactReports : ∀ index,
      Set.EqOn (· ∈ observed index) (fun name => (reports name).isSome = true) (scope index)) :
    Set.EqOn (· ∈ reported scope observed) (fun name => (reports name).isSome = true)
      (⋃ index, scope index) := by
  intro name covered
  obtain ⟨index, assigned⟩ := Set.mem_iUnion.mp covered
  exact (scoped_membership_union scope observed (fun f s _ o => (exactReports f o.1).trans (exactReports s o.2).symm)
    index assigned).symm.trans (exactReports index assigned)

/-- Testing the union alone can hide a shard's omission behind another
shard's report. Checking overlaps as well recovers every local inventory. -/
public theorem exact_iff_overlap_and_union (scope observed : Index → Set Name)
    (reports : Name → Option (Except Diagnostic Job)) :
    (∀ index, Set.EqOn (· ∈ observed index)
      (fun name => (reports name).isSome = true) (scope index)) ↔
    (∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second)
      (scope first ∩ scope second)) ∧
    Set.EqOn (· ∈ reported scope observed) (fun name => (reports name).isSome = true)
      (⋃ index, scope index) :=
  ⟨fun localExact => ⟨(scoped_membership_common_iff scope observed).mp
      ⟨{name | (reports name).isSome = true}, localExact⟩,
      reported_eqOn_union scope observed reports localExact⟩,
    fun ⟨overlap, onUnion⟩ index => (scoped_membership_union scope observed overlap index).trans
      (onUnion.mono (Set.subset_iUnion scope index))⟩

/-- Repartitioning a fixed report map preserves all earlier answers exactly
when earlier absences remain covered. Reports carry their own evidence. -/
public theorem repartition_iff (earlier : Discovery Name Job Diagnostic)
    (scope : Index → Set Name) :
    Set.EqOn earlier.lookup (discovery earlier.report scope).lookup
      {name | earlier.lookup name ≠ .unknown} ↔
    {name | earlier.lookup name = .absent} ⊆ ⋃ index, scope index := by
  rw [Discovery.lookup_eqOn_known_iff]
  exact ⟨fun ⟨_, preserves⟩ name absent =>
      (preserves name ((Discovery.lookup_absent_iff _ _).mp absent).1
        ((Discovery.lookup_absent_iff _ _).mp absent).2).2,
    fun covered => ⟨fun _ _ b => b, fun name missing assigned =>
      ⟨missing, covered ((Discovery.lookup_absent_iff earlier name).mpr ⟨missing, assigned⟩)⟩⟩⟩

/-- To certify exact local inventories and one permitted interpretation,
retain each locally listed report and check every retained binding against
the same reference, including those outside the scopes. That reference
needs coverage only at local omissions. Overlap agreement follows. -/
public theorem admissible_iff (scope observed : Index → Set Name)
    (reports : Name → Option (Except Diagnostic Job))
    (allowed : Set (Discovery Name Job Diagnostic)) :
    ((∀ index, Set.EqOn (· ∈ observed index)
      (fun name => (reports name).isSome = true) (scope index)) ∧
      ∃ reference ∈ allowed, Set.EqOn (discovery reports scope).lookup reference.lookup
        {name | (discovery reports scope).lookup name ≠ .unknown}) ↔
    ∃ reference ∈ allowed, (discovery reports scope).ExtendsReports reference ∧
      ∀ index, scope index ∩ observed index ⊆ {name | (reports name).isSome = true} ∧
        scope index \ observed index ⊆ {name | reference.lookup name = .absent} := by
  constructor
  · rintro ⟨loc, ref, perm, ag⟩
    obtain ⟨ext, neg⟩ := (Discovery.lookup_eqOn_known_iff _ _).mp ag
    refine ⟨ref, perm, ext, fun idx => ⟨fun _ h => (Iff.of_eq (loc idx h.1)).mp h.2, fun n om => ?_⟩⟩
    have miss : reports n = none := by by_contra p; exact om.2 ((Iff.of_eq (loc idx om.1)).mpr (Option.isSome_iff_ne_none.mpr p))
    exact (Discovery.lookup_absent_iff ref n).mpr (neg n miss (Set.mem_iUnion.mpr ⟨idx, om.1⟩))
  · rintro ⟨ref, perm, ext, chk⟩
    refine ⟨fun idx n a => propext ⟨fun l => (chk idx).1 ⟨a, l⟩, fun p => by
        obtain ⟨ans, b⟩ := Option.isSome_iff_exists.mp p; by_contra om
        cases ((Discovery.lookup_absent_iff ref n).mp ((chk idx).2 ⟨a, om⟩)).1.symm.trans (ext n ans b)⟩,
      ref, perm, (Discovery.lookup_eqOn_known_iff _ _).mpr ⟨ext, fun n miss cov => ?_⟩⟩
    obtain ⟨idx, a⟩ := Set.mem_iUnion.mp cov
    exact (Discovery.lookup_absent_iff ref n).mp ((chk idx).2 ⟨a, fun l => Option.isSome_iff_ne_none.mp ((chk idx).1 ⟨a, l⟩) miss⟩)

/-- A name is absent exactly where a certified scope covers it and no
certified observation reports it. Overlap preserves each local membership. -/
public theorem lookup_absent_iff (scope observed : Index → Set Name)
    (reports : Name → Option (Except Diagnostic Job))
    (exactReports : ∀ index,
      Set.EqOn (· ∈ observed index) (fun name => (reports name).isSome = true) (scope index))
    (name : Name) : (discovery reports scope).lookup name = .absent ↔
      name ∈ (⋃ index, scope index) \ reported scope observed := by
  rw [Discovery.lookup_absent_iff]
  change (reports name = none ∧ name ∈ ⋃ index, scope index) ↔
    name ∈ (⋃ index, scope index) ∧ name ∉ reported scope observed
  rw [and_comm]; refine and_congr_right fun covered => ?_
  have member : (name ∈ reported scope observed) = ((reports name).isSome = true) :=
    reported_eqOn_union scope observed reports exactReports covered
  rw [member, Option.isSome_iff_ne_none, not_not]

/-- A common reference must agree on the full report binding on each scope.
It must certify coverage wherever the scope has no report. -/
public def AgreesWith (reports : Name → Option (Except Diagnostic Job))
    (scope : Index → Set Name) (reference : Discovery Name Job Diagnostic) : Prop :=
  ∀ index, Set.EqOn reports reference.report (scope index) ∧
    scope index ∩ {name | reports name = none} ⊆ reference.coverage

/-- On the union, the composed discovery has the exact answers of the common
reference. This includes both missing names and diagnostic reports. -/
public theorem lookup_eqOn_union {reports : Name → Option (Except Diagnostic Job)}
    {scope : Index → Set Name} {reference : Discovery Name Job Diagnostic}
    (coherent : AgreesWith reports scope reference) :
    Set.EqOn (discovery reports scope).lookup reference.lookup (⋃ index, scope index) := by
  intro name covered
  obtain ⟨index, assigned⟩ := Set.mem_iUnion.mp covered
  have equalReports : reports name = reference.report name := (coherent index).1 assigned
  cases binding : reports name with
  | none =>
    exact ((Discovery.lookup_absent_iff _ _).mpr ⟨binding, covered⟩).trans
      ((Discovery.lookup_absent_iff _ _).mpr
        ⟨equalReports.symm.trans binding, (coherent index).2 ⟨assigned, binding⟩⟩).symm
  | some _ =>
    exact ((Discovery.lookup_report_iff _ _ _).mpr binding).trans
      ((Discovery.lookup_report_iff _ _ _).mpr (equalReports.symm.trans binding)).symm

/-- Repartitioning can leave different names covered or add overlapping
witnesses. Answers wherever both partitions certify coverage are invariant. -/
public theorem lookup_eqOn_overlap {Other : Sort*} {reference : Discovery Name Job Diagnostic}
    {first second : Name → Option (Except Diagnostic Job)}
    {left : Index → Set Name} {right : Other → Set Name}
    (one : AgreesWith first left reference) (two : AgreesWith second right reference) :
    Set.EqOn (discovery first left).lookup (discovery second right).lookup
      ((⋃ index, left index) ∩ (⋃ index, right index)) :=
  fun _ covered => (lookup_eqOn_union one covered.1).trans (lookup_eqOn_union two covered.2).symm

/-- A common reference also preserves retained reports outside the coverage
union when those report values are independently admitted. -/
public theorem lookup_refines_known {accepted reference : Discovery Name Job Diagnostic}
    {scope : Index → Set Name} (coherent : AgreesWith accepted.report scope reference)
    (sound : accepted.ExtendsReports reference) :
    Set.EqOn (discovery accepted.report scope).lookup reference.lookup
      {name | (discovery accepted.report scope).lookup name ≠ .unknown} :=
  (Discovery.lookup_eqOn_known_iff _ _).mpr ⟨sound, fun _ missing covered =>
    (Discovery.lookup_absent_iff _ _).mp ((lookup_eqOn_union coherent covered).symm.trans
      ((Discovery.lookup_absent_iff _ _).mpr ⟨missing, covered⟩))⟩

/-- Agreement of two inventories on every overlap is insufficient if a
retained positive lies on a name both inventories purport to omit. -/
public theorem overlap_does_not_check_retained_reports :
    ∃ (scope observed : Bool → Set Unit) (reports : Unit → Option (Except Unit Unit)),
      (∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second)) ∧
      () ∈ (⋃ index, scope index) \ reported scope observed ∧
      (discovery reports scope).lookup () = .present () :=
  ⟨fun _ => Set.univ, fun _ => ∅, fun _ => some (.ok ()), fun _ _ _ _ => rfl,
    by simp [reported], (Discovery.lookup_present_iff _ _ _).mpr rfl⟩

/-- Both singleton scopes can choose a permitted reference for the same
input when the provider permits either both jobs or neither. The mixed
positive and absence cannot belong to any one permitted reference. -/
public theorem local_absence_does_not_identify_common_reference :
    ∃ (discovered : Discovery Bool Unit Unit) (allowed : Set (Bool → Outcome Unit Unit)),
      discovered.lookup false = .present () ∧ discovered.lookup true = .absent ∧
      (∀ name, ∃ reference ∈ allowed, Set.EqOn discovered.lookup reference {name}) ∧
      ¬ ∃ reference ∈ allowed, Set.EqOn discovered.lookup reference Set.univ := by
  let discovered : Discovery Bool Unit Unit := ⟨fun name => if name then none else some (.ok ()), Set.univ⟩
  let positive : Bool → Outcome Unit Unit := fun _ => .present ()
  let negative : Bool → Outcome Unit Unit := fun _ => .absent
  let allowed : Set (Bool → Outcome Unit Unit) := {positive, negative}
  have found : discovered.lookup false = .present () := (Discovery.lookup_present_iff _ _ _).mpr rfl
  have absent : discovered.lookup true = .absent := (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, trivial⟩
  refine ⟨discovered, allowed, found, absent, fun name => by cases name with
    | false => exact ⟨positive, by simp [allowed], Set.eqOn_singleton.mpr found⟩
    | true => exact ⟨negative, by simp [allowed], Set.eqOn_singleton.mpr absent⟩, ?_⟩
  rintro ⟨reference, (rfl | rfl), coincides⟩
  · cases (coincides (Set.mem_univ true)).symm.trans absent
  · cases (coincides (Set.mem_univ false)).symm.trans found

/-- A matching union can hide a conflicting omission at a shared name. -/
public theorem union_does_not_check_overlap :
    ∃ (scope observed : Bool → Set Unit) (reports : Unit → Option (Except Unit Unit)),
      Set.EqOn (· ∈ reported scope observed) (fun name => (reports name).isSome = true)
        (⋃ index, scope index) ∧
      () ∈ scope true ∩ observed true ∧ () ∈ scope false \ observed false :=
  ⟨fun _ => Set.univ, fun index => if index then Set.univ else ∅, fun _ => some (.ok ()),
    fun _ _ => by simp [reported], by simp⟩

/-- Agreement on a covered absence and even on report membership everywhere
does not protect a diagnostic outside the scopes from being replaced by a job. -/
public theorem membership_does_not_check_bindings :
    ∃ (scope : Bool → Set Bool) (reports : Bool → Option (Except Unit Unit))
      (reference : Discovery Bool Unit Unit),
      AgreesWith reports scope reference ∧
      (∀ name, (reports name).isSome = (reference.report name).isSome) ∧
      (discovery reports scope).lookup false = .absent ∧
      true ∉ (⋃ index, scope index) ∧
      (discovery reports scope).lookup true = .error () ∧
      reference.lookup true = .present () :=
  ⟨fun _ => {false}, fun name => if name then some (.error ()) else none,
    ⟨fun name => if name then some (.ok ()) else none, {false}⟩,
    fun _ => ⟨Set.eqOn_singleton.mpr rfl, fun _ covered => covered.1⟩,
    fun name => by cases name <;> rfl,
    (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, by simp [discovery]⟩,
    by simp, (Discovery.lookup_report_iff _ _ (.error ())).mpr rfl,
    (Discovery.lookup_present_iff _ _ _).mpr rfl⟩

/-- Two overlapping scopes certify the same omission. One also lists a
job, and the retained diagnostic lies outside both. The common reference
covers just the omission. -/
public theorem compatible_partial_reference :
    ∃ (scope observed : Bool → Set (Option Bool))
      (reports : Option Bool → Option (Except Unit Unit))
      (reference : Discovery (Option Bool) Unit Unit),
      none ∈ scope true ∩ scope false ∧ reference.coverage = {none} ∧
      some false ∈ scope false ∩ observed false ∧ some true ∉ (⋃ index, scope index) ∧
      (discovery reports scope).lookup none = .absent ∧
      (discovery reports scope).lookup (some false) = .present () ∧
      (discovery reports scope).lookup (some true) = .error () ∧
      (∀ index, Set.EqOn (· ∈ observed index)
        (fun name => (reports name).isSome = true) (scope index)) ∧
      Set.EqOn (discovery reports scope).lookup reference.lookup
        {name | (discovery reports scope).lookup name ≠ .unknown} := by
  let reports : Option Bool → Option (Except Unit Unit) := Option.map (fun name => if name then .error () else .ok ())
  let observed : Bool → Set (Option Bool) := fun index => if index then ∅ else {some false}
  let scope := fun index => insert none (observed index)
  let reference : Discovery (Option Bool) Unit Unit := ⟨reports, {none}⟩
  obtain ⟨inventories, _, rfl, agrees⟩ := (admissible_iff scope observed reports {reference}).mpr
    ⟨reference, rfl, fun _ _ b => b, fun index => ⟨fun _ listed => by
        have h := listed.2; cases index <;> simp [observed] at h; subst h; rfl,
      fun _ omitted => by cases (Set.mem_insert_iff.mp omitted.1).resolve_right omitted.2; exact (Discovery.lookup_absent_iff reference none).mpr ⟨rfl, rfl⟩⟩⟩
  exact ⟨scope, observed, reports, reference, by simp [scope], rfl, by simp [scope, observed], by simp [scope, observed],
    (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, by simp [discovery, scope]⟩, (Discovery.lookup_present_iff _ _ _).mpr rfl,
    (Discovery.lookup_report_iff _ _ (.error ())).mpr rfl, inventories, agrees⟩

end Coverage

/-! Completing a parent's recorded reports with scoped shard answers. -/

/-- The parent contributes recorded jobs and diagnostics, excluding prior
absences. Each new binding and each claimed absence requires a matching
shard witness. Graph equality permits any such witness, independently of
which index claims coverage. It does not establish authority to seal. -/
public theorem assemble_with_history_iff {Index : Sort*}
    {history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic}
    {parent : Invocation} {prior : Result Id Key Provenance Name Job Diagnostic}
    (recorded : history parent = some prior)
    (admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic))
    (reports : Name → Option (Except Diagnostic Job)) (scope : Index → Set Name) :
    let final := Coverage.discovery reports scope
    let early := knownGraph prior.discovery.lookup {n | (prior.discovery.report n).isSome}
    let shards := assemble parent prior.source admitted
    early ∪ shards = knownGraph final.lookup Set.univ ↔
      history.Accepts parent ⟨prior.source, final⟩ ∧
      shards ⊆ knownGraph final.lookup Set.univ ∧
      (∀ n answer, prior.discovery.report n = none → reports n = some answer →
        (n, answer.recOn Outcome.error Outcome.present) ∈ shards) ∧
      (∀ n ∈ ⋃ i, scope i, reports n = none → (n, .absent) ∈ shards) := by
  intro final early shards
  rw [show history.Accepts parent ⟨prior.source, final⟩ ↔ prior.discovery.ExtendsReports final by simp [MembershipHistory.Accepts, recorded]]
  constructor
  · intro ex
    refine ⟨fun n ans old => (final.lookup_report_iff n ans).mp (mem_knownGraph_iff.mp (ex.le (.inl
        (mem_knownGraph_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_, old⟩, (prior.discovery.lookup_report_iff n ans).mpr old,
          by cases ans <;> simp⟩)))).2.1,
      Set.subset_union_right.trans ex.le,
      fun n ans fresh b => (ex.ge (mem_knownGraph_iff.mpr ⟨Set.mem_univ n, (final.lookup_report_iff n ans).mpr b,
        by cases ans <;> simp⟩)).resolve_left fun h => Option.isSome_iff_ne_none.mp (mem_knownGraph_iff.mp h).1 fresh,
      fun n cov miss => (ex.ge (mem_knownGraph_iff.mpr ⟨Set.mem_univ n, (final.lookup_absent_iff n).mpr ⟨miss, cov⟩,
        by simp⟩)).resolve_left fun h => Option.isSome_iff_ne_none.mp (mem_knownGraph_iff.mp h).1
        ((prior.discovery.lookup_absent_iff n).mp (mem_knownGraph_iff.mp h).2.1).1⟩
  · rintro ⟨ext, ag, fresh, cert⟩
    refine Set.Subset.antisymm (Set.union_subset (fun ⟨n, a⟩ m => ?_) ag) (fun ⟨n, a⟩ m => ?_)
    · obtain ⟨rep, obs, k⟩ := mem_knownGraph_iff.mp m
      exact mem_knownGraph_iff.mpr ⟨Set.mem_univ _, ((Discovery.extendsReports_iff_lookup_eq_on_reports _ _).mp ext rep).symm.trans obs, k⟩
    · obtain ⟨_, rfl, k⟩ := mem_knownGraph_iff.mp m
      cases old : prior.discovery.report n with
      | some _ => exact .inl (mem_knownGraph_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_, old⟩, Discovery.lookup_eq_of_extendsReports ext old, k⟩)
      | none =>
        refine .inr (match b : reports n with
        | some v => by rw [(final.lookup_report_iff n v).mpr b]; exact fresh n v old b
        | none => by
          have cov : n ∈ ⋃ i, scope i := by by_contra u; exact k (by simp [final, Coverage.discovery, Discovery.lookup, b, u])
          rw [(final.lookup_absent_iff n).mpr ⟨b, cov⟩]; exact cert n cov b)

/-- A silent shard is assigned the second name. Keeping the first job and
all shard evidence still leaves the claimed absence unsupported. -/
public theorem assignment_does_not_certify_absence :
    let prior : Result Unit Unit Unit Bool Unit Unit :=
      ⟨⟨(), (), ()⟩, ⟨fun n => if n then none else some (.ok ()), ∅⟩⟩
    let history : MembershipHistory Unit Unit Unit Unit Bool Unit Unit := fun _ => some prior
    let scope : Unit → Set Bool := fun _ => {true}
    let silent : Fragment Unit Unit Unit Unit Bool Unit Unit :=
      ⟨(), scope (), ⟨prior.source, ⟨fun _ => none, ∅⟩⟩⟩
    let early := knownGraph prior.discovery.lookup {n | (prior.discovery.report n).isSome}
    let shards := assemble () prior.source {silent}
    let final := Coverage.discovery prior.discovery.report scope
    history.Accepts () ⟨prior.source, final⟩ ∧
      early ∪ shards = {(false, .present ())} ∧
      knownGraph final.lookup Set.univ = {(false, .present ()), (true, .absent)} := by
  intro prior history scope silent early shards final
  refine ⟨⟨rfl, fun _ _ h => h⟩, ?_, ?_⟩ <;> ext ⟨n, answer⟩ <;>
    cases n <;> cases answer <;> simp [early, shards, mem_knownGraph_iff, mem_assemble_iff, silent, prior,
      final, Coverage.discovery, scope, Discovery.lookup]

end Hydra.Evaluation.Distributed
