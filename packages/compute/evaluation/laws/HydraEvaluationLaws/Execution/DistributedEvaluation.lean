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

private theorem mem_assemble_iff {invocation : Invocation} {source : InputObservation Id Key Provenance}
    {admitted : Set (Fragment Invocation Id Key Provenance Name Job Diagnostic)}
    {name : Name} {answer : Outcome Job Diagnostic} :
    (name, answer) ∈ assemble invocation source admitted ↔
      ∃ fragment ∈ admitted, fragment.Matches invocation source ∧ name ∈ fragment.scope ∧
        fragment.result.discovery.lookup name = answer ∧ answer ≠ .unknown := by
  simp only [assemble, SetRel.mem_image, contributes, Set.mem_ofPred_eq, mem_knownGraph_iff]

/-- Refinement of one reference observation checks the known answers of each
fragment. The reference is shared across all fragments. -/
private theorem assemble_refines_iff {invocation : Invocation}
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
private theorem assemble_eq_knownGraph_iff {invocation : Invocation}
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
private theorem scoped_membership_union {Index : Sort*} {Child : Type*}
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
private theorem reported_eqOn_union (scope observed : Index → Set Name)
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

end Hydra.Evaluation.Distributed
