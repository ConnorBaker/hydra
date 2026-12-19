module

public import HydraEvaluationLaws.Execution.DistributedEvaluation

/-! Local, exact report inventories can justify absence across their union.
The inventories describe one admitted input interpretation. Report membership
includes diagnostics, whose presence carries information of its own. -/

namespace Hydra.Evaluation.Distributed.Coverage

variable {Index : Sort*} {Name Job Diagnostic : Type*}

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
  have agrees : ∀ first second,
      Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second) := by
    intro first second name overlap
    exact (exactReports first overlap.1).trans (exactReports second overlap.2).symm
  intro name covered
  obtain ⟨index, assigned⟩ := Set.mem_iUnion.mp covered
  exact (scoped_membership_union scope observed agrees index assigned).symm.trans
    (exactReports index assigned)

/-- Testing the union alone can hide a shard's omission behind another
shard's report. Checking overlaps as well recovers every local inventory. -/
public theorem exact_iff_overlap_and_union (scope observed : Index → Set Name)
    (reports : Name → Option (Except Diagnostic Job)) :
    (∀ index, Set.EqOn (· ∈ observed index)
      (fun name => (reports name).isSome = true) (scope index)) ↔
    (∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second)
      (scope first ∩ scope second)) ∧
    Set.EqOn (· ∈ reported scope observed) (fun name => (reports name).isSome = true)
      (⋃ index, scope index) := by
  constructor
  · intro localExact
    exact ⟨(scoped_membership_common_iff scope observed).mp
      ⟨{name | (reports name).isSome = true}, localExact⟩,
      reported_eqOn_union scope observed reports localExact⟩
  · rintro ⟨overlap, onUnion⟩ index
    exact (scoped_membership_union scope observed overlap index).trans
      (onUnion.mono (Set.subset_iUnion scope index))

/-- Repartitioning a fixed report map preserves all earlier answers exactly
when earlier absences remain covered. Reports carry their own evidence. -/
public theorem repartition_iff (earlier : Discovery Name Job Diagnostic)
    (scope : Index → Set Name) :
    Set.EqOn earlier.lookup (discovery earlier.report scope).lookup
      {name | earlier.lookup name ≠ .unknown} ↔
    {name | earlier.lookup name = .absent} ⊆ ⋃ index, scope index := by
  rw [Discovery.lookup_eqOn_known_iff]
  constructor
  · rintro ⟨_, preserves⟩ name absent
    obtain ⟨missing, covered⟩ := (Discovery.lookup_absent_iff _ _).mp absent
    exact (preserves name missing covered).2
  · intro covered
    exact ⟨fun _ _ binding => binding, fun name missing assigned =>
      ⟨missing, covered ((Discovery.lookup_absent_iff earlier name).mpr ⟨missing, assigned⟩)⟩⟩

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
  · rintro ⟨localExact, reference, permitted, agrees⟩
    obtain ⟨extendsBindings, negatives⟩ := (Discovery.lookup_eqOn_known_iff _ _).mp agrees
    refine ⟨reference, permitted, extendsBindings, fun index => ⟨?_, ?_⟩⟩
    · exact fun _ listed => (Iff.of_eq (localExact index listed.1)).mp listed.2
    · intro name omitted
      have missing : reports name = none := by
        by_contra present
        exact omitted.2 ((Iff.of_eq (localExact index omitted.1)).mpr
          (Option.isSome_iff_ne_none.mpr present))
      exact (Discovery.lookup_absent_iff reference name).mpr
        (negatives name missing (Set.mem_iUnion.mpr ⟨index, omitted.1⟩))
  · rintro ⟨reference, permitted, extendsBindings, checked⟩
    refine ⟨?_, reference, permitted, (Discovery.lookup_eqOn_known_iff _ _).mpr
      ⟨extendsBindings, ?_⟩⟩
    · intro index name assigned
      apply propext
      refine ⟨fun listed => (checked index).1 ⟨assigned, listed⟩, ?_⟩
      intro present
      obtain ⟨answer, binding⟩ := Option.isSome_iff_exists.mp present
      by_contra omitted
      have absent := (Discovery.lookup_absent_iff reference name).mp
        ((checked index).2 ⟨assigned, omitted⟩)
      cases absent.1.symm.trans (extendsBindings name answer binding)
    · intro name missing covered
      obtain ⟨index, assigned⟩ := Set.mem_iUnion.mp covered
      exact (Discovery.lookup_absent_iff reference name).mp
        ((checked index).2 ⟨assigned, fun listed =>
          Option.isSome_iff_ne_none.mp ((checked index).1 ⟨assigned, listed⟩) missing⟩)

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
  rw [and_comm]
  refine and_congr_right fun covered => ?_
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
  | some answer =>
    exact ((Discovery.lookup_report_iff _ _ _).mpr binding).trans
      ((Discovery.lookup_report_iff _ _ _).mpr (equalReports.symm.trans binding)).symm

/-- Repartitioning can leave different names covered or add overlapping
witnesses. Answers wherever both partitions certify coverage are invariant. -/
public theorem lookup_eqOn_overlap {Other : Sort*} {reference : Discovery Name Job Diagnostic}
    {first second : Name → Option (Except Diagnostic Job)}
    {left : Index → Set Name} {right : Other → Set Name}
    (one : AgreesWith first left reference) (two : AgreesWith second right reference) :
    Set.EqOn (discovery first left).lookup (discovery second right).lookup
      ((⋃ index, left index) ∩ (⋃ index, right index)) := by
  intro name covered
  exact (lookup_eqOn_union one covered.1).trans (lookup_eqOn_union two covered.2).symm

/-- A common reference also preserves retained reports outside the coverage
union when those report values are independently admitted. -/
public theorem lookup_refines_known {accepted reference : Discovery Name Job Diagnostic}
    {scope : Index → Set Name} (coherent : AgreesWith accepted.report scope reference)
    (sound : accepted.ExtendsReports reference) :
    Set.EqOn (discovery accepted.report scope).lookup reference.lookup
      {name | (discovery accepted.report scope).lookup name ≠ .unknown} := by
  apply (Discovery.lookup_eqOn_known_iff _ _).mpr
  refine ⟨sound, ?_⟩
  intro name missing covered
  exact (Discovery.lookup_absent_iff _ _).mp
    ((lookup_eqOn_union coherent covered).symm.trans
      ((Discovery.lookup_absent_iff _ _).mpr ⟨missing, covered⟩))

/-- Agreement of two inventories on every overlap is insufficient if a
retained positive lies on a name both inventories purport to omit. -/
public theorem overlap_does_not_check_retained_reports :
    ∃ (scope observed : Bool → Set Unit) (reports : Unit → Option (Except Unit Unit)),
      (∀ first second, Set.EqOn (· ∈ observed first) (· ∈ observed second) (scope first ∩ scope second)) ∧
      () ∈ (⋃ index, scope index) \ reported scope observed ∧
      (discovery reports scope).lookup () = .present () := by
  refine ⟨fun _ => Set.univ, fun _ => ∅, fun _ => some (.ok ()), ?_, ?_, ?_⟩
  · exact fun _ _ _ _ => rfl
  · simp [reported]
  · exact (Discovery.lookup_present_iff _ _ _).mpr rfl

/-- Both singleton scopes can choose a permitted reference for the same
input when the provider permits either both jobs or neither. The mixed
positive and absence cannot belong to any one permitted reference. -/
public theorem local_absence_does_not_identify_common_reference :
    ∃ (discovered : Discovery Bool Unit Unit) (allowed : Set (Bool → Outcome Unit Unit)),
      discovered.lookup false = .present () ∧ discovered.lookup true = .absent ∧
      (∀ name, ∃ reference ∈ allowed, Set.EqOn discovered.lookup reference {name}) ∧
      ¬ ∃ reference ∈ allowed, Set.EqOn discovered.lookup reference Set.univ := by
  let discovered : Discovery Bool Unit Unit :=
    ⟨fun name => if name then none else some (.ok ()), Set.univ⟩
  let positive : Bool → Outcome Unit Unit := fun _ => .present ()
  let negative : Bool → Outcome Unit Unit := fun _ => .absent
  let allowed : Set (Bool → Outcome Unit Unit) := {positive, negative}
  have found : discovered.lookup false = .present () := (Discovery.lookup_present_iff _ _ _).mpr rfl
  have absent : discovered.lookup true = .absent := (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, trivial⟩
  refine ⟨discovered, allowed, found, absent, ?_, ?_⟩
  · intro name
    cases name with
    | false => exact ⟨positive, by simp [allowed], Set.eqOn_singleton.mpr found⟩
    | true => exact ⟨negative, by simp [allowed], Set.eqOn_singleton.mpr absent⟩
  · rintro ⟨reference, permitted, coincides⟩
    rcases (by simpa [allowed] using permitted : reference = positive ∨ reference = negative) with rfl | rfl
    · have answer := coincides (Set.mem_univ true)
      rw [absent] at answer
      cases answer
    · have answer := coincides (Set.mem_univ false)
      rw [found] at answer
      cases answer

/-- A matching union can hide a conflicting omission at a shared name. -/
public theorem union_does_not_check_overlap :
    ∃ (scope observed : Bool → Set Unit) (reports : Unit → Option (Except Unit Unit)),
      Set.EqOn (· ∈ reported scope observed) (fun name => (reports name).isSome = true)
        (⋃ index, scope index) ∧
      () ∈ scope true ∩ observed true ∧ () ∈ scope false \ observed false := by
  refine ⟨fun _ => Set.univ, fun index => if index then Set.univ else ∅, fun _ => some (.ok ()),
    ?_, by simp⟩
  intro name _
  simp [reported]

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
      reference.lookup true = .present () := by
  refine ⟨fun _ => {false}, fun name => if name then some (.error ()) else none,
    ⟨fun name => if name then some (.ok ()) else none, {false}⟩, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · exact fun _ => ⟨Set.eqOn_singleton.mpr rfl, fun _ covered => covered.1⟩
  · intro name
    cases name <;> rfl
  · exact (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, by simp [discovery]⟩
  · exact (Discovery.lookup_report_iff _ _ (.error ())).mpr rfl
  · exact (Discovery.lookup_present_iff _ _ _).mpr rfl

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
  let reports : Option Bool → Option (Except Unit Unit) :=
    Option.map (fun name => if name then .error () else .ok ())
  let observed : Bool → Set (Option Bool) := fun index => if index then ∅ else {some false}
  let scope := fun index => insert none (observed index)
  let reference : Discovery (Option Bool) Unit Unit := ⟨reports, {none}⟩
  have admitted := (admissible_iff scope observed reports {reference}).mpr (by
    refine ⟨reference, rfl, fun _ _ binding => binding, fun index => ⟨?_, ?_⟩⟩
    · intro name listed
      have atJob : name = some false := by
        have h := listed.2
        cases index <;> simp [observed] at h
        exact h
      subst name
      rfl
    · intro name omitted
      have atMissing := (Set.mem_insert_iff.mp omitted.1).resolve_right omitted.2
      subst name
      exact (Discovery.lookup_absent_iff reference none).mpr ⟨rfl, rfl⟩)
  obtain ⟨inventories, other, permitted, agrees⟩ := admitted
  have same : other = reference := permitted
  subst other
  exact ⟨scope, observed, reports, reference, by simp [scope], rfl, by simp [scope, observed],
    by simp [scope, observed], (Discovery.lookup_absent_iff _ _).mpr ⟨rfl, by simp [discovery, scope]⟩,
    (Discovery.lookup_present_iff _ _ _).mpr rfl,
    (Discovery.lookup_report_iff _ _ (.error ())).mpr rfl, inventories, agrees⟩

end Hydra.Evaluation.Distributed.Coverage
