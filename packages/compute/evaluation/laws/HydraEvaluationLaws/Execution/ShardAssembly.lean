module

public import HydraEvaluationLaws.Execution.DiscoveryCoverage
public import HydraEvaluationLaws.MembershipHistory
import all HydraEvaluationLaws.MembershipHistory
import all HydraStoreApi.Evaluation
import all HydraEvaluationLaws.Execution.DiscoveryCoverage

/-! Completing a parent's recorded reports with scoped shard answers. -/

namespace Hydra.Evaluation.Distributed

variable {Invocation Id Key Provenance Name Job Diagnostic : Type*}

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
  have accepts : history.Accepts parent ⟨prior.source, final⟩ ↔
      prior.discovery.ExtendsReports final := by
    simp [MembershipHistory.Accepts, recorded]
  rw [accepts]
  constructor
  · intro exactness
    refine ⟨?_, Set.subset_union_right.trans exactness.le, ?_, ?_⟩
    · intro n answer old
      have known := (prior.discovery.lookup_report_iff n answer).mpr old
      have member : (n, answer.recOn Outcome.error Outcome.present) ∈ early :=
        mem_knownGraph_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_, old⟩, known,
          by cases answer <;> simp⟩
      exact (final.lookup_report_iff n answer).mp
        (mem_knownGraph_iff.mp (exactness.le (.inl member))).2.1
    · intro n answer fresh binding
      have member := exactness.ge (mem_knownGraph_iff.mpr ⟨Set.mem_univ n,
        (final.lookup_report_iff n answer).mpr binding, by cases answer <;> simp⟩)
      exact member.resolve_left fun h =>
        Option.isSome_iff_ne_none.mp (mem_knownGraph_iff.mp h).1 fresh
    · intro n covered missing
      have member := exactness.ge (mem_knownGraph_iff.mpr ⟨Set.mem_univ n,
        (final.lookup_absent_iff n).mpr ⟨missing, covered⟩, by simp⟩)
      apply member.resolve_left
      intro h
      obtain ⟨reported, absent, _⟩ := mem_knownGraph_iff.mp h
      exact Option.isSome_iff_ne_none.mp reported ((prior.discovery.lookup_absent_iff n).mp absent).1
  · rintro ⟨extendsOld, agrees, fresh, certified⟩
    apply Set.Subset.antisymm
    · apply Set.union_subset _ agrees
      rintro ⟨n, answer⟩ member
      obtain ⟨reported, observed, known⟩ := mem_knownGraph_iff.mp member
      have same := (Discovery.extendsReports_iff_lookup_eq_on_reports _ _).mp extendsOld reported
      exact mem_knownGraph_iff.mpr ⟨Set.mem_univ _, same.symm.trans observed, known⟩
    · rintro ⟨n, answer⟩ member
      obtain ⟨_, rfl, known⟩ := mem_knownGraph_iff.mp member
      cases old : prior.discovery.report n with
      | some binding =>
        exact Or.inl (mem_knownGraph_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_, old⟩,
          Discovery.lookup_eq_of_extendsReports extendsOld old, known⟩)
      | none =>
        apply Or.inr
        cases binding : reports n with
        | some value =>
          rw [(final.lookup_report_iff n value).mpr binding]
          exact fresh n value old binding
        | none =>
          have covered : n ∈ ⋃ i, scope i := by
            by_contra uncovered
            exact known (by simp [final, Coverage.discovery, Discovery.lookup, binding, uncovered])
          rw [(final.lookup_absent_iff n).mpr ⟨binding, covered⟩]
          exact certified n covered binding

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
  refine ⟨⟨rfl, fun _ _ h => h⟩, ?_, ?_⟩
  · ext ⟨n, answer⟩
    cases n <;> cases answer <;> simp [early, shards, mem_knownGraph_iff, mem_assemble_iff, silent, prior,
      Discovery.lookup]
  · ext ⟨n, answer⟩
    cases n <;> cases answer <;> simp [mem_knownGraph_iff, final, Coverage.discovery, prior, scope,
      Discovery.lookup]

end Hydra.Evaluation.Distributed
