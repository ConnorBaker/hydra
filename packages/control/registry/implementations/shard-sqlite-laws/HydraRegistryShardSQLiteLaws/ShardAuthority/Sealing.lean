module

public import HydraRegistryShardSQLite.Sealing
import all HydraRegistryShardSQLite.Sealing

namespace Hydra.Controller.ShardAuthority.Sealing

open SQLite (Assignment Entry Parent)

/-- The executable lookup presents exactly the report and coverage semantics
of its observation. -/
public theorem Observation.lookup_denotes (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = (observation.discovery member).lookup name := by
  classical
  let discovery := observation.discovery member
  have foundReport : discovery.report name =
      (observation.canonical.find? (·.name == name)).map Except.ok := rfl
  have covered : name ∈ discovery.coverage ↔ covers observation member name = true := Iff.rfl
  cases found : observation.canonical.find? (·.name == name) with
  | some report =>
    have present := (discovery.lookup_present_iff name report).mpr (by simp [foundReport, found])
    simp [lookup, found, discovery, ← present]
  | none =>
    have unreported : discovery.report name = none := by simp [foundReport, found]
    have absent := discovery.lookup_absent_iff name
    by_cases hasCoverage : covers observation member name = true
    · have lookupAbsent := absent.mpr ⟨unreported, covered.mpr hasCoverage⟩
      change observation.lookup member name = discovery.lookup name
      simp [lookup, found, hasCoverage, lookupAbsent]
    · change observation.lookup member name = discovery.lookup name
      cases observed : discovery.lookup name with
      | present report =>
        have reported := (discovery.lookup_present_iff name report).mp observed
        simp [unreported] at reported
      | absent => exact (hasCoverage (covered.mp (absent.mp observed).2)).elim
      | error diagnostic => exact diagnostic.elim
      | unknown => simp [lookup, found, hasCoverage]

/-- Within this observation API an absence entails both successful coverage
of the queried name and lack of any retained positive citation for that name. -/
public theorem Observation.lookup_absent_iff (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String) :
    observation.lookup member name = .absent ↔
      observation.canonical.find? (·.name == name) = none ∧
        ∃ parent coverage, observation.receipt = some ⟨parent, .succeeded coverage⟩ ∧
          member parent coverage.evidence name = true := by
  rw [lookup_denotes, Hydra.Evaluation.Discovery.lookup_absent_iff]
  simp only [discovery, Option.map_eq_none_iff, Set.mem_ofPred_eq]
  cases receipt : observation.receipt with
  | none => simp [covers, receipt]
  | some value =>
    rcases value with ⟨parent, outcome⟩
    cases outcome <;> simp [covers, receipt, and_assoc]

/-- An unmet request policy preserves uncertainty about any unreported name. -/
public theorem Observation.lookup_unsatisfied_unknown (observation : Observation)
    (member : Parent → String → List String → Bool) (name : List String)
    {parent : Parent} {reason : String} {children : Array Citation}
    (receipt : observation.receipt = some ⟨parent, .unsatisfied reason children⟩)
    (unreported : observation.canonical.find? (·.name == name) = none) :
    observation.lookup member name = .unknown := by
  simp [lookup, covers, receipt, unreported]

private theorem settlementBinding {entry : Entry} {shard : String} {assignment : Assignment}
    (found : settledUnder entry = some (shard, assignment)) :
    shard = entry.obligation.id ∧ assignment.epoch = entry.epoch ∧
      some assignment.worker = entry.worker ∧
      ∃ covered evidence successors,
        entry.terminal = some (.settle shard assignment covered evidence successors) := by
  cases terminal : entry.terminal with
  | none => simp [settledUnder, terminal] at found
  | some command =>
    cases command with
    | claim => simp [settledUnder, terminal] at found
    | abandon => simp [settledUnder, terminal] at found
    | settle id authority covered evidence successors =>
      simp only [settledUnder, terminal] at found
      split at found <;> simp_all

private theorem checked_entry {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    matchesEntry observation coverage entry = true := by
  have checked : observation.frontier.entries.all (matchesEntry observation coverage) = true := by
    simp only [Observation.certify] at accepted
    split at accepted
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  obtain ⟨i, bound, atIndex⟩ := Array.mem_iff_getElem.mp retained
  rw [← atIndex]
  exact Array.all_eq_true.mp checked i bound

/-- A checked candidate witnessed a settlement for each retained obligation.
An unresolved obligation or abandonment cannot count as coverage. -/
public theorem Observation.certify_requires_settlement {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ id assignment covered evidence successors,
      entry.terminal = some (.settle id assignment covered evidence successors) := by
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some scope =>
    obtain ⟨_, _, _, covered, evidence, successors, terminal⟩ := settlementBinding settlement
    exact ⟨scope.1, scope.2, covered, evidence, successors, terminal⟩

/-- Each retained obligation has an exact replay candidate with precisely the
positive reports accepted for that physical authority. -/
public theorem Observation.certify_reconciles_positives {observation : Observation}
    {coverage : Coverage} {certified : CertifiedCoverage}
    (accepted : observation.certify coverage = some certified) {entry : Entry}
    (retained : entry ∈ observation.frontier.entries) :
    ∃ child ∈ coverage.children, child.parent = observation.frontier.parent ∧
      child.obligation = entry.obligation ∧ child.citation.shard = entry.obligation.id ∧
      child.citation.assignment.epoch = entry.epoch ∧
      some child.citation.assignment.worker = entry.worker ∧
      ∀ report, report ∈ child.positives ↔ report ∈ observation.physical ∧
        report.shard = child.citation.shard ∧ report.assignment = child.citation.assignment := by
  have matched := checked_entry accepted retained
  cases settlement : settledUnder entry with
  | none => simp [matchesEntry, settlement] at matched
  | some assignment =>
    let candidates := coverage.children.find? (sameChild assignment.1 assignment.2)
    have found : candidates.any (matchesChild observation entry) = true := by
      simpa [matchesEntry, settlement, candidates] using matched
    obtain ⟨child, witness, exactMatch⟩ := (Option.any_eq_true _ _).mp found
    have fields := Bool.and_eq_true_iff.mp exactMatch
    have binding := Bool.and_eq_true_iff.mp fields.1
    have exactChild := Array.find?_some witness
    simp only [sameChild, Bool.and_eq_true_iff, beq_iff_eq] at exactChild
    obtain ⟨shard, epoch, worker, _⟩ := settlementBinding settlement
    refine ⟨child, Array.mem_of_find?_eq_some witness, beq_iff_eq.mp binding.1,
      beq_iff_eq.mp binding.2, exactChild.1.trans shard, exactChild.2 ▸ epoch,
      exactChild.2 ▸ worker, fun report => ?_⟩
    rw [← beq_iff_eq.mp fields.2, Array.mem_mergeSort, Array.mem_filter]
    simp only [Bool.and_eq_true_iff, beq_iff_eq]

end Hydra.Controller.ShardAuthority.Sealing
