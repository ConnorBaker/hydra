module

public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Sealing
import all HydraRegistryShardSQLite.IetsCoverage

namespace Hydra.Controller.ShardAuthority.IetsCoverage

open Hydra.Evaluator
open SQLite (Entry Obligation Parent Report)

/-- The manifest's complete-report policy can be checked on consecutive pages. -/
public theorem Manifest.complete_append (manifest : Manifest) (parent : Parent) (scope : Obligation)
    (left right : Array (Iets.Report × String)) (outcome : IetsJournal.TerminalOutcome) :
    manifest.complete parent scope (left ++ right) outcome =
      (manifest.complete parent scope left outcome && manifest.complete parent scope right outcome) := by
  simp [Manifest.complete, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- An unmet name belongs to the original manifest and precludes a positive
certificate from the same evidence. This decision asserts no job absence. -/
public theorem Manifest.unsatisfied_refuses_certificate {manifest : Manifest}
    {observation : Sealing.Observation} {name : List String}
    (failed : manifest.unsatisfied observation = some name) :
    (∃ expected ∈ manifest.required, expected.name = name) ∧ manifest.certify observation = none := by
  unfold Manifest.unsatisfied at failed
  split at failed
  · obtain ⟨expected, found, rfl⟩ := Option.map_eq_some_iff.mp failed
    have unmet := Array.find?_some found
    have inManifest := Array.mem_of_find?_eq_some found
    obtain ⟨i, bound, index⟩ := Array.mem_iff_getElem.mp inManifest
    have incomplete : manifest.required.all (retained observation) = false := by
      apply Bool.eq_false_iff.mpr
      intro covered
      have matchesAt := Array.all_eq_true.mp covered i bound
      rw [index] at matchesAt
      simp [matchesAt] at unmet
    exact ⟨⟨expected, inManifest, rfl⟩, by simp [Manifest.certify, incomplete]⟩
  · contradiction

/-- Once bound to the manifest, an immutable inventory supplies a positive
certificate exactly when no required positive is left unsatisfied. -/
public theorem Manifest.unsatisfied_none_iff {manifest : Manifest} {observation : Sealing.Observation}
    (bound : observation.frontier.parent.root.scope = manifest.evidence) :
    manifest.unsatisfied observation = none ↔ manifest.certify observation = some manifest.evidence := by
  simp only [Manifest.unsatisfied, Manifest.certify, bound, beq_self_eq_true, ite_true,
    Option.map_eq_none_iff, Array.find?_eq_none]
  constructor
  · intro noneUnmet
    have covered : manifest.required.all (retained observation) = true :=
      Array.all_eq_true_iff_forall_mem.mpr fun expected required => by
        simpa using noneUnmet expected required
    simp [covered]
  · intro certified expected required
    split at certified
    · have covered : manifest.required.all (retained observation) = true := by assumption
      have observed := Array.all_eq_true_iff_forall_mem.mp covered expected required
      simp [observed]
    · contradiction

/-- A covered name has a first citation and agrees with its expected fact if
the manifest specified one. A missing required name therefore prevents a seal. -/
public theorem Manifest.certify_requires_positive {manifest : Manifest}
    {observation : Sealing.Observation} {evidence : String} {name : List String}
    (closed : manifest.certify observation = some evidence)
    (covered : manifest.member observation.frontier.parent evidence name = true) :
    ∃ (required : Expected) (report : Report), required ∈ manifest.required ∧ required.name = name ∧
      observation.canonical.find? (·.name == name) = some report ∧
      report.parent = observation.frontier.parent ∧
      (∀ fact, required.fact = some fact → report.fact = fact) ∧
      ∃ (latest : Report) (entry : Entry) (scope settlement : String) (successors : Array Obligation),
        latest ∈ observation.physical ∧ latest.parent = observation.frontier.parent ∧
        latest.name = name ∧ latest.fact = report.fact ∧ entry ∈ observation.frontier.entries ∧
        entry.terminal = some (.settle latest.shard latest.assignment scope settlement successors) := by
  have allRetained : manifest.required.all (retained observation) = true := by
    unfold Manifest.certify at closed
    split at closed
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · contradiction
  have known : (manifest.required.any (·.name == name)) = true := by
    unfold Manifest.member at covered
    exact (Bool.and_eq_true_iff.mp covered).2
  obtain ⟨i, bound, requiredAt⟩ := Array.any_eq_true.mp known
  have sameName : manifest.required[i].name = name := beq_iff_eq.mp requiredAt
  have retainedAt : retained observation manifest.required[i] = true :=
    Array.all_eq_true.mp allRetained i bound
  unfold retained at retainedAt
  cases found : observation.canonical.find? (·.name == manifest.required[i].name) with
  | none => simp [found] at retainedAt
  | some report =>
    rw [found] at retainedAt
    have fields := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp retainedAt).1
    rw [sameName] at found
    refine ⟨manifest.required[i], report, Array.getElem_mem bound, sameName, found,
      beq_iff_eq.mp fields.1, ?_, ?_⟩
    · intro fact specified
      have checked := fields.2
      simp only [specified, Option.all_some, beq_iff_eq] at checked
      exact checked.symm
    · obtain ⟨j, inPhysical, physicalAt⟩ := Array.any_eq_true.mp (Bool.and_eq_true_iff.mp retainedAt).2
      simp only [sameName, Bool.and_eq_true_iff, beq_iff_eq] at physicalAt
      obtain ⟨k, inEntries, current⟩ := Array.any_eq_true.mp physicalAt.2
      let latest := observation.physical[j]
      let entry := observation.frontier.entries[k]
      change settledFor latest entry = true at current
      cases terminal : entry.terminal with
      | none => simp [settledFor, terminal] at current
      | some command =>
        cases command with
        | claim => simp [settledFor, terminal] at current
        | abandon => simp [settledFor, terminal] at current
        | settle id assignment scope settlement successors =>
          simp only [settledFor, terminal, Bool.and_eq_true_iff, beq_iff_eq] at current
          obtain ⟨⟨⟨⟨sameShard, _⟩, sameAssignment⟩, _⟩, _⟩ := current
          refine ⟨latest, entry, scope, settlement, successors, Array.getElem_mem inPhysical,
            physicalAt.1.1.1, physicalAt.1.1.2, physicalAt.1.2, Array.getElem_mem inEntries, ?_⟩
          simpa only [sameShard, sameAssignment] using terminal

/-- A seal backed by this certificate cannot report a name absent. Membership
asserts that the name is required, and the certificate requires its citation. -/
public theorem Manifest.lookup_ne_absent {manifest : Manifest} {observation : Sealing.Observation}
    {coverage : Sealing.CertifiedCoverage} {name : List String}
    (closed : manifest.certify observation = some coverage.evidence)
    (sealed : observation.receipt = some ⟨observation.frontier.parent, .succeeded coverage⟩) :
    observation.lookup manifest.member name ≠ .absent := by
  intro absent
  obtain ⟨missing, parent, certified, receipt, covered⟩ :=
    (observation.lookup_absent_iff manifest.member name).mp absent
  rw [sealed] at receipt
  cases receipt
  obtain ⟨_, _, _, _, reported, _⟩ := Manifest.certify_requires_positive closed covered
  rw [reported] at missing
  contradiction

/-- A diagnostic at any ancestor of a required name blocks coverage even
when the diagnostic's producer would not own the descendant. -/
public theorem Manifest.complete_refuses_requested_prefix {manifest : Manifest} {parent : Parent}
    {scope : Obligation} {rows : Array (Iets.Report × String)} {outcome : IetsJournal.TerminalOutcome}
    {path : List String} {diagnostic : Iets.Diagnostic} {raw : String} {required : Expected}
    (observed : (⟨path, .error diagnostic⟩, raw) ∈ rows) (requested : required ∈ manifest.required)
    (ancestor : path <+: required.name) : manifest.complete parent scope rows outcome = false := by
  apply Bool.eq_false_iff.mpr
  intro closed
  have accepted := (Bool.and_eq_true_iff.mp closed).2
  obtain ⟨i, inRows, row⟩ := Array.mem_iff_getElem.mp observed
  obtain ⟨j, inManifest, expected⟩ := Array.mem_iff_getElem.mp requested
  have failed := Array.all_eq_true.mp accepted i inRows
  rw [row] at failed
  have hasPrefix : (manifest.required.any fun expected => path.isPrefixOf expected.name) = true :=
    Array.any_eq_true.mpr ⟨j, inManifest, by simpa [expected] using List.isPrefixOf_iff_prefix.mpr ancestor⟩
  simp [Manifest.allowsReport, hasPrefix] at failed

end Hydra.Controller.ShardAuthority.IetsCoverage
