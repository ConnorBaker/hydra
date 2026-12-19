module

public import Mathlib.Data.Set.Operations

/-!
# Evaluation observations

Discovery describes what can be reported about named jobs. A result has a
source input observation, and a later input observation can cite that result.
The effective input key includes the specification, resolved inputs, and
evaluation context. Observation identity and provenance accompany the key.
-/

namespace Hydra.Evaluation

/-- What a discovery establishes about one name. -/
public inductive Outcome (Job Diagnostic : Type*) where
  | present (job : Job)
  | absent
  | error (diagnostic : Diagnostic)
  | unknown

/-- Reports carry discovered jobs and errors. Coverage certifies that a missing
report establishes absence at the covered name. -/
public structure Discovery (Name Job Diagnostic : Type*) where
  /-- The recorded job or diagnostic for each name with a report. -/
  report : Name → Option (Except Diagnostic Job)
  /-- Names for which a missing report establishes absence. -/
  coverage : Set Name

namespace Discovery

variable {Name Job Diagnostic : Type*}

/-- Interpret the report and coverage together. Specification-only (`noncomputable`):
`coverage` is an arbitrary `Set Name` predicate, so this is not a runtime operation. -/
@[expose] public noncomputable def lookup (discovery : Discovery Name Job Diagnostic) (name : Name) :
    Outcome Job Diagnostic := by
  classical
  exact match discovery.report name with
  | some (.ok job) => .present job
  | some (.error diagnostic) => .error diagnostic
  | none => if name ∈ discovery.coverage then .absent else .unknown

public theorem lookup_absent_iff (discovery : Discovery Name Job Diagnostic) (name : Name) :
    discovery.lookup name = .absent ↔
      discovery.report name = none ∧ name ∈ discovery.coverage := by
  classical
  cases reported : discovery.report name with
  | none =>
    by_cases covered : name ∈ discovery.coverage <;> simp [lookup, reported, covered]
  | some answer => cases answer <;> simp [lookup, reported]

/-- Observing a report depends on the report alone. -/
public theorem lookup_report_iff (discovery : Discovery Name Job Diagnostic) (name : Name)
    (answer : Except Diagnostic Job) :
    discovery.lookup name = answer.recOn Outcome.error Outcome.present ↔
      discovery.report name = some answer := by
  classical
  cases reported : discovery.report name with
  | none =>
    cases answer <;> by_cases covered : name ∈ discovery.coverage <;> simp [lookup, reported, covered]
  | some previous => cases previous <;> cases answer <;> simp [lookup, reported]

/-- A positive observation requires a matching report, even with empty coverage. -/
public theorem lookup_present_iff (discovery : Discovery Name Job Diagnostic) (name : Name)
    (job : Job) : discovery.lookup name = .present job ↔ discovery.report name = some (.ok job) :=
  lookup_report_iff discovery name (.ok job)

/-- A diagnostic is visible as soon as its report is accepted. -/
public theorem lookup_error_iff (discovery : Discovery Name Job Diagnostic) (name : Name)
    (diagnostic : Diagnostic) :
    discovery.lookup name = .error diagnostic ↔ discovery.report name = some (.error diagnostic) :=
  lookup_report_iff discovery name (.error diagnostic)

/-- Without a report or a coverage witness, the answer is unknown. -/
public theorem lookup_unknown_iff (discovery : Discovery Name Job Diagnostic) (name : Name) :
    discovery.lookup name = .unknown ↔ discovery.report name = none ∧ name ∉ discovery.coverage := by
  classical
  cases reported : discovery.report name with
  | none => simp [lookup, reported]
  | some answer => cases answer <;> simp [lookup, reported]

/-- A later discovery view preserves every previously accepted named report. -/
public abbrev ExtendsReports (earlier later : Discovery Name Job Diagnostic) : Prop :=
  ∀ name answer, earlier.report name = some answer → later.report name = some answer

/-- A preserved binding has the same observed answer in both views. -/
public theorem lookup_eq_of_extendsReports {earlier later : Discovery Name Job Diagnostic}
    (extension : earlier.ExtendsReports later) {name : Name} {answer : Except Diagnostic Job}
    (reported : earlier.report name = some answer) : earlier.lookup name = later.lookup name := by
  have before := (lookup_report_iff earlier name answer).mpr reported
  have after := (lookup_report_iff later name answer).mpr (extension name answer reported)
  exact before.trans after.symm

/-- Agreement on the previously reported names characterizes report preservation. -/
public theorem extendsReports_iff_lookup_eq_on_reports
    (earlier later : Discovery Name Job Diagnostic) :
    earlier.ExtendsReports later ↔
      Set.EqOn earlier.lookup later.lookup {name | (earlier.report name).isSome} := by
  constructor
  · intro extension name hasReport
    obtain ⟨answer, reported⟩ := Option.isSome_iff_exists.mp hasReport
    exact lookup_eq_of_extendsReports extension reported
  · intro agree name answer reported
    have hasReport : (earlier.report name).isSome := Option.isSome_iff_exists.mpr ⟨answer, reported⟩
    exact (lookup_report_iff later name answer).mp
      ((agree hasReport).symm.trans ((lookup_report_iff earlier name answer).mpr reported))

/-- Preserving every known lookup preserves the report bindings and each
absence established by coverage. -/
public theorem lookup_eqOn_known_iff (earlier later : Discovery Name Job Diagnostic) :
    Set.EqOn earlier.lookup later.lookup {name | earlier.lookup name ≠ .unknown} ↔
      earlier.ExtendsReports later ∧
        ∀ name, earlier.report name = none → name ∈ earlier.coverage →
          later.report name = none ∧ name ∈ later.coverage := by
  constructor
  · intro agrees
    constructor
    · intro name answer reported
      have observation := (earlier.lookup_report_iff name answer).mpr reported
      have known : earlier.lookup name ≠ .unknown := by
        cases answer <;> simp [observation]
      exact (later.lookup_report_iff name answer).mp ((agrees known).symm.trans observation)
    · intro name unreported covered
      have absent := (earlier.lookup_absent_iff name).mpr ⟨unreported, covered⟩
      have known : earlier.lookup name ≠ .unknown := by simp [absent]
      exact (later.lookup_absent_iff name).mp ((agrees known).symm.trans absent)
  · rintro ⟨reports, absences⟩ name known
    classical
    cases reported : earlier.report name with
    | none =>
      by_cases covered : name ∈ earlier.coverage
      · exact ((earlier.lookup_absent_iff name).mpr ⟨reported, covered⟩).trans
          ((later.lookup_absent_iff name).mpr (absences name reported covered)).symm
      · exact False.elim (known (by simp [lookup, reported, covered]))
    | some answer => exact lookup_eq_of_extendsReports reports reported

/-- A compatible later prefix still observes each previously reported job. -/
public theorem lookup_present_of_extendsReports {earlier later : Discovery Name Job Diagnostic}
    (extension : earlier.ExtendsReports later) {name : Name} {job : Job}
    (present : earlier.lookup name = .present job) : later.lookup name = .present job := by
  apply (lookup_present_iff later name job).mpr
  exact extension name (.ok job) ((lookup_present_iff earlier name job).mp present)

/-- Limit both the reports and their coverage to a set of names. Specification-only
(`noncomputable`): `scope` is an arbitrary `Set Name` predicate, so this is not a
runtime operation. -/
public noncomputable def restrict (discovery : Discovery Name Job Diagnostic) (scope : Set Name) :
    Discovery Name Job Diagnostic := by
  classical
  exact ⟨fun name => if name ∈ scope then discovery.report name else none,
    discovery.coverage ∩ scope⟩

open scoped Classical in
/-- Restriction commutes with interpreting a name's observation. -/
public theorem lookup_restrict (discovery : Discovery Name Job Diagnostic) (scope : Set Name)
    (name : Name) :
    (discovery.restrict scope).lookup name =
      (if name ∈ scope then discovery.lookup name else .unknown) := by
  have inter : name ∈ discovery.coverage ∩ scope ↔ name ∈ discovery.coverage ∧ name ∈ scope := Iff.rfl
  by_cases inside : name ∈ scope
  · cases reported : discovery.report name <;> simp [lookup, restrict, inter, inside, reported]
  · simp [lookup, restrict, inter, inside]

/-- The same reports can support either absence or uncertainty. -/
public theorem reports_do_not_determine_absence :
    ∃ covered uncovered : Discovery Unit Unit Unit,
      covered.report = uncovered.report ∧
        covered.lookup () = .absent ∧ uncovered.lookup () = .unknown := by
  refine ⟨⟨fun _ => none, Set.univ⟩, ⟨fun _ => none, ∅⟩, rfl, ?_, ?_⟩
  · simp [lookup]
  · exact (lookup_unknown_iff _ _).mpr ⟨rfl, id⟩

/-- Extending only the report bindings can replace an observed absence with
presence even if the coverage scope stays fixed. -/
public theorem extendsReports_can_change_absence :
    ∃ earlier later : Discovery Unit Unit Unit,
      earlier.ExtendsReports later ∧ earlier.coverage = later.coverage ∧
        earlier.lookup () = .absent ∧ later.lookup () = .present () := by
  refine ⟨⟨fun _ => none, Set.univ⟩, ⟨fun _ => some (.ok ()), Set.univ⟩,
    ?_, rfl, ?_, ?_⟩
  · intro _ _ impossible
    cases impossible
  · exact (lookup_absent_iff _ _).mpr ⟨rfl, Set.mem_univ _⟩
  · exact (lookup_present_iff _ _ _).mpr rfl

end Discovery

/-- What was requested and which inputs were observed on that occasion. -/
public structure InputObservation (Id Key Provenance : Type*) where
  /-- Identity of this input observation. -/
  id : Id
  /-- The specification, resolved inputs, and context that govern evaluation. -/
  effectiveInputs : Key
  /-- How the observed inputs were obtained. -/
  provenance : Provenance

/-- Discovery together with the input observation that produced it. -/
public structure Result (Id Key Provenance Name Job Diagnostic : Type*) where
  /-- The input observation that produced this discovery. -/
  source : InputObservation Id Key Provenance
  /-- The answers the result establishes about named jobs. -/
  discovery : Discovery Name Job Diagnostic

/-- The answer to one input observation, possibly by citation of earlier discovery. -/
public structure Observation (Id Key Provenance Name Job Diagnostic : Type*) where
  /-- The input observation being answered. -/
  input : InputObservation Id Key Provenance
  /-- The cited discovery result, including its original source. -/
  result : Result Id Key Provenance Name Job Diagnostic

namespace Observation

variable {Id Key Provenance Name Job Diagnostic : Type*}

/-- Specification-only (`noncomputable`) lookup on the cited discovery result; not a
runtime operation. -/
public noncomputable def lookup (observation : Observation Id Key Provenance Name Job Diagnostic) :
    Name → Outcome Job Diagnostic :=
  observation.result.discovery.lookup

/-- The cited answers are among the allowed results for the observed inputs. -/
public def admissible (observation : Observation Id Key Provenance Name Job Diagnostic)
    (allowed : Key → Set (Name → Outcome Job Diagnostic)) : Prop :=
  observation.lookup ∈ allowed observation.input.effectiveInputs

end Observation

namespace Result

variable {Id Key Provenance Name Job Diagnostic : Type*}

/-- Answer a new input observation by citing a discovery result and its source. -/
public def cite (result : Result Id Key Provenance Name Job Diagnostic)
    (input : InputObservation Id Key Provenance) : Observation Id Key Provenance Name Job Diagnostic :=
  ⟨input, result⟩

public theorem cite_observation (result : Result Id Key Provenance Name Job Diagnostic)
    (input : InputObservation Id Key Provenance) : (result.cite input).input = input := by
  rw [cite]

public theorem cite_result (result : Result Id Key Provenance Name Job Diagnostic)
    (input : InputObservation Id Key Provenance) : (result.cite input).result = result := by
  rw [cite]

public theorem cite_lookup (result : Result Id Key Provenance Name Job Diagnostic)
    (input : InputObservation Id Key Provenance) :
    (result.cite input).lookup = result.discovery.lookup := by
  rw [Observation.lookup, cite_result]

/-- Equal effective inputs preserve the admissibility of the cited answers. -/
public theorem cite_admissible_iff (result : Result Id Key Provenance Name Job Diagnostic)
    (input : InputObservation Id Key Provenance)
    (allowed : Key → Set (Name → Outcome Job Diagnostic))
    (sameInputs : input.effectiveInputs = result.source.effectiveInputs) :
    (result.cite input).admissible allowed ↔ result.discovery.lookup ∈ allowed result.source.effectiveInputs := by
  simp only [Observation.admissible, cite_lookup, cite_observation, sameInputs]

end Result

end Hydra.Evaluation
