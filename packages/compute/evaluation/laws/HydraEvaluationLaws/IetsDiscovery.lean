module

public import HydraIngestion.Ingestion

/-!
# Iets discovery refinement

Connects `ReportTable` stream offers and sealing to actual snapshot evaluation
denotations. A sealed journal prefix with no independent coverage witness
(`certificate = none`) yields `.unknown` rather than `.absent` for every
unreported attribute path. With a verified coverage certificate covering the
requested paths (excluding ancestor traversal errors and unexpanded aggregate
members), lookup agrees pointwise with the actual snapshot while preserving
all earlier accepted reports and the original source observation.
-/

namespace Hydra.Evaluator.Iets.Discovery

open Hydra.Evaluation
open Hydra.Evaluator.Ingestion (ReportTable)

/-- A journal prefix sealed without an independent coverage certificate
(`none`, as after late failure, traversal errors, or aggregate-only emission
without branch inventory) cannot certify absence for any unreported path. -/
public theorem prefix_without_coverage_unknown
    {Id Key Provenance Job Diagnostic Terminal : Type*}
    (table : ReportTable Id Key Provenance Job Diagnostic Terminal)
    (openPhase : table.phase = .open) (terminal : Terminal) (name : List String)
    (unreported : table.reports[name]? = none) :
    let sealed := (table.finish terminal none).interpret
    sealed.discovery.lookup name = .unknown ∧
      ∀ path, sealed.discovery.lookup path ≠ .absent := by
  intro sealed
  have hfin : sealed = table.interpret.finish terminal none :=
    table.interpret_finish terminal none
  refine ⟨?_, ?_⟩
  · rw [hfin]
    refine (Discovery.lookup_unknown_iff _ _).mpr ⟨?_, ?_⟩
    · simpa [Prefix.finish, Prefix.discovery, ReportTable.interpret] using unreported
    · dsimp [Prefix.finish, Prefix.discovery, Phase.coverage, Phase.finish, ReportTable.interpret]
      rw [openPhase]
      exact fun h => h
  · intro path habs
    rw [hfin] at habs
    have h := (Prefix.finish_lookup_absent_iff table.interpret terminal none openPhase path).mp habs
    exact h.2

/-- When emitted reports in an attributed `ReportTable` are sound for the
actual snapshot denotation `actual` and complete on a verified coverage
certificate `cert` (excluding ancestor errors and unexpanded aggregates),
sealing with `some cert` refines `actual` pointwise on `cert` while preserving
the source observation and every previously accepted job or diagnostic. -/
public theorem refines_actual_snapshot
    {Id Key Provenance Job Diagnostic Terminal : Type*}
    (table : ReportTable Id Key Provenance Job Diagnostic Terminal)
    (openPhase : table.phase = .open) (terminal : Terminal)
    (cert : Set (List String))
    (actual : List String → Option (Except Diagnostic Job))
    (sound : ∀ name answer, table.reports[name]? = some answer → actual name = some answer)
    (complete : ∀ name ∈ cert, ∀ answer, actual name = some answer → table.reports[name]? = some answer) :
    let sealed := (table.finish terminal (some cert)).interpret
    sealed.result.source = table.source ∧
      (∀ name answer, table.reports[name]? = some answer →
        sealed.discovery.lookup name = answer.recOn Outcome.error Outcome.present) ∧
      ∀ name ∈ cert,
        sealed.discovery.lookup name =
          match actual name with
          | some (.ok job) => .present job
          | some (.error diag) => .error diag
          | none => .absent := by
  intro sealed
  have hfin : sealed = table.interpret.finish terminal (some cert) :=
    table.interpret_finish terminal (some cert)
  have hsrc : sealed.result.source = table.source := by
    rw [hfin]
    exact (Prefix.finish_preserves_source_and_reports table.interpret terminal (some cert)).1
  have hpres : ∀ name answer, table.reports[name]? = some answer →
      sealed.discovery.lookup name = answer.recOn Outcome.error Outcome.present := by
    intro name answer hrep
    rw [hfin]
    refine (Discovery.lookup_report_iff _ _ _).mpr ?_
    simpa [Prefix.finish, Prefix.discovery, ReportTable.interpret] using hrep
  refine ⟨hsrc, hpres, ?_⟩
  intro name hmem
  cases hrep : table.reports[name]? with
  | some answer =>
    rw [sound name answer hrep]
    have hl := hpres name answer hrep
    cases answer <;> simpa using hl
  | none =>
    have hact : actual name = none := by
      cases ha : actual name with
      | none => rfl
      | some answer =>
        have hsome := complete name hmem answer ha
        rw [hrep] at hsome
        cases hsome
    rw [hact, hfin]
    exact (Prefix.finish_lookup_absent_iff table.interpret terminal (some cert) openPhase name).mpr
      ⟨by simp [ReportTable.interpret, hrep], by simpa using hmem⟩

end Hydra.Evaluator.Iets.Discovery
