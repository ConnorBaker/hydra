module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery

/-!
# Distributed evaluator refinement

Establishes a common permitted interpretation for admitted distributed shard
results across predecessor prefixes, compatible replacements, and replay
cursors (`admitted_common`), and separates positive lookup, certified absence,
diagnostic agreement, and unresolved/ancestor-error uncertainty (`verdict_iff`).
-/

namespace Hydra.Evaluation.DistributedRefinement

open Hydra.Evaluator Hydra.Evaluation
open Hydra.Controller.ShardAuthority
open Hydra.Controller.ShardAuthority.IetsCoverage (Manifest)
open Hydra.Controller.ShardAuthority.IetsRun (Config)
open Hydra.Controller.ShardAuthority.Sealing (Coverage CertifiedCoverage)
open Hydra.Controller.ShardAuthority.Refinement (Semantics Preserves JournalView
  positives requested lookup completed open_refinement)

/-- For a directed semantic family `allowed c.input` and sound journal views
backing every child replay in a certified shard observation, all admitted
positive facts (across predecessor prefixes and compatible replacements) agree
with one common `reference ∈ allowed c.input`, retain their first-citation
parent attribution, and match `Refinement.lookup m obs` on `requested m`.
An unsealed open candidate also embeds into a permitted reference without
claiming absence. -/
public theorem admitted_common {E : Type} {c : Config E}
    {views : List (JournalView c)} {allowed : Semantics}
    {obs : Sealing.Observation} {coverage : Coverage} {cert : CertifiedCoverage} {m : Manifest}
    (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed)
    (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence)
    (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) :
    ∃ reference ∈ allowed c.input,
      Set.EqOn (lookup m obs) reference (requested m) ∧
      (∀ p ∈ positives views, reference p.1 = .present p.2) ∧
      (∀ name ∈ requested m, ∃ first : SQLite.Report,
        obs.lookup m.member name = .present first ∧
        first.parent = c.parent ∧
        ∀ fact, (name, fact) ∈ positives views ↔ fact = first.fact) ∧
      ∀ (unsealed : Sealing.Observation), unsealed.receipt = none →
        (∀ row ∈ unsealed.canonical, ∃ view ∈ views, view.Cites row) →
        ∃ openRef ∈ allowed c.input,
          Distributed.knownGraph (lookup m unsealed) Set.univ ⊆
            Distributed.knownGraph openRef Set.univ := by
  obtain ⟨ref, hmem, heq, hpos, hfirst⟩ :=
    completed possible combine valid parent closed checked backed
  refine ⟨ref, hmem, heq, hpos, hfirst, ?_⟩
  intro unsealed hrec hcited
  exact open_refinement possible combine valid hrec hcited m

/-- Guarded verdict combining positive canonical citations from a sealing
observation, explicit diagnostics, and an `unresolved` set representing
covering shards that have not resolved or carry ancestor failures. -/
@[expose] public noncomputable def guardedVerdict
    (obs : Sealing.Observation)
    (member : SQLite.Parent → String → List String → Bool)
    (diagnostics : List String → Option Iets.Diagnostic)
    (unresolved : Set (List String))
    (name : List String) : Outcome SQLite.Report Iets.Diagnostic := by
  classical
  exact match obs.canonical.find? (·.name == name) with
  | some report => .present report
  | none =>
    match diagnostics name with
    | some diag => .error diag
    | none =>
      if name ∉ unresolved then
        match obs.lookup member name with
        | .absent => .absent
        | _ => .unknown
      else .unknown

/-- Separate positive lookup, diagnostic agreement, certified absence, and
unresolved/ancestor-error uncertainty:
- positive lookup retains the canonical `SQLite.Report` (with segmented name
  and normalized derivation/output fact);
- diagnostics appear whenever no positive report occupies `name`;
- absence holds iff no canonical report or diagnostic exists, no unresolved
  covering shard or ancestor failure covers `name`, and `obs` carries a
  `succeeded` seal receipt whose `member` predicate covers `name`;
- any unresolved covering shard or ancestor error leaves absence uncertified
  (`.unknown`, never `.absent`). -/
public theorem verdict_iff
    (obs : Sealing.Observation)
    (member : SQLite.Parent → String → List String → Bool)
    (diagnostics : List String → Option Iets.Diagnostic)
    (unresolved : Set (List String))
    (name : List String) :
    (∀ report, guardedVerdict obs member diagnostics unresolved name = .present report ↔
      obs.canonical.find? (·.name == name) = some report) ∧
    (∀ diag, guardedVerdict obs member diagnostics unresolved name = .error diag ↔
      obs.canonical.find? (·.name == name) = none ∧ diagnostics name = some diag) ∧
    (guardedVerdict obs member diagnostics unresolved name = .absent ↔
      obs.canonical.find? (·.name == name) = none ∧
      diagnostics name = none ∧
      name ∉ unresolved ∧
      ∃ parent coverage, obs.receipt = some ⟨parent, .succeeded coverage⟩ ∧
        member parent coverage.evidence name = true) ∧
    (obs.canonical.find? (·.name == name) = none →
      diagnostics name = none →
      name ∈ unresolved →
      guardedVerdict obs member diagnostics unresolved name = .unknown) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro report
    cases hrep : obs.canonical.find? (·.name == name) with
    | some r => simp [guardedVerdict, hrep]
    | none =>
      cases hdiag : diagnostics name with
      | some d => simp [guardedVerdict, hrep, hdiag]
      | none =>
        by_cases hun : name ∈ unresolved
        · simp [guardedVerdict, hrep, hdiag, hun]
        · cases hl : obs.lookup member name <;> simp [guardedVerdict, hrep, hdiag, hun, hl]
  · intro diag
    cases hrep : obs.canonical.find? (·.name == name) with
    | some r => simp [guardedVerdict, hrep]
    | none =>
      cases hdiag : diagnostics name with
      | some d => simp [guardedVerdict, hrep, hdiag]
      | none =>
        by_cases hun : name ∈ unresolved
        · simp [guardedVerdict, hrep, hdiag, hun]
        · cases hl : obs.lookup member name <;> simp [guardedVerdict, hrep, hdiag, hun, hl]
  · have habs := Sealing.Observation.lookup_absent_iff obs member name
    cases hrep : obs.canonical.find? (·.name == name) with
    | some r => simp [guardedVerdict, hrep]
    | none =>
      cases hdiag : diagnostics name with
      | some d => simp [guardedVerdict, hrep, hdiag]
      | none =>
        by_cases hun : name ∈ unresolved
        · simp [guardedVerdict, hrep, hdiag, hun]
        · cases hl : obs.lookup member name with
          | absent =>
            have hseal := (habs.mp hl).2
            simp [guardedVerdict, hrep, hdiag, hun, hl, hseal]
          | present r =>
            have hne : obs.lookup member name ≠ .absent := by simp [hl]
            simp only [guardedVerdict, hrep, hdiag, hun, hl, not_false_eq_true, ↓reduceIte,
              reduceCtorEq, false_iff, true_and]
            intro hseal
            exact hne (habs.mpr ⟨hrep, hseal⟩)
          | error e => exact e.elim
          | unknown =>
            have hne : obs.lookup member name ≠ .absent := by simp [hl]
            simp only [guardedVerdict, hrep, hdiag, hun, hl, not_false_eq_true, ↓reduceIte,
              reduceCtorEq, false_iff, true_and]
            intro hseal
            exact hne (habs.mpr ⟨hrep, hseal⟩)
  · intro hrep hdiag hun
    simp [guardedVerdict, hrep, hdiag, hun]

end Hydra.Evaluation.DistributedRefinement
