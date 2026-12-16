module

public import HydraRegistry.StandingEvaluation
public import HydraExecutionLaws.ReleaseValidator.Joint
import all HydraRegistry.StandingEvaluation
import all HydraExecutionLaws.ReleaseValidator
import all HydraExecutionLaws.ReleaseValidator.Joint

/-! Projection into an accepted standing scope. A preferred release for
display and evidence discharging exact revisions are separate observations. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator

variable (m : Manifest) (o : Observations) (check : Joint.Check)

/-- Every qualifying scan in the supplied release scope, before ranking. -/
public def results : Set (Evaluation.Result String String String Path Job Unit) :=
  {r | ∃ a chosen, (Joint.constrained m o check).qualifies a r chosen}

/-- Correlate qualifying occurrences and effective inputs. The caller
supplies the accepted requests for the same configured scope. -/
public def snapshot (accepted : List Request) : Snapshot Request String String :=
  ⟨accepted, (Joint.candidates m o check).map fun entry =>
    let s := (o.scan entry.1).source
    (s.1, s.2.1)⟩

/-- A projected source pair comes from one complete jointly admissible
family. Every qualifying pair survives, including lower-ranked revisions. -/
public theorem sources (accepted : List Request) (pair : String × String) :
    pair ∈ (snapshot m o check accepted).qualified ↔
    ∃ r ∈ results m o check, (r.source.id, r.source.effectiveInputs) = pair := by
  rw [snapshot, List.mem_map]
  constructor
  · rintro ⟨⟨a, rows⟩, mem, rfl⟩
    obtain ⟨r, chosen, yes, _⟩ := (Joint.mem_candidates m o check).mp mem
    obtain rfl := Joint.observed m o check yes
    exact ⟨_, ⟨a, chosen, yes⟩, rfl⟩
  · rintro ⟨r, ⟨a, chosen, yes⟩, rfl⟩
    obtain rfl := Joint.observed m o check yes
    exact ⟨(a, Joint.rows m o chosen), (Joint.mem_candidates m o check).mpr
      ⟨_, chosen, yes, rfl⟩, rfl⟩

/-- Compute exactly the requests still outstanding at this observation,
without assuming that a selected greatest release covers every request. -/
public theorem outstanding (accepted : List Request) (permits : Request → String × String → Bool) :
    {request | request ∈ (snapshot m o check accepted).outstanding permits} =
      StandingDemand.outstanding (fun request => {pair | permits request pair = true})
        {request | request ∈ accepted} (results m o check) :=
  Snapshot.outstanding_refines _ permits _ (sources m o check accepted)

/-- An independent projection of a completed producer journal at an
identified history cut. Each position gives the segmented job path,
derivation, output and artifact, or no such direct output. The provider
must preserve every position, including those outside the selection. -/
public structure Seal where
  /-- Journal authority and epoch, distinct from the receiving cut. -/
  cut : String × Nat
  /-- Producer, invocation and attempt of this completed journal. -/
  attempt : Attempt
  /-- Effective source binding, including historical provenance. -/
  source : Source
  /-- Exclusive offset of the successful terminal marker. -/
  count : Nat
  /-- Original order, without sorting or compacting the projection. -/
  reports : List (Option (Path × String × String × String))

/-- Independent journal read. Missing evidence cannot discharge demand. -/
public abbrev Read := Attempt → Option Seal

variable (cut : String × Nat) (read : Read)

/-- Evidence for every selected receipt at its claimed original offset.
The scan is allowed to enumerate these reports in a different order. -/
public def Cited (a : Attempt) (receipts : List (Path × Receipt)) : Prop :=
  ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
    s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
    ∀ row ∈ receipts, s.reports[row.2.job.ordinal]? =
      some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact))

/-- Only a complete projection of the requested journal can give a
negative citation answer. Missing, count-inconsistent or crossed evidence gives
no answer. A negative answer concerns only this receipt family. -/
public def citations (a : Attempt) (receipts : List (Path × Receipt)) : Option Bool := do
  let s ← read a
  guard (s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧
    s.count = s.reports.length)
  return receipts.all fun (n, c) =>
    decide (s.reports[c.job.ordinal]? =
      some (some (n, c.job.derivation, c.job.output, c.artifact)))

/-- A positive answer is exactly a simultaneous match against one seal. -/
public theorem citations_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some true ↔ Cited o cut read a receipts := by
  cases h : read a with
  | none => simp [citations, Cited, h]
  | some s =>
    simp [citations, Cited, h, guard]
    split <;> simp_all [List.all_eq_true]

/-- A negative answer requires a bound, full-length projection and a
specific citation that fails there. It says nothing about other families. -/
public theorem negative_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some false ↔
    ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
      ∃ row ∈ receipts, s.reports[row.2.job.ordinal]? ≠
        some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact)) := by
  cases h : read a with
  | none => simp [citations, h]
  | some s =>
    simp [citations, h, guard]
    split <;> simp_all [List.all_eq_false]

/-- Unavailable evidence is independent of the receipts. A missing row
within a matching complete projection instead refutes its citation. -/
public theorem unavailable_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = none ↔
    ¬ ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length := by
  cases h : read a with
  | none => simp [citations, h]
  | some s =>
    simp [citations, h, guard]

/-- Check journal evidence together with the existing family constraint
before ranking or projecting sources for standing demand. -/
public def confirmed : Joint.Check := fun a receipts =>
  check a receipts && citations o cut read a receipts == some true

/-- The extra guard neither substitutes a different family nor changes
the policy's ordinary registration, destination and scan requirements. -/
public theorem qualifies_iff (a : Attempt) (r) (chosen : Joint.Family m o) :
    (Joint.constrained m o (confirmed o check cut read)).qualifies a r chosen ↔
    (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) := by
  rw [← citations_iff]
  constructor
  · rintro ⟨bound, distinct, perm, diag, supplied, usable, pass⟩
    obtain ⟨checked, cited⟩ := Bool.and_eq_true _ _ |>.mp pass
    exact ⟨⟨bound, distinct, perm, diag, supplied, usable, checked⟩, beq_iff_eq.mp cited⟩
  · rintro ⟨⟨bound, distinct, perm, diag, supplied, usable, checked⟩, cited⟩
    exact ⟨bound, distinct, perm, diag, supplied, usable, Bool.and_eq_true _ _ |>.mpr
      ⟨checked, beq_iff_eq.mpr cited⟩⟩

/-- Compare ranks only among the original qualifying families whose
own selected receipts are independently cited. Equal ranks survive. -/
public theorem mem_validate_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    (a, receipts) ∈ Joint.validate m o (confirmed o check cut read) ↔
    ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Joint.rows m o chosen = receipts ∧ Cited o cut read a receipts ∧
      ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) →
        ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [Joint.mem_validate]
  let p := Joint.constrained m o (confirmed o check cut read)
  constructor
  · rintro ⟨r, chosen, ⟨yes, best⟩, rfl⟩
    obtain ⟨yes, cited⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp yes)
    refine ⟨r, chosen, yes, rfl, cited, ?_⟩
    exact fun b s family ok seen =>
      best b s family ((p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨ok, seen⟩))
  · rintro ⟨r, chosen, yes, rfl, cited, best⟩
    refine ⟨r, chosen, ⟨(p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨yes, cited⟩), ?_⟩, rfl⟩
    intro b s family accepted
    obtain ⟨ok, seen⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp accepted)
    exact best b s family ok seen

/-- Characterize standing demand against the original release semantics
and independent journal, without discarding older accepted revisions. -/
public theorem outstanding_iff (accepted : List Request) (permits : Request → String × String → Bool)
    (q : Request) :
    q ∈ (snapshot m o (confirmed o check cut read) accepted).outstanding permits ↔
    q ∈ accepted ∧ ¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧
      permits q (r.source.id, r.source.effectiveInputs) = true := by
  have eq := Set.ext_iff.mp (outstanding m o (confirmed o check cut read) accepted permits) q
  simp only [Set.mem_ofPred_eq, StandingDemand.outstanding, StandingDemand.discharged,
    Set.mem_sdiff, results] at eq
  rw [eq]
  constructor
  · rintro ⟨mem, no⟩
    refine ⟨mem, ?_⟩
    rintro ⟨a, r, chosen, yes, cites, allowed⟩
    exact no ⟨r, ⟨a, chosen, (qualifies_iff ..).mpr ⟨yes, cites⟩⟩, allowed⟩
  · rintro ⟨mem, no⟩
    refine ⟨mem, ?_⟩
    rintro ⟨r, ⟨a, chosen, yes⟩, allowed⟩
    obtain ⟨yes, cites⟩ := (qualifies_iff ..).mp yes
    exact no ⟨a, r, chosen, yes, cites, allowed⟩

end Hydra.Controller.StandingEvaluation.Release
