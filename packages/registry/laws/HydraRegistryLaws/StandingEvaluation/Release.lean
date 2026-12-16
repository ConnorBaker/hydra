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

end Hydra.Controller.StandingEvaluation.Release
