module

public import HydraIngestion.EvaluationJournal
import all HydraIngestion.EvaluationJournal
import all HydraIngestion.EvaluationIngestion
import all HydraIngestion.ReportDelivery

/-!
# Evaluation observations after promotion

The consumer inbox recovers by replaying deliveries for the same invocation
from the same checkpoint. Its acknowledged logical prefix covers accepted
deliveries whose observations are to be preserved. A serving snapshot extends
the covered promoted journal, and callers use the same source observation to
project the inbox. Fencing and arranging these snapshots belong to the service.

Accepted report positions and the retained terminal marker provide distinct
evidence. The marker can survive a promotion while unresolved report positions
still prevent a sealed discovery.
-/

namespace Hydra.Evaluation.Journal.Failover

open Hydra.Evaluator.ReportDelivery
open Hydra.Evaluator.ReportStream (EndMarker Reports)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- A covered promotion preserves each acknowledged accepted report at its
original position and name. A retry of the exact report emits no visible action. -/
public theorem acknowledged_report_survives [DecidableEq Invocation] [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name]
    [DecidableEq Job] [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    {acknowledged protectedLog promoted served : List (Invocation × Event Name Job Diagnostic Terminal)}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (source : InputObservation Id Key Provenance)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job)
    (accepted : (replay invocation checkpoint acknowledged).reports.positions[position]? = some (name, answer)) :
    let recovered := replay invocation checkpoint served
    recovered.reports.positions[position]? = some (name, answer) ∧
      (recovered.project source).discovery.lookup name = answer.recOn Outcome.error Outcome.present ∧
      recovered.deliver (.report position name answer) = recovered ∧
      recovered.actions (.report position name answer) = [] := by
  dsimp only
  obtain ⟨suffix, rfl⟩ := protects.trans (promotion.trans serving)
  rw [replay_append]
  let recovered := replay invocation (replay invocation checkpoint acknowledged) suffix
  have received : recovered.reports.positions[position]? = some (name, answer) :=
    State.run_retains _ _ (.report position name answer) accepted
  have reported := (Reports.report_eq_some_iff recovered.reports name answer).mpr ⟨position, received⟩
  refine ⟨received, (Discovery.lookup_report_iff _ name answer).mpr ?_,
    recovered.report_replay position name answer received⟩
  rw [State.project_eq]
  exact reported

/-- A covered promotion preserves the first terminal marker. The recovered inbox
can use it when the remaining reports arrive. -/
public theorem acknowledged_marker_survives [DecidableEq Invocation] [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name]
    [DecidableEq Job] [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    {acknowledged protectedLog promoted served : List (Invocation × Event Name Job Diagnostic Terminal)}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (marker : EndMarker Name Terminal)
    (retained : (replay invocation checkpoint acknowledged).marker = some marker) :
    (replay invocation checkpoint served).marker = some marker := by
  obtain ⟨suffix, rfl⟩ := protects.trans (promotion.trans serving)
  rw [replay_append]
  exact State.run_retains_marker _ _ marker retained

/-- Once an acknowledged marker and its full report range seal the inbox, a
covered promotion preserves the inbox and its entire discovery projection. -/
public theorem acknowledged_seal_survives [DecidableEq Invocation] [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name]
    [DecidableEq Job] [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    {acknowledged protectedLog promoted served : List (Invocation × Event Name Job Diagnostic Terminal)}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (marker : EndMarker Name Terminal)
    (retained : (replay invocation checkpoint acknowledged).marker = some marker)
    (complete : (replay invocation checkpoint acknowledged).reports.Complete marker.reportCount) :
    replay invocation checkpoint served = replay invocation checkpoint acknowledged := by
  obtain ⟨suffix, rfl⟩ := protects.trans (promotion.trans serving)
  rw [replay_append]
  exact State.run_eq_of_ready _ _ marker ((State.ready_some_iff _ _).mpr ⟨retained, complete⟩)

end Hydra.Evaluation.Journal.Failover
