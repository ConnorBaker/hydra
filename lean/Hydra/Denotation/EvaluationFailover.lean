module

public import Hydra.Denotation.EvaluationJournal
import all Hydra.Denotation.EvaluationJournal
import all Hydra.Denotation.EvaluationIngestion
import all Hydra.Evaluator.ReportDelivery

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

open Hydra.Evaluator.ReportDelivery (Event State)
open Hydra.Evaluator.ReportStream (EndMarker Reports)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}

private theorem run_retains_report (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) (position : Nat)
    (record : Name × Except Diagnostic Job) (observed : state.reports.positions[position]? = some record) :
    (state.run events).reports.positions[position]? = some record := by
  induction events generalizing state with
  | nil => exact observed
  | cons event later ih =>
    change ((state.deliver event).run later).reports.positions[position]? = some record
    apply ih
    cases event with
    | ended => exact observed
    | report next name answer =>
      change (state.reports.receive _ next name answer).positions[position]? = some record
      by_cases same : next = position
      · subst next
        rw [state.reports.receive_occupied _ position record observed]
        exact observed
      · rw [state.reports.receive_other _ next position name answer same]
        exact observed

private theorem run_retains_marker (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) : (state.run events).marker = some marker := by
  induction events generalizing state with
  | nil => exact retained
  | cons event later ih =>
    change ((state.deliver event).run later).marker = some marker
    exact ih (state.deliver event) (state.deliver_retains_marker event marker retained)

/-- A covered promotion preserves each acknowledged accepted report at its
original position and name. A retry of the exact report emits no visible action. -/
public theorem acknowledged_report_survives [DecidableEq Invocation] (invocation : Invocation)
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
    run_retains_report _ _ position (name, answer) accepted
  have reported := (Reports.report_eq_some_iff recovered.reports name answer).mpr ⟨position, received⟩
  refine ⟨received, (Discovery.lookup_report_iff _ name answer).mpr ?_,
    recovered.report_replay position name answer received⟩
  change (recovered.reports.project source recovered.marker).report name = some answer
  rw [Reports.project_report]
  exact reported

/-- A covered promotion preserves the first terminal marker. The recovered inbox
can use it when the remaining reports arrive. -/
public theorem acknowledged_marker_survives [DecidableEq Invocation] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    {acknowledged protectedLog promoted served : List (Invocation × Event Name Job Diagnostic Terminal)}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (marker : EndMarker Name Terminal)
    (retained : (replay invocation checkpoint acknowledged).marker = some marker) :
    (replay invocation checkpoint served).marker = some marker := by
  obtain ⟨suffix, rfl⟩ := protects.trans (promotion.trans serving)
  rw [replay_append]
  exact run_retains_marker _ _ marker retained

private theorem run_eq_of_complete (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) (complete : state.reports.Complete marker.reportCount) :
    state.run events = state := by
  have unchanged (event : Event Name Job Diagnostic Terminal) : state.deliver event = state := by
    cases state with
    | mk reports previous =>
      change previous = some marker at retained
      change reports.Complete marker.reportCount at complete
      subst previous
      cases event with
      | ended => rfl
      | report => simp [State.deliver, Reports.receive_after_complete _ _ complete]
  induction events with
  | nil => rfl
  | cons event later ih =>
    change (state.deliver event).run later = state
    rw [unchanged, ih]

/-- Once an acknowledged marker and its full report range seal the inbox, a
covered promotion preserves the inbox and its entire discovery projection. -/
public theorem acknowledged_seal_survives [DecidableEq Invocation] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    {acknowledged protectedLog promoted served : List (Invocation × Event Name Job Diagnostic Terminal)}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (marker : EndMarker Name Terminal)
    (retained : (replay invocation checkpoint acknowledged).marker = some marker)
    (complete : (replay invocation checkpoint acknowledged).reports.Complete marker.reportCount) :
    replay invocation checkpoint served = replay invocation checkpoint acknowledged := by
  obtain ⟨suffix, rfl⟩ := protects.trans (promotion.trans serving)
  rw [replay_append]
  exact run_eq_of_complete _ _ marker retained complete

end Hydra.Evaluation.Journal.Failover
