module

public import HydraWorkerSession.Protocol.WorkerControl
public import Cslib.Computability.Languages.LanguageHom
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation
import all HydraAuthority.WorkerExecution
import all HydraWorkerSession.Protocol.WorkerControl

/-!
Compose an evaluator's report reader with the session for its consumed launch
permission. Report delivery and observed command exit describe the invocation.
Only the reservation authority can act on evidence that the exact protected
occurrence is closed and has no outstanding work. The deployment associates
the chosen reader and its original binding with that consumed grant.
-/

namespace Hydra.Protocol.EvaluationSettlement

open Cslib
open WorkerControl

variable {Reader Report Exit Grant Occurrence : Type}

/-- Distinguish report delivery, the attributed command receipt, loss of a
transport observation, and the operation on the original reservation. -/
public inductive Observation (Report Exit Grant Occurrence : Type) where
  /-- An event from the report reader's session, including a completed read. -/
  | report (event : Report)
  /-- Confirmed command status under the immutable dispatch. -/
  | commandExit (exit : Exit)
  /-- A transport call supplied no confirmed effect. -/
  | cut
  /-- A typed observation or effect on the exact reservation. -/
  | reservation (event : Managed.Label Grant Occurrence)

/-- The same reader and physical authority states serve the combined session. -/
public abbrev State (Reader Grant Occurrence : Type) :=
  Reader × Managed.State Grant Occurrence

variable {reports : LTS Reader Report} {binding : Managed.Binding Grant Occurrence}
  {required : Set Occurrence} {closed : Managed.Quiescence Grant Occurrence → Prop}
  {exited : Managed.Binding Grant Occurrence → Exit → Prop}

/-- A response changes only the authority responsible for it. A trusted exit
receipt supplies command status and leaves the two existing states intact. -/
public inductive Step (reports : LTS Reader Report) (binding : Managed.Binding Grant Occurrence)
    (required : Set Occurrence) (closed : Managed.Quiescence Grant Occurrence → Prop)
    (exited : Managed.Binding Grant Occurrence → Exit → Prop) :
    State Reader Grant Occurrence → Observation Report Exit Grant Occurrence → State Reader Grant Occurrence → Prop where
  /-- Perform exactly the reader's transition. -/
  | report {before after : Reader} {event : Report} (read : reports.Tr before event after)
      (held : Managed.State Grant Occurrence) :
      Step reports binding required closed exited (before, held) (.report event) (after, held)
  /-- Observe a command receipt attributed to the original grant. -/
  | commandExit (state : State Reader Grant Occurrence) (exit : Exit) (observed : exited binding exit) :
      Step reports binding required closed exited state (.commandExit exit) state
  /-- Loss supplies no observation to either authority. -/
  | cut (state : State Reader Grant Occurrence) :
      Step reports binding required closed exited state .cut state
  /-- Apply the separately authorized reservation transition. -/
  | reservation {before after : Managed.State Grant Occurrence} {event : Managed.Label Grant Occurrence}
      (effect : (Managed.session binding required closed).Tr before event after) (reader : Reader) :
      Step reports binding required closed exited (reader, before) (.reservation event) (reader, after)

/-- Interleave reader, command, and reservation observations for this grant. -/
public def session (reports : LTS Reader Report) (binding : Managed.Binding Grant Occurrence)
    (required : Set Occurrence) (closed : Managed.Quiescence Grant Occurrence → Prop)
    (exited : Managed.Binding Grant Occurrence → Exit → Prop) :
    LTS (State Reader Grant Occurrence) (Observation Report Exit Grant Occurrence) :=
  ⟨Step reports binding required closed exited⟩

/-- Keep only the transitions of the report reader. -/
public def reportEvents : Language.Hom (Observation Report Exit Grant Occurrence) Report :=
  Language.Hom.lift fun
    | .report event => [event]
    | _ => []

/-- Keep only the transitions of the original reservation. -/
public def reservationEvents :
    Language.Hom (Observation Report Exit Grant Occurrence) (Managed.Label Grant Occurrence) :=
  Language.Hom.lift fun
    | .reservation event => [event]
    | _ => []

private theorem simulates_reader :
    (session reports binding required closed exited).IsSimulationMap (reports.mapHom reportEvents) Prod.fst := by
  intro before event after step
  apply LTS.mapHom_tr.mpr
  cases step with
  | report read _ => simpa [reportEvents, Language.Hom.lift_eq_flatMap] using LTS.MTr.stepL read .refl
  | commandExit | cut | reservation => exact .refl

private theorem simulates_reservation :
    (session reports binding required closed exited).IsSimulationMap
      ((Managed.session binding required closed).mapHom reservationEvents) Prod.snd := by
  intro before event after step
  apply LTS.mapHom_tr.mpr
  cases step with
  | reservation effect _ => simpa [reservationEvents, Language.Hom.lift_eq_flatMap] using LTS.MTr.stepL effect .refl
  | report | commandExit | cut => exact .refl

/-- Both projections preserve the original traces of their component
sessions. The report reader can use the bounded-delivery refinement. -/
public theorem project_trace {before after : State Reader Grant Occurrence} {observed}
    (trace : (session reports binding required closed exited).MTr before observed after) :
    reports.MTr before.1 (reportEvents observed) after.1 ∧
      (Managed.session binding required closed).MTr before.2 (reservationEvents observed) after.2 :=
  ⟨LTS.mapHom_mTr.mp (simulates_reader.sim_trace trace),
    LTS.mapHom_mTr.mp (simulates_reservation.sim_trace trace)⟩

/-- A prefix containing only report, command, and transport observations
retains the entire original reservation state. -/
public theorem no_reservation_effect {before after : State Reader Grant Occurrence} {observed}
    (trace : (session reports binding required closed exited).MTr before observed after)
    (isolated : reservationEvents observed = []) : after.2 = before.2 := by
  have projected := (project_trace trace).2
  rw [isolated] at projected
  exact ((LTS.MTr.nil_iff _ _ _).mp projected).symm

/-- Any reachable release of the original hold requires retained evidence
for that exact grant, protected occurrence, and epoch. -/
public theorem release_requires_whole_attempt {initial : Reader} {after : State Reader Grant Occurrence} {observed}
    (trace : (session reports binding required closed exited).MTr (initial, .initial) observed after)
    (released : ¬ after.2.retained.phase.holds) :
    ∃ evidence, after.2.retained.evidence = some evidence ∧ evidence.Exact binding required (closed evidence) :=
  Managed.settlement_requires_exact_evidence (project_trace trace).2 released

/-- Even with reservation queries and retries, absence of admissible
whole-attempt evidence keeps a consumed grant charged. -/
public theorem holds_without_whole_attempt {initial : Reader} {after : State Reader Grant Occurrence} {observed}
    (trace : (session reports binding required closed exited).MTr (initial, .initial) observed after)
    (missing : ∀ evidence : Managed.Quiescence Grant Occurrence,
      ¬ evidence.Exact binding required (closed evidence)) : after.2.retained.phase.holds := by
  by_contra released
  obtain ⟨evidence, _, verified⟩ := release_requires_whole_attempt trace released
  exact missing evidence verified

private theorem lift_reports {before after : Reader} {events}
    (trace : reports.MTr before events after) (held : Managed.State Grant Occurrence) :
    (session reports binding required closed exited).MTr (before, held)
      (events.map Observation.report) (after, held) := by
  induction trace with
  | refl => exact .refl
  | stepL read _ ih => exact .stepL (.report read held) ih

/-- Even after the full report reader trace and an attributed command exit,
an exact settlement query can still find the hold busy. The binding reply
and the later cut make no progress towards physical quiescence. -/
public theorem reported_exit_can_leave_hold_busy {before after : Reader} {events}
    (reportsRead : reports.MTr before events after) (exit : Exit) (observedExit : exited binding exit) :
    let observed := events.map Observation.report ++ [.commandExit exit, .cut,
      .reservation (.binding binding true), .reservation (.settlement .busy)]
    let final : Managed.State Grant Occurrence := ⟨.consumed, true⟩
    (session reports binding required closed exited).MTr (before, .initial) observed (after, final) ∧
      final.retained.phase.holds := by
  dsimp only
  refine ⟨(LTS.MTr.append_iff _).mpr ⟨(after, .initial), lift_reports reportsRead .initial, ?_⟩, ?_⟩
  · exact .stepL (.commandExit _ exit observedExit) (.stepL (.cut _)
      (.stepL (.reservation (.attached _) after) (.stepL (.reservation .busy after) .refl)))
  · simp [Managed.Retained.phase, WorkerExecution.Phase.holds]

end Hydra.Protocol.EvaluationSettlement
