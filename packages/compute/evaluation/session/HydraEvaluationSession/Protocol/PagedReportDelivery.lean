module

public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
public import HydraIngestion.Remote
public import HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote
import all HydraIngestion.ReportDelivery

/-!
A bounded read can retry a smaller page at the same journal position. Its
accepted rows deliver reports in order, and its end marker reaches the inbox
only at the drained count. This model concerns finite observations of one bound
producer. The inbox accounts for accepted delivery before application callbacks.
-/

namespace Hydra.Protocol.PagedReportDelivery

open Cslib
open Hydra.Evaluator.Journal (Page Terminal)
open Hydra.Evaluator.ReportDelivery (Event)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)

variable {Source Report Outcome Name Job Diagnostic : Type}

/-- These stops end a read without observing a producer result. -/
public inductive Stop where
  | deadline
  | resourceExhausted

/-- The reader tracks its bound cursor and the current wire request's limit. -/
public inductive Phase (Source Outcome : Type) where
  | ready (cursor : Cursor Source Outcome)
  | reading (cursor : Cursor Source Outcome) (limit : Nat)
  | drained (cursor : Cursor Source Outcome)
  | stopped (cursor : Cursor Source Outcome) (cause : Stop)

/-- A successful read contributes its page and, when drained, a terminal observation. -/
public inductive Observation (Source Report Outcome : Type) where
  | pull (limit : Nat)
  | resourceRetry
  | page (value : Page Source Report Outcome) (completed : Option (Terminal Outcome))
  | stop (cause : Stop)

private def Phase.limit : Phase Source Outcome → Nat
  | .reading _ limit => limit
  | _ => 0

/-- A producer marker becomes a delivery observation only at its declared count. -/
public def completedMarker (cursor : Cursor Source Outcome) : Option (Terminal Outcome) :=
  cursor.terminal.filter (fun marker => marker.reportCount == cursor.ordinal)

/-- The next phase once the reader has advanced the cursor past one accepted page. -/
public def Phase.afterPage (cursor : Cursor Source Outcome) : Phase Source Outcome :=
  if (completedMarker cursor).isSome then .drained cursor else .ready cursor

/-- The bounded read fragment of the reader. A failed unary call contributes
no page. The last size failure terminates at limit one. A deadline can stop
the read irrespective of the outstanding limit. -/
public inductive Read : Phase Source Outcome → Observation Source Report Outcome →
    Phase Source Outcome → Prop where
  | pull (cursor : Cursor Source Outcome) (limit : Nat) (positive : 0 < limit) :
      Read (.ready cursor) (.pull limit) (.reading cursor limit)
  | resourceRetry (cursor : Cursor Source Outcome) (limit : Nat) (shrinkable : 1 < limit) :
      Read (.reading cursor limit) .resourceRetry (.reading cursor (limit / 2))
  | page (cursor : Cursor Source Outcome) (limit : Nat) (value : Page Source Report Outcome)
      (accepted : Accepts cursor limit value) :
      Read (.reading cursor limit) (.page value (completedMarker (cursor.advance value)))
        (Phase.afterPage (cursor.advance value))
  | deadline (cursor : Cursor Source Outcome) (limit : Nat) :
      Read (.reading cursor limit) (.stop .deadline) (.stopped cursor .deadline)
  | resourceExhausted (cursor : Cursor Source Outcome) :
      Read (.reading cursor 1) (.stop .resourceExhausted) (.stopped cursor .resourceExhausted)

/-- Each retry holds the entire cursor fixed and strictly reduces the positive limit. -/
public theorem resource_retry_same_cursor {before after : Phase Source Outcome}
    (retry : Read (Report := Report) before .resourceRetry after) :
    ∃ cursor limit, before = .reading cursor limit ∧ after = .reading cursor (limit / 2) ∧
      0 < limit / 2 ∧ limit / 2 < limit := by
  cases retry with
  | resourceRetry cursor limit shrinkable => exact ⟨cursor, limit, rfl, rfl, by omega, by omega⟩

/-- A single read cannot retry on size failures indefinitely, provided each
call returns. This measure supplies no bound on the time a call takes. -/
public theorem resource_retries_wellFounded :
    WellFounded (fun after before : Phase Source Outcome =>
      Read (Report := Report) before .resourceRetry after) :=
  (measure Phase.limit).wf.mono fun _ _ step => by
    obtain ⟨_, _, rfl, rfl, _, decreases⟩ := resource_retry_same_cursor step
    exact decreases

private def events (interpret : Report → Name × Except Diagnostic Job) :
    Observation Source Report Outcome → List (Event Name Job Diagnostic Outcome)
  | .page page completed =>
      (page.reports.toList.map fun row =>
        let (name, answer) := interpret row.report
        Event.report row.ordinal name answer) ++
      (completed.map fun marker => Event.ended ⟨marker.reportCount, marker.outcome, none⟩).toList
  | .pull _ | .resourceRetry | .stop _ => []

/-- The observation homomorphism preserves concatenation and discards transport
steps that deliver no reports or producer marker. -/
public def deliveries (interpret : Report → Name × Except Diagnostic Job) :
    Language.Hom (Observation Source Report Outcome) (Event Name Job Diagnostic Outcome) :=
  Language.Hom.lift (events interpret)

/-- An accepted page projects to the same deliveries as an implementation
progress value when its fresh rows and cursor observation correspond. -/
public theorem page_deliveries_match_progress
    (interpret : Report → Name × Except Diagnostic Job) (page : Page Source Report Outcome)
    (before : Cursor Source Outcome) (progress : Hydra.Evaluator.Remote.Progress Source Report Outcome)
    (rows : progress.reports = page.reports)
    (ordinal : progress.cursor.next = (before.advance page).ordinal)
    (terminal : progress.cursor.terminal = (before.advance page).terminal) :
    deliveries interpret [.page page (completedMarker (before.advance page))] =
      progress.delivery interpret := by
  simp only [deliveries, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, events, Hydra.Evaluator.Remote.Progress.delivery,
    Hydra.Evaluator.Remote.Cursor.completedMarker, completedMarker, rows, ordinal, terminal]

open Hydra.Evaluator.ReportDelivery (State)

section
variable [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name] [DecidableEq Job] [DecidableEq Diagnostic]

/-- The accepted inbox receives one delivery in each transition. -/
public noncomputable def inbox :
    LTS (State Name Job Diagnostic Outcome) (Event Name Job Diagnostic Outcome) :=
  ⟨fun before event after => after = before.deliver event⟩

private theorem inbox_trace_iff {before after : State Name Job Diagnostic Outcome} {observed} :
    inbox.MTr before observed after ↔ after = before.run observed := by
  induction observed generalizing before with
  | nil => exact (LTS.MTr.nil_iff inbox before after).trans eq_comm
  | cons event later induct =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨_, rfl, suffix⟩
      exact induct.mp suffix
    · intro result
      exact ⟨_, rfl, induct.mpr result⟩

/-- Track one transport execution and its local inbox. A read with no observed
page leaves the inbox fixed. -/
public noncomputable def transport (interpret : Report → Name × Except Diagnostic Job) :
    LTS (Phase Source Outcome × State Name Job Diagnostic Outcome) (Observation Source Report Outcome) :=
  ⟨fun before event after => Read before.1 event after.1 ∧ after.2 = before.2.run (events interpret event)⟩

/-- Forgetting transport state is a simulation into report delivery with the
CSLib map that expands each wire observation to its deliveries. -/
public theorem transport_simulates_inbox
    (interpret : Report → Name × Except Diagnostic Job) :
    LTS.IsSimulationMap (transport (Source := Source) (Outcome := Outcome) interpret)
      (inbox.mapHom (deliveries interpret)) Prod.snd := by
  intro before event after step
  apply LTS.mapHom_tr.mpr
  apply inbox_trace_iff.mpr
  simpa only [deliveries, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using step.2

/-- A finite bounded-read trace delivers exactly its projected events, with
the same final inbox. Transport retries and successful empty open pages may
project to the empty trace. -/
public theorem trace_delivers (interpret : Report → Name × Except Diagnostic Job)
    {before after : Phase Source Outcome × State Name Job Diagnostic Outcome} {observed}
    (trace : (transport interpret).MTr before observed after) :
    inbox.MTr before.2 (deliveries interpret observed) after.2 :=
  LTS.mapHom_mTr.mp ((transport_simulates_inbox interpret).sim_trace trace)

/-- Compose transport refinement with the inbox interpretation. New markers
introduced by the projection carry no coverage certificate. -/
public theorem trace_refines_prefix [DecidableEq Name] (interpret : Report → Name × Except Diagnostic Job)
    {Id Key Provenance : Type} (source : Hydra.Evaluation.InputObservation Id Key Provenance)
    {before after : Phase Source Outcome × State Name Job Diagnostic Outcome} {observed}
    (trace : (transport interpret).MTr before observed after) :
    after.2.project source =
      (before.2.trace (deliveries interpret observed)).foldl
        Hydra.Evaluator.ReportDelivery.Action.apply (before.2.project source) := by
  rw [inbox_trace_iff.mp (trace_delivers interpret trace)]
  exact before.2.run_refines source _

end

end Hydra.Protocol.PagedReportDelivery
