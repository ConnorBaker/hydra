module

public import HydraIngestion.ReportStream
import all HydraIngestion.ReportStream
import all HydraIngestion.EvaluationIngestion
import HydraStoreApi.Evaluation

/-!
One inbox receives deliveries attributed to one producer invocation. Its marker records a
terminal observation and any independently justified coverage. Invocation attribution and
marker authenticity are adapter obligations. This model concerns finite delivery histories.
-/

namespace Hydra.Evaluator.ReportDelivery

open Hydra.Evaluation
open Hydra.Evaluator.ReportStream

variable {Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- An indexed report or terminal marker delivered by the producer. -/
public inductive Event (Name Job Diagnostic Terminal : Type*) where
  /-- Receive the answer sent at a report position. -/
  | report (position : Nat) (name : Name) (answer : Except Diagnostic Job)
  /-- Receive the producer's terminal observation and report count. -/
  | ended (marker : EndMarker Name Terminal)

/-- An action visible at the evaluation prefix interface. -/
public inductive Action (Name Job Diagnostic Terminal : Type*) where
  /-- Offer an answer at a previously unreported name. -/
  | offer (name : Name) (answer : Except Diagnostic Job)
  /-- Seal with the terminal observation and independently justified coverage. -/
  | seal (terminal : Terminal) (certificate : Option (Set Name))

/-- Interpret visible actions with the evaluation prefix operations. -/
public def Action.apply [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (discovery : Prefix Id Key Provenance Name Job Diagnostic Terminal) :
    Action Name Job Diagnostic Terminal → Prefix Id Key Provenance Name Job Diagnostic Terminal
  | .offer name answer => (discovery.offer name answer).2
  | .seal terminal certificate => discovery.finish terminal certificate

/-- The current inbox and the first terminal marker delivered for this invocation. -/
public structure State (Name Job Diagnostic Terminal : Type*) where
  /-- The ordinal-indexed inbox for the invocation. -/
  reports : Reports Name Job Diagnostic
  /-- The retained first marker, if a terminal observation has arrived. -/
  marker : Option (EndMarker Name Terminal)

namespace State

/-- The receiver before any deliveries. -/
public def initial : State Name Job Diagnostic Terminal :=
  ⟨Reports.empty, none⟩

/-- Receive one event. Later markers leave the first marker in place. -/
public def deliver [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) :
    Event Name Job Diagnostic Terminal → State Name Job Diagnostic Terminal
  | .report position name answer =>
    { state with reports := state.reports.receive (state.marker.map EndMarker.reportCount) position name answer }
  | .ended marker => { state with marker := state.marker.or (some marker) }

/-- A row is retained at its exact ordinal with its name and answer.
A marker is retained with all its fields, including any coverage. -/
@[expose] public def Retains (s : State Name Job Diagnostic Terminal) :
    Event Name Job Diagnostic Terminal → Prop
  | .ended m => s.marker = some m
  | .report i n a => s.reports.positions[i]? = some (n, a)

/-- Observe the receiver through the evaluation prefix interface. -/
public def project [DecidableEq Name] (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) : Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  state.reports.project source state.marker

/-- The retained marker is ready to seal once its entire range has been received. -/
public def ready (state : State Name Job Diagnostic Terminal) : Option (EndMarker Name Terminal) :=
  state.reports.readyMarker state.marker

/-- Only growth can expose a new report. Take the already computed successor so
tracing never redelivers the event to determine the offer or seal. -/
private def emitted [DecidableEq Name] (state next : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) : List (Action Name Job Diagnostic Terminal) :=
  if state.ready.isSome then [] else
    let seals : List (Action Name Job Diagnostic Terminal) := match next.ready with
      | some m => [.seal m.terminal m.certificate]
      | none => []
    match event with
    | .ended _ => seals
    | .report _ name answer =>
      if next.reports.positions.size ≠ state.reports.positions.size ∧ state.reports.report name = none then
        .offer name answer :: seals else seals

/-- A delivery can expose an offer, enable a seal, or do both in that order.
An event that leaves the visible prefix unchanged emits no actions. -/
public def actions [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) : List (Action Name Job Diagnostic Terminal) :=
  state.emitted (state.deliver event) event

/-- The receiver after a finite history. -/
public def run [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) : State Name Job Diagnostic Terminal :=
  events.foldl deliver state

/-- The visible actions generated along a finite delivery history. -/
public def trace [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) :
    List (Event Name Job Diagnostic Terminal) → List (Action Name Job Diagnostic Terminal)
  | [] => []
  | event :: later =>
    let next := state.deliver event
    state.emitted next event ++ next.trace later

private theorem ready_some_iff (state : State Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal) :
    state.ready = some marker ↔ state.marker = some marker ∧ state.reports.Complete marker.reportCount := by
  simp only [ready, Reports.readyMarker, Option.filter_eq_some_iff, decide_eq_true_eq]

private theorem project_eq [DecidableEq Name] (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) :
    state.project (Terminal := Terminal) source =
      ⟨source, state.reports.report, match state.ready with
        | none => .open
        | some marker => .sealed marker.terminal marker.certificate⟩ := by rfl

/-- Even for conflicting histories, delivery adds exactly its own event if
it fills a new slot. The first marker occupies a separate slot; only new
report positions increase the map size, never replays or refusals. -/
public theorem retains_deliver_iff [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) (x e : Event Name Job Diagnostic Terminal) :
    (state.deliver x).Retains e ↔ state.Retains e ∨ (e = x ∧ match x with
      | .ended _ => state.marker = none
      | .report .. => (state.deliver x).reports.positions.size ≠ state.reports.positions.size) := by
  cases x with
  | ended m =>
    cases e <;> cases h : state.marker <;> simp [Retains, deliver, h, eq_comm]
  | report i n a =>
    cases e with
    | ended => simp [Retains, deliver]
    | report j k b =>
      simp only [Retains, deliver]
      unfold Reports.receive
      split
      · rename_i fresh
        by_cases same : i = j
        · subst j
          simp [fresh.2.1, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.contains_eq_isSome_getElem?, eq_comm]
        · simp [Std.ExtTreeMap.getElem?_insert, same, Ne.symm same]
      · simp

/-- Any retained observation survives any finite suffix, including conflicts. -/
public theorem run_retains [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) (events : List (Event Name Job Diagnostic Terminal))
    (e : Event Name Job Diagnostic Terminal) (kept : state.Retains e) :
    (state.run events).Retains e :=
  events.foldlRecOn (motive := fun s => s.Retains e) deliver kept fun s prior x _ =>
    (s.retains_deliver_iff x e).mpr (.inl prior)

/-- A delivery preserves the first retained marker. -/
public theorem deliver_retains_marker [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) : (state.deliver event).marker = some marker :=
  (state.retains_deliver_iff event (.ended marker)).mpr (.inl retained)

/-- Every suffix of deliveries preserves the first retained marker. -/
public theorem run_retains_marker [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) : (state.run events).marker = some marker :=
  state.run_retains events (.ended marker) retained

private theorem deliver_eq_of_ready [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal)
    (ready : state.ready = some marker) : state.deliver event = state := by
  obtain ⟨retained, complete⟩ := (state.ready_some_iff marker).mp ready
  cases event <;> simp [deliver, retained, Reports.receive_after_complete _ _ complete] <;>
    rw [← retained]

private theorem run_eq_of_ready [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) (events : List (Event Name Job Diagnostic Terminal))
    (marker : EndMarker Name Terminal) (ready : state.ready = some marker) : state.run events = state :=
  events.foldlRecOn (motive := (· = state)) deliver rfl fun _ eq e _ =>
    eq ▸ state.deliver_eq_of_ready e marker ready

private theorem report_deliver_iff [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal) (i : Nat) (n : Name) (a : Except Diagnostic Job)
    (k : Name) (b : Except Diagnostic Job) :
    (state.deliver (.report i n a)).reports.report k = some b ↔
      state.reports.report k = some b ∨ k = n ∧ b = a ∧
        (state.deliver (.report i n a)).reports.positions.size ≠ state.reports.positions.size := by
  have seen (s : State Name Job Diagnostic Terminal) :
      s.reports.report k = some b ↔ ∃ j, s.Retains (.report j k b) := s.reports.report_eq_some_iff k b
  rw [seen, seen]
  refine (exists_congr fun j => state.retains_deliver_iff (.report i n a) (.report j k b)).trans ?_
  simp only [exists_or, Event.report.injEq, and_assoc, exists_eq_left]

/-- Each delivery refines its sequence of prefix actions. A final delayed report may both
offer a new answer and enable the retained terminal marker. -/
public theorem step_refines [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (event : Event Name Job Diagnostic Terminal) :
    (state.deliver event).project source = (state.actions event).foldl Action.apply (state.project source) := by
  cases ready : state.ready with
  | some marker =>
    have same := state.deliver_eq_of_ready event marker ready
    simp [actions, emitted, ready, same]
  | none =>
    let next := state.deliver event
    let seals : List (Action Name Job Diagnostic Terminal) := match next.ready with
      | some m => [.seal m.terminal m.certificate]
      | none => []
    have finish : next.project source = seals.foldl Action.apply
        (⟨source, next.reports.report, .open⟩ : Prefix Id Key Provenance Name Job Diagnostic Terminal) := by
      rw [project_eq]
      unfold seals
      cases next.ready <;> rfl
    rw [finish, project_eq state, ready]
    simp only [actions, emitted, ready, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases event with
    | ended => rfl
    | report i n a =>
      dsimp only
      have graph := state.report_deliver_iff i n a
      by_cases fresh : next.reports.positions.size ≠ state.reports.positions.size ∧ state.reports.report n = none
      · have eq : Function.update state.reports.report n (some a) = next.reports.report :=
          Function.update_eq_iff.mpr ⟨((graph n a).mpr (.inr ⟨rfl, rfl, fresh.1⟩)).symm,
            fun k ne => Option.ext fun b => by simp [next, graph, ne]⟩
        rw [ite_eq_left fresh, List.foldl_cons]
        simp only [Action.apply, Prefix.offer, fresh.2, Phase.offerDisposition, ite_true, eq]
        rfl
      · rw [ite_eq_right fresh]
        have eq : next.reports.report = state.reports.report := by
          funext k
          apply Option.ext
          intro b
          unfold next
          rw [graph, or_iff_left_iff_imp]
          rintro ⟨rfl, rfl, kept⟩
          cases before : state.reports.report k with
          | none => exact (fresh ⟨kept, before⟩).elim
          | some prior =>
            exact ((graph k prior).mpr (.inl before)).symm.trans
              ((graph k b).mpr (.inr ⟨rfl, rfl, kept⟩))
        rw [eq]

/-- Every finite delivery history refines a finite trace of evaluation prefix actions.
An empty action list for a delivery represents stuttering. -/
public theorem run_refines [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (events : List (Event Name Job Diagnostic Terminal)) :
    (state.run events).project source = (state.trace events).foldl Action.apply (state.project source) := by
  induction events generalizing state with
  | nil => rfl
  | cons event later ih =>
    simp only [run, trace, List.foldl_cons, List.foldl_append]
    rw [← actions, ← state.step_refines source event]
    exact ih (state.deliver event)

/-- Before delivery the receiver denotes the initial evaluation prefix. -/
public theorem initial_project [DecidableEq Name] (source : InputObservation Id Key Provenance) :
    (initial : State Name Job Diagnostic Terminal).project source = Prefix.initial source := by
  simp [initial, project_eq, ready, Reports.readyMarker, Prefix.initial, funext_iff]

/-- An exact replay has no visible action and preserves the receiver. -/
public theorem report_replay [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job)
    (recorded : state.reports.positions[position]? = some (name, answer)) :
    state.deliver (.report position name answer) = state ∧
      state.actions (.report position name answer) = [] := by
  have unchanged : state.deliver (.report position name answer) = state := by
    simp [deliver, Reports.receive_replay _ _ _ _ _ recorded]
  refine ⟨unchanged, ?_⟩
  cases enabled : state.ready <;> simp [actions, emitted, unchanged, enabled]

/-- Once the first marker has arrived, receiving a marker again has
no effect, including while the inbox still has gaps. -/
public theorem marker_replay [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (first later : EndMarker Name Terminal) (retained : state.marker = some first) :
    state.deliver (.ended later) = state ∧ state.actions (.ended later) = [] := by
  have same : state.deliver (.ended later) = state := by
    simp only [deliver, Option.or_eq_left_of_isSome (Option.isSome_of_eq_some retained)]
  refine ⟨same, ?_⟩
  cases enabled : state.ready <;> simp [actions, emitted, same, enabled]

/-- A single missing report arriving after a one-row marker exposes
the offer before the seal, for any answer and declared scope. -/
public theorem offer_then_seal [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (name : Name) (answer : Except Diagnostic Job)
    (outcome : Terminal) (scope : Option (Set Name)) :
    let marker : EndMarker Name Terminal := ⟨1, outcome, scope⟩
    let awaiting := (initial : State Name Job Diagnostic Terminal).deliver (.ended marker)
    awaiting.actions (.report 0 name answer) = [.offer name answer, .seal outcome scope] := by
  intro marker awaiting
  simp [actions, emitted, ready, Reports.readyMarker, Option.filter_some, awaiting, initial,
    deliver, Reports.receive, Reports.Complete, marker]
  simp [Reports.empty, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.maxKey?_insert]

/-- A missing report remains unknown while delivery has yet to enable a seal. -/
public theorem lookup_unknown_of_pending [DecidableEq Name] (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (name : Name)
    (pending : state.ready = none) (missing : state.reports.report name = none) :
    (state.project source).discovery.lookup name = .unknown := by
  rw [project_eq, pending]
  exact (Discovery.lookup_unknown_iff _ _).mpr ⟨missing, id⟩

/-- A report arriving at position one is visible before position zero. Its replay after
the marker stutters. An unrelated missing name becomes absent when position zero arrives. -/
public theorem reordered_delivery_example :
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    let marker : EndMarker Nat Unit := ⟨2, (), some Set.univ⟩
    let first : Event Nat Unit Unit Unit := .report 1 1 (.ok ())
    let late : Event Nat Unit Unit Unit := .report 0 0 (.ok ())
    let pending := initial.run [first, .ended marker, first]
    (pending.project source).discovery.lookup 1 = .present () ∧
      (pending.project source).discovery.lookup 2 = .unknown ∧
      ((pending.deliver late).project source).discovery.lookup 2 = .absent := by
  intro source marker first late pending
  let s : State Nat Unit Unit Unit := initial.deliver first
  have one : s.reports.positions = (∅ : Std.ExtTreeMap Nat (Nat × Except Unit Unit)).insert 1 (1, .ok ()) := by
    change ((Reports.empty : Reports Nat Unit Unit).receive none 1 1 (.ok ())).positions = _
    unfold Reports.receive
    split
    · rfl
    · rename_i refused
      exact (refused ⟨rfl, by simp [Reports.empty], by simp⟩).elim
  have received : s.reports.positions[1]? = some (1, .ok ()) := by rw [one]; simp
  have replay := ((s.deliver (.ended marker)).report_replay 1 1 (.ok ()) received).1
  have other (k : Nat) (ne : k ≠ 1) : s.reports.report k = none := by
    simp [s, first, Option.eq_none_iff_forall_ne_some, report_deliver_iff, ne]
    simp [initial]
  have gap : (s.deliver (.ended marker)).ready = none := by
    simp [deliver, ready, Reports.readyMarker, Reports.Complete, one, Std.ExtTreeMap.size_insert,
      show s.marker = none from rfl, Option.filter_some, marker]
  have missing : (s.deliver (.ended marker)).reports.report 2 = none := other 2 (by decide)
  have absent : ((s.deliver (.ended marker)).deliver late).reports.report 2 = none := by
    simp [Option.eq_none_iff_forall_ne_some, late, report_deliver_iff, missing]
  have complete : (s.reports.receive (some 2) 0 0 (.ok ())).Complete 2 := by
    simp [Reports.receive, other 0 (by decide), one, Reports.Complete,
      Std.ExtTreeMap.size_insert, Std.ExtTreeMap.maxKey?_insert, Nat.isLE_compare]
  have same : pending = s.deliver (.ended marker) := replay
  rw [same]
  exact ⟨s.reports.lookup_present_of_received source (some marker) 1 1 () received,
    lookup_unknown_of_pending _ _ _ gap missing,
    (Reports.lookup_absent_iff _ source marker 2).mpr ⟨complete, absent, Set.mem_univ _⟩⟩

end State

end Hydra.Evaluator.ReportDelivery
