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

local instance {ε α : Type*} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun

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

/-- Observe the receiver through the evaluation prefix interface. -/
public def project [DecidableEq Name] (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) : Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  state.reports.project source state.marker

/-- The retained marker is ready to seal once its entire range has been received. -/
public def ready (state : State Name Job Diagnostic Terminal) :
    Option (EndMarker Name Terminal) :=
  state.marker.bind fun marker =>
    if state.reports.Complete marker.reportCount then some marker else none

private def offerActions [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) : List (Action Name Job Diagnostic Terminal) :=
  match event with
  | .report position name answer =>
    if (state.deliver event).reports.positions[position]? = some (name, answer) ∧
      state.reports.report name = none then [.offer name answer] else []
  | .ended _ => []

/-- A delivery can expose an offer, enable a seal, or do both in that order.
An event that leaves the visible prefix unchanged emits no actions. -/
public def actions [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) : List (Action Name Job Diagnostic Terminal) :=
  state.offerActions event ++
    (match state.ready, (state.deliver event).ready with
      | none, some marker => [.seal marker.terminal marker.certificate]
      | _, _ => [])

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
  | event :: later => state.actions event ++ (state.deliver event).trace later

private theorem ready_some_iff (state : State Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal) :
    state.ready = some marker ↔ state.marker = some marker ∧ state.reports.Complete marker.reportCount := by
  classical
  cases found : state.marker with
  | none => simp [ready, found]
  | some endMarker =>
    by_cases complete : state.reports.Complete endMarker.reportCount
    · simp only [ready, found, Option.bind_some, ite_eq_left complete, Option.some.injEq]
      exact ⟨fun same => ⟨same, same ▸ complete⟩, And.left⟩
    · simpa [ready, found, complete] using show
        ¬ (endMarker = marker ∧ state.reports.Complete marker.reportCount) from by
          rintro ⟨rfl, allReceived⟩
          exact complete allReceived

private theorem project_eq [DecidableEq Name] (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) :
    state.project (Terminal := Terminal) source =
      ⟨source, state.reports.report, match state.ready with
        | none => .open
        | some marker => .sealed marker.terminal marker.certificate⟩ := by
  classical
  cases marker : state.marker with
  | none => simp [project, Reports.project, Reports.openPrefix, ready, marker]
  | some endMarker =>
    by_cases complete : state.reports.Complete endMarker.reportCount <;>
      simp [project, Reports.project, Reports.openPrefix, ready, marker, complete, Prefix.finish, Phase.finish]

/-- A delivery preserves the first retained marker. -/
public theorem deliver_retains_marker [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) : (state.deliver event).marker = some marker := by
  cases event <;> simp [deliver, retained]

/-- Every suffix of deliveries preserves the first retained marker. -/
public theorem run_retains_marker [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (events : List (Event Name Job Diagnostic Terminal)) (marker : EndMarker Name Terminal)
    (retained : state.marker = some marker) : (state.run events).marker = some marker := by
  induction events generalizing state with
  | nil => exact retained
  | cons event later ih =>
    change ((state.deliver event).run later).marker = some marker
    exact ih (state.deliver event) (state.deliver_retains_marker event marker retained)

private theorem deliver_eq_of_ready [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (event : Event Name Job Diagnostic Terminal) (marker : EndMarker Name Terminal)
    (ready : state.ready = some marker) : state.deliver event = state := by
  obtain ⟨retained, complete⟩ := (state.ready_some_iff marker).mp ready
  cases event with
  | report position name answer =>
    cases state
    simp_all [deliver, Reports.receive_after_complete]
  | ended later =>
    cases state
    simp_all [deliver]

private theorem receive_other_name [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name other : Name) (answer : Except Diagnostic Job) (different : other ≠ name) :
    (reports.receive bound position name answer).report other = reports.report other := by
  apply Option.ext
  intro value
  simp only [Reports.report_eq_some_iff]
  unfold Reports.receive
  split
  · constructor
    · rintro ⟨index, observed⟩
      by_cases delivered : position = index
      · subst index
        rw [Std.ExtTreeMap.getElem?_insert_self] at observed
        obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj observed)
        exact (different same.symm).elim
      · exact ⟨index, by simpa [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, delivered] using observed⟩
    · rintro ⟨index, observed⟩
      rename_i admitted
      have differentIndex : position ≠ index := by
        rintro rfl
        simp [admitted.2.1] at observed
      exact ⟨index, by simpa [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, differentIndex] using observed⟩
  · rfl

private theorem receive_named [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job) :
    (reports.receive bound position name answer).report name =
      if (reports.receive bound position name answer).positions[position]? = some (name, answer) ∧
          reports.report name = none then
        some answer
      else reports.report name := by
  unfold Reports.receive
  split
  · rename_i admitted
    simp only [Std.ExtTreeMap.getElem?_insert_self, true_and]
    trans some answer
    · exact (Reports.report_eq_some_iff _ _ _).mpr ⟨position, Std.ExtTreeMap.getElem?_insert_self⟩
    · cases previously : reports.report name with
      | none => simp
      | some prior =>
        obtain ⟨index, record⟩ := (reports.report_eq_some_iff name prior).mp previously
        simp [(Reports.all_compatible_iff ..).mp admitted.2.2 index prior record]
  · have noNew : ¬(reports.positions[position]? = some (name, answer) ∧ reports.report name = none) := by
      rintro ⟨recorded, missing⟩
      have observed := (reports.report_eq_some_iff name answer).mpr ⟨position, recorded⟩
      simp [missing] at observed
    simp [noNew]

private theorem offerActions_apply [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (event : Event Name Job Diagnostic Terminal) :
    (state.offerActions event).foldl Action.apply
      (⟨source, state.reports.report, .open⟩ : Prefix Id Key Provenance Name Job Diagnostic Terminal) =
      ⟨source, (state.deliver event).reports.report, .open⟩ := by
  classical
  cases event with
  | ended marker => rfl
  | report position name answer =>
    simp only [offerActions, deliver]
    let bound := state.marker.map EndMarker.reportCount
    let next := state.reports.receive bound position name answer
    change (if next.positions[position]? = some (name, answer) ∧ state.reports.report name = none
      then [.offer name answer] else []).foldl Action.apply _ = ⟨source, next.report, .open⟩
    have same := receive_named state.reports bound position name answer
    have other := receive_other_name state.reports bound position name
    split <;> rename_i observed
    · have recorded : some answer = next.report name := by simpa [next, observed] using same.symm
      simp only [List.foldl_cons, List.foldl_nil, Action.apply]
      have inserted : ((⟨source, state.reports.report, .open⟩ :
          Prefix Id Key Provenance Name Job Diagnostic Terminal).offer name answer).1 = .inserted :=
        (Prefix.offer_inserted_iff _ _ _).mpr ⟨rfl, observed.2⟩
      change Phase.offerDisposition (Phase.open : Phase Name Terminal)
        (state.reports.report name) answer = .inserted at inserted
      simp only [Prefix.offer, inserted, ite_true, Prefix.mk.injEq, true_and, and_true]
      funext query
      by_cases sameName : query = name
      · subst query
        simpa using recorded
      · rw [Function.update_of_ne sameName]
        exact (other query answer sameName).symm
    · have unchanged : next.report name = state.reports.report name := by simpa [next, observed] using same
      simp only [List.foldl_nil, Prefix.mk.injEq, true_and, and_true]
      funext query
      by_cases sameName : query = name
      · subst query
        exact unchanged.symm
      · exact (other query answer sameName).symm

/-- Each delivery refines its sequence of prefix actions. A final delayed report may both
offer a new answer and enable the retained terminal marker. -/
public theorem step_refines [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) (event : Event Name Job Diagnostic Terminal) :
    (state.deliver event).project source = (state.actions event).foldl Action.apply (state.project source) := by
  cases ready : state.ready with
  | none =>
    rw [actions, List.foldl_append, project_eq state, ready, offerActions_apply, project_eq]
    cases (state.deliver event).ready
    · rfl
    · rfl
  | some marker =>
    have unchanged := state.deliver_eq_of_ready event marker ready
    have noOffer : state.offerActions event = [] := by
      classical
      cases event with
      | ended later => rfl
      | report position name answer =>
        simp only [offerActions, unchanged]
        have notFresh : ¬(state.reports.positions[position]? = some (name, answer) ∧
            state.reports.report name = none) := by
          rintro ⟨received, missing⟩
          have observed := (state.reports.report_eq_some_iff name answer).mpr ⟨position, received⟩
          simp [missing] at observed
        simp [notFresh]
    simp [actions, noOffer, unchanged, ready]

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
    rw [← state.step_refines source event]
    exact ih (state.deliver event)

/-- Before delivery the receiver denotes the initial evaluation prefix. -/
public theorem initial_project [DecidableEq Name] (source : InputObservation Id Key Provenance) :
    (initial : State Name Job Diagnostic Terminal).project source = Prefix.initial source := by
  simp only [initial, Prefix.initial, project_eq, ready, Option.bind_none, Prefix.mk.injEq,
    true_and, and_true]
  funext name
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro answer reported
  obtain ⟨position, recorded⟩ := (Reports.report_eq_some_iff _ name answer).mp reported
  simp [Reports.empty] at recorded

/-- An exact replay has no visible action and preserves the receiver. -/
public theorem report_replay [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job)
    (recorded : state.reports.positions[position]? = some (name, answer)) :
    state.deliver (.report position name answer) = state ∧
      state.actions (.report position name answer) = [] := by
  classical
  have replay := state.reports.receive_replay (state.marker.map EndMarker.reportCount) position name answer recorded
  have unchanged : state.deliver (.report position name answer) = state := by
    cases state
    simp_all [deliver]
  have observed := (state.reports.report_eq_some_iff name answer).mpr ⟨position, recorded⟩
  refine ⟨unchanged, ?_⟩
  cases enabled : state.ready <;> simp [actions, offerActions, unchanged, enabled, observed]

/-- Once the first marker has arrived, receiving a marker again has
no effect, including while the inbox still has gaps. -/
public theorem marker_replay [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (first later : EndMarker Name Terminal) (retained : state.marker = some first) :
    state.deliver (.ended later) = state ∧ state.actions (.ended later) = [] := by
  have same : state.deliver (.ended later) = state := by
    cases state
    simp_all [deliver]
  refine ⟨same, ?_⟩
  cases enabled : state.ready <;> simp [actions, offerActions, same, enabled]

/-- A single missing report arriving after a one-row marker exposes
the offer before the seal, for any answer and declared scope. -/
public theorem offer_then_seal [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (name : Name) (answer : Except Diagnostic Job)
    (outcome : Terminal) (scope : Option (Set Name)) :
    let marker : EndMarker Name Terminal := ⟨1, outcome, scope⟩
    let awaiting := (initial : State Name Job Diagnostic Terminal).deliver (.ended marker)
    awaiting.actions (.report 0 name answer) = [.offer name answer, .seal outcome scope] := by
  classical
  let marker : EndMarker Name Terminal := ⟨1, outcome, scope⟩
  let awaiting : State Name Job Diagnostic Terminal := ⟨Reports.empty, some marker⟩
  let filled := (Reports.empty : Reports Name Job Diagnostic).receive (some 1) 0 name answer
  have inserted : filled.positions[0]? = some (name, answer) :=
    Reports.receive_fresh Reports.empty _ _ _ _ rfl (by simp [Reports.empty]) (by simp [Reports.empty])
  have complete : filled.Complete 1 := by
    apply (filled.complete_iff 1).mpr
    rintro (_ | n)
    · simp [inserted]
    · have other := (Reports.empty : Reports Name Job Diagnostic).receive_other
        (some 1) 0 (n + 1) name answer (by omega)
      rw [show filled.positions[n + 1]? = _ from other]
      simp [Reports.empty]
  have pending : awaiting.ready = none := by
    have gap : ¬ (Reports.empty : Reports Name Job Diagnostic).Complete 1 := by
      intro done
      have zero := ((Reports.empty.complete_iff 1).mp done 0).mpr (by decide)
      simp [Reports.empty] at zero
    simp [ready, awaiting, marker, gap]
  have sealed : (awaiting.deliver (.report 0 name answer)).ready = some marker :=
    (ready_some_iff _ _).mpr ⟨rfl, complete⟩
  have missing : awaiting.reports.report name = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro a seen
    obtain ⟨_, recorded⟩ := (Reports.report_eq_some_iff _ _ _).mp seen
    simp [awaiting, Reports.empty] at recorded
  have recorded : (awaiting.deliver (.report 0 name answer)).reports.positions[0]? =
      some (name, answer) := inserted
  change awaiting.actions (.report 0 name answer) = _
  simp [actions, offerActions, pending, sealed, recorded, missing, marker]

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
  let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
  let marker : EndMarker Nat Unit := ⟨2, (), some Set.univ⟩
  let first : Event Nat Unit Unit Unit := .report 1 1 (.ok ())
  let late : Event Nat Unit Unit Unit := .report 0 0 (.ok ())
  let inbox : Reports Nat Unit Unit := Reports.empty.receive none 1 1 (.ok ())
  let awaiting : State Nat Unit Unit Unit := ⟨inbox, some marker⟩
  let filled := inbox.receive (some 2) 0 0 (.ok ())
  have receivedOne : inbox.positions[1]? = some (1, .ok ()) :=
    Reports.receive_fresh Reports.empty none 1 1 (.ok ()) rfl
      (by simp [Reports.empty]) (by simp [Reports.empty])
  have otherPosition (position : Nat) (different : 1 ≠ position) : inbox.positions[position]? = none := by
    change (Reports.empty.receive none 1 1 (.ok ()) : Reports Nat Unit Unit).positions[position]? = none
    rw [Reports.receive_other _ _ _ _ _ _ different]
    simp [Reports.empty]
  have replay := (awaiting.report_replay 1 1 (.ok ()) receivedOne).1
  change ((awaiting.deliver first).project source).discovery.lookup 1 = .present () ∧
    ((awaiting.deliver first).project source).discovery.lookup 2 = .unknown ∧
    (((awaiting.deliver first).deliver late).project source).discovery.lookup 2 = .absent
  rw [replay]
  have pending : awaiting.ready = none := by
    have incomplete : ¬inbox.Complete 2 := by
      intro complete
      have zeroReceived := ((inbox.complete_iff 2).mp complete 0).mpr (by decide)
      simp [otherPosition 0 (by decide)] at zeroReceived
    simp [ready, awaiting, marker, incomplete]
  have missing : inbox.report 2 = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro answer recorded
    obtain ⟨position, observed⟩ := (inbox.report_eq_some_iff 2 answer).mp recorded
    by_cases here : 1 = position
    · subst position
      simp [receivedOne] at observed
    · simp [otherPosition position here] at observed
  refine ⟨inbox.lookup_present_of_received source (some marker) 1 1 () receivedOne,
    awaiting.lookup_unknown_of_pending source 2 pending missing, ?_⟩
  have receivedZero : filled.positions[0]? = some (0, .ok ()) := by
    apply inbox.receive_fresh (some 2) 0 0 (.ok ()) (by decide) (otherPosition 0 (by decide))
    intro position answer observed
    by_cases here : 1 = position
    · subst position
      simp [receivedOne] at observed
    · simp [otherPosition position here] at observed
  have retainedOne : filled.positions[1]? = some (1, .ok ()) := by
    show (inbox.receive (some 2) 0 0 (.ok ())).positions[1]? = _
    rw [inbox.receive_other (some 2) 0 1 0 (.ok ()) (by decide)]
    exact receivedOne
  have filledOther (position : Nat) (notZero : 0 ≠ position) (notOne : 1 ≠ position) :
      filled.positions[position]? = none :=
    (inbox.receive_other (some 2) 0 position 0 (.ok ()) notZero).trans (otherPosition position notOne)
  have complete : filled.Complete 2 := by
    apply (filled.complete_iff 2).mpr
    intro position
    rcases position with _ | _ | position
    · simp [receivedZero]
    · simp [retainedOne]
    · rw [filledOther _ (by omega) (by omega)]
      simp
  have stillMissing : filled.report 2 = none := by
    change (inbox.receive (some 2) 0 0 (.ok ())).report 2 = none
    rw [receive_other_name inbox (some 2) 0 0 2 (.ok ()) (by decide)]
    exact missing
  change (filled.project source (some marker)).discovery.lookup 2 = .absent
  exact (filled.lookup_absent_iff source marker 2).mpr ⟨complete, stillMissing, Set.mem_univ _⟩

end State

end Hydra.Evaluator.ReportDelivery
