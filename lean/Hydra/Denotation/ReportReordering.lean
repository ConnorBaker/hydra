module

public import Hydra.Evaluator.ReportDelivery
import all Hydra.Evaluator.ReportDelivery
import all Hydra.Evaluator.ReportStream

/-! Composition and reordering of attributed deliveries within one invocation.
Concatenating histories threads the receiver state into the second chunk.
Moving compatible reports can preserve the final discovery even when the
history of offers retains their order. -/

namespace Hydra.Evaluator.ReportDelivery.State

open Hydra.Evaluation
open Hydra.Evaluator.ReportStream (EndMarker Reports)

variable {Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- The actions emitted by two consecutive chunks concatenate after replaying
the first chunk to obtain the second chunk's checkpoint. -/
public theorem trace_append (state : State Name Job Diagnostic Terminal)
    (earlier later : List (Event Name Job Diagnostic Terminal)) :
    state.trace (earlier ++ later) = state.trace earlier ++ (state.run earlier).trace later := by
  induction earlier generalizing state with
  | nil => rfl
  | cons event earlier ih =>
    simp only [List.cons_append, trace, run, List.foldl_cons, List.append_assoc]
    rw [ih, run]

private theorem receive_compatible_later (reports : Reports Name Job Diagnostic)
    (bound : Option Nat) (first second : Nat) (firstName secondName : Name)
    (firstAnswer secondAnswer : Except Diagnostic Job) (distinct : first ≠ second)
    (received : (reports.receive bound first firstName firstAnswer).positions[first]? =
      some (firstName, firstAnswer))
    (inRange : bound.all (fun count => decide (second < count)))
    (vacant : reports.positions[second]? = none)
    (agrees : ∀ (position : Nat) prior, reports.positions[position]? = some (secondName, prior) →
      prior = secondAnswer)
    (compatible : firstName = secondName → firstAnswer = secondAnswer) :
    ((reports.receive bound first firstName firstAnswer).receive bound second secondName
      secondAnswer).positions[second]? = some (secondName, secondAnswer) := by
  refine Reports.receive_fresh _ _ _ _ _ inRange
    ((Reports.receive_other _ _ _ _ _ _ distinct).trans vacant) ?_
  intro position prior known
  by_cases same : first = position
  · subst position
    rw [received] at known
    obtain ⟨nameEq, answerEq⟩ := Prod.mk.inj (Option.some.inj known)
    exact answerEq.symm.trans (compatible nameEq)
  · exact agrees position prior ((Reports.receive_other _ _ _ _ _ _ same).symm.trans known)

/-- Two individually admissible reports of one invocation at distinct positions
give the same discovery in either order if their answers agree when their
names coincide. The terminal marker and its range stay fixed. -/
public theorem project_two_reports_comm (state : State Name Job Diagnostic Terminal)
    (source : InputObservation Id Key Provenance) {left right : Nat} {leftName rightName : Name}
    {leftAnswer rightAnswer : Except Diagnostic Job} (distinct : left ≠ right)
    (leftInRange : (state.marker.map EndMarker.reportCount).all (fun count => decide (left < count)))
    (rightInRange : (state.marker.map EndMarker.reportCount).all (fun count => decide (right < count)))
    (leftVacant : state.reports.positions[left]? = none)
    (rightVacant : state.reports.positions[right]? = none)
    (leftAgrees : ∀ (position : Nat) prior, state.reports.positions[position]? = some (leftName, prior) →
      prior = leftAnswer)
    (rightAgrees : ∀ (position : Nat) prior, state.reports.positions[position]? = some (rightName, prior) →
      prior = rightAnswer)
    (compatible : leftName = rightName → leftAnswer = rightAnswer) :
    ((state.deliver (.report left leftName leftAnswer)).deliver
        (.report right rightName rightAnswer)).project source =
      ((state.deliver (.report right rightName rightAnswer)).deliver
        (.report left leftName leftAnswer)).project source := by
  let bound := state.marker.map EndMarker.reportCount
  let afterLeft := state.reports.receive bound left leftName leftAnswer
  let afterRight := state.reports.receive bound right rightName rightAnswer
  let leftThenRight := afterLeft.receive bound right rightName rightAnswer
  let rightThenLeft := afterRight.receive bound left leftName leftAnswer
  have leftPresent : afterLeft.positions[left]? = some (leftName, leftAnswer) :=
    Reports.receive_fresh _ _ _ _ _ leftInRange leftVacant leftAgrees
  have rightPresent : afterRight.positions[right]? = some (rightName, rightAnswer) :=
    Reports.receive_fresh _ _ _ _ _ rightInRange rightVacant rightAgrees
  have keptRight : leftThenRight.positions[right]? = some (rightName, rightAnswer) :=
    receive_compatible_later _ _ _ _ _ _ _ _ distinct leftPresent
      rightInRange rightVacant rightAgrees compatible
  have keptLeft : rightThenLeft.positions[left]? = some (leftName, leftAnswer) :=
    receive_compatible_later _ _ _ _ _ _ _ _ distinct.symm rightPresent
      leftInRange leftVacant leftAgrees (fun same => (compatible same.symm).symm)
  change leftThenRight.project source state.marker = rightThenLeft.project source state.marker
  apply Reports.project_eq_of_positions _ _ _ source state.marker
  intro position
  by_cases atLeft : left = position
  · subst position
    exact (Reports.receive_other _ _ _ _ _ _ distinct.symm).trans (leftPresent.trans keptLeft.symm)
  by_cases atRight : right = position
  · subst position
    exact keptRight.trans (rightPresent.symm.trans (Reports.receive_other _ _ _ _ _ _ distinct).symm)
  calc
    _ = afterLeft.positions[position]? := Reports.receive_other _ _ _ _ _ _ atRight
    _ = state.reports.positions[position]? := Reports.receive_other _ _ _ _ _ _ atLeft
    _ = afterRight.positions[position]? := (Reports.receive_other _ _ _ _ _ _ atRight).symm
    _ = _ := (Reports.receive_other _ _ _ _ _ _ atLeft).symm

private theorem first_report_retained (source : InputObservation Unit Unit Unit)
    (first second : Nat) (different : first ≠ second) (answer other : Bool) :
    ((((initial : State Unit Bool Unit Unit).deliver (.report first () (.ok answer))).deliver
      (.report second () (.ok other))).project source).discovery.lookup () = .present answer := by
  have received := Reports.receive_fresh (Reports.empty : Reports Unit Bool Unit) none first ()
    (.ok answer) rfl (by simp [Reports.empty]) (by simp [Reports.empty])
  exact Reports.lookup_present_of_received _ source none first () answer
    ((Reports.receive_other _ _ _ _ _ _ different.symm).trans received)

/-- Distinct positions alone do not permit reordering. If two reports disagree
on the answer to the same name, the first accepted binding determines lookup. -/
public theorem conflicting_reports_change_projection :
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    let state : State Unit Bool Unit Unit := initial
    let first : Event Unit Bool Unit Unit := .report 0 () (.ok true)
    let second : Event Unit Bool Unit Unit := .report 1 () (.ok false)
    (((state.deliver first).deliver second).project source).discovery.lookup () = .present true ∧
      (((state.deliver second).deliver first).project source).discovery.lookup () = .present false := by
  exact ⟨first_report_retained _ 0 1 (by decide) true false,
    first_report_retained _ 1 0 (by decide) false true⟩

end Hydra.Evaluator.ReportDelivery.State
