module

public import HydraIngestion.ReportDelivery
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import Mathlib.Data.List.Induction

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
public theorem trace_append [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
    (earlier later : List (Event Name Job Diagnostic Terminal)) :
    state.trace (earlier ++ later) = state.trace earlier ++ (state.run earlier).trace later := by
  induction earlier generalizing state with
  | nil => rfl
  | cons event earlier ih =>
    simp only [List.cons_append, trace, run, List.foldl_cons, List.append_assoc]
    rw [ih, run]

private theorem receive_compatible_later [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic)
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
public theorem project_two_reports_comm [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (state : State Name Job Diagnostic Terminal)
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

/-- A row is retained at its exact ordinal with its name and answer.
A marker is retained with all its fields, including any coverage. -/
@[expose] public def Retains (s : State Name Job Diagnostic Terminal) :
    Event Name Job Diagnostic Terminal → Prop
  | .ended m => s.marker = some m
  | .report i n a => s.reports.positions[i]? = some (n, a)

/-- A single possible inbox agrees with every event. Its report table
enforces agreement at each position and on answers for repeated names.
The bound is required only for markers in the supplied inventory. The
witness can have extra entries and need not itself be ready. -/
@[expose] public def Witnesses (w : State Name Job Diagnostic Terminal)
    (xs : List (Event Name Job Diagnostic Terminal)) : Prop :=
  (∀ e ∈ xs, Retains w e) ∧
  ∀ m i n a, .ended m ∈ xs → .report i n a ∈ xs → i < m.reportCount

private theorem Witnesses.subset {xs ys : List (Event Name Job Diagnostic Terminal)}
    {w : State Name Job Diagnostic Terminal} (h : Witnesses w xs) (sub : ys ⊆ xs) :
    Witnesses w ys :=
  ⟨fun e he => h.1 e (sub he), fun m i n a hm hr => h.2 m i n a (sub hm) (sub hr)⟩

/-- From an empty receiver every distinct delivered event is retained.
This does not preserve the order of offers. -/
public theorem retains_iff_mem [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    {w : State Name Job Diagnostic Terminal}
    {xs : List (Event Name Job Diagnostic Terminal)} (ok : Witnesses w xs) :
    ∀ e, Retains (State.initial.run xs) e ↔ e ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro e
    cases e <;> simp [State.initial, State.run, Retains, Reports.empty]
  | append_singleton xs x ih =>
    have prior : Witnesses w xs := ok.subset (List.subset_append_left ..)
    let s : State Name Job Diagnostic Terminal := State.initial.run xs
    have old : ∀ e, Retains s e ↔ e ∈ xs := ih prior
    have hit := ok.1 x (by simp)
    intro e
    change Retains (List.foldl State.deliver State.initial (xs ++ [x])) e ↔ _
    rw [List.foldl_append, List.mem_append, List.mem_singleton]
    change Retains (s.deliver x) e ↔ _
    cases x with
    | ended m =>
      have now : (s.deliver (.ended m)).marker = some m := by
        cases eq : s.marker with
        | none => simp [State.deliver, eq]
        | some t =>
          have bound := prior.1 _ ((old (.ended t)).mp eq)
          have same : t = m := Option.some.inj (Eq.trans (Eq.symm bound) hit)
          simp [State.deliver, eq, same]
      cases e with
      | report i n a => simpa [Retains, State.deliver] using old (.report i n a)
      | ended t =>
        simp only [Retains, now, Option.some.injEq, Event.ended.injEq]
        exact ⟨fun h => Or.inr h.symm, fun h => h.elim
          (fun mem => Option.some.inj (Eq.trans (Eq.symm hit) (prior.1 _ mem))) Eq.symm⟩
    | report i n a =>
      have inside : (s.marker.map EndMarker.reportCount).all (fun b => decide (i < b)) := by
        cases eq : s.marker with
        | none => rfl
        | some m =>
          have h := ok.2 m i n a (List.mem_append_left _ ((old (.ended m)).mp eq)) (by simp)
          simpa using h
      have valid : ∀ j : Nat, ∀ b, s.reports.positions[j]? = some (n, b) → b = a :=
        fun j b row => w.reports.agreesByName j i n b a
          (prior.1 _ ((old (.report j n b)).mp row)) hit
      have now : (s.deliver (.report i n a)).reports.positions[i]? = some (n, a) := by
        cases eq : s.reports.positions[i]? with
        | none => exact Reports.receive_fresh _ _ _ _ _ inside eq valid
        | some pair =>
          obtain ⟨k, b⟩ := pair
          have prev := prior.1 _ ((old (.report i k b)).mp eq)
          have same : (k, b) = (n, a) := Option.some.inj (Eq.trans (Eq.symm prev) hit)
          cases same
          simp only [State.deliver, Reports.receive_replay _ _ _ _ _ eq, eq]
      cases e with
      | ended m => simpa [Retains, State.deliver] using old (.ended m)
      | report j k b =>
        by_cases eq : i = j
        · subst j
          simp only [Retains, now, Option.some.injEq, Prod.mk.injEq, Event.report.injEq, true_and]
          constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
          · rintro (prev | ⟨rfl, rfl⟩)
            · exact Prod.mk.inj (Option.some.inj (Eq.trans (Eq.symm hit) (prior.1 _ prev)))
            · exact ⟨rfl, rfl⟩
        · simpa [Retains, State.deliver, Reports.receive_other _ _ _ _ _ _ eq, Ne.symm eq]
            using old (.report j k b)

/-- Characterize exact retention under arbitrary finite omissions, retries
and reorderings of a single invocation. Testing a marker before a report
forces the range condition even if the original order never did. -/
public theorem exact_retention_iff [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (xs : List (Event Name Job Diagnostic Terminal)) :
    (∀ ys ⊆ xs, ∀ e, Retains (State.initial.run ys) e ↔ e ∈ ys) ↔
    ∃ w, Witnesses w xs := by
  constructor
  · intro all
    refine ⟨State.initial.run xs, fun e mem => (all xs (fun _ h => h) e).mpr mem, ?_⟩
    intro m i n a hm hr
    by_contra no
    have mem := (all [.ended m, .report i n a] (by simp [List.cons_subset, hm, hr])
      (.report i n a)).mpr (by simp)
    simp [State.run, State.initial, State.deliver, Retains, Reports.receive, no, Reports.empty] at mem
  · rintro ⟨w, h⟩ ys sub
    exact retains_iff_mem (h.subset sub)

/-- Equal event membership suffices for equal final discovery at the same
source. No equality of intermediate observations or hash tables is needed. -/
public theorem project_eq_of_same_events [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    {xs ys : List (Event Name Job Diagnostic Terminal)}
    {w : State Name Job Diagnostic Terminal} (h : Witnesses w xs)
    (same : ∀ e, e ∈ xs ↔ e ∈ ys)
    (source : InputObservation Id Key Provenance) :
    (State.initial.run xs).project source = (State.initial.run ys).project source := by
  have eq (e : Event Name Job Diagnostic Terminal) :
      Retains (State.initial.run xs) e ↔ Retains (State.initial.run ys) e :=
    (retains_iff_mem h e).trans ((same e).trans
      (retains_iff_mem (h.subset (ys := ys) (fun x => (same x).mpr)) e).symm)
  have marker : (State.initial.run xs).marker = (State.initial.run ys).marker :=
    Option.ext (fun m => eq (.ended m))
  unfold State.project
  rw [marker]
  apply Reports.project_eq_of_positions
  intro i
  exact Option.ext (fun ⟨n, a⟩ => eq (.report i n a))

/-- Under the same compatibility check, readiness requires precisely the
marker and an event at every ordinal it covers. -/
public theorem ready_iff_all_positions [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    {xs : List (Event Name Job Diagnostic Terminal)}
    {w : State Name Job Diagnostic Terminal} (h : Witnesses w xs) (m : EndMarker Name Terminal) :
    (State.initial.run xs).ready = some m ↔
    .ended m ∈ xs ∧ ∀ i < m.reportCount, ∃ n a, .report i n a ∈ xs := by
  have marker : (State.initial.run xs).marker = some m ↔ .ended m ∈ xs := retains_iff_mem h (.ended m)
  rw [State.ready_some_iff, marker, Reports.complete_iff]
  constructor
  · rintro ⟨arrived, complete⟩
    refine ⟨arrived, fun i inside => ?_⟩
    obtain ⟨⟨n, a⟩, entry⟩ := Option.isSome_iff_exists.mp ((complete i).mpr inside)
    exact ⟨n, a, (retains_iff_mem h (.report i n a)).mp entry⟩
  · rintro ⟨arrived, all⟩
    refine ⟨arrived, fun i => ?_⟩
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨n, a⟩, entry⟩
      exact h.2 m i n a arrived ((retains_iff_mem h (.report i n a)).mp entry)
    · intro inside
      obtain ⟨n, a, mem⟩ := all i inside
      exact ⟨(n, a), (retains_iff_mem h (.report i n a)).mpr mem⟩

/-- A compatible repeat at another ordinal gives the same open discovery.
Under the same suffix only the receiver already holding position zero
seals. Even without an early marker, discovery loses checkpoint data. -/
public theorem positions_matter (source : InputObservation Id Key Provenance) :
    let first : Event Unit Unit Unit Unit := .report 0 () (.ok ())
    let second : Event Unit Unit Unit Unit := .report 1 () (.ok ())
    let marker : EndMarker Unit Unit := ⟨2, (), none⟩
    let s : State Unit Unit Unit Unit := initial
    (s.run [first]).project source = (s.run [second]).project source ∧
      (s.run [first, second, .ended marker]).ready = some marker ∧
      (s.run [second, second, .ended marker]).ready ≠ some marker := by
  intro first second marker s
  let atPos (i : Nat) := (Reports.empty : Reports Unit Unit Unit).receive none i () (.ok ())
  have hit (i : Nat) : (atPos i).positions[i]? = some ((), .ok ()) :=
    Reports.receive_fresh _ _ _ _ _ rfl (by simp [Reports.empty]) (by simp [Reports.empty])
  have same (i : Nat) : (atPos i).report () = some (.ok ()) :=
    (Reports.report_eq_some_iff ..).mpr ⟨i, hit i⟩
  have agree : (atPos 0).report = (atPos 1).report :=
    funext fun () => (same 0).trans (same 1).symm
  refine ⟨?_, ?_⟩
  · change (atPos 0).project source (none : Option (EndMarker Unit Unit)) =
      (atPos 1).project source none
    exact congrArg (fun report =>
      (⟨source, report, .open⟩ : Prefix Id Key Provenance Unit Unit Unit Unit)) agree
  let both := (atPos 0).receive none 1 () (.ok ())
  have pos1 : both.positions[1]? = some ((), .ok ()) := by
    apply Reports.receive_fresh _ _ _ _ _ rfl
    · exact (Reports.receive_other _ _ _ _ _ _ (by decide : 0 ≠ 1)).trans (by simp [Reports.empty])
    · exact fun i a h => (atPos 0).agreesByName i 0 _ _ _ h (hit 0)
  have pos0 : both.positions[0]? = some ((), .ok ()) :=
    (Reports.receive_other _ _ _ _ _ _ (by decide : 1 ≠ 0)).trans (hit 0)
  have valid : Witnesses ⟨both, some marker⟩ [first, second, .ended marker] := by
    constructor
    · simp [first, second, Retains, pos0, pos1]
    · intro m i n a hm hr
      simp [first, second] at hm hr
      subst m
      rcases hr with (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide
  have sub : [second, second, .ended marker] ⊆ [first, second, .ended marker] := by
    simp [List.cons_subset]
  rw [ready_iff_all_positions valid, ne_eq, ready_iff_all_positions (valid.subset sub)]
  constructor
  · refine ⟨by simp, fun i lt => ⟨(), .ok (), ?_⟩⟩
    change i < 2 at lt
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [first, second]
  · intro h
    obtain ⟨_, _, row⟩ := h.2 0 (by decide)
    simp [second] at row

end Hydra.Evaluator.ReportDelivery.State
