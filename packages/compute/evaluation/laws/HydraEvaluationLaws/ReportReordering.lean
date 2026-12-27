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
source. No equality of intermediate observations or maps is needed. -/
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
  have stateEq : State.initial.run xs = State.initial.run ys := by
    cases hx : State.initial.run xs; cases hy : State.initial.run ys; congr 1
    · cases ‹Reports ..›; cases ‹Reports ..›; congr; exact Std.ExtTreeMap.ext_getElem? fun i =>
        Option.ext fun ⟨n, a⟩ => by simpa [Retains, hx, hy] using eq (.report i n a)
    · exact Option.ext fun m => by simpa [Retains, hx, hy] using eq (.ended m)
  rw [stateEq]

/-- Under the same compatibility check, readiness requires precisely the
marker and an event at every ordinal it covers. -/
public theorem ready_iff_all_positions [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    {xs : List (Event Name Job Diagnostic Terminal)}
    {w : State Name Job Diagnostic Terminal} (h : Witnesses w xs) (m : EndMarker Name Terminal) :
    (State.initial.run xs).ready = some m ↔
    .ended m ∈ xs ∧ ∀ i < m.reportCount, ∃ n a, .report i n a ∈ xs := by
  have marker : (State.initial.run xs).marker = some m ↔ .ended m ∈ xs := retains_iff_mem h (.ended m)
  have row (i : Nat) (n : Name) (a : Except Diagnostic Job) :
      (State.initial.run xs).reports.positions[i]? = some (n, a) ↔ .report i n a ∈ xs :=
    retains_iff_mem h (.report i n a)
  rw [State.ready_some_iff, marker, Reports.complete_iff]
  refine and_congr_right fun arrived => ?_
  simp only [Option.isSome_iff_exists, Prod.exists, row]
  exact ⟨fun all i inside => (all i).mpr inside, fun all i =>
    ⟨fun ⟨n, a, mem⟩ => h.2 m i n a arrived mem, fun inside => all i inside⟩⟩

end Hydra.Evaluator.ReportDelivery.State
