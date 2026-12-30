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
    have agrees (e) (kept : s.Retains e) := prior.1 e ((old e).mp kept)
    suffices now : (s.deliver x).Retains x by
      intro e
      rw [List.mem_append, List.mem_singleton, State.run, List.foldl_append]
      change (s.deliver x).Retains e ↔ _
      by_cases same : e = x
      · subst e; exact iff_of_true now (.inr rfl)
      · simp [retains_deliver_iff, old, same]
    cases x with
    | ended m =>
      cases eq : s.marker with
      | none => simp [Retains, State.deliver, eq]
      | some t =>
        have same : t = m := Option.some.inj (Eq.trans (Eq.symm (agrees (.ended t) eq)) hit)
        simp [Retains, State.deliver, eq, same]
    | report i n a =>
      cases eq : s.reports.positions[i]? with
      | some row =>
        obtain ⟨k, b⟩ := row
        have same : (k, b) = (n, a) :=
          Option.some.inj (Eq.trans (Eq.symm (agrees (.report i k b) eq)) hit)
        exact (s.retains_deliver_iff _ _).mpr (.inl (eq.trans (congrArg some same)))
      | none =>
        refine Reports.receive_fresh s.reports (s.marker.map EndMarker.reportCount) i n a ?_ eq ?_
        · cases found : s.marker with
          | none => rfl
          | some m =>
            have mem := List.mem_append_left [Event.report i n a] ((old (.ended m)).mp found)
            simpa using ok.2 m i n a mem (by simp)
        · exact fun j b row => w.reports.agreesByName j i n b a (agrees (.report j n b) row) hit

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
