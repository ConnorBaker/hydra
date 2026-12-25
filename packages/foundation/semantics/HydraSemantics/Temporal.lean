module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Nat.Find

/-! Reusable temporal primitives for first occurrences, bounded eligibility
windows, step-at-most-one crossings, and fair watch executions over `Cslib.LTS`. -/

namespace Hydra.Semantics.Temporal

open Cslib Filter

/-- First index at or after `cut` where `p` holds. -/
@[expose] public def FirstSince (cut : Nat) (p : Nat → Prop) (t : Nat) : Prop :=
  cut ≤ t ∧ p t ∧ ∀ u, cut ≤ u → u < t → ¬ p u

/-- If `p` holds at some index `t ≥ cut`, then it has a unique first occurrence `≥ cut`. -/
public theorem exists_first_since {cut : Nat} {p : Nat → Prop}
    (hit : ∃ t, cut ≤ t ∧ p t) : ∃ t, FirstSince cut p t := by
  classical
  obtain ⟨lo, yes⟩ := Nat.find_spec hit
  exact ⟨Nat.find hit, lo, yes, fun _ ge lt ok => Nat.find_min hit lt ⟨ge, ok⟩⟩

/-- If `eligible` holds at `start` and survives every miss before `start + budget`,
then the first `hit` within `[start, start + budget]` occurs while `eligible`. -/
public theorem holds_until_first {eligible hit : Nat → Prop} {start budget : Nat}
    (startElig : eligible start)
    (keep : ∀ d < budget, eligible (start + d) → ¬ hit (start + d) → eligible (start + d + 1))
    (seen : ∃ d ≤ budget, hit (start + d)) :
    ∃ i, start ≤ i ∧ i ≤ start + budget ∧ eligible i ∧ hit i := by
  classical
  obtain ⟨d, bound, found⟩ := seen
  have existsHit : ∃ k, hit (start + k) := ⟨d, found⟩
  have first : Nat.find existsHit ≤ budget := (Nat.find_min' existsHit found).trans bound
  have held : ∀ k ≤ Nat.find existsHit, eligible (start + k) := by
    intro k le
    induction k with
    | zero => exact startElig
    | succ k ih =>
      exact keep k (by omega) (ih (by omega)) (Nat.find_min existsHit (by omega))
  exact ⟨start + Nat.find existsHit, Nat.le_add_right _ _, Nat.add_le_add_left first _,
    held _ le_rfl, Nat.find_spec existsHit⟩

/-- Eligibility starts at `start` and survives every miss strictly before `start + budget`. -/
@[expose] public def Keeps (eligible hit : Nat → Prop) (start budget : Nat) : Prop :=
  eligible start ∧
    ∀ d < budget, eligible (start + d) → ¬ hit (start + d) → eligible (start + d + 1)

/-- The first hit within a `Keeps` window occurs while `eligible`. -/
public theorem Keeps.first {eligible hit : Nat → Prop} {start budget : Nat}
    (keep : Keeps eligible hit start budget) (seen : ∃ d ≤ budget, hit (start + d)) :
    ∃ i, start ≤ i ∧ i ≤ start + budget ∧ eligible i ∧ hit i :=
  holds_until_first keep.1 keep.2 seen

/-- A natural-valued clock that advances by at most 1 per step and advances
infinitely often cannot skip any target value `≥ clock 0`. -/
public theorem crossing_of_step_le_one {clock : Nat → Nat}
    (steps : ∀ i, clock (i + 1) = clock i ∨ clock (i + 1) = clock i + 1)
    (often : ∃ᶠ i in atTop, clock (i + 1) = clock i + 1)
    (target : Nat) (ahead : clock 0 ≤ target) :
    ∃ i, clock i = target ∧ clock (i + 1) = clock i + 1 := by
  classical
  have mono : Monotone clock := monotone_nat_of_le_succ fun i => by
    have := steps i; omega
  obtain ⟨f, increasing, moves⟩ := ωSequence.frequently_iff_strictMono.mp often
  have bound (k : Nat) : k < clock (f k + 1) := by
    induction k with
    | zero => rw [moves]; omega
    | succ k ih =>
      rw [moves]
      exact Nat.succ_lt_succ (ih.trans_le (mono (increasing (Nat.lt_succ_self k))))
  have beyond : ∃ i, target < clock (i + 1) := ⟨f target, bound target⟩
  have atMost : clock (Nat.find beyond) ≤ target := by
    cases eq : Nat.find beyond with
    | zero => exact ahead
    | succ j => exact Nat.le_of_not_lt (Nat.find_min beyond (m := j) (by omega))
  have spec := Nat.find_spec beyond
  have step := steps (Nat.find beyond)
  exact ⟨Nat.find beyond, by omega, by omega⟩

section Watch

variable {S L : Type*} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- All transitions strictly before index `n` are valid steps of `ts`. -/
@[expose] public def Reached (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L)
    (n : Nat) : Prop :=
  ∀ i < n, ts.Tr (states i) (labels i) (states (i + 1))

/-- An execution is either infinite (`OmegaExecution`) or stops at a terminal state. -/
@[expose] public def Maximal (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) : Prop :=
  ts.OmegaExecution states labels ∨
    ∃ n, Reached ts states labels n ∧ ts.IsTerminal (states n)

/-- A watched pending condition paired with a local revision clock and eligibility predicate. -/
public structure Watch (S : Type*) where
  /-- Index of the next winning local revision. -/
  next : S → Nat
  /-- Whether the watched obligation still awaits a productive visit. -/
  pending : S → Prop
  /-- Whether the service opportunity is available at a local revision. -/
  eligible : Nat → Prop

/-- A winning transition that visits the watched obligation while eligible. -/
@[expose] public def Watch.Visit (w : Watch S) (hit : Nat → Prop) (s t : S) : Prop :=
  w.pending s ∧ w.next t = w.next s + 1 ∧ w.eligible (w.next s) ∧ hit (w.next s)

/-- Fairness conditions ensuring a pending watch sees a productive visit along
any maximal execution admitting an eligible window. -/
public structure Watch.Fair (w : Watch S) (hit : Nat → Prop)
    (ts : LTS S L) (states : ωSequence S) (labels : ωSequence L) : Prop where
  /-- The watched obligation starts pending. -/
  initial : w.pending (states 0)
  /-- Deadlock is excluded at reached pending states. -/
  enabled : ∀ i, Reached ts states labels i → w.pending (states i) → ¬ ts.IsTerminal (states i)
  /-- Each global transition advances the local revision clock by at most one. -/
  advances : ∀ i, Reached ts states labels (i + 1) → w.pending (states i) →
    w.next (states (i + 1)) = w.next (states i) ∨
      w.next (states (i + 1)) = w.next (states i) + 1
  /-- The obligation remains pending across transitions that do not satisfy `Visit`. -/
  retained : ∀ i, Reached ts states labels (i + 1) → w.pending (states i) →
    ¬ w.Visit hit (states i) (states (i + 1)) → w.pending (states (i + 1))
  /-- A perpetually pending execution advances the local clock infinitely often. -/
  recurring : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
    ∃ᶠ i in atTop, w.next (states (i + 1)) = w.next (states i) + 1

/-- Every maximal execution satisfying `Watch.Fair` and presenting an eligible
hit window must perform a productive `Watch.Visit`. -/
public theorem Watch.Fair.visit {w : Watch S} {hit : Nat → Prop}
    (fair : w.Fair hit ts states labels)
    (run : Maximal ts states labels)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ budget,
        Keeps w.eligible hit start budget ∧ ∃ d ≤ budget, hit (start + d)) :
    ∃ i, Reached ts states labels (i + 1) ∧ w.Visit hit (states i) (states (i + 1)) := by
  by_contra missed
  have waiting (i : Nat) (reached : Reached ts states labels i) : w.pending (states i) := by
    induction i with
    | zero => exact fair.initial
    | succ i ih =>
      exact fair.retained i reached (ih fun j lt => reached j (by omega))
        (fun s => missed ⟨i, reached, s⟩)
  rcases run with infinite | ⟨n, reached, terminal⟩
  · have full : ∀ n, Reached ts states labels n := fun _ i _ => infinite i
    have pending : ∀ n, w.pending (states n) := fun n => waiting n (full n)
    obtain ⟨start, later, budget, keep, seen⟩ := window infinite pending
    obtain ⟨page, le, _, ready, found⟩ := keep.first seen
    obtain ⟨i, atPage, advance⟩ := crossing_of_step_le_one (clock := fun j => w.next (states j))
      (fun i => fair.advances i (full _) (pending i)) (fair.recurring infinite pending)
      page (later.trans le)
    exact missed ⟨i, full _, pending i, advance, atPage.symm ▸ ready, atPage.symm ▸ found⟩
  · exact fair.enabled n reached (waiting n reached) terminal

end Watch

end Hydra.Semantics.Temporal