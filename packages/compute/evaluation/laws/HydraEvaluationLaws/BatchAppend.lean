module

public import HydraEvaluationApi.Journal
public import HydraEvaluationApi.Capture
public import HydraFoundationProof.WP.Core
import all HydraEvaluationApi.Capture

/-!
# Batched evaluator journal append equivalence

Within one bound attempt, sequential append and a single overlap check
have the same final state and receipt. This says nothing about the visibility
of intermediate writes, reply loss or how a SQL provider handles a race.
-/

namespace Hydra.Evaluator.Journal.Batch

/-- Pure state of a single evaluation attempt in a journal. -/
public structure AttemptState (Report : Type) where
  /-- Committed reports indexed by ordinal (`ordinal < reports.length`). -/
  reports : List Report
  /-- Whether the attempt has been sealed with a terminal marker. -/
  sealed : Bool
  deriving DecidableEq, Repr

/-- Pure reference step for appending one report at `ordinal`. -/
@[expose] public def appendOne {Report : Type} [DecidableEq Report]
    (st : AttemptState Report) (ordinal : Nat) (report : Report) :
    AppendResult × AttemptState Report :=
  if h : ordinal < st.reports.length then
    if st.reports[ordinal]'h = report then (.replayed, st)
    else (.conflict, st)
  else if st.sealed then
    (.closed, st)
  else if ordinal > st.reports.length then
    (.offsetAhead st.reports.length, st)
  else
    (.appended, { st with reports := st.reports ++ [report] })

/-- Pure `StateM` journal store adapter backed by `appendOne`. -/
@[expose] public def stateStore {Report : Type} [DecidableEq Report] :
    StoreM (StateM (AttemptState Report)) Unit Report Unit where
  begin := fun _ _ => pure .replayed
  append := fun _ ord r st => appendOne st ord r
  «seal» := fun _ _ => pure .replayed
  reader := { readPage := fun _ _ _ => pure .unknown }

variable {R : Type} [DecidableEq R]

/-- Compare the overlapping prefixes once. An existing mismatch wins even on
sealed attempts. Only a matching overlap can extend the committed prefix. -/
@[expose] public def compareSlice (st : AttemptState R) (start : Nat) (rows : List R)
    (seen : Bool) : AppendResult × AttemptState R :=
  let n := st.reports.length - start
  if (st.reports.drop start).take rows.length ≠ rows.take n then (.conflict, st)
  else if rows.length ≤ n then (if seen then .appended else .replayed, st)
  else if st.sealed then (.closed, st)
  else if start > st.reports.length then (.offsetAhead st.reports.length, st)
  else (.appended, { st with reports := st.reports ++ rows.drop n })

/-- The empty batch is an accepted no-op; a nonempty batch starts without
any newly appended row. -/
@[expose] public def appendBatch (st : AttemptState R) (start : Nat) (rows : List R) :=
  compareSlice st start rows rows.isEmpty

/-- The fallback at the actual API boundary, including the empty request
(no lookup even beyond the end), partial replay and the first refusal. -/
public theorem appendBatch_eq (st : AttemptState R) (attempt : Attempt) (start : Nat)
    (rows : List R) :
    (stateStore.appendBatch attempt start rows.toArray).run st = appendBatch st start rows := by
  suffices seq :
      (stateStore.appendBatchSequential attempt start rows.toArray).run st =
      appendBatch st start rows by
    cases rows <;> exact seq
  simp only [appendBatch, StoreM.appendBatchSequential, List.forIn_toArray, List.isEmpty_toArray]
  generalize rows.isEmpty = acc
  induction rows generalizing start st acc with
  | nil => simp [compareSlice]; rfl
  | cons r rs ih =>
    rw [List.forIn_cons]
    simp only [StateT.run, Bind.bind, StateT.bind, Pure.pure, stateStore] at ih ⊢
    by_cases lt : start < st.reports.length
    · have d : st.reports.length - start = st.reports.length - (start + 1) + 1 := by omega
      have step := List.drop_eq_getElem_cons lt
      by_cases eq : st.reports[start] = r
      · rw [show appendOne st start r = (.replayed, st) by simp [appendOne, lt, eq]]
        refine (ih st (start + 1) acc).trans ?_
        unfold compareSlice
        rw [step, d, eq]
        simp [show ¬st.reports.length < start + 1 by omega, show ¬st.reports.length < start by omega]
      · rw [show appendOne st start r = (.conflict, st) by simp [appendOne, lt, eq]]
        unfold compareSlice
        rw [step, d]
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq,
          eq, false_and, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
    · have ge := Nat.le_of_not_gt lt
      have d := Nat.sub_eq_zero_of_le ge
      by_cases closed : st.sealed
      · simp [appendOne, lt, closed, compareSlice, List.drop_of_length_le ge, d]; rfl
      by_cases ahead : st.reports.length < start
      · simp [appendOne, lt, closed, ahead, compareSlice, List.drop_of_length_le ge, d]; rfl
      have atEnd : start = st.reports.length := by omega
      subst start
      rw [show appendOne st st.reports.length r =
        (.appended, { st with reports := st.reports ++ [r] }) by simp [appendOne, closed]]
      refine (ih { st with reports := st.reports ++ [r] } (st.reports.length + 1) true).trans ?_
      cases rs <;> simp [compareSlice, closed]

end Hydra.Evaluator.Journal.Batch

namespace Hydra.Evaluator.Capture

open Journal

/-- Conditional on the begin reply, the entire capture, including its final world,
is that reply followed by `.existing`; the staging callback need not return. -/
public theorem replay_stops_at_begin {Source Event Outcome Report Marker : Type}
    (store : Writer Source Report Marker) (attempt : Attempt) (source : Source)
    (run : (Event → IO Unit) → IO Outcome) (encode : Event → Report) (observe : Outcome → Option Marker)
    {s t : Hydra.WP.World}
    (reply : (store.begin attempt source).toBaseIO s = .mk (.ok .replayed) t) :
    runStream store attempt source run encode observe s = .mk (.ok .existing) t := by
  unfold runStream
  rw [Hydra.WP.BaseIO.bind_of_mk _ reply]
  exact Hydra.WP.BaseIO.pure_eq _ _

end Hydra.Evaluator.Capture
