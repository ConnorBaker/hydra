module

public import HydraEvaluationApi.Journal

/-!
# Batched evaluator journal append equivalence

A pure reference specification of `append_reports_batch` (PostgreSQL `UNNEST`
and SQLite single-transaction batch append), together with the proof that on
any valid open or sealed attempt it agrees with sequential `append` across the
contiguous slice `[start, start + reports.size)`.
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

/-- Execute a contiguous batch sequentially using `StoreM.appendBatchSequential`,
stopping at the first non-accepting result. -/
@[expose] public def appendSeq {Report : Type} [DecidableEq Report]
    (st : AttemptState Report) (start : Nat) (reports : List Report)
    (sawAppended : Bool := false) : AppendResult × AttemptState Report :=
  match reports with
  | [] => (if sawAppended then .appended else .replayed, st)
  | r :: rs =>
    match appendOne st start r with
    | (.appended, next) => appendSeq next (start + 1) rs true
    | (.replayed, next) => appendSeq next (start + 1) rs sawAppended
    | (err, next) => (err, next)

/-- `appendSeq` agrees identically with `Journal.StoreM.appendBatchSequential`
on the pure `StateM` journal store `stateStore` for every non-empty batch. -/
public theorem appendSeq_eq_storeM {Report : Type} [DecidableEq Report]
    (st : AttemptState Report) (start : Nat) (reports : List Report)
    (hnonempty : reports ≠ []) (sawAppended : Bool := false) :
    (StoreM.appendBatchSequential (stateStore (Report := Report)) ⟨0, 0⟩ start
      reports.toArray sawAppended).run st = appendSeq st start reports sawAppended := by
  have hgo : ∀ (xs : List Report) (i : Nat) (acc : AttemptState Report) (s : Nat) (seen : Bool),
      StoreM.appendBatchSequential.go (stateStore (Report := Report)) ⟨0, 0⟩ s
        xs.toArray i seen acc = appendSeq acc (s + i) (xs.drop i) seen := by
    intro xs i acc s seen
    induction hrem : xs.length - i generalizing i acc seen with
    | zero =>
      have hge : xs.length ≤ i := by omega
      rw [StoreM.appendBatchSequential.go, dite_eq_right (by simpa using hge),
        List.drop_of_length_le hge]
      rfl
    | succ k ih =>
      have hlt : i < xs.length := by omega
      have ha : i < xs.toArray.size := by simpa using hlt
      rw [StoreM.appendBatchSequential.go, dite_eq_left ha, List.drop_eq_getElem_cons hlt]
      simp only [List.getElem_toArray, appendSeq]
      change (match (appendOne acc (s + i) (xs[i]'hlt)).1 with
        | .appended =>
          StoreM.appendBatchSequential.go stateStore ⟨0, 0⟩ s xs.toArray (i + 1) true
        | .replayed =>
          StoreM.appendBatchSequential.go stateStore ⟨0, 0⟩ s xs.toArray (i + 1) seen
        | other => fun st => (other, st)) (appendOne acc (s + i) (xs[i]'hlt)).2 = _
      cases h1 : appendOne acc (s + i) (xs[i]'hlt) with
      | mk res nxt =>
        cases res <;> simp only []
        · have hstep := ih (i + 1) nxt true (by omega)
          rwa [show s + (i + 1) = s + i + 1 by omega] at hstep
        · have hstep := ih (i + 1) nxt seen (by omega)
          rwa [show s + (i + 1) = s + i + 1 by omega] at hstep
  cases reports with
  | nil => exact absurd rfl hnonempty
  | cons r rs =>
    change StoreM.appendBatchSequential.go stateStore ⟨0, 0⟩ start (r :: rs).toArray 0
      ((r :: rs).toArray.isEmpty || sawAppended) st = _
    simpa [List.drop_zero, Nat.add_zero] using hgo (r :: rs) 0 st start sawAppended

/-- Atomic batch append matching `append_reports_batch`: checks overlap conflict
first, then full replay, then closed / ahead, then appends the whole suffix. -/
@[expose] public def appendBatch {Report : Type} [DecidableEq Report]
    (st : AttemptState Report) (start : Nat) (reports : List Report) :
    AppendResult × AttemptState Report :=
  let next := st.reports.length
  let overlapConflict :=
    (List.zipIdx reports start).any fun (r, ord) =>
      if h : ord < next then decide (st.reports[ord]'h ≠ r) else false
  if overlapConflict then (.conflict, st)
  else if start + reports.length ≤ next then (.replayed, st)
  else if st.sealed then (.closed, st)
  else if start > next then (.offsetAhead next, st)
  else
    let suffix := (List.zipIdx reports start).filterMap fun (r, ord) =>
      if ord < next then none else some r
    (.appended, { st with reports := st.reports ++ suffix })

private theorem zipIdx_snd_ge {α : Type} (l : List α) (k : Nat) {p : α × Nat}
    (hp : p ∈ List.zipIdx l k) : k ≤ p.2 := by
  induction l generalizing k with
  | nil => simp at hp
  | cons _ xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact Nat.le_refl k
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (ih (k + 1) hmem))

/-- On an open or sealed attempt, starting at or before `next`, atomic batch
append agrees with sequential `appendOne` across every contiguous batch (empty,
full replay, partial overlap + suffix, conflict, closed, and offsetAhead). -/
public theorem appendBatch_eq_appendSeq {Report : Type} [DecidableEq Report]
    (st : AttemptState Report) (start : Nat) (reports : List Report)
    (hnonempty : reports ≠ [])
    (hnoOverlapOrAhead : ¬ (start > st.reports.length ∧
      ∃ p, p ∈ (List.zipIdx reports start) ∧ p.2 < st.reports.length)) :
    appendBatch st start reports = appendSeq st start reports := by
  induction reports generalizing st start with
  | nil => exact absurd rfl hnonempty
  | cons r rs ih =>
    have hzip : List.zipIdx (r :: rs) start = (r, start) :: List.zipIdx rs (start + 1) := rfl
    by_cases hlt : start < st.reports.length
    · by_cases heq : st.reports[start]'hlt = r
      · cases rs with
        | nil =>
          simp [appendBatch, appendSeq, appendOne, hlt, heq, Nat.succ_le_of_lt hlt]
        | cons r2 rs2 =>
          have hstep : appendSeq st start (r :: r2 :: rs2) =
              appendSeq st (start + 1) (r2 :: rs2) := by
            simp [appendSeq, appendOne, hlt, heq]
          rw [hstep, ← ih st (start + 1) (by simp) (by
            intro ⟨hgt, _⟩
            omega)]
          unfold appendBatch
          simp only [hzip, List.any_cons, hlt, ↓reduceDIte, heq, ne_eq, not_true_eq_false,
            decide_false, Bool.false_or, List.length_cons, List.filterMap_cons, ite_true]
          have hadd : start + (rs2.length + 1 + 1) = start + 1 + (rs2.length + 1) := by omega
          rw [hadd]
          by_cases hconf : ((r2 :: rs2).zipIdx (start + 1)).any
              (fun x => if h : x.2 < st.reports.length then decide (st.reports[x.2]'h ≠ x.1) else false)
          · simp only [hconf, ↓reduceIte]
          · simp only [hconf, Bool.false_eq_true, ↓reduceIte]
            by_cases hle : start + 1 + (rs2.length + 1) ≤ st.reports.length
            · simp [hle]
            · simp only [hle, ↓reduceIte]
              by_cases hsealed : st.sealed
              · simp [hsealed]
              · simp only [hsealed, Bool.false_eq_true, ↓reduceIte]
                have hnotgt : ¬ (start > st.reports.length) := by omega
                have hnotgt1 : ¬ (start + 1 > st.reports.length) := by omega
                simp [hnotgt, hnotgt1]
      · simp [appendBatch, appendSeq, appendOne, hlt, heq]
    · by_cases hsealed : st.sealed
      · have hnoConf : ((r :: rs).zipIdx start).any
            (fun x => if h : x.2 < st.reports.length then decide (st.reports[x.2]'h ≠ x.1) else false) = false := by
          rw [List.any_eq_false]
          intro x hx
          have hge : start ≤ x.2 := zipIdx_snd_ge (r :: rs) start hx
          have hnotlt : ¬ (x.2 < st.reports.length) := by omega
          simp [hnotlt]
        have hnotle : ¬ (start + (r :: rs).length ≤ st.reports.length) := by
          simp; omega
        simp only [appendBatch, hnoConf, Bool.false_eq_true, ↓reduceIte, hnotle, hsealed]
        simp [appendSeq, appendOne, hlt, hsealed]
      · by_cases hgt : start > st.reports.length
        · have hnoConf : ((r :: rs).zipIdx start).any
              (fun x => if h : x.2 < st.reports.length then decide (st.reports[x.2]'h ≠ x.1) else false) = false := by
            rw [List.any_eq_false]
            intro x hx
            have hge : start ≤ x.2 := zipIdx_snd_ge (r :: rs) start hx
            have hnotlt : ¬ (x.2 < st.reports.length) := by omega
            simp [hnotlt]
          have hnotle : ¬ (start + (r :: rs).length ≤ st.reports.length) := by
            simp; omega
          simp only [appendBatch, hnoConf, Bool.false_eq_true, ↓reduceIte, hnotle, hsealed, hgt,
            Bool.false_eq_true]
          simp [appendSeq, appendOne, hlt, hsealed, hgt]
        · have heqlen : start = st.reports.length := by omega
          have hnoConf : ((r :: rs).zipIdx start).any
              (fun x => if h : x.2 < st.reports.length then decide (st.reports[x.2]'h ≠ x.1) else false) = false := by
            rw [List.any_eq_false]
            intro x hx
            have hge : start ≤ x.2 := zipIdx_snd_ge (r :: rs) start hx
            have hnotlt : ¬ (x.2 < st.reports.length) := by omega
            simp [hnotlt]
          have hnotle : ¬ (start + (r :: rs).length ≤ st.reports.length) := by
            simp; omega
          have hseq : ∀ (l : List Report) (acc : List Report),
              appendSeq ⟨acc, false⟩ acc.length l true =
                (.appended, ⟨acc ++ l, false⟩) := by
            intro l
            induction l with
            | nil => intro acc; simp [appendSeq]
            | cons x xs ihx =>
              intro acc
              simp only [appendSeq, appendOne, Nat.lt_irrefl, ↓reduceDIte, Bool.false_eq_true,
                ↓reduceIte, gt_iff_lt]
              have := ihx (acc ++ [x])
              simp only [List.length_append, List.length_singleton] at this
              rw [this, List.append_assoc, List.singleton_append]
          have hsuf : ((r :: rs).zipIdx start).filterMap
              (fun x => if x.2 < st.reports.length then none else some x.1) = r :: rs := by
            have hgen : ∀ (l : List Report) (k : Nat), start ≤ k →
                (l.zipIdx k).filterMap (fun x => if x.2 < st.reports.length then none else some x.1) = l := by
              intro l
              induction l with
              | nil => intro k _; rfl
              | cons x xs ihx =>
                intro k hk
                have : ¬ (k < st.reports.length) := by omega
                simp [List.zipIdx_cons, this, ihx (k + 1) (by omega)]
            exact hgen (r :: rs) start (Nat.le_refl _)
          simp only [appendBatch, hnoConf, Bool.false_eq_true, ↓reduceIte, hnotle, hsealed, hgt,
            hsuf]
          simp only [appendSeq, appendOne, hlt, ↓reduceDIte, hsealed, hgt, Bool.false_eq_true,
            ↓reduceIte]
          have hrec := hseq rs (st.reports ++ [r])
          simp only [List.length_append, List.length_singleton, ← heqlen] at hrec
          rw [hrec, List.append_assoc, List.singleton_append]

end Hydra.Evaluator.Journal.Batch
