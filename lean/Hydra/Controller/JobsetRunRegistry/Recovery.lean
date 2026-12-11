module

public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Find

/-! The observation of a scoped registration history is a list ordered by
strictly increasing invocation keys. A traversal fixes a cut in that history.
It records confirmed submissions in order, leaving the other registrations
available from the retained cursor. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

variable {Row Key : Type*} [LinearOrder Key]

/-- The retained registrations strictly after a cursor. -/
public def pending (key : Row → Key) (after : Key) (history : List Row) : List Row :=
  history.filter fun row => decide (after < key row)

private theorem pending_append (key : Row → Key) (after : Key) (left right : List Row) :
    pending key after (left ++ right) = pending key after left ++ pending key after right :=
  List.filter_append left right

/-- An exact keyset page from a single ordered snapshot. -/
public def page (key : Row → Key) (after : Key) (limit : Nat) (visible : List Row) : List Row :=
  (pending key after visible).take limit

/-- Advance to the last confirmed invocation, or keep the cursor if no
submission was confirmed. -/
public def advance (key : Row → Key) (after : Key) (confirmed : List Row) : Key :=
  (confirmed.getLast?.map key).getD after

/-- Restricting a page to a fixed cut recovers its exact page at that cut even
when a later snapshot contains additional registrations. -/
public theorem page_at_cut (key : Row → Key) (after cut : Key) (limit : Nat)
    (retained newer : List Row) (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ row ∈ newer, cut < key row) :
    (page key after limit (retained ++ newer)).takeWhile (fun row => decide (key row ≤ cut)) =
      page key after limit retained := by
  rw [page, pending_append, List.take_append, List.takeWhile_append]
  have left : ∀ row ∈ (pending key after retained).take limit, decide (key row ≤ cut) = true := by
    intro row listed
    exact decide_eq_true (below row ((List.mem_filter.mp (List.mem_of_mem_take listed)).1))
  have right : ∀ row ∈ (pending key after newer).take (limit - (pending key after retained).length),
      decide (key row ≤ cut) = false := by
    intro row listed
    exact decide_eq_false (not_le_of_gt (above row ((List.mem_filter.mp (List.mem_of_mem_take listed)).1)))
  have keep : ((pending key after retained).take limit).takeWhile (fun row => decide (key row ≤ cut)) =
      (pending key after retained).take limit := by
    rw [List.takeWhile_eq_take_findIdx_not, List.findIdx_eq_length_of_false, List.take_length]
    intro row listed
    simp [left row listed]
  have stop : ((pending key after newer).take (limit - (pending key after retained).length)).takeWhile
      (fun row => decide (key row ≤ cut)) = [] := by
    cases later : (pending key after newer).take (limit - (pending key after retained).length) with
    | nil => rfl
    | cons row rest =>
      have outside := right row (by simp [later])
      simp [outside]
  simp [keep, stop, page]

/-- With a positive page limit, an empty page at the cut means that the
original inventory has no remaining registration after this cursor. -/
public theorem page_at_cut_empty_iff (key : Row → Key) (after cut : Key) (limit : Nat)
    (retained newer : List Row) (positive : 0 < limit)
    (below : ∀ row ∈ retained, key row ≤ cut) (above : ∀ row ∈ newer, cut < key row) :
    (page key after limit (retained ++ newer)).takeWhile (fun row => decide (key row ≤ cut)) = [] ↔
      pending key after retained = [] := by
  rw [page_at_cut key after cut limit retained newer below above]
  simp [page, List.take_eq_nil_iff, Nat.ne_of_gt positive]

/-- A confirmed prefix and the inventory seen at the advanced cursor
partition the original pending inventory, in order and with the original rows. -/
public theorem confirmed_prefix (key : Row → Key) (after : Key) (history confirmed : List Row)
    (ordered : history.Pairwise (fun left right => key left < key right))
    (initial : confirmed <+: pending key after history) :
    pending key after history = confirmed ++ pending key (advance key after confirmed) history := by
  cases last : confirmed.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    simp [empty, advance]
  | some row =>
    let rest := (pending key after history).drop confirmed.length
    have split : confirmed ++ rest = pending key after history := List.prefix_iff_eq_append.mp initial
    have joined : (confirmed ++ rest).Pairwise (fun left right => key left < key right) := by
      rw [split]
      exact ordered.filter _
    obtain ⟨orderedConfirmed, _, cross⟩ := List.pairwise_append.mp joined
    obtain ⟨previous, confirmedEq⟩ := List.getLast?_eq_some_iff.mp last
    have inConfirmed : row ∈ confirmed := by simp [confirmedEq]
    have afterRow : after < key row := of_decide_eq_true ((List.mem_filter.mp (initial.mem inConfirmed)).2)
    have noAccepted : confirmed.filter (fun r => decide (key row < key r)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rw [confirmedEq, List.mem_append, List.mem_singleton] at hr
      rcases hr with earlier | same
      · have sorted := confirmedEq ▸ orderedConfirmed
        have before := (List.pairwise_append.mp sorted).2.2 r earlier row (by simp)
        simp [not_lt_of_ge (le_of_lt before)]
      · simp [same]
    have keepRest : rest.filter (fun r => decide (key row < key r)) = rest :=
      List.filter_eq_self.mpr fun r hr => decide_eq_true (cross row inConfirmed r hr)
    have singleFilter : (pending key after history).filter (fun r => decide (key row < key r)) =
        pending key (key row) history := by
      simp only [pending, List.filter_filter]
      congr 1
      funext r
      by_cases newer : key row < key r
      · simp [newer, afterRow.trans newer]
      · simp [newer]
    have tail : pending key (key row) history = rest := by
      rw [← singleFilter, ← split, List.filter_append, noAccepted, keepRest, List.nil_append]
    simpa [advance, last, tail] using split.symm

/-- Submitting just a confirmed prefix of the page at a fixed cut preserves
the unconfirmed remainder at that cut and the exact next bounded page. -/
public theorem resume_at_cut (key : Row → Key) (after cut : Key) (limit nextLimit : Nat)
    (retained firstNewer nextNewer confirmed : List Row)
    (ordered : retained.Pairwise (fun left right => key left < key right))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (firstAbove : ∀ row ∈ firstNewer, cut < key row) (nextAbove : ∀ row ∈ nextNewer, cut < key row)
    (accepted : confirmed <+:
      (page key after limit (retained ++ firstNewer)).takeWhile (fun row => decide (key row ≤ cut))) :
    pending key after retained = confirmed ++ pending key (advance key after confirmed) retained ∧
      (page key (advance key after confirmed) nextLimit (retained ++ nextNewer)).takeWhile
        (fun row => decide (key row ≤ cut)) = ((pending key after retained).drop confirmed.length).take nextLimit := by
  rw [page_at_cut key after cut limit retained firstNewer below firstAbove] at accepted
  have initial := accepted.trans (List.take_prefix limit (pending key after retained))
  have split := confirmed_prefix key after retained confirmed ordered initial
  refine ⟨split, ?_⟩
  rw [page_at_cut key (advance key after confirmed) cut nextLimit retained nextNewer below nextAbove]
  rw [split, List.drop_append]
  simp [page]

/-- If every nonempty remainder eventually has some confirmed progress,
finitely many steps recover the entire original sequence of registrations.
Empty confirmation steps can represent cuts, backpressure, or read failures. -/
public theorem eventual_coverage {Row : Type*} (remaining confirmed : Nat → List Row)
    (step : ∀ n, remaining n = confirmed n ++ remaining (n + 1))
    (eventual : ∀ n, remaining n ≠ [] → ∃ later ≥ n, confirmed later ≠ []) :
    ∃ n, (List.range n).flatMap confirmed = remaining 0 := by
  classical
  have sizes (n : Nat) : (remaining n).length = (confirmed n).length + (remaining (n + 1)).length := by
    conv_lhs => rw [step n, List.length_append]
  have decreasing : Antitone (fun n => (remaining n).length) :=
    antitone_nat_of_succ_le fun n => by have h := sizes n; omega
  let occurs := fun size : Nat => ∃ n, (remaining n).length = size
  have existsSize : ∃ size, occurs size := ⟨(remaining 0).length, 0, rfl⟩
  obtain ⟨last, minLength⟩ := Nat.find_spec existsSize
  change (remaining last).length = Nat.find existsSize at minLength
  have drained : remaining last = [] := by
    by_contra notEmpty
    obtain ⟨later, time, accepted⟩ := eventual last notEmpty
    have progress := List.length_pos_iff.mpr accepted
    have laterLength : (remaining later).length ≤ (remaining last).length := decreasing time
    have stepLength := sizes later
    have minimum := Nat.find_min' existsSize (m := (remaining (later + 1)).length) ⟨later + 1, rfl⟩
    omega
  have history (n : Nat) : (List.range n).flatMap confirmed ++ remaining n = remaining 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.range_succ, List.flatMap_append, List.append_assoc, ← step n] using ih
  exact ⟨last, by simpa [drained] using history last⟩

/-- Advancing to the end of an offered page loses two still-unconfirmed
registrations from the current traversal when the first submission declines. -/
public theorem advance_after_refusal_skips :
    let history : List Nat := [2, 5]
    let offered := page id 0 2 history
    let confirmed := offered.takeWhile (fun _ => false)
    confirmed = [] ∧ page id (advance id 0 offered) 2 history = [] ∧
      page id (advance id 0 confirmed) 2 history = history := by decide

/-- An append-only history can grow by one after each successful page.
Refreshing the cut every time can then miss the end forever. -/
public theorem moving_cut_can_prevent_wraparound (time : Nat) :
    page id (time + 1) 1 (List.range' 1 (time + 2)) = [time + 2] ∧
      advance id (time + 1) [time + 2] < time + 3 := by
  have earlier : pending id (time + 1) (List.range' 1 (time + 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row listed accepted
    have bound := (List.mem_range'_1.mp listed).2
    have later : time + 1 < row := of_decide_eq_true accepted
    omega
  have appended : List.range' 1 (time + 2) = List.range' 1 (time + 1) ++ [time + 2] := by
    change List.range' 1 ((time + 1) + 1) = List.range' 1 (time + 1) ++ [(time + 1) + 1]
    rw [List.range'_concat, Nat.one_mul, Nat.add_comm 1 (time + 1)]
  have advances : time + 1 < time + 2 := by omega
  refine ⟨?_, by simp [advance]⟩
  have visible : pending id (time + 1) (List.range' 1 (time + 2)) = [time + 2] := by
    rw [appended, pending_append, earlier]
    simp [pending, advances]
  simp [page, visible]

end Hydra.Controller.JobsetRunRegistry.Recovery
