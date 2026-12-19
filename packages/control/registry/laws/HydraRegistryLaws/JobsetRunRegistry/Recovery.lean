module

public import Mathlib.Order.Monotone.Basic
import HydraSemantics.KeysetScan

/-! The observation of a scoped registration history is a list ordered by
strictly increasing invocation keys. A traversal fixes a cut in that history.
It records confirmed submissions in order, leaving the other registrations
available from the retained cursor. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

open Hydra.Semantics

variable {Row Key : Type*} [LinearOrder Key]

/-- The retained registrations strictly after a cursor. -/
public def pending (key : Row → Key) (after : Key) (history : List Row) : List Row :=
  history.filter fun row => decide (after < key row)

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
      page key after limit retained :=
  KeysetScan.page_at_cut key after cut limit retained newer below above

/-- With a positive page limit, an empty page at the cut means that the
original inventory has no remaining registration after this cursor. -/
public theorem page_at_cut_empty_iff (key : Row → Key) (after cut : Key) (limit : Nat)
    (retained newer : List Row) (positive : 0 < limit)
    (below : ∀ row ∈ retained, key row ≤ cut) (above : ∀ row ∈ newer, cut < key row) :
    (page key after limit (retained ++ newer)).takeWhile (fun row => decide (key row ≤ cut)) = [] ↔
      pending key after retained = [] :=
  KeysetScan.page_at_cut_empty_iff key after cut limit retained newer positive below above

/-- A confirmed prefix and the inventory seen at the advanced cursor
partition the original pending inventory, in order and with the original rows. -/
public theorem confirmed_prefix (key : Row → Key) (after : Key) (history confirmed : List Row)
    (ordered : history.Pairwise (fun left right => key left < key right))
    (initial : confirmed <+: pending key after history) :
    pending key after history = confirmed ++ pending key (advance key after confirmed) history :=
  KeysetScan.confirmed_prefix key after history confirmed ordered initial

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
        (fun row => decide (key row ≤ cut)) = ((pending key after retained).drop confirmed.length).take nextLimit :=
  KeysetScan.resume_at_cut key after cut limit nextLimit retained firstNewer nextNewer confirmed
    ordered below firstAbove nextAbove accepted

/-- If every nonempty remainder eventually has some confirmed progress,
finitely many steps recover the entire original sequence of registrations.
Empty confirmation steps can represent cuts, backpressure, or read failures. -/
public theorem eventual_coverage {Row : Type*} (remaining confirmed : Nat → List Row)
    (step : ∀ n, remaining n = confirmed n ++ remaining (n + 1))
    (eventual : ∀ n, remaining n ≠ [] → ∃ later ≥ n, confirmed later ≠ []) :
    ∃ n, (List.range n).flatMap confirmed = remaining 0 :=
  KeysetScan.eventual_coverage remaining confirmed step eventual

/-- Original rows in global order of winning comparisons before slot `n`.
Idle slots and losses have no winner. Count committed comparisons even
when their replies were lost. -/
public def winsBefore (win : Nat → Option Row) (n : Nat) : List Row :=
  (List.range n).flatMap fun i => (win i).toList

/-- One traversal of an immutable registration cut. Slots order all
comparisons on this cursor, with idle slots after completion. A winner
attests a visit to the least remaining row even when the visit failed.
If each nonempty remainder eventually sees another win, the winners
recover the original suffix. The attempt at zero-based rank `k` has
exactly `k` prior wins, with no bound on losses or elapsed time. -/
public theorem attempted_at_cut (key : Row → Key) (cut : Key) (retained : List Row)
    (newer : Nat → List Row) (cursor : Nat → Key) (win : Nat → Option Row)
    (attempted : Nat → Row → Prop)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ n, ∀ row ∈ newer n, cut < key row)
    (visit : ∀ n row, win n = some row → attempted n row ∧ key row ≤ cut ∧
      row ∈ page key (cursor n) 1 (retained ++ newer n))
    (step : ∀ n, cursor (n + 1) = advance key (cursor n) (win n).toList)
    (eventual : ∀ n, pending key (cursor n) retained ≠ [] → ∃ i ≥ n, win i ≠ none) :
    ∃ n, winsBefore win n = pending key (cursor 0) retained ∧
      ∀ k row, (pending key (cursor 0) retained)[k]? = some row →
        ∃ i < n, (winsBefore win i).length = k ∧ win i = some row ∧ attempted i row :=
  KeysetScan.attempted_at_cut key cut retained newer cursor win attempted ordered below above
    visit step eventual

/-- A retained row whose key matches an independent lower bound on
all eligible keys is the exact width-one page. Later appends cannot
change this conclusion. No assumption about consecutive keys is needed. -/
public theorem page_of_least (key : Row → Key) (after least : Key) (retained newer : List Row)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (row : Row) (member : row ∈ retained) (ahead : after < key row)
    (same : key row = least) (minimum : ∀ r ∈ retained, after < key r → least ≤ key r) :
    page key after 1 (retained ++ newer) = [row] :=
  KeysetScan.page_of_least key after least retained newer ordered row member ahead same minimum

/-- Rank attempts using the selected row and a faithful minimum instead
of assuming a complete page. Count comparisons in authority order, including
committed updates whose replies never reached the caller. -/
public theorem attempted_of_least (key : Row → Key) (cut : Key) (retained : List Row)
    (newer : Nat → List Row) (cursor : Nat → Key) (win : Nat → Option Row)
    (attempted : Nat → Row → Prop)
    (ordered : retained.Pairwise (fun a b => key a < key b))
    (below : ∀ row ∈ retained, key row ≤ cut)
    (above : ∀ n, ∀ row ∈ newer n, cut < key row)
    (visit : ∀ n row, win n = some row → attempted n row ∧
      row ∈ retained ++ newer n ∧ cursor n < key row ∧ key row ≤ cut ∧
      ∀ r ∈ retained, cursor n < key r → key row ≤ key r)
    (step : ∀ n, cursor (n + 1) = advance key (cursor n) (win n).toList)
    (eventual : ∀ n, pending key (cursor n) retained ≠ [] → ∃ i ≥ n, win i ≠ none) :
    ∃ n, winsBefore win n = pending key (cursor 0) retained ∧
      ∀ k row, (pending key (cursor 0) retained)[k]? = some row →
        ∃ i < n, (winsBefore win i).length = k ∧ win i = some row ∧ attempted i row :=
  KeysetScan.attempted_of_least key cut retained newer cursor win attempted ordered below above
    visit step eventual

/-- Both endpoints and the width can be valid while an earlier invocation
is omitted. A point lookup of the later row cannot repair this gap. -/
public theorem skipped_least :
    let history := [7, 42]
    let observed := [42]
    observed.length = 1 ∧ (∀ k ∈ observed, k ∈ history ∧ 0 < k ∧ k ≤ 42) ∧
      observed ≠ page id 0 1 history ∧ pending id (advance id 0 observed) history = [] :=
  KeysetScan.skipped_least

/-- Advancing to the end of an offered page loses two still-unconfirmed
registrations from the current traversal when the first submission declines. -/
public theorem advance_after_refusal_skips :
    let history : List Nat := [2, 5]
    let offered := page id 0 2 history
    let confirmed := offered.takeWhile (fun _ => false)
    confirmed = [] ∧ page id (advance id 0 offered) 2 history = [] ∧
      page id (advance id 0 confirmed) 2 history = history :=
  KeysetScan.advance_after_refusal_skips

/-- An append-only history can grow by one after each successful page.
Refreshing the cut every time can then miss the end forever. -/
public theorem moving_cut_can_prevent_wraparound (time : Nat) :
    page id (time + 1) 1 (List.range' 1 (time + 2)) = [time + 2] ∧
      advance id (time + 1) [time + 2] < time + 3 :=
  KeysetScan.moving_cut_can_prevent_wraparound time

end Hydra.Controller.JobsetRunRegistry.Recovery
