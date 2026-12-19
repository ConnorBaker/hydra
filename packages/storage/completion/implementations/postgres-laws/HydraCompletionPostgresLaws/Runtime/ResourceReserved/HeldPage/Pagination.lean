module

public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP

namespace Hydra.Completion.ResourceReservedPostgres.HeldPage

open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A returned page retains the exact ordered calls and assignments and
the same window. Even an empty page requires a matching ledger and pool. -/
public theorem checked_ok {w : Window} {after : Option Position} {limit : Nat}
    {id : String} {binding : ByteArray} {observed rows : List Row} {next : Option Cursor}
    (ok : checked w after limit id binding observed = .ok (rows, next)) :
    id = w.history ∧ binding = w.binding ∧ rows = observed ∧ rows.length ≤ limit ∧
      (∀ r ∈ rows, w.contains after r ∧ r.exact w) ∧
      rows.IsChain (fun a b => a.position.before b.position = true) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  unfold checked at ok
  split at ok
  · rename_i pass
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at pass
    cases ok
    exact ⟨pass.1.1.1.1, pass.1.1.1.2, rfl, pass.1.1.2, pass.1.2, pass.2, rfl⟩
  · cases ok

/-- Every successful query uses a bounded page and the original range,
pool and history retained in any supplied cursor. -/
public theorem query_scope {tx : Postgres.Transaction} {w : Window} {cursor : Option Cursor}
    {limit : Nat} {s t : Token} {reply : Observation}
    (ok : query tx w cursor limit s = .ok reply t) :
    0 < limit ∧ limit ≤ 1024 ∧ w.minimum ≤ w.maximum ∧
      ∀ c ∈ cursor, c.window = w ∧ w.minimum ≤ c.position.key.request ∧
        c.position.key.request ≤ w.maximum := by
  unfold query at ok
  split at ok
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    refine ⟨valid.1.1.1.2, valid.1.1.2, valid.1.2, ?_⟩
    intro c mem
    obtain rfl : cursor = some c := mem
    exact of_decide_eq_true valid.2
  · exfalso
    set_option experimental.vcgen true in
    apply Triple.of_ok ok; vcgen

/-- Connect a live read to the single checked reader invocation. -/
public theorem read_ok {tx : Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode}
    {after : Option Cursor} {n : Nat} {s t : Token} {rows : List Row} {next : Option Cursor}
    (ok : read tx pin pool limits lo hi after n mode s = .ok (rows, next) t) :
    let w := window pin pool limits lo hi mode
    query tx w after n s = .ok ⟨w.history, w.binding, rows⟩ t ∧
      rows.length ≤ n ∧ (∀ r ∈ rows, w.contains (after.map Cursor.position) r ∧ r.exact w) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  let w := window pin pool limits lo hi mode
  unfold read at ok
  split at ok
  · have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
        (h : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      set_option experimental.vcgen true in
      apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    have hobs : ∃ obs, query tx w after n s = .ok obs t ∧
        checked w (after.map Cursor.position) n obs.history obs.binding obs.rows = .ok (rows, next) := by
      obtain ⟨obs, u, hq, hchk⟩ := step ok
      cases hc : checked w (after.map Cursor.position) n obs.history obs.binding obs.rows with
      | error e =>
        rw [hc] at hchk
        exfalso; set_option experimental.vcgen true in apply Triple.of_ok hchk; vcgen; simp_all
      | ok res =>
        rw [hc] at hchk
        have heq : res = (rows, next) ∧ u = t := by
          set_option experimental.vcgen true in
          apply Triple.of_ok hchk; vcgen <;> simp_all
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨obs, hq, hc⟩
    obtain ⟨⟨id, bytes, actual⟩, hr, result⟩ := hobs
    obtain ⟨rfl, rfl, same, size, exact, _, cursor⟩ := checked_ok result
    dsimp only at same
    rw [← same] at hr
    exact ⟨hr, size, exact, cursor⟩
  · exfalso
    set_option experimental.vcgen true in
    apply Triple.of_ok ok; vcgen

/-- The canonical order of all physical grant rows in one snapshot. -/
public def Ordered (rows : List Row) : Prop :=
  rows.Pairwise fun a b => a.position.before b.position ∧ ¬ b.position.before a.position

/-- Select charged comparisons in the inclusive request interval. The
membership test is independent of the current logical winner. -/
public def inventory (w : Window) (held : Row → Bool) (grants : List Row) : List Row :=
  grants.filter fun r => held r && w.contains none r

public theorem mem_inventory {w : Window} {held : Row → Bool} {grants : List Row} {r : Row} :
    r ∈ inventory w held grants ↔
      r ∈ grants ∧ held r ∧ w.minimum ≤ r.call.key.request ∧ r.call.key.request ≤ w.maximum := by
  simp [inventory, Window.contains]

/-- Pagination on a single ordered inventory neither skips nor duplicates a
grant. The provider must show its statement returns the indicated prefix.
A later statement may see a different inventory after release or admission. -/
public theorem continuation {w : Window} {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants) (n m : Nat) {r : Row}
    (last : ((inventory w held grants).take n).getLast? = some r) :
    let items := inventory w held grants
    items.take n ++ ((items.filter fun b => r.position.before b.position).take m) =
      items.take (n + m) := by
  let items := inventory w held grants
  have all : Ordered items := List.Pairwise.filter _ ordered
  obtain ⟨pre, split⟩ := List.getLast?_eq_some_iff.mp last
  have eq : pre ++ [r] ++ items.drop n = items := by rw [← split]; exact List.take_append_drop n _
  have sorted := all
  unfold Ordered at sorted
  rw [← eq] at sorted
  obtain ⟨front, _, cross⟩ := List.pairwise_append.mp sorted
  have earlier := (List.pairwise_append.mp front).2.2
  have suffix : (items.filter fun b => r.position.before b.position) = items.drop n := by
    conv => lhs; rw [← eq]
    rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append, List.filter_eq_self.mpr]
    · exact fun b mem => (cross r (by simp) b mem).1
    · intro a mem
      rcases List.mem_append.mp mem with h | h
      · exact (earlier a h r (by simp)).2
      · obtain rfl := List.mem_singleton.mp h
        simp [Position.before, Std.lt_irrefl]
  change items.take n ++ _ = items.take (n + m)
  rw [List.take_add, suffix]

/-- The SQL correspondence obligation for this call. The snapshot supplies
the original successful comparisons and the physical holds in this history.
The SQL projection must preserve their association and ordered prefix. -/
public def Reflects (tx : Postgres.Transaction) (w : Window) (after : Option Cursor) (n : Nat)
    (s t : Token) (held : Row → Bool) (grants : List Row) : Prop :=
  ∀ observed, query tx w after n s = .ok observed t →
    observed.rows = ((inventory w held grants).filter fun r =>
      after.all (fun c => c.position.before r.position)).take n

/-- Two successful reads over the same ordered inventory return its
combined prefix. Changing holds can invalidate a common snapshot.
Independent statement snapshots alone do not imply both prefix equations. -/
public theorem pages {tx : Postgres.Transaction} {pin : LedgerLineage} {pool : String}
    {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode} {n m : Nat} {s t u v : Token}
    {rows rest : List Row} {cursor : Cursor} {next : Option Cursor}
    {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants)
    (first : read tx pin pool limits lo hi none n mode s = .ok (rows, some cursor) t)
    (second : read tx pin pool limits lo hi (some cursor) m mode u = .ok (rest, next) v)
    (prefix₁ : Reflects tx (window pin pool limits lo hi mode) none n s t held grants)
    (prefix₂ : Reflects tx (window pin pool limits lo hi mode) (some cursor) m u v held grants) :
    rows ++ rest = (inventory (window pin pool limits lo hi mode) held grants).take (n + m) := by
  obtain ⟨observed, _, _, saved⟩ := read_ok first
  have left := prefix₁ _ observed
  have right := prefix₂ _ (read_ok second).1
  simp only [Option.all_none, List.filter_true] at left
  obtain ⟨last, lastEq, rfl⟩ := Option.map_eq_some_iff.mp saved.symm
  rw [left] at lastEq ⊢
  simp only [Option.all_some] at right
  rw [right]
  exact continuation ordered n m lastEq

end Hydra.Completion.ResourceReservedPostgres.HeldPage
