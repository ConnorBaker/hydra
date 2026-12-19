module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
import all HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
import HydraFoundationProof.WP
import all HydraCompletionSQLite.ResourceReserved
import all HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import Mathlib.Data.Finset.Card

namespace Hydra.Completion.ResourceReservedSQLite

open Controller.JobsetRunRegistry.Recovery
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

end

variable {K : Type} [LinearOrder K] {s : Scan K} {target : RecordedGrant}
  {possible : Finset K} {i start : Nat}

/-- A saved position parses as an in-range SQL tuple with a valid
inclusive bound. The marker can refer to a grant no longer held. -/
public def Scan.ValidMarker (s : Scan K) (i : Nat) : Prop :=
  markerFields (s.marker i) = some (s.anchor i, s.cut i) ∧
  ∃ key op, (∀ u, decodeAnchor (s.anchor i) u = .ok (key, op) u) ∧
    s.lo ≤ key.request ∧ key.request ≤ s.cut i ∧ s.cut i ≤ s.hi

omit [LinearOrder K] in
private theorem saved_round (valid : s.ValidMarker i)
    (pin : s.pin.domain = "hydra_resource_reserved")
    {u v : Token} {tail : Array RecordedGrant}
    (read : heldPage s.exe s.config.ledger (s.cut i) (some (s.anchor i))
      (s.config.realizationBatch.getD 8) s.lo (some s.pin) u = .ok tail v)
    (result : if tail.isEmpty then
       ∃ upper w t, s.lo ≤ upper ∧
         heldUpper s.exe s.config.ledger (some s.pin) s.hi v = .ok (some upper) w ∧
         heldPage s.exe s.config.ledger upper none (s.config.realizationBatch.getD 8) s.lo
           (some s.pin) w = .ok (s.rows i) t ∧
         s.next i = (s.rows i).back?.map (fun g => markerText g.anchor upper)
      else s.rows i = tail ∧ s.next i = tail.back?.map (fun g => markerText g.anchor (s.cut i))) :
    ∃ t, heldRound s.exe s.config.ledger s.hi (some (s.marker i))
      (s.config.realizationBatch.getD 8) s.lo (some s.pin) u = .ok (s.rows i, s.next i) t := by
  obtain ⟨fields, key, op, decoded, low, high, range⟩ := valid
  have lo := UInt64.le_trans low (UInt64.le_trans high range)
  have size := s.batch
  have limit : checkLimit (s.config.realizationBatch.getD 8) u = EST.Out.ok () u := by
    unfold checkLimit
    split
    · exact pure_apply () u
    · rename_i h; simp at h; omega
  have parsed : IO.ofExcept (Lean.Json.parse (s.marker i) >>= Lean.fromJson? : Except String Round) u =
      EST.Out.ok ⟨s.anchor i, s.cut i⟩ u := by
    unfold markerFields at fields
    cases eq : (Lean.Json.parse (s.marker i) >>= Lean.fromJson? : Except String Round) with
    | error _ => rw [eq] at fields; contradiction
    | ok r =>
      rw [eq] at fields
      change some (r.after, r.through) = _ at fields
      obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj fields)
      rw [← a, ← b]
      exact ofExcept_ok _ u
  unfold heldRound
  erw [EIO.bind_of_ok _ limit]
  simp only [lo, pin, tablePrefix, bne_self_eq_false, Option.any_some,
    Bool.false_eq_true, ↓reduceIte]
  unfold grantRound
  dsimp only
  erw [EIO.bind_of_ok _ parsed]
  erw [EIO.bind_of_ok _ (decoded u)]
  simp only [low, high, range, decide_true, Bool.and_self, ↓reduceIte]
  have suffix : (do
      let rs ← heldPage s.exe s.config.ledger (s.cut i) (some (s.anchor i))
        (s.config.realizationBatch.getD 8) s.lo (some s.pin)
      return (rs, rs.back?.map fun (g : RecordedGrant) => markerText g.anchor (s.cut i))) u =
      EST.Out.ok (tail, tail.back?.map fun g => markerText g.anchor (s.cut i)) v := by
    erw [EIO.bind_of_ok _ read]
    exact pure_apply _ v
  erw [EIO.bind_of_ok _ suffix]
  split at result
  · rename_i empty
    obtain ⟨upper, w, t, le, latest, fresh, next⟩ := result
    simp only [empty, ↓reduceIte]
    erw [EIO.bind_of_ok _ latest]
    have enough : ¬ upper < s.lo := fun h => Nat.not_lt_of_ge
      (UInt64.le_iff_toNat_le.mp le) (UInt64.lt_iff_toNat_lt.mp h)
    simp only [enough, ↓reduceIte]
    erw [EIO.bind_of_ok _ fresh]
    exact ⟨t, by rw [next]; exact pure_apply _ t⟩
  · rename_i full
    simp only [full, Bool.false_eq_true, ↓reduceIte]
    exact ⟨v, by rw [result.1, result.2]; exact pure_apply _ v⟩

/-- One supplied roster, interpreted as the charged grants in the request
range. The query applies the inclusive request cut before taking the
exclusive keyset page. The target can be above the old cut. -/
public def Scan.Slice (s : Scan K) (target : RecordedGrant) (possible : Finset K)
    (cut : UInt64) (cursor : K) (visible : List K) (rows : Array RecordedGrant) : Prop :=
  ∃ roster : List RecordedGrant,
    target ∈ roster ∧
    (∀ g ∈ roster, s.key g.anchor ∈ possible) ∧
    roster.Pairwise (fun a b => s.key a.anchor < s.key b.anchor) ∧
    let eligible := roster.filter fun g => decide (g.call.key.request ≤ cut)
    visible = eligible.map (fun g => s.key g.anchor) ∧
    rows.toList = page (fun g => s.key g.anchor) cursor (s.config.realizationBatch.getD 8) eligible

private theorem Scan.Slice.project {cut : UInt64} {cursor : K} {visible : List K}
    {rows : Array RecordedGrant} (h : s.Slice target possible cut cursor visible rows) :
    (∀ k ∈ visible, k ∈ possible) ∧ visible.Pairwise (· < ·) ∧
    rows.toList.map (fun g => s.key g.anchor) =
      page id cursor (s.config.realizationBatch.getD 8) visible ∧
    (target.call.key.request.toNat ≤ cut.toNat → s.key target.anchor ∈ visible) := by
  obtain ⟨roster, held, bounded, sorted, rfl, result⟩ := h
  refine ⟨?_, List.pairwise_map.mpr (sorted.filter _), ?_, ?_⟩
  · intro k mem
    obtain ⟨g, listed, rfl⟩ := List.mem_map.mp mem
    exact bounded g (List.mem_filter.mp listed).1
  · rw [result]
    simp only [page, pending, List.map_take, List.filter_map]
    rfl
  · exact fun le => List.mem_map.mpr
      ⟨target, List.mem_filter.mpr ⟨held, decide_eq_true (UInt64.le_iff_toNat_le.mpr le)⟩, rfl⟩

/-- Successful individual database calls in execution order. A nonempty
suffix keeps its bound. On wrap the maximum and the new first page can
come from different snapshots, each still containing the target. -/
public def Scan.Queries (s : Scan K) (target : RecordedGrant) (possible : Finset K) (i : Nat) : Prop :=
  let size := s.config.realizationBatch.getD 8
  let db := s.config.ledger
  ∃ u v tail,
    heldPage s.exe db (s.cut i) (some (s.anchor i)) size s.lo (some s.pin) u = .ok tail v ∧
    s.Slice target possible (s.cut i) (s.key (s.anchor i)) (s.suffix i) tail ∧
    if tail.isEmpty then
      ∃ upper w t,
        heldUpper s.exe db (some s.pin) s.hi v = .ok (some upper) w ∧
        target.call.key.request.toNat ∈ s.requests i ∧ IsGreatest (s.requests i) upper.toNat ∧
        heldPage s.exe db upper none size s.lo (some s.pin) w = .ok (s.rows i) t ∧
        s.Slice target possible upper s.bottom (s.fresh i) (s.rows i) ∧
        s.next i = (s.rows i).back?.map (fun g => markerText g.anchor upper)
    else
      s.fresh i = [] ∧ s.rows i = tail ∧
      s.next i = tail.back?.map (fun g => markerText g.anchor (s.cut i))

/-- A finite run of retained cursor updates. The application must
supply the SQL ordering on canonical rows and truthful snapshots.
Stop after the first target page and its saved marker. -/
public def Scan.Window (s : Scan K) (target : RecordedGrant) (start : Nat)
    (possible : Finset K) : Prop :=
  s.pin.domain = "hydra_resource_reserved" ∧
  s.bottom < s.key target.anchor ∧
  s.lo ≤ target.call.key.request ∧ target.call.key.request ≤ s.hi ∧
  (∀ g : RecordedGrant, s.key g.anchor = s.key target.anchor →
    g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  (∀ g : RecordedGrant, ∀ r, markerFields (markerText g.anchor r) = some (g.anchor, r)) ∧
  ∀ n ≤ s.delay target start possible,
    (∀ j < n, s.key target.anchor ∉ (s.rows (start+j)).toList.map (fun g => s.key g.anchor)) →
    s.ValidMarker (start+n) ∧ s.ValidMarker (start+n+1) ∧
    s.Queries target possible (start+n) ∧ s.next (start+n) = some (s.marker (start+n+1))

/-- Ordered query snapshots and the retained bytes imply the installed
bounded scan premise. No composite round result is assumed. -/
public theorem Scan.Window.wins (window : s.Window target start possible) :
    s.Wins target start possible := by
  obtain ⟨pin, low, fromLo, _, separate, codec, calls⟩ := window
  have member : s.key target.anchor ∈ possible := by
    obtain ⟨_, _, _, _, ⟨_, held, bounded, _⟩, _⟩ := (calls 0 (Nat.zero_le _) (by simp)).2.2.1
    exact bounded _ held
  refine ⟨low, fromLo, member, separate, ?_⟩
  intro n le prior
  obtain ⟨here, later, ⟨u, v, tail, read, first, result⟩, saved⟩ := calls n le prior
  obtain ⟨bounded, ordered, mapped, includes⟩ := first.project
  have next := later.1
  have transfer : ∀ g : RecordedGrant, ∀ r, s.next (start+n) = some (markerText g.anchor r) →
      s.anchor (start+n+1) = g.anchor ∧ s.cut (start+n+1) = r := by
    intro g r eq
    have same := Option.some.inj (saved.symm.trans eq)
    rw [same, codec] at next
    exact Prod.mk.inj (Option.some.inj next.symm)
  have served := saved_round here pin read
  have round := served (by
    split at result
    · rename_i empty
      rw [ite_eq_left empty]
      obtain ⟨upper, w, t, last, live, maximum, fresh, _, marker⟩ := result
      exact ⟨upper, w, t, UInt64.le_trans fromLo (UInt64.le_iff_toNat_le.mpr (maximum.2 live)),
        last, fresh, marker⟩
    · rename_i full
      rw [ite_eq_right full]
      exact result.2)
  obtain ⟨t, round⟩ := round
  refine ⟨?_, ordered, ?_, here.1, transfer, u, t, round, ?_, ?_⟩
  · intro k mem
    rcases List.mem_append.mp mem with a | b
    · exact bounded k a
    split at result
    · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result
      exact second.project.1 k b
    · rw [result.1] at b; contradiction
  · split at result
    · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result
      exact second.project.2.1
    · rw [result.1]; exact .nil
  · intro rs v' eq
    obtain ⟨rfl, _⟩ := EST.Out.ok.inj (read.symm.trans eq)
    exact ⟨mapped, fun le _ => includes le⟩
  · intro v' q w' empty last
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (read.symm.trans empty)
    simp only [Array.isEmpty_empty, ↓reduceIte] at result
    obtain ⟨upper, w, _, maximum, live, greatest, _, second, _⟩ := result
    obtain ⟨rfl, _⟩ := EST.Out.ok.inj (last.symm.trans maximum)
    exact ⟨upper, rfl, live, greatest, fun _ => ⟨second.project.2.2.1, second.project.2.2.2 (greatest.2 live)⟩⟩

/-- A finite cursor budget suffices for an exact charged receipt. The
headroom includes the successful update for the target page itself. -/
public theorem Scan.Window.visit (window : s.Window target start possible)
    (auth : s.Authentic target) (revision : Nat)
    (space : revision + s.delay target start possible + 1 < 2^63) :
    ∃ d ≤ s.delay target start possible, d ≤ 2 * possible.card ∧
      revision + d + 1 < 2^63 ∧
      s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      s.next (start+d) = some (s.marker (start+d+1)) := by
  obtain ⟨d, le, read, mem, prior⟩ := window.wins.first_row auth
  obtain ⟨_, _, _, _, _, _, saves⟩ := window
  refine ⟨d, le, ?_, by omega, read, mem, (saves d le prior).2.2.2⟩
  have left := possible.card_filter_le (s.key (s.anchor start) < ·)
  have right := possible.card_filter_le (· < s.key target.anchor)
  unfold Scan.delay at le
  omega

/-- With a batch of one, lifting the inclusive cut before each suffix
query follows each new arrival. Holding it fixed empties the suffix,
so the wrap can return the older request even at the new maximum.
These are request numbers in range, with one anchor per request. -/
public theorem moving_upper (n : Nat) (within : n+4 < 2^64) :
    let roster := [2, n+3, n+4]
    let through := fun m => roster.filter (fun r => decide (r ≤ m))
    roster.Pairwise (· < ·) ∧
    (∀ r ∈ roster, r < 2^64) ∧
    page id (n+3) 1 (through (n+3)) = [] ∧
    page id 0 1 (through (n+4)) = [2] ∧
    page id (n+3) 1 (through (n+4)) = [n+4] := by
  simp [page, pending, show 2 ≤ n+3 by omega, show 2 ≤ n+4 by omega,
    show ¬ n+3 < 2 by omega, show n+3 ≤ n+4 by omega, show ¬ n+4 ≤ n+3 by omega]
  omega

end Hydra.Completion.ResourceReservedSQLite
