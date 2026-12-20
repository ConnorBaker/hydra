module

public import HydraCompletionSQLite.ResourceReserved
public import HydraSemantics.KeysetScan
import all HydraCompletionSQLite.ResourceReserved
import HydraSqlApi.Identifier
public import HydraFoundationProof.WP
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Finset.Image

/-! Revisit a held grant from a saved cursor. Successful reads are indexed
by consecutive winning revisions of the same scan. The SQL observations,
tuple order and transfer of the winning marker remain adapter premises.
The result only needs the finite interval up to the first hit. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Semantics.KeysetScan
open Hydra.WP Std.WP

/-- The held scan's separate observation of the highest charged request. -/
public def heldUpper (exe db : System.FilePath) (pin : Option LedgerLineage) (hi : UInt64) :=
  lastRequest (inventoryQuery exe db pin) "slot_held = 1" hi

/-- Read the last tuple and inclusive request bound in a saved marker. -/
public def markerFields (encoded : String) : Option (String × UInt64) :=
  ((Lean.Json.parse encoded >>= Lean.fromJson? : Except String Round).toOption.map
    fun r => (r.after, r.through))

/-- The saved anchor and bound are written as one marker. -/
public def markerText (anchor : String) (through : UInt64) :=
  (Lean.toJson (⟨anchor, through⟩ : Round)).compress

variable {exe db : System.FilePath} {pin : Option LedgerLineage} {lo hi : UInt64}

private theorem anchor_token {s t : World} {a : String} {key : Key × UInt64}
    (ok : decodeAnchor a s = .ok key t) : s = t := by
  have step {x : String} {v : UInt64} {b c : World} (h : Hydra.Sql.decodeUInt64 x b = .ok v c) : b = c := by
    obtain ⟨_, eq⟩ := Hydra.Sql.decodeUInt64_eq_ofExcept x; rw [eq] at h; exact (IO.ofExcept_ok h).2
  unfold decodeAnchor at ok; generalize a.splitOn ":" = xs at ok
  match xs with
  | [_, _, _] =>
    dsimp only at ok
    obtain ⟨_, _, a, ok⟩ := EIO.bind_ok ok; obtain ⟨_, _, b, ok⟩ := EIO.bind_ok ok
    obtain ⟨_, _, c, ok⟩ := EIO.bind_ok ok
    exact (step a).trans ((step b).trans ((step c).trans (EIO.pure_ok ok).2))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact (EIO.throw_ok_absurd (by exact ok)).elim

/-- With a request still held in range at each upper-bound observation,
a successful call first tries the retained suffix. An empty suffix causes a
separate upper-bound read and a fresh page. Both paths return the last
anchor paired with the bound actually used, or no marker on an empty page. -/
public theorem held_step {after anchor : String} {cut : UInt64} {limit : Nat}
    {s t : World} {rows : Array HeldGrant} {next : Option String}
    (upper : ∀ v q w, heldPage exe db cut (some anchor) limit lo pin s = .ok #[] v →
      heldUpper exe db pin hi v = .ok q w →
      ∃ r, q = some r ∧ lo ≤ r)
    (fields : markerFields after = some (anchor, cut))
    (ok : heldRound exe db hi (some after) limit lo pin s = .ok (rows, next) t) :
    ∃ v suffix through,
      heldPage exe db cut (some anchor) limit lo pin s = .ok suffix v ∧
      next = rows.back?.map (fun last => markerText last.anchor through) ∧
      ((suffix ≠ #[] ∧ rows = suffix ∧ through = cut ∧ v = t) ∨
       (suffix = #[] ∧ ∃ w, heldUpper exe db pin hi v = .ok (some through) w ∧
         lo ≤ through ∧ heldPage exe db through none limit lo pin w = .ok rows t)) := by
  apply Triple.of_ok ok
  unfold heldRound checkLimit grantRound heldUpper markerText
  set_option experimental.vcgen true in
  vcgen <;> subst_vars <;>
    (cases ‹(_, _) = (_, next)›
     simp only [markerFields, ‹_ = Except.ok _›, Except.toOption, Option.map_some,
       Option.some.injEq, Prod.mk.injEq] at fields
     obtain ⟨rfl, rfl⟩ := fields
     obtain rfl := anchor_token ‹_›)
  · cases Array.isEmpty_iff.mp ‹_›
    obtain ⟨through, eq, ge⟩ := upper _ _ _ ‹_› ‹_›
    cases eq
    exact (Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp ge) (UInt64.lt_iff_toNat_lt.mp ‹_›)).elim
  · exact ⟨_, _, _, ‹_›, rfl, .inr ⟨Array.isEmpty_iff.mp ‹_›, _, ‹_›, UInt64.le_iff_toNat_le.mpr
      (Nat.le_of_not_lt fun h => ‹¬_ < lo› (UInt64.lt_iff_toNat_lt.mpr h)), ‹_›⟩⟩
  · cases Array.isEmpty_iff.mp ‹_›
    obtain ⟨through, eq, _⟩ := upper _ _ _ ‹_› ‹_›
    exact (‹∀ t, _ = some t → False› through eq).elim
  · exact ⟨_, _, _, ‹_›, rfl, .inl ⟨mt Array.isEmpty_iff.mpr ‹_›, rfl, rfl, rfl⟩⟩

variable {K : Type} [LinearOrder K]

/-- Every ordering of the stored anchor tuples has a finite covering set.
A smaller bound can use the actual candidate keys for the observed interval. -/
public theorem finite_anchors (key : String → K) :
    ∃ possible : Finset K, ∀ g : RecordedGrant, key g.anchor ∈ possible := by
  let : Fintype UInt64 := Fintype.ofInjective UInt64.toFin
    (Function.LeftInverse.injective UInt64.ofFin_toFin)
  exact ⟨Finset.univ.image fun p : UInt64 × UInt64 × UInt64 => key s!"{p.1}:{p.2.1}:{p.2.2}",
    fun g => Finset.mem_image.mpr ⟨(g.call.key.request, g.call.key.generation, g.call.operation),
      Finset.mem_univ _, rfl⟩⟩

/-- A positive page limit and marker comparison lift the held scan to
the revisit bound. The order key must implement the ledger's tuple order.
Supply exact SQL observations only until the first hit. The upper-bound
snapshot and the fresh page have independent visibility obligations. -/
public theorem held_progress
    (key : String → K) (bottom : K) (target : RecordedGrant) (possible : Finset K)
    (limit : Nat → Nat) (marker anchor : Nat → String) (cut : Nat → UInt64)
    (suffix fresh : Nat → List K) (requests : Nat → Set Nat)
    (rows : Nat → Array RecordedGrant) (next : Nat → Option String)
    (low : bottom < key target.anchor) (fromLo : lo ≤ target.call.key.request)
    (inRange : key target.anchor ∈ possible)
    (distinguish : ∀ g : RecordedGrant, key g.anchor = key target.anchor →
      g.call.key = target.call.key ∧ g.call.operation = target.call.operation) :
    let hit := key target.anchor
    let request := target.call.key.request.toNat
    let out := fun n => (rows n).toList.map (fun r => key r.anchor)
    let bound := (possible.filter (key (anchor 0) < ·)).card + (possible.filter (· < hit)).card
    (∀ n ≤ bound, (∀ i < n, hit ∉ out i) →
      0 < limit n ∧
      (∀ k ∈ suffix n ++ fresh n, k ∈ possible) ∧
      (suffix n).Pairwise (· < ·) ∧ (fresh n).Pairwise (· < ·) ∧
      markerFields (marker n) = some (anchor n, cut n) ∧
      (∀ g : RecordedGrant, ∀ through, next n = some (markerText g.anchor through) →
        anchor (n + 1) = g.anchor ∧ cut (n + 1) = through) ∧
      ∃ s t, heldRound exe db hi (some (marker n)) (limit n) lo pin s = .ok (rows n, next n) t ∧
      (∀ rs v, heldPage exe db (cut n) (some (anchor n)) (limit n) lo pin s = .ok rs v →
        rs.toList.map (fun r => key r.anchor) = page id (key (anchor n)) (limit n) (suffix n) ∧
        (request ≤ (cut n).toNat → key (anchor n) < hit → hit ∈ suffix n)) ∧
      (∀ v q w, heldPage exe db (cut n) (some (anchor n)) (limit n) lo pin s = .ok #[] v →
        heldUpper exe db pin hi v = .ok q w →
        ∃ r, q = some r ∧ request ∈ requests n ∧ IsGreatest (requests n) r.toNat ∧
          (heldPage exe db r none (limit n) lo pin w = .ok (rows n) t →
            out n = page id bottom (limit n) (fresh n) ∧ hit ∈ fresh n))) →
    ∃ i ≤ bound, ∃ g ∈ rows i,
      g.call.key = target.call.key ∧ g.call.operation = target.call.operation := by
  intro hit request out bound calls
  by_contra missing
  have absent (i : Nat) (h : i ≤ bound) : hit ∉ out i := by
    intro mem
    obtain ⟨g, listed, eq⟩ := List.mem_map.mp mem
    exact missing ⟨i, h, g, Array.mem_toList_iff.mp listed, distinguish g eq⟩
  have supplied (n : Nat) (h : n ≤ bound) :=
    calls n h (fun i hi => absent i (hi.le.trans h))
  -- Pad beyond the finite budget. No extra database operations are postulated.
  let pos (n : Nat) := if n ≤ bound + 1 then key (anchor n) else hit
  let eligible (n : Nat) := request ≤ (cut n).toNat ∨ bound + 1 < n
  let old (n : Nat) := if n ≤ bound then suffix n else [hit]
  let newRows (n : Nat) := if n ≤ bound then fresh n else [hit]
  let result (n : Nat) := if n ≤ bound then out n else [hit]
  let size (n : Nat) := if n ≤ bound then limit n else 1
  have casesAt (n : Nat) :
      (result n ≠ [] → pos (n + 1) = advance id (pos n) (result n)) ∧
      (eligible n → pos n < hit → hit ∈ old n) ∧
      (let p := page id (pos n) (size n) (old n)
       (result n = p ∧ p ≠ [] ∧ (eligible n → eligible (n + 1))) ∨
       (p = [] ∧ eligible (n + 1) ∧ hit ∈ newRows n ∧ result n = page id bottom (size n) (newRows n))) := by
    by_cases h : n ≤ bound
    · obtain ⟨positive, _, _, _, fields, saved, s, t, call, prior, restart⟩ := supplied n h
      obtain ⟨v, rs, through, read, stored, branch⟩ := held_step (fun v q w empty observed => by
        obtain ⟨r, rfl, mem, greatest, _⟩ := restart v q w empty observed
        exact ⟨r, rfl, UInt64.le_iff_toNat_le.mpr
          ((UInt64.le_iff_toNat_le.mp fromLo).trans (greatest.2 mem))⟩) fields call
      obtain ⟨exactRows, held⟩ := prior rs v read
      have moves (someRows : out n ≠ []) :
          key (anchor (n + 1)) = advance id (key (anchor n)) (out n) ∧ cut (n + 1) = through := by
        obtain ⟨last, back⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp someRows)
        simp only [out, List.getLast?_map, Array.getLast?_toList] at back
        obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp back
        obtain ⟨same, high⟩ := saved g through (by rw [stored, found]; rfl)
        exact ⟨by simp [advance, out, Array.getLast?_toList, found, same], high⟩
      simp only [result, size, pos, eligible, old, newRows, h, show n ≤ bound + 1 by omega,
        show n + 1 ≤ bound + 1 by omega, show ¬bound + 1 < n by omega,
        show ¬bound + 1 < n + 1 by omega, or_false, ↓reduceIte]
      refine ⟨fun hn => (moves hn).1, held, ?_⟩
      rcases branch with ⟨nonzero, same, rfl, _⟩ | ⟨rfl, w, observed, _, got⟩
      · subst rs
        have someRows : out n ≠ [] := by simpa [out] using nonzero
        exact .inl ⟨exactRows, exactRows ▸ someRows, by rw [(moves someRows).2]; exact id⟩
      · obtain ⟨_, eq, mem, greatest, ready⟩ := restart _ _ _ read observed
        cases eq
        obtain ⟨equal, present⟩ := ready got
        have someRows : out n ≠ [] := by
          rw [equal]
          have mem : hit ∈ pending id bottom (fresh n) :=
            List.mem_filter.mpr ⟨present, decide_eq_true low⟩
          simp only [ne_eq, page, List.take_eq_nil_iff, Nat.ne_of_gt positive, false_or]
          exact fun h => by rw [h] at mem; contradiction
        exact .inr ⟨exactRows.symm, by rw [(moves someRows).2]; exact greatest.2 mem, present, equal⟩
    · have later : pos (n + 1) = hit := by simp [pos, h]
      simp only [old, newRows, size, result, h, ↓reduceIte, later]
      refine ⟨by simp [advance], by simp, ?_⟩
      by_cases lt : pos n < hit
      · left; simp [page, pending, lt, eligible, show bound + 1 < n + 1 by omega]
      · right; simp [page, pending, lt, show bottom < hit from low, eligible, show bound + 1 < n + 1 by omega]
  have hbound : ∀ n k, k ∈ old n ++ newRows n → k ∈ possible := fun n k mem => by
    by_cases h : n ≤ bound
    · exact (supplied n h).2.1 k (by simpa [old, newRows, h] using mem)
    · exact (by simpa [old, newRows, h] using mem : k = hit) ▸ inRange
  have hord : ∀ n, (old n).Pairwise (· < ·) ∧ (newRows n).Pairwise (· < ·) := fun n => by
    by_cases h : n ≤ bound
    · simpa [old, newRows, h] using And.intro (supplied n h).2.2.1 (supplied n h).2.2.2.1
    · simp [old, newRows, h]
  have hpos : ∀ n, 0 < size n := fun n => by unfold size; split <;> [exact (supplied n ‹_›).1; decide]
  let oldSweep : Sweep K := ⟨possible, old, pos, size,
    fun n k h => hbound n k (List.mem_append_left _ h), fun n => (hord n).1, hpos,
    fun n h => by
      rcases (casesAt n).2.2 with ⟨eq, _⟩ | ⟨_, _⟩
      · rw [← eq] at h ⊢; exact (casesAt n).1 h
      · contradiction⟩
  obtain ⟨n, _, empty, prior, _⟩ := coverage_at_finite_cut oldSweep.possible oldSweep.visible
    oldSweep.cursor oldSweep.limit oldSweep.bounded oldSweep.ordered oldSweep.positive oldSweep.step
  have restart : eligible (n + 1) ∧ hit ∈ newRows n ∧ result n = page id bottom (size n) (newRows n) := by
    rcases (casesAt n).2.2 with ⟨_, someRows, _⟩ | ⟨_, good⟩ <;> [exact (someRows empty).elim; exact good]
  have above (i : Nat) : eligible (n + i + 1) := by
    induction i with
    | zero => exact restart.1
    | succ i ih => rcases (casesAt (n + i + 1)).2.2 with ⟨_, _, keep⟩ | ⟨_, now, _⟩ <;> [exact keep ih; exact now]
  let nextRows : Nat → List K := fun i => Nat.casesOn i (newRows n) (fun j => old (n + j + 1))
  let nextPos : Nat → K := fun i => Nat.casesOn i bottom (fun j => pos (n + j + 1))
  let nextPage (i : Nat) := page id (nextPos i) (size (n + i)) (nextRows i)
  have returned (i : Nat) (h : nextPage i ≠ []) : result (n + i) = nextPage i := by
    cases i with
    | zero => exact restart.2.2
    | succ i => rcases (casesAt (n + i + 1)).2.2 with ⟨same, _⟩ | ⟨none, _⟩ <;> [exact same; exact (h none).elim]
  let nextSweep : Sweep K := ⟨possible, nextRows, nextPos, fun i => size (n + i),
    (by intro i k h; cases i <;> [exact hbound n k (List.mem_append_right _ h);
      exact hbound (n + _ + 1) k (List.mem_append_left _ h)]),
    (by intro i; cases i <;> [exact (hord n).2; exact (hord (n + _ + 1)).1]),
    (fun i => hpos _),
    (by
      intro i h
      have move := (casesAt (n + i)).1 (by rw [returned i h]; exact h)
      rw [returned i h] at move
      obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp
        (mt List.getLast?_eq_none_iff.mp (show nextPage i ≠ [] from h))
      change pos (n + i + 1) = advance id (nextPos i) (nextPage i)
      rw [move]; simp [advance, last])⟩
  obtain ⟨l, m, stop, before, _, found, beforeBound⟩ := Sweep.held_revisit oldSweep nextSweep hit low (by
    intro i h; cases i <;> [exact restart.2.1; exact (casesAt _).2.1 (above _) h])
  have : l = n := le_antisymm
    (le_of_not_gt fun lt => before n lt empty) (le_of_not_gt fun lt => prior l lt stop)
  subst l
  have h : n + m ≤ bound := by simpa [oldSweep, nextSweep, pos, bound] using beforeBound
  have ne : nextPage m ≠ [] := fun h0 => by rw [show nextSweep.rows m = [] from h0] at found; contradiction
  change hit ∈ nextPage m at found
  exact absent (n + m) h (by simpa [result, h, ← returned m ne] using found)

end Hydra.Completion.ResourceReservedSQLite
