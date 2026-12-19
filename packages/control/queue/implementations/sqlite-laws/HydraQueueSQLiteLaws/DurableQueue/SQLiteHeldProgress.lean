module

public import HydraCompletionSQLite.ResourceReserved
public import HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import all HydraRegistryLaws.JobsetRunRegistry.HeldRevisits
import all HydraRegistryLaws.JobsetRunRegistry.Recovery
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionSQLite.Reserved
import HydraFoundationProof.WP
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Finset.Image

/-! Revisit a held grant from a saved cursor. Successful reads are indexed
by consecutive winning revisions of the same scan. The SQL observations,
tuple order and transfer of the winning marker remain adapter premises.
The result only needs the finite interval up to the first hit. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Controller.JobsetRunRegistry.Recovery
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem throw_bind_ne_ok {ε α β : Type} (e : ε) (f : α → EIO ε β) {b : β} {s t : World}
    (h : (throw e >>= f) s = .ok b t) : False := by
  apply Triple.of_ok h
  vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) = pure a := by
  funext s
  rw [pure_apply]
  apply Triple.ok_of
  vcgen <;> grind

private theorem io_ofExcept_error {ε α : Type} [ToString ε] (e : ε) :
    (IO.ofExcept (.error e : Except ε α) : IO α) = throw (IO.userError (toString e)) := by
  funext s
  rw [throw_apply]
  apply Triple.error_of
  vcgen <;> grind

end

local notation "Token" => ST.Internal.Void IO.RealWorld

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

private theorem pure_ok {α : Type} {x y : α} {s t : Token}
    (h : (pure x : IO α) s = .ok y t) : x = y ∧ s = t := by
  rw [pure_apply] at h
  exact EST.Out.ok.inj h

private theorem parsed_ok {e : Except String Round} {r : Round} {s t : Token}
    (h : IO.ofExcept e s = .ok r t) : e = .ok r ∧ s = t := by
  cases e with
  | error => rw [io_ofExcept_error, throw_apply] at h; cases h
  | ok => rw [io_ofExcept_ok] at h; exact ⟨congrArg Except.ok (pure_ok h).1, (pure_ok h).2⟩

private theorem anchor_token {s t : Token} {a : String} {key : Key × UInt64}
    (ok : decodeAnchor a s = .ok key t) : s = t := by
  have same {x : String} {v : UInt64} {b c : Token}
      (h : ReservedSQLite.decodeUInt64 x b = .ok v c) : b = c := by
    unfold ReservedSQLite.decodeUInt64 at h
    cases e : x.toNat? with
    | none => rw [e] at h; dsimp only at h; rw [throw_apply] at h; cases h
    | some v =>
      rw [e] at h
      dsimp only at h
      split at h
      · exact (pure_ok h).2
      · rw [throw_apply] at h; cases h
  unfold decodeAnchor at ok
  generalize a.splitOn ":" = xs at ok
  match xs with
  | [_, _, _] =>
    dsimp only at ok
    obtain ⟨_, _, a, ok⟩ := bind_ok.mp ok
    obtain ⟨_, _, b, ok⟩ := bind_ok.mp ok
    obtain ⟨_, _, c, ok⟩ := bind_ok.mp ok
    exact (same a).trans ((same b).trans ((same c).trans (pure_ok ok).2))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only at ok; rw [throw_apply] at ok; cases ok

/-- With a request still held in range at each upper-bound observation,
a successful call first tries the retained suffix. An empty suffix causes a
separate upper-bound read and a fresh page. Both paths return the last
anchor paired with the bound actually used, or no marker on an empty page. -/
public theorem held_step {after anchor : String} {cut : UInt64} {limit : Nat}
    {s t : Token} {rows : Array HeldGrant} {next : Option String}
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
  unfold heldRound at ok
  obtain ⟨_, _, valid, ok⟩ := bind_ok.mp ok
  unfold checkLimit at valid
  split at valid
  case isFalse => rw [throw_apply] at valid; cases valid
  obtain rfl := (pure_ok valid).2
  split at ok
  case isFalse => exact False.elim (throw_bind_ne_ok _ _ ok)
  split at ok
  case isTrue => exact False.elim (throw_bind_ne_ok _ _ ok)
  unfold grantRound at ok
  dsimp only at ok
  obtain ⟨r, _, parsed, ok⟩ := bind_ok.mp ok
  unfold markerFields at fields
  obtain ⟨content, rfl⟩ := parsed_ok parsed
  rw [content] at fields
  change some (r.after, r.through) = _ at fields
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj fields)
  obtain ⟨⟨_, _⟩, u, decoded, ok⟩ := bind_ok.mp ok
  obtain rfl := anchor_token decoded
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (throw_bind_ne_ok _ _ ok)
  obtain ⟨page, v, read, ok⟩ := bind_ok.mp ok
  obtain ⟨suffix, v', served, val⟩ := bind_ok.mp read
  obtain ⟨rfl, rfl⟩ := pure_ok val
  split at ok
  · rename_i empty
    obtain ⟨cut, w, bound, ok⟩ := bind_ok.mp ok
    obtain ⟨through, rfl, ge⟩ := upper _ _ _ ((Array.isEmpty_iff.mp empty) ▸ served) bound
    dsimp only at ok
    have within : ¬through < lo := fun h =>
      Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp ge) (UInt64.lt_iff_toNat_lt.mp h)
    rw [ite_eq_right within] at ok
    obtain ⟨fresh, endAt, got, val⟩ := bind_ok.mp ok
    obtain ⟨eq, rfl⟩ := pure_ok val
    obtain ⟨rfl, saved⟩ := Prod.mk.inj eq
    exact ⟨_, suffix, through, served, saved.symm,
      .inr ⟨Array.isEmpty_iff.mp empty, w, bound, ge, got⟩⟩
  · rename_i nonempty
    obtain ⟨eq, rfl⟩ := pure_ok ok
    obtain ⟨rfl, saved⟩ := Prod.mk.inj eq
    exact ⟨_, suffix, _, served, saved.symm,
      .inl ⟨mt Array.isEmpty_iff.mpr nonempty, rfl, rfl, rfl⟩⟩

variable {K : Type} [LinearOrder K]

private theorem nonempty {cursor target : K} {visible : List K} {limit : Nat}
    (positive : 0 < limit) (behind : cursor < target) (held : target ∈ visible) :
    page id cursor limit visible ≠ [] := by
  have mem : target ∈ pending id cursor visible := List.mem_filter.mpr ⟨held, decide_eq_true behind⟩
  simp only [ne_eq, page, List.take_eq_nil_iff, Nat.ne_of_gt positive, false_or]
  exact fun h => by rw [h] at mem; contradiction

private theorem revisit {cursor : Nat → K} {suffix fresh result : Nat → List K}
    {limit : Nat → Nat} {eligible : Nat → Prop} {target bottom : K}
    (possible : Finset K) (low : bottom < target)
    (bounded : ∀ n, ∀ k ∈ suffix n ++ fresh n, k ∈ possible)
    (ordered : ∀ n, (suffix n).Pairwise (· < ·) ∧ (fresh n).Pairwise (· < ·))
    (positive : ∀ n, 0 < limit n)
    (progress : ∀ n, result n ≠ [] → cursor (n + 1) = advance id (cursor n) (result n))
    (visible : ∀ n, eligible n → cursor n < target → target ∈ suffix n)
    (step : ∀ n,
      let p := page id (cursor n) (limit n) (suffix n)
      (result n = p ∧ p ≠ [] ∧ (eligible n → eligible (n + 1))) ∨
      (p = [] ∧ eligible (n + 1) ∧ target ∈ fresh n ∧
       result n = page id bottom (limit n) (fresh n))) :
    ∃ i, target ∈ result i ∧
      i ≤ (possible.filter (cursor 0 < ·)).card + (possible.filter (· < target)).card := by
  let old : Sweep K := ⟨possible, suffix, cursor, limit,
    fun n k h => bounded n k (List.mem_append_left _ h), fun n => (ordered n).1, positive, by
      intro n h
      rcases step n with ⟨eq, _⟩ | ⟨empty, _⟩
      · rw [← eq] at h ⊢
        exact progress n h
      · contradiction⟩
  obtain ⟨n, _, empty, prior, _⟩ := coverage_at_finite_cut old.possible old.visible old.cursor
    old.limit old.bounded old.ordered old.positive old.step
  have restart : eligible (n + 1) ∧ target ∈ fresh n ∧ result n = page id bottom (limit n) (fresh n) := by
    rcases step n with ⟨_, someRows, _⟩ | ⟨_, good⟩
    · exact (someRows empty).elim
    · exact good
  have above (i : Nat) : eligible (n + i + 1) := by
    induction i with
    | zero => exact restart.1
    | succ i ih =>
      rcases step (n + i + 1) with ⟨_, _, keep⟩ | ⟨_, now, _⟩
      · exact keep ih
      · exact now
  let newRows : Nat → List K := fun i => Nat.casesOn i (fresh n) (fun j => suffix (n + j + 1))
  let newPos : Nat → K := fun i => Nat.casesOn i bottom (fun j => cursor (n + j + 1))
  let newPage (i : Nat) := page id (newPos i) (limit (n + i)) (newRows i)
  have returned (i : Nat) (h : newPage i ≠ []) : result (n + i) = newPage i := by
    cases i with
    | zero => exact restart.2.2
    | succ i =>
      rcases step (n + i + 1) with ⟨same, _⟩ | ⟨none, _⟩
      · exact same
      · exact (h none).elim
  let next : Sweep K := ⟨possible, newRows, newPos, fun i => limit (n + i), by
    intro i k h
    cases i with
    | zero => exact bounded n k (List.mem_append_right _ h)
    | succ i => exact bounded (n + i + 1) k (List.mem_append_left _ h), by
    intro i
    cases i with
    | zero => exact (ordered n).2
    | succ i => exact (ordered (n + i + 1)).1, fun i => positive _, by
    intro i h
    have move := progress (n + i) (by rw [returned i h]; exact h)
    rw [returned i h] at move
    obtain ⟨k, last⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp
      (show newPage i ≠ [] from h))
    change cursor (n + i + 1) = advance id (newPos i) (newPage i)
    rw [move]
    simp [advance, last]⟩
  obtain ⟨l, m, stop, before, _, hit, bound⟩ := held_revisit old next target low (by
    intro i h
    cases i with
    | zero => exact restart.2.1
    | succ i => exact visible _ (above i) h)
  have : l = n := le_antisymm
    (le_of_not_gt fun lt => before n lt empty) (le_of_not_gt fun lt => prior l lt stop)
  subst l
  refine ⟨n + m, ?_, bound⟩
  rw [returned m (by intro h; rw [show next.rows m = [] from h] at hit; contradiction)]
  exact hit

/-- Every ordering of the stored anchor tuples has a finite covering set.
A smaller bound can use the actual candidate keys for the observed interval. -/
public theorem finite_anchors (key : String → K) :
    ∃ possible : Finset K, ∀ g : RecordedGrant, key g.anchor ∈ possible := by
  let : Fintype UInt64 := Fintype.ofInjective UInt64.toFin
    (Function.LeftInverse.injective UInt64.ofFin_toFin)
  let encode (p : UInt64 × UInt64 × UInt64) := key s!"{p.1}:{p.2.1}:{p.2.2}"
  exact ⟨Finset.univ.image encode, fun g => Finset.mem_image.mpr
    ⟨(g.call.key.request, g.call.key.generation, g.call.operation), Finset.mem_univ _, rfl⟩⟩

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
      have upper v q w (empty : heldPage exe db (cut n) (some (anchor n)) (limit n) lo pin s = .ok #[] v)
          (observed : heldUpper exe db pin hi v = .ok q w) : ∃ r, q = some r ∧ lo ≤ r := by
        obtain ⟨r, rfl, mem, greatest, _⟩ := restart v q w empty observed
        exact ⟨r, rfl, UInt64.le_iff_toNat_le.mpr
          ((UInt64.le_iff_toNat_le.mp fromLo).trans (greatest.2 mem))⟩
      obtain ⟨v, rs, through, read, stored, branch⟩ := held_step upper fields call
      obtain ⟨exactRows, held⟩ := prior rs v read
      have moves (someRows : out n ≠ []) :
          key (anchor (n + 1)) = advance id (key (anchor n)) (out n) ∧ cut (n + 1) = through := by
        obtain ⟨last, back⟩ := Option.ne_none_iff_exists'.mp
          (mt List.getLast?_eq_none_iff.mp someRows)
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
        have someRows : out n ≠ [] := by rw [equal]; exact nonempty positive low present
        exact .inr ⟨exactRows.symm, by rw [(moves someRows).2]; exact greatest.2 mem, present, equal⟩
    · have later : pos (n + 1) = hit := by simp [pos, h]
      simp only [old, newRows, size, result, h, ↓reduceIte, later]
      refine ⟨by simp [advance], by simp, ?_⟩
      by_cases lt : pos n < hit
      · left
        simp [page, pending, lt, eligible, show bound + 1 < n + 1 by omega]
      · right
        simp [page, pending, lt, show bottom < hit from low, eligible, show bound + 1 < n + 1 by omega]
  obtain ⟨i, found, before⟩ := revisit (cursor := pos) (suffix := old) (fresh := newRows)
    (result := result) (limit := size) (eligible := eligible) possible low (by
      intro n k mem
      by_cases h : n ≤ bound
      · exact (supplied n h).2.1 k (by simpa [old, newRows, h] using mem)
      · have eq : k = hit := by simpa [old, newRows, h] using mem
        exact eq.symm ▸ inRange) (by
      intro n
      by_cases h : n ≤ bound
      · simpa [old, newRows, h] using And.intro (supplied n h).2.2.1 (supplied n h).2.2.2.1
      · simp [old, newRows, h]) (by
      intro n
      unfold size
      split
      · exact (supplied n ‹_›).1
      · decide) (fun i => (casesAt i).1) (fun i => (casesAt i).2.1) (fun i => (casesAt i).2.2)
  have h : i ≤ bound := by simpa [pos, bound] using before
  exact absent i h (by simpa [result, h] using found)

end Hydra.Completion.ResourceReservedSQLite
