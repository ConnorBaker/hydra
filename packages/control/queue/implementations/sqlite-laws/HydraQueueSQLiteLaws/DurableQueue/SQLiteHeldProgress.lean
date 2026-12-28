module

public import HydraCompletionSQLite.ResourceReserved
public import HydraSemantics.KeysetScan
public import HydraQueue.DurableQueue.Cursor
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraQueueLaws.NamedRealizationConsumer.Port
public import HydraPlacementLaws.Admission.Dispatch
public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraFoundationProof.WP
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import HydraSqlApi.Identifier
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-! Revisit a held grant from a saved cursor, cold first-pass scans, and
service-level polling opportunities. Successful reads are indexed by
consecutive winning revisions of the same scan. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Semantics.KeysetScan Hydra.WP Std.WP

section Core

/-- The held scan's separate observation of the highest charged request. -/
public def heldUpper (exe db : System.FilePath) (pin : Option LedgerLineage) (hi : UInt64) :=
  lastRequest (inventoryQuery exe db pin) "slot_held = 1" hi

/-- Read the last tuple and inclusive request bound in a saved marker. -/
public def markerFields (encoded : String) : Option (String × UInt64) :=
  ((Lean.Json.parse encoded >>= Lean.fromJson? : Except String Round).toOption.map fun r => (r.after, r.through))

/-- The saved anchor and bound are written as one marker. -/
public def markerText (anchor : String) (through : UInt64) := (Lean.toJson (⟨anchor, through⟩ : Round)).compress

private theorem markerFields_eq {encoded anchor : String} {cut : UInt64} (h : markerFields encoded = some (anchor, cut)) :
    (Lean.Json.parse encoded >>= Lean.fromJson? : Except String Round) = .ok ⟨anchor, cut⟩ := by
  unfold markerFields at h
  cases eq : (Lean.Json.parse encoded >>= Lean.fromJson? : Except String Round) with
  | error _ => rw [eq] at h; contradiction
  | ok r => rw [eq] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

variable {exe db : System.FilePath} {pin : Option LedgerLineage} {lo hi : UInt64}

/-- With a request still held in range at each upper-bound observation,
a successful call first tries the retained suffix. An empty suffix causes a
separate upper-bound read and a fresh page. Both paths return the last
anchor paired with the bound actually used, or no marker on an empty page. -/
private theorem held_step {after anchor : String} {cut : UInt64} {limit : Nat}
    {s t : World} {rows : Array HeldGrant} {next : Option String}
    (upper : ∀ v q w, heldPage exe db cut (some anchor) limit lo pin s = .ok #[] v →
      heldUpper exe db pin hi v = .ok q w → ∃ r, q = some r ∧ lo ≤ r)
    (fields : markerFields after = some (anchor, cut))
    (ok : heldRound exe db hi (some after) limit lo pin s = .ok (rows, next) t) :
    ∃ v suffix through,
      heldPage exe db cut (some anchor) limit lo pin s = .ok suffix v ∧
      next = rows.back?.map (fun last => markerText last.anchor through) ∧
      ((suffix ≠ #[] ∧ rows = suffix ∧ through = cut ∧ v = t) ∨
       (suffix = #[] ∧ ∃ w, heldUpper exe db pin hi v = .ok (some through) w ∧
         lo ≤ through ∧ heldPage exe db through none limit lo pin w = .ok rows t)) := by
  have parsed := markerFields_eq fields
  apply Triple.of_ok ok; unfold heldRound checkLimit grantRound Hydra.Semantics.KeysetScan.readRound heldUpper markerText
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    (cases ‹(_, _) = (_, next)›; cases Except.ok.inj (parsed.symm.trans ‹_ = Except.ok (_ : Round)›))
  · cases Array.isEmpty_iff.mp ‹_›; obtain ⟨_, eq, ge⟩ := upper _ _ _ ‹_› ‹_›; cases eq
    exact (Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp ge) (UInt64.lt_iff_toNat_lt.mp ‹_›)).elim
  · exact ⟨_, _, _, ‹_›, rfl, .inr ⟨Array.isEmpty_iff.mp ‹_›, _, ‹_›, UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun h => ‹¬_ < lo› (UInt64.lt_iff_toNat_lt.mpr h)), ‹_›⟩⟩
  · cases Array.isEmpty_iff.mp ‹_›; obtain ⟨_, eq, _⟩ := upper _ _ _ ‹_› ‹_›; exact (‹∀ t, _ = some t → False› _ eq).elim
  · exact ⟨_, _, _, ‹_›, rfl, .inl ⟨mt Array.isEmpty_iff.mpr ‹_›, rfl, rfl, rfl⟩⟩

variable {K : Type} [LinearOrder K]

/-- A positive page limit and marker comparison lift the held scan to the revisit bound. -/
public theorem held_progress
    (key : String → K) (bottom : K) (target : RecordedGrant) (possible : Finset K)
    (limit : Nat → Nat) (marker anchor : Nat → String) (cut : Nat → UInt64)
    (suffix fresh : Nat → List K) (requests : Nat → Set Nat)
    (rows : Nat → Array RecordedGrant) (next : Nat → Option String)
    (low : bottom < key target.anchor) (fromLo : lo ≤ target.call.key.request)
    (distinguish : ∀ g : RecordedGrant, key g.anchor = key target.anchor →
      g.call.key = target.call.key ∧ g.call.operation = target.call.operation) :
    let hit := key target.anchor; let request := target.call.key.request.toNat
    let out := fun n => (rows n).toList.map (fun r => key r.anchor)
    let bound := (possible.filter (key (anchor 0) < ·)).card + (possible.filter (· < hit)).card
    (∀ n ≤ bound, (∀ i < n, hit ∉ out i) →
      0 < limit n ∧ (∀ k ∈ suffix n ++ fresh n, k ∈ possible) ∧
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
    ∃ i ≤ bound, (∃ g ∈ rows i, g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
      ∀ j < i, hit ∉ out j := by
  intro hit request out bound calls
  let pos n := key (anchor n)
  let earlier := possible.filter (· < hit)
  -- Once the target is ahead and covered by this cut, count only earlier
  -- keys. Otherwise allow the entire suffix and a fresh run up to the target.
  let delay n := if request ≤ (cut n).toNat ∧ pos n < hit then (earlier.filter (pos n < ·)).card
    else (possible.filter (pos n < ·)).card + earlier.card
  have budget n : delay n ≤ (possible.filter (pos n < ·)).card + earlier.card := by
    unfold delay; split <;> [exact (earlier.card_filter_le _).trans (Nat.le_add_left ..); exact le_rfl]
  have initial : delay 0 ≤ bound := budget 0
  obtain ⟨i, le, found, first⟩ := firstWithin delay (fun n => hit ∈ out n) fun n h prior absent => by
    obtain ⟨positive, bounded, ordered, freshOrder, fields, saved, s, t, call, suffixAt, restart⟩ :=
      calls n (h.trans initial) prior
    obtain ⟨v, rs, through, read, stored, branch⟩ := held_step (fun v q w empty observed =>
      let ⟨r, hr, mem, greatest, _⟩ := restart v q w empty observed
      ⟨r, hr, UInt64.le_iff_toNat_le.mpr ((UInt64.le_iff_toNat_le.mp fromLo).trans (greatest.2 mem))⟩) fields call
    obtain ⟨exactRows, held⟩ := suffixAt rs v read
    have moves {after : K} {visible : List K} (eq : out n = page id after (limit n) visible)
        (ne : page id after (limit n) visible ≠ []) :
        pos (n+1) = advance id after (page id after (limit n) visible) ∧ cut (n+1) = through := by
      obtain ⟨_, back⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp (eq.symm ▸ ne : out n ≠ []))
      obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [out, Array.getLast?_toList] using back)
      obtain ⟨same, high⟩ := saved g through (by rw [stored, found]; rfl)
      exact ⟨by rw [← eq]; simp [advance, out, pos, Array.getLast?_toList, found, same], high⟩
    rcases branch with ⟨nonzero, rfl, rfl, _⟩ | ⟨rfl, w, observed, _, got⟩
    · have ne : page id (pos n) (limit n) (suffix n) ≠ [] := by rw [← exactRows]; simpa using nonzero
      obtain ⟨step, high⟩ := moves exactRows ne
      obtain ⟨ahead, mem⟩ := moved (keys := possible) (fun k hk => bounded k (List.mem_append_left _ hk)) ne step
      by_cases watching : request ≤ (cut n).toNat ∧ pos n < hit
      · unfold delay; rw [ite_eq_left watching]
        have below : pos (n+1) < hit := step ▸ (miss ordered positive watching.2 (held watching.1 watching.2)
          (exactRows ▸ absent)).2
        rw [ite_eq_left ⟨high ▸ watching.1, below⟩]
        exact decreases ahead (Finset.mem_filter.mpr ⟨mem, below⟩)
      · conv => rhs; unfold delay; rw [ite_eq_right watching]
        exact (budget _).trans_lt (Nat.add_lt_add_right (decreases ahead mem) _)
    · obtain ⟨_, eq, mem, greatest, ready⟩ := restart _ _ _ read observed
      cases eq; obtain ⟨equal, present⟩ := ready got
      obtain ⟨ne, below⟩ := miss freshOrder positive low present (equal ▸ absent)
      obtain ⟨step, high⟩ := moves equal ne
      obtain ⟨ahead, member⟩ := moved (keys := possible) (fun k hk => bounded k (List.mem_append_right _ hk)) ne step
      have lt : pos (n+1) < hit := step ▸ below
      have less := decreases (keys := earlier) ahead (Finset.mem_filter.mpr ⟨member, lt⟩)
      have outside : ¬ (request ≤ (cut n).toNat ∧ pos n < hit) := fun watch =>
        (miss ordered positive watch.2 (held watch.1 watch.2) (by rw [← exactRows]; simp)).1 exactRows.symm
      unfold delay; rw [ite_eq_left ⟨high ▸ greatest.2 mem, lt⟩, ite_eq_right outside]
      exact less.trans_le ((earlier.card_filter_le _).trans (Nat.le_add_left ..))
  obtain ⟨g, listed, eq⟩ := List.mem_map.mp found
  exact ⟨i, le.trans initial, ⟨g, Array.mem_toList_iff.mp listed, distinguish g eq⟩, first⟩

end Core

/-! ### Cold first-pass scan -/

section ColdSection

open Controller.DurableQueue

/-- A successful held read without a saved marker may have no maximum
in range. In that case it returns neither rows nor a marker. -/
private theorem held_initial {exe db : System.FilePath} {pin : Option LedgerLineage}
    {lo hi : UInt64} {limit : Nat} {s t : World} {rows : Array HeldGrant} {next : Option String}
    (ok : heldRound exe db hi none limit lo pin s = .ok (rows, next) t) :
    ∃ v q, heldUpper exe db pin hi s = .ok q v ∧
      ((rows = #[] ∧ next = none ∧ v = t ∧ (q = none ∨ ∃ r, q = some r ∧ r < lo)) ∨
       ∃ r, q = some r ∧ lo ≤ r ∧ heldPage exe db r none limit lo pin v = .ok rows t ∧
         next = rows.back?.map (fun last => markerText last.anchor r)) := by
  apply Triple.of_ok ok; unfold heldRound checkLimit grantRound Hydra.Semantics.KeysetScan.readRound heldUpper markerText
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> cases ‹(_, _) = (_, next)›
  · exact ⟨_, _, ‹_›, .inl ⟨rfl, rfl, rfl, .inr ⟨_, rfl, ‹_›⟩⟩⟩
  · exact ⟨_, _, ‹_›, .inr ⟨_, rfl, UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun h => ‹¬_ < lo› (UInt64.lt_iff_toNat_lt.mpr h)), ‹_›, rfl⟩⟩
  · cases ‹Option UInt64› with | none => exact ⟨_, _, ‹_›, .inl ⟨rfl, rfl, rfl, .inl rfl⟩⟩ | some r => exact (‹∀ through, some r = some through → False› r rfl).elim

/-- The actual observation and read of one window, before visiting it. -/
public structure Window where
  /-- Observed scan position and revision check. -/
  cursor : WindowCursor
  /-- Held grants supplied by the reader. -/
  rows : Array RecordedGrant
  /-- Returned marker, if any. -/
  next : Option String
  /-- World before observing the cursor. -/
  before : World
  /-- World at the held read. -/
  readAt : World
  /-- World at entry to the visitor. -/
  visitAt : World

/-- Fixed parameters of a named scan and its protected ordered inventory. -/
public structure Cold where
  /-- SQLite executable. -/
  exe : System.FilePath
  /-- Queue database. -/
  db : System.FilePath
  /-- Pinned reservation lineage. -/
  pin : LedgerLineage
  /-- Inclusive lower request bound. -/
  lo : UInt64
  /-- Inclusive upper request bound. -/
  hi : UInt64
  /-- Maximum used by the first page. -/
  upper : UInt64
  /-- Configured batch size. -/
  size : Nat
  /-- Held grants in SQL order. -/
  roster : List RecordedGrant
  /-- Observer for one fixed cursor scope. -/
  observe : IO WindowCursor
  /-- Finite prefix of calls, indexed from zero. -/
  window : Nat → Window

namespace Cold

variable (c : Cold)

/-- The production reader at the configured batch size. -/
@[expose] public def read (after : Option String) := heldRound c.exe c.db c.hi after c.size c.lo (some c.pin)

/-- The protected inventory in the SQL ordering, starting at a row offset. -/
@[expose] public def page (offset : Nat) := ((c.roster.drop offset).take c.size).toArray

/-- Finite evidence through call n with exact ordered SQL snapshots and handoff. -/
public structure Stable (n : Nat) : Prop where
  /-- Nonempty page budget. -/
  positive : 0 < c.size
  /-- Distinct full grant records. -/
  distinct : c.roster.Nodup
  /-- No saved marker. -/
  initial : (c.window 0).cursor.after = none
  /-- Successful cursor observations. -/
  observe : ∀ i ≤ n, c.observe (c.window i).before = .ok (c.window i).cursor (c.window i).readAt
  /-- Successful pinned reads. -/
  success : ∀ i ≤ n, let w := c.window i
    c.read w.cursor.after w.readAt = .ok (w.rows, w.next) w.visitAt
  /-- Exact readback, independent of which comparison won. -/
  handoff : ∀ i < n, (c.window (i+1)).cursor.after = (c.window i).next
  /-- In-range high water mark and faithful first page. -/
  maximum : ∀ q v, heldUpper c.exe c.db (some c.pin) c.hi (c.window 0).readAt = .ok q v →
    q = some c.upper ∧ c.lo ≤ c.upper ∧
    ∀ rows t, heldPage c.exe c.db c.upper none c.size c.lo (some c.pin) v = .ok rows t → rows = c.page 0
  /-- Round trips for the markers in this inventory. -/
  codec : ∀ g ∈ c.roster, markerFields (markerText g.anchor c.upper) = some (g.anchor, c.upper)
  /-- Exact suffix when reading after an observed marker. -/
  suffix : ∀ i < n, ∀ j (h : j < c.roster.length) rows t,
    (c.window (i+1)).cursor.after = some (markerText c.roster[j].anchor c.upper) →
    heldPage c.exe c.db c.upper (some c.roster[j].anchor) c.size c.lo (some c.pin)
      (c.window (i+1)).readAt = .ok rows t → rows = c.page (j+1)

variable {c} {n : Nat}

private theorem Stable.pages (s : c.Stable n) (enough : n * c.size < c.roster.length) (i : Nat) (h : i ≤ n) :
    (c.window i).rows = c.page (i*c.size) ∧
    (c.window i).next = (c.page (i*c.size)).back?.map (fun g => markerText g.anchor c.upper) := by
  induction i with
  | zero =>
    have ok := s.success 0 h; dsimp only at ok; rw [s.initial] at ok
    obtain ⟨v, q, readMax, cases⟩ := held_initial ok; obtain ⟨rfl, ge, first⟩ := s.maximum _ _ readMax
    rcases cases with ⟨_, _, _, no | ⟨r, rr, lt⟩⟩ | ⟨r, eq, _, start, marker⟩
    · contradiction
    · cases rr; exact (Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp ge) (UInt64.lt_iff_toNat_lt.mp lt)).elim
    · cases eq; rw [Nat.zero_mul, marker, first _ _ start]; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have within := lt_of_le_of_lt (Nat.mul_le_mul_right c.size h) enough; have pos := s.positive; rw [Nat.succ_mul] at within
    let j := i*c.size + c.size - 1; have hj : j < c.roster.length := by unfold j; omega
    have back : (c.page (i*c.size)).back? = some c.roster[j] := by
      rw [Array.back?_eq_getElem?, page, List.getElem?_toArray, List.getElem?_take, ite_eq_left (by simp; omega), List.getElem?_drop]
      simp [j, show i*c.size + (min c.size (c.roster.length - i*c.size) - 1) = j by unfold j; omega, hj]
    have ok := s.success (i+1) h; dsimp only at ok
    have saved : (c.window (i+1)).cursor.after = some (markerText c.roster[j].anchor c.upper) := by rw [s.handoff i h, (ih (by omega)).2, back, Option.map_some]
    rw [saved] at ok
    have nonempty v (e : heldPage c.exe c.db c.upper (some c.roster[j].anchor) c.size c.lo (some c.pin) (c.window (i+1)).readAt = .ok #[] v) : False := by
      have eq := congrArg Array.size (s.suffix i h j hj _ _ saved e).symm; simp only [page, List.size_toArray, List.length_take, List.length_drop] at eq; change min _ _ = 0 at eq; unfold j at eq; omega
    obtain ⟨_, _, _, got, marker, cases⟩ := held_step (fun v _ _ e _ => (nonempty v e).elim) (s.codec _ (List.getElem_mem hj)) ok
    rcases cases with ⟨_, eq, rfl, _⟩ | ⟨_, _⟩
    · rw [marker, eq, s.suffix i h j hj _ _ saved got, show j+1 = (i+1)*c.size by rw [Nat.succ_mul]; unfold j; omega]; exact ⟨rfl, rfl⟩
    · subst_vars; exact (nonempty _ got).elim

/-- The finish continuation passed to the page visitor, with no obligation
on the visitor to use it. -/
@[expose] public def finish {β : Type} (w : Window) (next : IO β) : IO β := do
  if let some token := w.next then discard <| w.cursor.advance token
  next

/-- Each successful prefix reduces to the visitor on exactly that slice
of the roster. No completion or worker response is required. -/
public theorem Stable.offered (s : c.Stable n) (enough : n * c.size < c.roster.length)
    (i : Nat) (h : i ≤ n) {β : Type} (visit : Array RecordedGrant → (IO β → IO β) → IO β) :
    let w := c.window i
    WindowCursor.withPage c.observe c.read visit w.before = visit (c.page (i*c.size)) (finish w) w.visitAt := by
  dsimp only; unfold WindowCursor.withPage
  erw [EIO.bind_of_ok _ (s.observe i h), EIO.bind_of_ok _ (s.success i h), (s.pages enough i h).1]; rfl

/-- With an initially absent cursor, position k in the stable roster
is first offered at call k / size, numbering both from zero. -/
public theorem Stable.first (k : Nat) (s : c.Stable (k / c.size)) (hk : k < c.roster.length) :
    c.roster[k] ∈ (c.window (k / c.size)).rows ∧ ∀ i < k / c.size, c.roster[k] ∉ (c.window i).rows := by
  have enough := lt_of_le_of_lt (Nat.div_mul_le_self k c.size) hk
  constructor
  · rw [(s.pages enough _ le_rfl).1]; refine Array.mem_of_getElem? (i := k % c.size) ?_
    rw [page, List.getElem?_toArray, List.getElem?_take, ite_eq_left (Nat.mod_lt _ s.positive), List.getElem?_drop, Nat.div_add_mod' k c.size]
    exact List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
  · intro i hi mem; rw [(s.pages enough _ hi.le).1] at mem; obtain ⟨j, hj, eq⟩ := Array.mem_iff_getElem.mp mem
    have atJ : (c.page (i*c.size))[j]? = some c.roster[k] := Array.getElem?_eq_some_iff.mpr ⟨hj, eq⟩
    simp only [page, List.size_toArray, List.length_take, List.length_drop] at hj
    rw [page, List.getElem?_toArray, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at atJ
    obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp atJ; have := s.distinct.getElem_inj_iff.mp same
    have bound := le_trans (Nat.mul_le_mul_right c.size hi) (Nat.div_mul_le_self k c.size); rw [Nat.succ_mul] at bound; omega

local notation "Handle" => Task (Except IO.Error Unit)
local notation "Start" => RecordedGrant → IO Unit
local notation "WaitFor" => Array (RecordedGrant × Handle) → (IO Unit → IO Unit) → IO Unit

private theorem schedule {start : Start} (rows : Array RecordedGrant) (i : Nat) (acc : Array Handle) (s : World) :
    ∃ tasks t, Array.mapM.map (m := IO) (fun row => IO.asTask (prio := .dedicated) (start row)) rows i acc s = .ok tasks t ∧
      tasks.size = acc.size + (rows.size - i) := by
  rw [Array.mapM.map]; split
  · let sp := IO.asTask (prio := .dedicated) (start rows[i]) s
    obtain ⟨tasks, t, got, sz⟩ := schedule rows (i+1) (acc.push sp.val) sp.state
    exact ⟨tasks, t, EIO.bind_ok_iff.mpr ⟨sp.val, sp.state, EIO.lift_BaseIO_eq _ s, got⟩, by rw [sz, Array.size_push]; omega⟩
  · exact ⟨acc, s, EIO.pure_eq _ s, by omega⟩
termination_by rows.size - i

/-- The named realization visitor up to the wait loop. The continuation
receives the paired rows and handles, then controls verification and the
cursor comparison. An issued task need not have succeeded or even run. -/
@[expose] public def submit (start : Start) (waitFor : WaitFor) (rows : Array RecordedGrant) (done : IO Unit → IO Unit) : IO Unit := do
  let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) (start row)
  waitFor (rows.zip tasks) done

/-- Across the first scan through the last nonempty page, the wait loops
receive exactly the original roster in order, independently of task outcomes. -/
public theorem Stable.scheduled (s : c.Stable n) (last : n * c.size < c.roster.length)
    (complete : c.roster.length ≤ (n+1) * c.size) (start : Nat → Start) :
    ∃ tasks : Nat → Array Handle,
      (∀ i ≤ n, let w := c.window i
        ∃ t, ((w.rows.mapM fun row => IO.asTask (prio := .dedicated) (start i row)) : IO (Array Handle)) w.visitAt = .ok (tasks i) t ∧
          ∀ waitFor : WaitFor, WindowCursor.withPage c.observe c.read (submit (start i) waitFor) w.before = waitFor (w.rows.zip (tasks i)) (finish w) t) ∧
      (List.range (n+1)).flatMap (fun i => ((c.window i).rows.zip (tasks i)).toList.map Prod.fst) = c.roster := by
  choose tasks times got size using fun i => schedule (start := start i) (c.window i).rows 0 (Array.emptyWithCapacity (c.window i).rows.size) (c.window i).visitAt
  refine ⟨tasks, fun i hi => ⟨times i, got i, fun waitFor => ?_⟩, ?_⟩
  · rw [s.offered last i hi, ← (s.pages last i hi).1]; exact EIO.bind_of_ok _ (got i)
  · suffices ∀ k ≤ n+1, (List.range k).flatMap (fun i => ((c.window i).rows.zip (tasks i)).toList.map Prod.fst) = c.roster.take (k*c.size) by
      rw [this _ le_rfl, List.take_of_length_le complete]
    intro k; induction k with | zero => simp | succ k ih =>
      intro hk; rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
        Array.toList_zip, List.map_fst_zip (by simp [size k]), (s.pages last k (by omega)).1, Nat.succ_mul, List.take_add, page, List.toList_toArray]

end Cold

end ColdSection

/-! ### Service scans and recurring polling -/

section Service

open Cslib Filter Controller.NamedRealizationConsumer CausalAdmission

local notation "Journal" => GrantRecovery.State UInt64 UInt64 String
variable {K : Type} [LinearOrder K]

/-- Core SQL responses and ordered snapshots for one held scan. -/
public structure HeldScan (K : Type) (ledgerPath : System.FilePath) (batchSize : Nat) where
  /-- Configured SQLite executable. -/
  exe : System.FilePath
  /-- Reservation lineage checked by inventory reads. -/
  pin : LedgerLineage
  /-- Inclusive lower request bound. -/
  lo : UInt64
  /-- Inclusive upper request bound. -/
  hi : UInt64
  /-- Order embedding of the SQL anchor tuples. -/
  key : String → K
  /-- Starting cursor before every eligible tuple. -/
  bottom : K
  /-- Batch bound checked at startup. -/
  batch : 0 < batchSize ∧ batchSize ≤ 32
  /-- Saved marker at each call. -/
  marker : Nat → String
  /-- Decoded exclusive tuple position. -/
  anchor : Nat → String
  /-- Decoded inclusive round bound. -/
  cut : Nat → UInt64
  /-- Ordered snapshot used for the suffix. -/
  suffix : Nat → List K
  /-- Ordered snapshot at a restart. -/
  fresh : Nat → List K
  /-- Held request numbers at the separate maximum read. -/
  requests : Nat → Set Nat
  /-- Page returned to the consumer. -/
  rows : Nat → Array RecordedGrant
  /-- Marker returned with the page. -/
  next : Nat → Option String

/-- Count calls before a guaranteed revisit from the saved cursor. -/
@[expose] public def HeldScan.delay {ledgerPath : System.FilePath} {batchSize : Nat}
    (s : HeldScan K ledgerPath batchSize) (target : RecordedGrant) (start : Nat) (possible : Finset K) :=
  (possible.filter (s.key (s.anchor start) < ·)).card + (possible.filter (· < s.key target.anchor)).card

/-- Exact successful reads and marker transfer through the first hit or finite budget. -/
@[expose] public def HeldScan.Wins {ledgerPath : System.FilePath} {batchSize : Nat}
    (s : HeldScan K ledgerPath batchSize) (target : RecordedGrant) (start : Nat) (possible : Finset K) : Prop :=
  let hit := s.key target.anchor; let request := target.call.key.request.toNat
  let out := fun i => (s.rows i).toList.map (fun r => s.key r.anchor)
  s.bottom < hit ∧ s.lo ≤ target.call.key.request ∧ hit ∈ possible ∧
  (∀ g : RecordedGrant, s.key g.anchor = hit → g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  ∀ n ≤ s.delay target start possible, (∀ j < n, hit ∉ out (start+j)) →
    let i := start+n
    (∀ k ∈ s.suffix i ++ s.fresh i, k ∈ possible) ∧ (s.suffix i).Pairwise (· < ·) ∧ (s.fresh i).Pairwise (· < ·) ∧
    markerFields (s.marker i) = some (s.anchor i, s.cut i) ∧
    (∀ g : RecordedGrant, ∀ through, s.next i = some (markerText g.anchor through) → s.anchor (i+1) = g.anchor ∧ s.cut (i+1) = through) ∧
    ∃ u t, heldRound s.exe ledgerPath s.hi (some (s.marker i)) batchSize s.lo (some s.pin) u = .ok (s.rows i, s.next i) t ∧
    (∀ rs v, heldPage s.exe ledgerPath (s.cut i) (some (s.anchor i)) batchSize s.lo (some s.pin) u = .ok rs v →
      rs.toList.map (fun r => s.key r.anchor) = page id (s.key (s.anchor i)) batchSize (s.suffix i) ∧
      (request ≤ (s.cut i).toNat → s.key (s.anchor i) < hit → hit ∈ s.suffix i)) ∧
    (∀ v q w, heldPage s.exe ledgerPath (s.cut i) (some (s.anchor i)) batchSize s.lo (some s.pin) u = .ok #[] v →
      heldUpper s.exe ledgerPath (some s.pin) s.hi v = .ok q w →
      ∃ r, q = some r ∧ request ∈ s.requests i ∧ IsGreatest (s.requests i) r.toNat ∧
        (heldPage s.exe ledgerPath r none batchSize s.lo (some s.pin) w = .ok (s.rows i) t →
          out i = page id s.bottom batchSize (s.fresh i) ∧ hit ∈ s.fresh i))

/-- A successful pinned call at this index with supplied rows and marker. -/
@[expose] public def HeldScan.Read {ledgerPath : System.FilePath} {batchSize : Nat}
    (s : HeldScan K ledgerPath batchSize) (i : Nat) : Prop :=
  ∃ u t, heldRound s.exe ledgerPath s.hi (some (s.marker i)) batchSize s.lo (some s.pin) u =
    .ok (s.rows i, s.next i) t

/-- First hit inside a winning `HeldScan` window, parameterized over an
arbitrary uniqueness proof for rows with matching key and operation. -/
public theorem HeldScan.Wins.first_row_of {ledgerPath : System.FilePath} {batchSize : Nat}
    {s : HeldScan K ledgerPath batchSize} {target : RecordedGrant} {start : Nat} {possible : Finset K}
    (seen : s.Wins target start possible)
    (unique : ∀ i actual, actual ∈ s.rows (start + i) →
      actual.call.key = target.call.key → actual.call.operation = target.call.operation → actual = target) :
    ∃ d ≤ s.delay target start possible, s.Read (start+d) ∧ target ∈ s.rows (start+d) ∧
      ∀ n < d, s.key target.anchor ∉ (s.rows (start+n)).toList.map (fun r => s.key r.anchor) := by
  obtain ⟨low, fromLo, _, distinguish, calls⟩ := seen
  obtain ⟨d, within, ⟨row, listed, key, op⟩, before⟩ := held_progress s.key s.bottom target possible
    (fun _ => batchSize) (fun i => s.marker (start+i)) (fun i => s.anchor (start+i)) (fun i => s.cut (start+i))
    (fun i => s.suffix (start+i)) (fun i => s.fresh (start+i)) (fun i => s.requests (start+i))
    (fun i => s.rows (start+i)) (fun i => s.next (start+i)) low fromLo distinguish fun i h prior =>
      ⟨s.batch.1, calls i h prior⟩
  obtain ⟨_, _, _, _, _, u, t, reading, _⟩ := calls d within before
  exact ⟨d, within, ⟨u, t, reading⟩, unique d row listed key op ▸ listed, before⟩

/-- A snapshot on the same protected history identifies the *whole* recorded
comparison, not just the three ordering coordinates. -/
public theorem RecordedGrant.identify {first later : Journal} {target row : RecordedGrant}
    (stored : first.records (target.call.key, target.call.operation) = some ⟨target.call.request, .granted target.assignment⟩)
    (steps : Relation.ReflTransGen GrantRecovery.State.Step first later)
    (seen : later.records (row.call.key, row.call.operation) = some ⟨row.call.request, .granted row.assignment⟩)
    (key : row.call.key = target.call.key) (op : row.call.operation = target.call.operation) : row = target := by
  rw [key, op, GrantRecovery.State.records_survive_steps steps stored] at seen
  rcases row with ⟨⟨⟩, _⟩; rcases target with ⟨⟨⟩, _⟩; simp at key op seen; simp [key, op, seen.1, seen.2]

/-- The SQL responses and ordered snapshots supplied for one held scan.
Each index counts one successful call winning the marker comparison. -/
public structure Scan (K : Type) where
  /-- Fixed queue, ledger path and realization routes. -/
  config : Config
  /-- Underlying parameterized held scan state and SQL responses. -/
  scan : HeldScan K config.ledger (config.realizationBatch.getD 8)

/-- Every returned row is backed by its immutable receipt on the same protected history. -/
@[expose] public def Scan.Authentic (s : Scan K) (target : RecordedGrant) : Prop :=
  ∃ history : Nat → Journal,
    (history 0).records (target.call.key, target.call.operation) = some ⟨target.call.request, .granted target.assignment⟩ ∧
    (∀ i, Relation.ReflTransGen GrantRecovery.State.Step (history i) (history (i+1))) ∧
    ∀ i, ∀ row ∈ s.scan.rows i, (history i).records (row.call.key, row.call.operation) = some ⟨row.call.request, .granted row.assignment⟩

variable {s : Scan K} {target : RecordedGrant} {start : Nat} {possible : Finset K}

omit [LinearOrder K] in
private theorem Scan.Authentic.identify {i : Nat} {row : RecordedGrant} (auth : s.Authentic target)
    (mem : row ∈ s.scan.rows i) (key : row.call.key = target.call.key) (operation : row.call.operation = target.call.operation) :
    row = target := by
  obtain ⟨history, stored, later, snapshots⟩ := auth
  exact RecordedGrant.identify stored
    (Nat.rec (motive := fun n => Relation.ReflTransGen GrantRecovery.State.Step (history 0) (history n))
      .refl (fun n ih => ih.trans (later n)) i) (snapshots _ row mem) key operation

private theorem Scan.first_row (seen : s.scan.Wins target start possible) (auth : s.Authentic target) :
    ∃ d ≤ s.scan.delay target start possible, s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) ∧
      ∀ n < d, s.scan.key target.anchor ∉ (s.scan.rows (start+n)).toList.map (fun r => s.scan.key r.anchor) :=
  HeldScan.Wins.first_row_of seen fun _ _ => auth.identify

/-- The exact comparison and assignment reappear, including the original
expectation and descriptor that the ordering tuple alone omits. -/
public theorem Scan.exact_row (seen : s.scan.Wins target start possible) (auth : s.Authentic target) :
    ∃ d ≤ s.scan.delay target start possible, s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) :=
  let ⟨d, within, read, mem, _⟩ := Scan.first_row seen auth; ⟨d, within, read, mem⟩

/-- Interpret the first allocation from its registered descriptor. The
provider must justify the interpretation of the work, including its origin. -/
@[expose] public def RecordedGrant.selection (row : RecordedGrant) (interpret : String → Option Work) : Option Candidate := do
  guard (row.assignment = 0 ∧ row.call.request.expected = none)
  return ⟨row.call.key, row.call.operation.toNat, row.call.request.claimant.toNat, ← interpret row.call.request.descriptor⟩

/-- Rows which can be offered to a configured client as initial assignments.
The map lookup is the one used by the realization consumer. A route alone
establishes neither successful verification nor worker service. -/
@[expose] public def Scan.pages {α : Type} (s : Scan K) (clients : Std.ExtTreeMap UInt64 α compare)
    (interpret : String → Option Work) : ωSequence (List (K × Candidate)) :=
  ⟨fun t => (s.scan.rows t).toList.filterMap fun row => do
    let _ ← clients[row.call.request.claimant]?
    return (s.scan.key row.anchor, ← row.selection interpret)⟩

variable {α R : Type} {connect : Route → α} {clients : Std.ExtTreeMap UInt64 α compare}
  {interpret : String → Option Work} {c : Candidate} {available : ωSequence Bool}

private theorem Scan.contact_of_mem {i : Nat} (mem : target ∈ s.scan.rows i) (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c) (ready : available i = true) :
    Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available i = true := by
  obtain ⟨_, lookup⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr (((Config.client_keys opened).2 _).mpr routed))
  simp [Held.contact, Scan.pages, ready]; exact ⟨target, mem, by simp [lookup, selected]⟩

/-- An exact held read within the service interval has a configured route
for the original claimant. Service includes successful
verification, routing, and delivery. Presence in the client map by itself
does not guarantee any of these effects. -/
public theorem Scan.contact (seen : s.scan.Wins target start possible) (auth : s.Authentic target)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c) (ready : ∀ d ≤ s.scan.delay target start possible, available (start+d) = true) :
    ∃ d ≤ s.scan.delay target start possible, s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) ∧
      Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available (start+d) = true :=
  let ⟨d, bound, read, mem⟩ := Scan.exact_row seen auth
  ⟨d, bound, read, mem, s.contact_of_mem mem opened routed selected (ready _ bound)⟩

/-- Compare ordered page keys at corresponding offsets through the first target page. -/
@[expose] public def Scan.Matching (s : Scan K) (target : RecordedGrant) (start gap : Nat) (left right : Finset K) : Prop :=
  let keys := fun i => (s.scan.rows i).toList.map (fun r => s.scan.key r.anchor)
  ∀ n ≤ min (s.scan.delay target start left) (s.scan.delay target (start+gap) right),
    (∀ j < n, s.scan.key target.anchor ∉ keys (start+j)) → (∀ j < n, s.scan.key target.anchor ∉ keys (start+gap+j)) →
    keys (start+n) = keys (start+gap+n)

private theorem Scan.paired_raw {gap : Nat} {other : Finset K}
    (seen : s.scan.Wins target start possible) (again : s.scan.Wins target (start+gap) other)
    (same : s.Matching target start gap possible other) (auth : s.Authentic target) :
    ∃ d ≤ min (s.scan.delay target start possible) (s.scan.delay target (start+gap) other),
      s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) ∧ s.scan.Read (start+gap+d) ∧ target ∈ s.scan.rows (start+gap+d) := by
  obtain ⟨i, hi, read, mem, before⟩ := Scan.first_row seen auth; obtain ⟨j, hj, read', mem', before'⟩ := Scan.first_row again auth
  have keys := same (min i j) (min_le_min hi hj)
    (fun _ h => before _ (lt_of_lt_of_le h (min_le_left ..))) (fun _ h => before' _ (lt_of_lt_of_le h (min_le_right ..)))
  dsimp only at keys
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [min_eq_left lt.le] at keys; exact (before' i lt (keys ▸ List.mem_map.mpr ⟨target, Array.mem_toList_iff.mpr mem, rfl⟩)).elim
    · rfl
    · rw [min_eq_right gt.le] at keys; exact (before j gt (keys.symm ▸ List.mem_map.mpr ⟨target, Array.mem_toList_iff.mpr mem', rfl⟩)).elim
  subst j; exact ⟨i, le_min hi hj, read, mem, read', mem'⟩

/-- Complementary service on matching pages recovers the grant and discharges contact. -/
public theorem Scan.paired {gap : Nat} {other : Finset K}
    (seen : s.scan.Wins target start possible) (again : s.scan.Wins target (start+gap) other)
    (same : s.Matching target start gap possible other) (auth : s.Authentic target)
    (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c)
    (service : ∀ d ≤ min (s.scan.delay target start possible) (s.scan.delay target (start+gap) other),
      available (start+d) = true ∨ available (start+gap+d) = true) :
    ∃ d ≤ min (s.scan.delay target start possible) (s.scan.delay target (start+gap) other),
      s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) ∧ s.scan.Read (start+gap+d) ∧ target ∈ s.scan.rows (start+gap+d) ∧
      (Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available (start+d) = true ∨
        Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available (start+gap+d) = true) :=
  let ⟨d, le, read, mem, read', mem'⟩ := Scan.paired_raw seen again same auth
  ⟨d, le, read, mem, read', mem', (service d le).imp
    (s.contact_of_mem mem opened routed selected) (s.contact_of_mem mem' opened routed selected)⟩

/-- One way to obtain complementary service. Count winning reads, starting
with either phase. An odd offset changes the phase at every position. -/
private theorem alternating_pair {gap : Nat} (odd : gap % 2 = 1)
    (alternates : ∀ t, available (t+1) = !available t) (start d : Nat) :
    available (start+d) = true ∨ available (start+gap+d) = true := by
  have flip : ∀ n, available (start+d+(2*n+1)) = !available (start+d) :=
    Nat.rec (by simpa using alternates (start+d)) fun n ih => by
      rw [show start+d+(2*(n+1)+1) = start+d+(2*n+1)+1+1 by omega, alternates, alternates, Bool.not_not, ih]
  rw [show start+gap+d = start+d+(2*(gap/2)+1) by omega, flip]; cases available (start+d) <;> simp

/-- Under alternating service, arbitrarily late matching windows an odd
number of winning reads apart give repeated contacts. No report or release
is assumed or concluded. -/
public theorem Scan.recurring_pairs (auth : s.Authentic target) (opened : s.config.clients connect = .ok clients)
    (routed : target.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : target.selection interpret = some c) (alternates : ∀ t, available (t+1) = !available t)
    (windows : ∃ᶠ i in atTop, ∃ gap left right, gap % 2 = 1 ∧ s.scan.Wins target i left ∧
      s.scan.Wins target (i+gap) right ∧ s.Matching target i gap left right) :
    ∃ᶠ t in atTop, s.scan.Read t ∧ target ∈ s.scan.rows t ∧
      Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available t = true := by
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨i, later, gap, left, right, odd, seen, again, same⟩ := frequently_atTop.mp windows n
  obtain ⟨d, _, read, mem, read', mem', hit | hit⟩ := Scan.paired seen again same auth opened routed selected (fun d _ => alternating_pair odd alternates i d)
  · exact ⟨i+d, by omega, read, mem, hit⟩
  · exact ⟨i+gap+d, by omega, read', mem', hit⟩

/-- At any contact, the full original comparison can be recovered from
its immutable receipt, even if interpretation forgets descriptor details. -/
public theorem Scan.Authentic.row {i : Nat} (auth : s.Authentic target) (selected : target.selection interpret = some c)
    (hit : Held.contact (s.pages clients interpret) (s.scan.key target.anchor) c available i = true) :
    target ∈ s.scan.rows i ∧ available i = true := by
  simp [Held.contact, Scan.pages] at hit; obtain ⟨row, mem, found⟩ := hit.1
  have selectionEq : row.selection interpret = some c := by
    cases lookup : clients[row.call.request.claimant]? <;> cases h : row.selection interpret <;> simp [lookup, h] at found; exact congrArg some found.2
  have pos (g : RecordedGrant) (h : g.selection interpret = some c) : g.call.key = c.key ∧ g.call.operation.toNat = c.operation := by
    cases desc : interpret g.call.request.descriptor <;> simp [RecordedGrant.selection, guard, desc] at h; split at h <;> simp at h; subst c; exact ⟨rfl, rfl⟩
  obtain ⟨k, op⟩ := pos row selectionEq; obtain ⟨k', op'⟩ := pos target selected
  exact ⟨(auth.identify mem (k.trans k'.symm) (UInt64.toNat_inj.mp (op.trans op'.symm))) ▸ mem, hit.2⟩

/-! ### Finite cursor window and query snapshots -/

section Window

variable {s : Scan K} {target : RecordedGrant} {possible : Finset K} {i start : Nat}

/-- A saved position parses as an in-range SQL tuple with a valid
inclusive bound. The marker can refer to a grant no longer held. -/
private def Scan.ValidMarker (s : Scan K) (i : Nat) : Prop :=
  markerFields (s.scan.marker i) = some (s.scan.anchor i, s.scan.cut i) ∧
  ∃ key op, decodeAnchor (s.scan.anchor i) = .ok (key, op) ∧ s.scan.lo ≤ key.request ∧ key.request ≤ s.scan.cut i ∧ s.scan.cut i ≤ s.scan.hi

omit [LinearOrder K] in
private theorem saved_round (valid : s.ValidMarker i) (pin : s.scan.pin.domain = "hydra_resource_reserved")
    {u v : World} {tail : Array RecordedGrant}
    (read : heldPage s.scan.exe s.config.ledger (s.scan.cut i) (some (s.scan.anchor i)) (s.config.realizationBatch.getD 8) s.scan.lo (some s.scan.pin) u = .ok tail v)
    (result : if tail.isEmpty then
       ∃ upper w t, s.scan.lo ≤ upper ∧ heldUpper s.scan.exe s.config.ledger (some s.scan.pin) s.scan.hi v = .ok (some upper) w ∧
         heldPage s.scan.exe s.config.ledger upper none (s.config.realizationBatch.getD 8) s.scan.lo (some s.scan.pin) w = .ok (s.scan.rows i) t ∧
         s.scan.next i = (s.scan.rows i).back?.map (fun g => markerText g.anchor upper)
      else s.scan.rows i = tail ∧ s.scan.next i = tail.back?.map (fun g => markerText g.anchor (s.scan.cut i))) :
    ∃ t, heldRound s.scan.exe s.config.ledger s.scan.hi (some (s.scan.marker i)) (s.config.realizationBatch.getD 8) s.scan.lo (some s.scan.pin) u =
      .ok (s.scan.rows i, s.scan.next i) t := by
  obtain ⟨fields, key, op, decoded, low, high, range⟩ := valid
  have lo := UInt64.le_trans low (UInt64.le_trans high range); have size := s.scan.batch; have parsed := markerFields_eq fields
  by_cases hempty : tail.isEmpty
  · simp only [hempty, ↓reduceIte] at result; obtain ⟨upper, w, t, le, latest, fresh, next⟩ := result; refine ⟨t, ?_⟩
    simp only [heldUpper, markerText] at *; apply Triple.ok_of; unfold heldRound checkLimit grantRound Hydra.Semantics.KeysetScan.readRound; simp only [parsed]
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> grind [tablePrefix, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at result; refine ⟨v, ?_⟩
    simp only [markerText] at *; apply Triple.ok_of; unfold heldRound checkLimit grantRound Hydra.Semantics.KeysetScan.readRound; simp only [parsed]
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> grind [tablePrefix, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

/-- One supplied roster, interpreted as the charged grants in the request
range. The query applies the inclusive request cut before taking the
exclusive keyset page. The target can be above the old cut. -/
public def Scan.Slice (s : Scan K) (target : RecordedGrant) (possible : Finset K)
    (cut : UInt64) (cursor : K) (visible : List K) (rows : Array RecordedGrant) : Prop :=
  ∃ roster : List RecordedGrant,
    target ∈ roster ∧ (∀ g ∈ roster, s.scan.key g.anchor ∈ possible) ∧ roster.Pairwise (fun a b => s.scan.key a.anchor < s.scan.key b.anchor) ∧
    let eligible := roster.filter fun g => decide (g.call.key.request ≤ cut)
    visible = eligible.map (fun g => s.scan.key g.anchor) ∧ rows.toList = page (fun g => s.scan.key g.anchor) cursor (s.config.realizationBatch.getD 8) eligible

private theorem Scan.Slice.project {cut : UInt64} {cursor : K} {visible : List K} {rows : Array RecordedGrant}
    (h : s.Slice target possible cut cursor visible rows) :
    (∀ k ∈ visible, k ∈ possible) ∧ visible.Pairwise (· < ·) ∧
    rows.toList.map (fun g => s.scan.key g.anchor) = page id cursor (s.config.realizationBatch.getD 8) visible ∧
    (target.call.key.request.toNat ≤ cut.toNat → s.scan.key target.anchor ∈ visible) := by
  obtain ⟨roster, held, bounded, sorted, rfl, result⟩ := h
  refine ⟨fun k mem => let ⟨g, listed, eq⟩ := List.mem_map.mp mem; eq ▸ bounded g (List.mem_filter.mp listed).1,
    List.pairwise_map.mpr (sorted.filter _), by rw [result]; simp only [page, pending, List.map_take, List.filter_map]; rfl,
    fun le => List.mem_map.mpr ⟨target, List.mem_filter.mpr ⟨held, decide_eq_true (UInt64.le_iff_toNat_le.mpr le)⟩, rfl⟩⟩

/-- Successful individual database calls in execution order. A nonempty
suffix keeps its bound. On wrap the maximum and the new first page can
come from different snapshots, each still containing the target. -/
private def Scan.Queries (s : Scan K) (target : RecordedGrant) (possible : Finset K) (i : Nat) : Prop :=
  let size := s.config.realizationBatch.getD 8; let db := s.config.ledger
  ∃ u v tail,
    heldPage s.scan.exe db (s.scan.cut i) (some (s.scan.anchor i)) size s.scan.lo (some s.scan.pin) u = .ok tail v ∧
    s.Slice target possible (s.scan.cut i) (s.scan.key (s.scan.anchor i)) (s.scan.suffix i) tail ∧
    if tail.isEmpty then
      ∃ upper w t, heldUpper s.scan.exe db (some s.scan.pin) s.scan.hi v = .ok (some upper) w ∧
        target.call.key.request.toNat ∈ s.scan.requests i ∧ IsGreatest (s.scan.requests i) upper.toNat ∧
        heldPage s.scan.exe db upper none size s.scan.lo (some s.scan.pin) w = .ok (s.scan.rows i) t ∧
        s.Slice target possible upper s.scan.bottom (s.scan.fresh i) (s.scan.rows i) ∧
        s.scan.next i = (s.scan.rows i).back?.map (fun g => markerText g.anchor upper)
    else
      s.scan.fresh i = [] ∧ s.scan.rows i = tail ∧ s.scan.next i = tail.back?.map (fun g => markerText g.anchor (s.scan.cut i))

/-- A finite run of retained cursor updates. The application must
supply the SQL ordering on canonical rows and truthful snapshots.
Stop after the first target page and its saved marker. -/
public def Scan.Window (s : Scan K) (target : RecordedGrant) (start : Nat) (possible : Finset K) : Prop :=
  s.scan.pin.domain = "hydra_resource_reserved" ∧ s.scan.bottom < s.scan.key target.anchor ∧
  s.scan.lo ≤ target.call.key.request ∧ target.call.key.request ≤ s.scan.hi ∧
  (∀ g : RecordedGrant, s.scan.key g.anchor = s.scan.key target.anchor → g.call.key = target.call.key ∧ g.call.operation = target.call.operation) ∧
  (∀ g : RecordedGrant, ∀ r, markerFields (markerText g.anchor r) = some (g.anchor, r)) ∧
  ∀ n ≤ s.scan.delay target start possible,
    (∀ j < n, s.scan.key target.anchor ∉ (s.scan.rows (start+j)).toList.map (fun g => s.scan.key g.anchor)) →
    s.ValidMarker (start+n) ∧ s.ValidMarker (start+n+1) ∧ s.Queries target possible (start+n) ∧ s.scan.next (start+n) = some (s.scan.marker (start+n+1))

/-- Ordered query snapshots and the retained bytes imply the installed
bounded scan premise. No composite round result is assumed. -/
public theorem Scan.Window.wins (window : s.Window target start possible) : s.scan.Wins target start possible := by
  obtain ⟨pin, low, fromLo, _, separate, codec, calls⟩ := window
  have member : s.scan.key target.anchor ∈ possible :=
    let ⟨_, _, _, _, ⟨_, held, bounded, _⟩, _⟩ := (calls 0 (Nat.zero_le _) (by simp)).2.2.1; bounded _ held
  refine ⟨low, fromLo, member, separate, fun n le prior => ?_⟩
  obtain ⟨here, later, ⟨u, v, tail, read, first, result⟩, saved⟩ := calls n le prior
  obtain ⟨bounded, ordered, mapped, includes⟩ := first.project; have next := later.1
  have transfer : ∀ g : RecordedGrant, ∀ r, s.scan.next (start+n) = some (markerText g.anchor r) → s.scan.anchor (start+n+1) = g.anchor ∧ s.scan.cut (start+n+1) = r :=
    fun g r eq => by have same := Option.some.inj (saved.symm.trans eq); rw [same, codec] at next; exact Prod.mk.inj (Option.some.inj next.symm)
  obtain ⟨t, round⟩ := saved_round here pin read (by
    split at result
    · rename_i empty; rw [ite_eq_left empty]; obtain ⟨upper, w, t, last, live, maximum, fresh, _, marker⟩ := result
      exact ⟨upper, w, t, UInt64.le_trans fromLo (UInt64.le_iff_toNat_le.mpr (maximum.2 live)), last, fresh, marker⟩
    · rename_i full; rw [ite_eq_right full]; exact result.2)
  refine ⟨?_, ordered, ?_, here.1, transfer, u, t, round, ?_, ?_⟩
  · intro k mem; rcases List.mem_append.mp mem with a | b
    · exact bounded k a
    · split at result
      · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result; exact second.project.1 k b
      · rw [show s.scan.fresh (start + n) = [] from result.1] at b; contradiction
  · split at result
    · obtain ⟨_, _, _, _, _, _, _, second, _⟩ := result; exact second.project.2.1
    · rw [show s.scan.fresh (start + n) = [] from result.1]; exact .nil
  · intro rs v' eq; obtain ⟨rfl, _⟩ := EST.Out.ok.inj (read.symm.trans eq); exact ⟨mapped, fun le _ => includes le⟩
  · intro v' q w' empty last; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (read.symm.trans empty)
    simp only [Array.isEmpty_empty, ↓reduceIte] at result; obtain ⟨upper, w, _, maximum, live, greatest, _, second, _⟩ := result
    obtain ⟨rfl, _⟩ := EST.Out.ok.inj (last.symm.trans maximum)
    exact ⟨upper, rfl, live, greatest, fun _ => ⟨second.project.2.2.1, second.project.2.2.2 (greatest.2 live)⟩⟩

/-- A finite cursor budget suffices for an exact charged receipt. The
headroom includes the successful update for the target page itself. -/
public theorem Scan.Window.visit (window : s.Window target start possible)
    (auth : s.Authentic target) (revision : Nat) (space : revision + s.scan.delay target start possible + 1 < 2^63) :
    ∃ d ≤ s.scan.delay target start possible, d ≤ 2 * possible.card ∧ revision + d + 1 < 2^63 ∧
      s.scan.Read (start+d) ∧ target ∈ s.scan.rows (start+d) ∧ s.scan.next (start+d) = some (s.scan.marker (start+d+1)) := by
  obtain ⟨d, le, read, mem, prior⟩ := Scan.first_row window.wins auth; obtain ⟨_, _, _, _, _, _, saves⟩ := window
  have left := possible.card_filter_le (s.scan.key (s.scan.anchor start) < ·); have right := possible.card_filter_le (· < s.scan.key target.anchor)
  unfold HeldScan.delay at le space; exact ⟨d, le, by omega, by omega, read, mem, (saves d le prior).2.2.2⟩

end Window

/-- Concrete SQLite conformance instance for the backend-neutral
`NamedRealizationConsumer.PreparedRowVisit` port, verified against
`Config.client_keys`, `Config.client_at`, `Scan.exact_row`, and
`Scan.first_row`. -/
public def sqlitePreparedRowVisit (K : Type) [LinearOrder K] :
    Hydra.Controller.NamedRealizationConsumer.PreparedRowVisit K where
  Row := RecordedGrant
  call := RecordedGrant.call
  assignment := RecordedGrant.assignment
  anchor := RecordedGrant.anchor
  Config := Config
  realizationWorkers := Config.realizationWorkers
  openClients := Config.clients
  client_keys := fun ok => Config.client_keys ok
  client_at := fun ok mem => (Config.client_at ok mem).1
  Scan := Scan K
  scanConfig := Scan.config
  verify := fun s id => verifySQLite id s.scan.exe s.config.ledger
  Read := (·.scan.Read)
  rows := (·.scan.rows)
  delay := (·.scan.delay)
  Wins := (·.scan.Wins)
  key := (·.scan.key)
  Matching := Scan.Matching
  Authentic := Scan.Authentic
  exact_row := fun win auth => Scan.exact_row win auth
  recurring_pairs := fun auth _ _ alternates windows => frequently_atTop.mpr fun n =>
    let ⟨i, later, gap, left, right, odd, seen, again, same⟩ := frequently_atTop.mp windows n
    let ⟨d, _, read, mem, read', mem'⟩ := Scan.paired_raw seen again same auth
    (alternating_pair odd alternates i d).elim (fun h => ⟨i+d, by omega, read, mem, h⟩) (fun h => ⟨i+gap+d, by omega, read', mem', h⟩)

/-- Concrete SQLite conformance instance for the backend-neutral
`NamedRealizationConsumer.Dispatch.ColdScan` port, verified against
`Cold.Stable.first`. -/
public def sqliteColdScan (K : Type) [LinearOrder K] (c : Cold) :
    Hydra.Controller.NamedRealizationConsumer.Dispatch.ColdScan (sqlitePreparedRowVisit K) where
  lo := c.lo
  hi := c.hi
  size := c.size
  roster := c.roster
  windowRows := fun i => (c.window i).rows
  Stable := c.Stable
  first := fun hk hs => Cold.Stable.first _ hs hk

end Service

end Hydra.Completion.ResourceReservedSQLite
