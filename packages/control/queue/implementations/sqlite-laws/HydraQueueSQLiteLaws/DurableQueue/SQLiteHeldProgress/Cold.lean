module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
public import HydraQueue.DurableQueue.Cursor
import all HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import all HydraCompletionSQLite.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress

/-! The first pass of a named realization scan, before any wrap. -/

namespace Hydra.Completion.ResourceReservedSQLite

open Controller.DurableQueue
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → EIO ε β} {b : β} {s t : Token} :
    (throw e >>= f) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem discard_ok {α : Type} {x : IO α} {s t : Token} :
    (discard x) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, hx⟩
    apply Triple.ok_of
    vcgen <;> grind

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

end

/-- A successful held read without a saved marker may have no maximum
in range. In that case it returns neither rows nor a marker. -/
public theorem held_initial {exe db : System.FilePath} {pin : Option LedgerLineage}
    {lo hi : UInt64} {limit : Nat} {s t : Token} {rows : Array HeldGrant}
    {next : Option String}
    (ok : heldRound exe db hi none limit lo pin s = .ok (rows, next) t) :
    ∃ v q, heldUpper exe db pin hi s = .ok q v ∧
      ((rows = #[] ∧ next = none ∧ v = t ∧ (q = none ∨ ∃ r, q = some r ∧ r < lo)) ∨
       ∃ r, q = some r ∧ lo ≤ r ∧ heldPage exe db r none limit lo pin v = .ok rows t ∧
         next = rows.back?.map (fun last => markerText last.anchor r)) := by
  unfold heldRound at ok
  obtain ⟨_, _, valid, ok⟩ := bind_ok.mp ok
  unfold checkLimit at valid
  split at valid
  case isFalse => rw [throw_apply] at valid; contradiction
  rw [pure_apply] at valid
  obtain rfl := (EST.Out.ok.inj valid).2
  split at ok
  case isFalse => exact False.elim (throw_bind_ne_ok ok)
  split at ok
  case isTrue => exact False.elim (throw_bind_ne_ok ok)
  unfold grantRound at ok
  dsimp only at ok
  obtain ⟨q, v, bound, ok⟩ := bind_ok.mp ok
  refine ⟨_, q, bound, ?_⟩
  cases q with
  | none =>
    dsimp only at ok
    rw [pure_apply] at ok
    obtain ⟨eq, rfl⟩ := EST.Out.ok.inj ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .inl ⟨rfl, rfl, rfl, .inl rfl⟩
  | some r =>
    dsimp only at ok
    split at ok
    · rename_i low
      rw [pure_apply] at ok
      obtain ⟨eq, rfl⟩ := EST.Out.ok.inj ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inl ⟨rfl, rfl, rfl, .inr ⟨_, rfl, low⟩⟩
    · rename_i high
      obtain ⟨_, _, got, val⟩ := bind_ok.mp ok
      rw [pure_apply] at val
      obtain ⟨eq, rfl⟩ := EST.Out.ok.inj val
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨_, rfl, UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt
        (fun h => high (UInt64.lt_iff_toNat_lt.mpr h))), got, rfl⟩

/-- The actual observation and read of one window, before visiting it. -/
public structure Window where
  /-- Observed scan position and revision check. -/
  cursor : WindowCursor
  /-- Held grants supplied by the reader. -/
  rows : Array RecordedGrant
  /-- Returned marker, if any. -/
  next : Option String
  /-- World before observing the cursor. -/
  before : Token
  /-- World at the held read. -/
  readAt : Token
  /-- World at entry to the visitor. -/
  visitAt : Token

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
@[expose] public def read (after : Option String) :=
  heldRound c.exe c.db c.hi after c.size c.lo (some c.pin)

/-- The protected inventory in the SQL ordering, starting at a row offset. -/
@[expose] public def page (offset : Nat) :=
  ((c.roster.drop offset).take c.size).toArray

/-- Finite evidence through call n. Require exact ordered SQL snapshots
on the actual read paths, including the maximum at the first read.
The next observation must see the preceding marker. Successful IO alone
does not imply that handoff. -/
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
    ∀ rows t, heldPage c.exe c.db c.upper none c.size c.lo (some c.pin) v = .ok rows t →
      rows = c.page 0
  /-- Round trips for the markers in this inventory. -/
  codec : ∀ g ∈ c.roster, markerFields (markerText g.anchor c.upper) = some (g.anchor, c.upper)
  /-- Exact suffix when reading after an observed marker. -/
  suffix : ∀ i < n, ∀ j (h : j < c.roster.length) rows t,
    (c.window (i+1)).cursor.after = some (markerText c.roster[j].anchor c.upper) →
    heldPage c.exe c.db c.upper (some c.roster[j].anchor) c.size c.lo (some c.pin)
      (c.window (i+1)).readAt = .ok rows t → rows = c.page (j+1)

variable {c} {n : Nat}

private theorem Stable.pages (s : c.Stable n) (enough : n * c.size < c.roster.length)
    (i : Nat) (h : i ≤ n) :
    (c.window i).rows = c.page (i*c.size) ∧
    (c.window i).next = (c.page (i*c.size)).back?.map (fun g => markerText g.anchor c.upper) := by
  induction i with
  | zero =>
    have ok := s.success 0 h
    dsimp only at ok
    rw [s.initial] at ok
    obtain ⟨v, q, readMax, cases⟩ := held_initial ok
    obtain ⟨rfl, ge, first⟩ := s.maximum _ _ readMax
    rcases cases with ⟨_, _, _, impossible⟩ | ⟨r, eq, _, start, marker⟩
    · rcases impossible with no | ⟨r, rr, lt⟩
      · contradiction
      · cases rr
        exact False.elim ((Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp ge))
          (UInt64.lt_iff_toNat_lt.mp lt))
    cases eq
    rw [Nat.zero_mul, marker, first _ _ start]
    exact ⟨rfl, rfl⟩
  | succ i ih =>
    have within := lt_of_le_of_lt (Nat.mul_le_mul_right c.size h) enough
    have pos := s.positive
    rw [Nat.succ_mul] at within
    let j := i*c.size + c.size - 1
    have hj : j < c.roster.length := by unfold j; omega
    have back : (c.page (i*c.size)).back? = some c.roster[j] := by
      rw [Array.back?_eq_getElem?]
      simp only [page, List.size_toArray, List.length_take, List.length_drop,
        List.getElem?_toArray, List.getElem?_take, List.getElem?_drop]
      rw [ite_eq_left (by omega), show i*c.size + (min c.size (c.roster.length - i*c.size) - 1) = j
        by unfold j; omega, List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩]
    have ok := s.success (i+1) h
    dsimp only at ok
    have saved : (c.window (i+1)).cursor.after = some (markerText c.roster[j].anchor c.upper) := by
      rw [s.handoff i h, (ih (by omega)).2, back, Option.map_some]
    rw [saved] at ok
    have full : c.page (j+1) ≠ #[] := by
      intro empty
      have eq := congrArg Array.size empty
      simp only [page, List.size_toArray, List.length_take, List.length_drop] at eq
      change min _ _ = 0 at eq
      unfold j at eq
      omega
    have nonempty (v) (e : heldPage c.exe c.db c.upper (some c.roster[j].anchor) c.size c.lo
        (some c.pin) (c.window (i+1)).readAt = .ok #[] v) :=
      full (s.suffix i h j hj _ _ saved e).symm
    obtain ⟨_, _, _, got, marker, cases⟩ := held_step
      (fun v _ _ e _ => (nonempty v e).elim) (s.codec _ (List.getElem_mem hj)) ok
    rcases cases with ⟨_, eq, rfl, _⟩ | ⟨empty, _⟩
    · rw [marker, eq, s.suffix i h j hj _ _ saved got, show j+1 = (i+1)*c.size by
        rw [Nat.succ_mul]; unfold j; omega]
      exact ⟨rfl, rfl⟩
    · subst_vars
      exact (nonempty _ got).elim

/-- The finish continuation passed to the page visitor, with no obligation
on the visitor to use it. -/
@[expose] public def finish {β : Type} (w : Window) (next : IO β) : IO β := do
  if let some token := w.next then discard <| w.cursor.advance token
  next

/-- An absent marker skips the cursor write. -/
public theorem finish_empty {β : Type} {w : Window} (empty : w.next = none) (next : IO β) :
    finish w next = next := by
  unfold finish
  rw [empty]

/-- The continuation runs after either Boolean result of the revision check. -/
public theorem finish_compared {β : Type} {w : Window} {s t : Token} {won : Bool}
    {token : String} (marker : w.next = some token)
    (compared : w.cursor.advance token s = .ok won t) (next : IO β) :
    finish w next s = next t := by
  unfold finish
  rw [marker]
  dsimp only
  have hd : (discard (w.cursor.advance token)) s = .ok () t :=
    discard_ok.mpr ⟨won, compared⟩
  rw [EIO.bind_of_ok _ hd]

/-- Each successful prefix reduces to the visitor on exactly that slice
of the roster. No completion or worker response is required. -/
public theorem Stable.offered (s : c.Stable n) (enough : n * c.size < c.roster.length)
    (i : Nat) (h : i ≤ n) {β : Type} (visit : Array RecordedGrant → (IO β → IO β) → IO β) :
    let w := c.window i
    WindowCursor.withPage c.observe c.read visit w.before =
      visit (c.page (i*c.size)) (finish w) w.visitAt := by
  dsimp only
  unfold WindowCursor.withPage
  erw [EIO.bind_of_ok _ (s.observe i h), EIO.bind_of_ok _ (s.success i h)]
  rw [(s.pages enough i h).1]
  rfl

/-- With an initially absent cursor, position k in the stable roster
is first offered at call k / size, numbering both from zero. -/
public theorem Stable.first (k : Nat) (s : c.Stable (k / c.size)) (hk : k < c.roster.length) :
    c.roster[k] ∈ (c.window (k / c.size)).rows ∧
    ∀ i < k / c.size, c.roster[k] ∉ (c.window i).rows := by
  have enough := lt_of_le_of_lt (Nat.div_mul_le_self k c.size) hk
  constructor
  · rw [(s.pages enough _ le_rfl).1]
    have member : (c.page (k / c.size * c.size))[k % c.size]? = some c.roster[k] := by
      rw [page, List.getElem?_toArray, List.getElem?_take, ite_eq_left (Nat.mod_lt _ s.positive),
        List.getElem?_drop, Nat.div_add_mod' k c.size]
      exact List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
    exact Array.mem_of_getElem? member
  · intro i hi mem
    rw [(s.pages enough _ hi.le).1] at mem
    obtain ⟨j, hj, eq⟩ := Array.mem_iff_getElem.mp mem
    have atJ : (c.page (i*c.size))[j]? = some c.roster[k] :=
      Array.getElem?_eq_some_iff.mpr ⟨hj, eq⟩
    simp only [page, List.size_toArray, List.length_take, List.length_drop] at hj
    rw [page, List.getElem?_toArray, List.getElem?_take, ite_eq_left (by omega),
      List.getElem?_drop] at atJ
    obtain ⟨valid, same⟩ := List.getElem?_eq_some_iff.mp atJ
    have sameIndex := (s.distinct.getElem_inj_iff).mp same
    have bound := le_trans (Nat.mul_le_mul_right c.size hi) (Nat.div_mul_le_self k c.size)
    rw [Nat.succ_mul] at bound
    omega

local notation "Handle" => Task (Except IO.Error Unit)
local notation "Start" => RecordedGrant → IO Unit
local notation "WaitFor" => Array (RecordedGrant × Handle) → (IO Unit → IO Unit) → IO Unit

private theorem schedule {start : Start} (rows : Array RecordedGrant) (i : Nat)
    (acc : Array Handle) (s : Token) :
    ∃ tasks t, Array.mapM.map (m := IO)
      (fun row => IO.asTask (prio := .dedicated) (start row)) rows i acc s = .ok tasks t ∧
      tasks.size = acc.size + (rows.size - i) := by
  rw [Array.mapM.map]
  split
  · rename_i lt
    let spawned := IO.asTask (prio := .dedicated) (start rows[i]) s
    obtain ⟨tasks, t, got, size⟩ := schedule (start := start) rows (i+1)
      (acc.push spawned.val) spawned.state
    refine ⟨tasks, t, bind_ok.mpr ⟨spawned.val, spawned.state, lift_base_apply _ s, got⟩, ?_⟩
    rw [size, Array.size_push]
    omega
  · exact ⟨acc, s, pure_apply _ s, by omega⟩
termination_by rows.size - i

/-- The named realization visitor up to the wait loop. The continuation
receives the paired rows and handles, then controls verification and the
cursor comparison. An issued task need not have succeeded or even run. -/
@[expose] public def submit (start : Start) (waitFor : WaitFor)
    (rows : Array RecordedGrant) (done : IO Unit → IO Unit) : IO Unit := do
  let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) (start row)
  waitFor (rows.zip tasks) done

/-- Across the first scan through the last nonempty page, the wait loops
receive exactly the original roster in order, independently of task outcomes. -/
public theorem Stable.scheduled (s : c.Stable n) (last : n * c.size < c.roster.length)
    (complete : c.roster.length ≤ (n+1) * c.size) (start : Nat → Start) :
    ∃ tasks : Nat → Array Handle,
      (∀ i ≤ n, let w := c.window i
        ∃ t, ((w.rows.mapM fun row => IO.asTask (prio := .dedicated) (start i row)) :
          IO (Array Handle)) w.visitAt = .ok (tasks i) t ∧
          ∀ waitFor : WaitFor, WindowCursor.withPage c.observe c.read (submit (start i) waitFor)
            w.before = waitFor (w.rows.zip (tasks i)) (finish w) t) ∧
      (List.range (n+1)).flatMap (fun i =>
        ((c.window i).rows.zip (tasks i)).toList.map Prod.fst) = c.roster := by
  have scheduled (i : Nat) := schedule (start := start i) (c.window i).rows 0
    (Array.emptyWithCapacity (c.window i).rows.size) (c.window i).visitAt
  choose tasks times got size using scheduled
  refine ⟨tasks, ?_, ?_⟩
  · intro i hi
    refine ⟨times i, got i, fun waitFor => ?_⟩
    rw [s.offered last i hi, ← (s.pages last i hi).1]
    unfold submit
    apply EIO.bind_of_ok
    exact got i
  · suffices ∀ k ≤ n+1, (List.range k).flatMap (fun i =>
        ((c.window i).rows.zip (tasks i)).toList.map Prod.fst) = c.roster.take (k*c.size) by
      rw [this _ le_rfl, List.take_of_length_le complete]
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have bound : (c.window k).rows.toList.length ≤ (tasks k).toList.length := by
        simp [size k]
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
        Array.toList_zip, List.map_fst_zip bound, (s.pages last k (by omega)).1,
        Nat.succ_mul, List.take_add, page, List.toList_toArray]

end Cold
end Hydra.Completion.ResourceReservedSQLite
