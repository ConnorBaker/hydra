module

public import HydraFoundationAlgebras.FencedCell
public import Cslib.Foundations.Relation.Preserves
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.PartialOrder

/-! Epoch-fenced mutable cells, monotonic epoch homomorphisms, and two-phase CAS handoffs. -/

namespace Hydra.Semantics.FencedCell

namespace Cell

variable {Value : Type*}

/-- A cell transition is an authority install or an atomic guarded publication. -/
public inductive Step : Cell Value → Cell Value → Prop where
  | install (cell : Cell Value) (epoch : Nat) : Step cell (cell.install epoch)
  | publish (cell : Cell Value) (epoch : Nat) (value : Value) :
      Step cell (cell.publish epoch value)

public theorem Step.epoch_le {before after : Cell Value} (step : Step before after) :
    before.epoch ≤ after.epoch := by
  cases step with
  | install epoch => exact Nat.le_max_left before.epoch epoch
  | publish epoch value =>
    by_cases authorized : epoch = before.epoch <;> simp [Cell.publish, authorized]

/-- Each finite cell history preserves or advances the current authority. -/
public theorem epoch_le_of_steps {before after : Cell Value}
    (steps : Relation.ReflTransGen Step before after) : before.epoch ≤ after.epoch := by
  have hpres : Relation.Preserves (Step (Value := Value)) (fun s => before.epoch ≤ s.epoch) :=
    fun _ _ step held => Nat.le_trans held step.epoch_le
  exact (Relation.preserves_reflTransGen_iff.mpr hpres) steps (Nat.le_refl _)

end Cell

/-- A transition system whose steps never decrease an underlying fencing epoch. -/
public structure FencedHom (State : Type*) where
  /-- Project concrete state to its fencing epoch. -/
  epoch : State → Nat
  /-- Step relation on concrete states. -/
  step : State → State → Prop
  /-- Every concrete step preserves or advances the epoch. -/
  mono : ∀ {before after}, step before after → epoch before ≤ epoch after

namespace FencedHom

variable {State : Type*}

/-- Any finite sequence of steps preserves or advances the projected epoch. -/
public theorem epoch_le_of_steps (h : FencedHom State) {before after : State}
    (steps : Relation.ReflTransGen h.step before after) : h.epoch before ≤ h.epoch after := by
  have hpres : Relation.Preserves h.step (fun s => h.epoch before ≤ h.epoch s) :=
    fun _ _ step held => Nat.le_trans held (h.mono step)
  exact (Relation.preserves_reflTransGen_iff.mpr hpres) steps (Nat.le_refl _)

/-- Any epoch strictly below a state's epoch stays strictly below after arbitrary steps. -/
public theorem lt_of_handoff (h : FencedHom State) {before after : State} {stale : Nat}
    (older : stale < h.epoch before) (steps : Relation.ReflTransGen h.step before after) :
    stale < h.epoch after :=
  Nat.lt_of_lt_of_le older (h.epoch_le_of_steps steps)

end FencedHom

/-- The `Cell` transition system forms a `FencedHom` via `Cell.epoch`. -/
@[expose] public def cellFencedHom (Value : Type*) : FencedHom (Cell Value) where
  epoch := Cell.epoch
  step := Cell.Step
  mono := Cell.Step.epoch_le

namespace TwoPhaseCAS

section Operations

variable {Value Request : Type*}

/-- Successful transitions of a two-phase CAS cell. -/
public inductive Step [DecidableEq Value] : Phase Value Request → Phase Value Request → Prop where
  /-- Acquire ownership from a matching stable version. -/
  | handoff {before after : Phase Value Request} {expected : Version Value}
      (accepted : replace before expected = some after) : Step before after
  /-- Reserve a pending write against a matching stable version. -/
  | reserve {before after : Phase Value Request} {expected : Version Value} {request : Request}
      (accepted : beginWrite before expected request = some after) : Step before after
  /-- Commit the pending write and advance the revision. -/
  | commit (before : Version Value) (request : Request) (nextValue : Value) :
      Step (.pending before request) (TwoPhaseCAS.commit before request nextValue)

/-- Every field of the CAS version must match for `beginWrite` to succeed. -/
public theorem accepted [DecidableEq Value] {s t : Phase Value Request} {expected : Version Value}
    {r : Request} (h : beginWrite s expected r = some t) :
    (∃ prior, s = .stable expected prior) ∧ t = .pending expected r := by
  cases s <;> simp [beginWrite] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨_, rfl⟩, rfl⟩

/-- Pending phases reject ownership handoffs, new reservations, and receipt lookups. -/
public theorem blocked [DecidableEq Value] [DecidableEq Request]
    (before : Version Value) (pendingReq req : Request) (expected expected' : Version Value) :
    replace (.pending before pendingReq) expected = none ∧
    beginWrite (.pending before pendingReq) expected' req = none ∧
    receipt (.pending before pendingReq) req = none :=
  ⟨rfl, rfl, rfl⟩

/-- Committing advances the revision, preventing reuse of the pre-write version while
retaining the request's receipt. -/
public theorem consumed [DecidableEq Value] [DecidableEq Request]
    (before : Version Value) (r : Request) (nextValue : Value) (req : Request) :
    let s := commit before r nextValue
    beginWrite s before req = none ∧
      receipt s r = some { before with revision := before.revision + 1, value := nextValue } := by
  dsimp only
  simp only [commit, beginWrite, receipt, ite_true, and_true]
  split
  · rename_i eq
    have := congrArg Version.revision eq
    simp at this
  · rfl

/-- The two-phase CAS transition system embeds into `FencedHom` via `ownerOf`. -/
@[expose] public def fencedHom [DecidableEq Value] : FencedHom (Phase Value Request) where
  epoch := ownerOf
  step := Step
  mono := by
    intro before after step
    cases step with
    | handoff h =>
      cases before <;> simp [replace] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Nat.le_succ _
    | reserve h =>
      obtain ⟨⟨_, rfl⟩, rfl⟩ := accepted h
      exact Nat.le_refl _
    | commit before request nextValue =>
      exact Nat.le_refl _

end Operations

end TwoPhaseCAS

namespace WithLineage

variable {Lineage Pos : Type*}

/-- Fibered preorder: `a ≤ b` iff both share the same lineage and `a.pos ≤ b.pos`. -/
public instance instPreorder [Preorder Pos] : Preorder (WithLineage Lineage Pos) where
  le a b := a.lineage = b.lineage ∧ a.pos ≤ b.pos
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Characterization of `≤` on `WithLineage`. -/
@[simp]
public theorem le_iff [Preorder Pos] {a b : WithLineage Lineage Pos} :
    a ≤ b ↔ a.lineage = b.lineage ∧ a.pos ≤ b.pos := Iff.rfl

/-- Characterization of `<` on `WithLineage`. -/
@[simp]
public theorem lt_iff [Preorder Pos] {a b : WithLineage Lineage Pos} :
    a < b ↔ a.lineage = b.lineage ∧ a.pos < b.pos := by
  constructor
  · intro h
    obtain ⟨⟨hl, hle⟩, hnot⟩ := lt_iff_le_not_ge.mp h
    exact ⟨hl, lt_iff_le_not_ge.mpr ⟨hle, fun hge => hnot ⟨hl.symm, hge⟩⟩⟩
  · rintro ⟨hl, hlt⟩
    obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
    exact lt_iff_le_not_ge.mpr ⟨⟨hl, hle⟩, fun ⟨_, hge⟩ => hnot hge⟩

/-- Elements from distinct lineages are incomparable. -/
public theorem incomparable_of_ne [DecidableEq Lineage] [Preorder Pos]
    {a b : WithLineage Lineage Pos} (hne : a.lineage ≠ b.lineage) :
    ¬ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun h => hne h.1, fun h => hne h.1.symm⟩

/-- Coverage is the converse of the fibered preorder on `WithLineage`. -/
@[simp]
public theorem covers_iff_le [Preorder Pos] {a b : WithLineage Lineage Pos} :
    a.Covers b ↔ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

/-- Coverage is transitive on any preorder within a lineage. -/
public theorem Covers.trans [Preorder Pos] {a b c : WithLineage Lineage Pos}
    (ab : a.Covers b) (bc : b.Covers c) : a.Covers c :=
  ⟨ab.1.trans bc.1, le_trans bc.2 ab.2⟩

end WithLineage

end Hydra.Semantics.FencedCell
