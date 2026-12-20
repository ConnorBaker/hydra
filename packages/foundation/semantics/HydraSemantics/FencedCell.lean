module

public import HydraFoundationAlgebras.FencedCell
public import Mathlib.Logic.Relation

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
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih step.epoch_le

/-- An epoch lower bound is all the cell can infer about a later state under the current guard. -/
public theorem steps_iff_epoch_le {before after : Cell Value} :
    Relation.ReflTransGen Step before after ↔ before.epoch ≤ after.epoch := by
  refine ⟨epoch_le_of_steps, fun le => ?_⟩
  have written : (before.install after.epoch).publish after.epoch after.observation = after := by
    simp [install, publish, Nat.max_eq_right le]
  exact written ▸ (Relation.ReflTransGen.single (Step.install before after.epoch)).tail
    (Step.publish _ after.epoch after.observation)

/-- An installed epoch fences every older publication through subsequent cell steps. -/
public theorem stale_after_install {before after : Cell Value} {stale installed : Nat}
    (older : stale < installed) (steps : Relation.ReflTransGen Step (before.install installed) after)
    (value : Value) : after.publish stale value = after :=
  after.publish_stale
    (Nat.lt_of_lt_of_le older (Nat.le_trans (Nat.le_max_right before.epoch installed) (epoch_le_of_steps steps)))
    value

/-- An old assignment passing a precheck can be superseded before an unguarded delayed write,
whereas the guarded publish leaves the state unchanged. -/
public theorem precheck_does_not_fence (before : Cell Value) (checked next : Nat)
    (precheck : checked = before.epoch) (advance : before.epoch < next)
    (oldValue newValue : Value) (distinct : oldValue ≠ newValue) :
    let current := (before.install next).publish next newValue
    let delayed := { current with observation := oldValue }
    current.observation = newValue ∧ delayed.observation ≠ current.observation ∧
      current.publish checked oldValue = current := by
  dsimp only
  have atNext : (before.install next).epoch = next :=
    Nat.max_eq_right (Nat.le_of_lt advance)
  have committed :
      (before.install next).publish next newValue = { before.install next with observation := newValue } := by
    simp [Cell.publish, atNext]
  rw [committed]
  refine ⟨rfl, distinct, Cell.publish_stale _ ?_ oldValue⟩
  change checked < (before.install next).epoch
  rw [precheck, atNext]
  exact advance

/-- At the write itself a publication preserves release order exactly when its epoch differs
from the installed one or its release is at least as new. -/
public theorem publish_preserves_iff (release : Value → Nat) (current : Cell Value)
    (epoch : Nat) (value : Value) :
    release current.observation ≤ release (current.publish epoch value).observation ↔
      epoch ≠ current.epoch ∨ release current.observation ≤ release value := by
  by_cases eq : epoch = current.epoch <;> simp [publish, eq]

/-- A delayed request passing the epoch check preserves release order across arbitrary steps
exactly when its value already has greatest release among all possible values. -/
public theorem delayed_preserves_iff (release : Value → Nat) (checked : Cell Value)
    (value : Value) :
    (∀ current, Relation.ReflTransGen Step checked current →
      release current.observation ≤ release (current.publish checked.epoch value).observation) ↔
      ∀ other, release other ≤ release value := by
  constructor
  · intro safe other
    have ok := safe ⟨checked.epoch, other⟩ (steps_iff_epoch_le.mpr (Nat.le_refl _))
    exact ((publish_preserves_iff ..).mp ok).resolve_left (fun h => h rfl)
  · intro greatest current _
    exact (publish_preserves_iff ..).mpr (.inr (greatest _))

end Cell

/-- Every update command produces a valid `Cell.Step`. -/
public theorem Update.apply_step {Value : Type*} (cell : Cell Value) (update : Update Value) :
    Cell.Step cell (update.apply cell) := by
  cases update with
  | install epoch => exact .install cell epoch
  | publish epoch value => exact .publish cell epoch value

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
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih (h.mono step)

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

/-- Handoff immediately fences every reservation request from an earlier owner. -/
public theorem handedOver [DecidableEq Value] {s t : Phase Value Request} {v expected : Version Value}
    (h : replace s v = some t) (r : Request) (old : expected.owner ≤ v.owner) :
    beginWrite t expected r = none := by
  cases s <;> simp [replace] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [beginWrite]
  split
  · rename_i eq
    have := congrArg Version.owner eq
    simp only at this
    omega
  · rfl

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

/-- After a handoff, every earlier owner's `beginWrite` stays rejected across arbitrary steps. -/
public theorem stale_after_handoff [DecidableEq Value]
    {before successor after : Phase Value Request} {expected expected' : Version Value}
    (handoff : replace before expected = some successor)
    (history : Relation.ReflTransGen Step successor after)
    (req : Request) (old : expected'.owner ≤ expected.owner) :
    beginWrite after expected' req = none := by
  have nextOwner : ownerOf successor = expected.owner + 1 := by
    cases before <;> simp [replace] at handoff
    obtain ⟨rfl, rfl⟩ := handoff
    rfl
  have newer : expected'.owner < ownerOf after :=
    (fencedHom (Value := Value) (Request := Request)).lt_of_handoff
      (show expected'.owner < ownerOf successor from by rw [nextOwner]; exact Nat.lt_succ_of_le old)
      history
  cases tried : beginWrite after expected' req with
  | none => rfl
  | some result =>
    obtain ⟨⟨_, rfl⟩, _⟩ := accepted tried
    exact (Nat.lt_irrefl _ newer).elim

end Operations

end TwoPhaseCAS

end Hydra.Semantics.FencedCell
