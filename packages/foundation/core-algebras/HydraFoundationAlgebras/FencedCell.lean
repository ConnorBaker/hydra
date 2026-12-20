module

/-! Epoch-fenced mutable cells and two-phase CAS handoffs. -/

namespace Hydra.Semantics.FencedCell

universe u v

/-- A mutable destination carrying a monotonic authority epoch and an observed value. -/
@[ext]
public structure Cell (Value : Type u) where
  /-- The currently authorized assignment epoch. -/
  epoch : Nat
  /-- The value visible to readers. -/
  observation : Value
  deriving DecidableEq, Repr

namespace Cell

variable {Value : Type u}

/-- Install an authorized epoch. An older or repeated install leaves authority unchanged. -/
@[expose] public def install (cell : Cell Value) (epoch : Nat) : Cell Value :=
  { cell with epoch := max cell.epoch epoch }

/-- Installation keeps the visible value and never lowers the authorized epoch. -/
public theorem install_eq (cell : Cell Value) (epoch : Nat) :
    cell.install epoch = ⟨max cell.epoch epoch, cell.observation⟩ := rfl

/-- Commit a value from the currently authorized epoch. -/
@[expose] public def publish (cell : Cell Value) (epoch : Nat) (value : Value) : Cell Value :=
  if epoch = cell.epoch then { cell with observation := value } else cell

/-- A publication from an older assignment leaves the entire cell unchanged. -/
public theorem publish_stale (cell : Cell Value) {epoch : Nat} (stale : epoch < cell.epoch)
    (value : Value) : cell.publish epoch value = cell := by
  simp [publish, Nat.ne_of_lt stale]

end Cell

/-- Commands updating a fenced cell. -/
public inductive Update (Value : Type u) where
  | install (epoch : Nat)
  | publish (epoch : Nat) (value : Value)
  deriving DecidableEq, Repr

/-- Apply a fenced-cell update command. -/
@[expose] public def Update.apply {Value : Type u} (cell : Cell Value) : Update Value → Cell Value
  | .install epoch => cell.install epoch
  | .publish epoch value => cell.publish epoch value

namespace TwoPhaseCAS

/-- Versioned CAS token pairing an owner epoch, a write revision, and a payload value. -/
@[ext]
public structure Version (Value : Type u) where
  /-- Generation of the controller allowed to write. -/
  owner : Nat
  /-- Monotonic write revision consumed on commit. -/
  revision : Nat
  /-- Payload carried by the versioned cell. -/
  value : Value
  deriving DecidableEq, Repr

/-- Two-phase CAS phase: stable with optional last receipt, or pending an unacknowledged write. -/
public inductive Phase (Value : Type u) (Request : Type v) where
  /-- A confirmed version with an optional last acknowledged request. -/
  | stable (current : Version Value) (receipt : Option Request)
  /-- A pending write reserved against `before`. -/
  | pending (before : Version Value) (request : Request)
  deriving DecidableEq, Repr

section Operations

variable {Value : Type u} {Request : Type v}

/-- Observe the active owner epoch in either stable or pending phase. -/
@[expose] public def ownerOf : Phase Value Request → Nat
  | .stable v _ => v.owner
  | .pending before _ => before.owner

/-- Acquire ownership by CAS on the full version, clearing any previous receipt. -/
@[expose] public def replace [DecidableEq Value] :
    Phase Value Request → Version Value → Option (Phase Value Request)
  | .stable v _, expected =>
    if v = expected then some (.stable { v with owner := v.owner + 1 } none) else none
  | .pending _ _, _ => none

/-- Reserve a write against an exact observed version. -/
@[expose] public def beginWrite [DecidableEq Value] :
    Phase Value Request → Version Value → Request → Option (Phase Value Request)
  | .stable v _, expected, request =>
    if v = expected then some (.pending expected request) else none
  | .pending _ _, _, _ => none

/-- Commit a pending write, advancing the revision and recording the request receipt. -/
@[expose] public def commit (before : Version Value) (request : Request) (nextValue : Value) :
    Phase Value Request :=
  .stable { before with revision := before.revision + 1, value := nextValue } (some request)

/-- Look up a retained receipt for an exact request. -/
@[expose] public def receipt [DecidableEq Request] :
    Phase Value Request → Request → Option (Version Value)
  | .stable v (some prior), req => if prior = req then some v else none
  | _, _ => none

end Operations

end TwoPhaseCAS

end Hydra.Semantics.FencedCell
