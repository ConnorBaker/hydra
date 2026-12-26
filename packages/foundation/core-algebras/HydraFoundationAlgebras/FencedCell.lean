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

/-- Compare-and-swap the cell value if the current cell matches `expected`. -/
@[expose] public def cas [DecidableEq Value] (cell expected : Cell Value) (next : Value) :
    Option (Cell Value) :=
  if cell = expected then some { cell with observation := next } else none

/-- `Cell.cas` succeeds iff `cell = expected`. -/
public theorem cas_eq_some_iff [DecidableEq Value] {cell expected nextCell : Cell Value}
    {next : Value} :
    cell.cas expected next = some nextCell ↔
      cell = expected ∧ nextCell = { expected with observation := next } := by
  unfold cas
  by_cases h : cell = expected <;> simp [h, eq_comm]

end Cell

/-- A cell carrying a monotonic write revision and payload value with atomic CAS. -/
@[ext]
public structure VersionedCell (Value : Type u) where
  /-- Monotonic write revision incremented on each accepted CAS. -/
  revision : Nat
  /-- Current payload value. -/
  value : Value
  deriving DecidableEq, Repr

namespace VersionedCell

variable {Value : Type u}

/-- Compare-and-swap on exact revision, incrementing the revision on commit. -/
@[expose] public def cas (cell : VersionedCell Value) (expectedRev : Nat) (next : Value) :
    Option (VersionedCell Value) :=
  if cell.revision = expectedRev then some ⟨cell.revision + 1, next⟩ else none

/-- `VersionedCell.cas` succeeds iff the current revision matches `expectedRev`. -/
public theorem cas_eq_some_iff {cell nextCell : VersionedCell Value}
    {expectedRev : Nat} {next : Value} :
    cell.cas expectedRev next = some nextCell ↔
      cell.revision = expectedRev ∧ nextCell = ⟨expectedRev + 1, next⟩ := by
  unfold cas
  by_cases h : cell.revision = expectedRev <;> simp [h, eq_comm]

/-- A successful `VersionedCell.cas` strictly advances the revision by 1. -/
public theorem cas_revision {cell nextCell : VersionedCell Value}
    {expectedRev : Nat} {next : Value} (h : cell.cas expectedRev next = some nextCell) :
    nextCell.revision = cell.revision + 1 ∧ nextCell.value = next := by
  obtain ⟨rfl, rfl⟩ := cas_eq_some_iff.mp h
  exact ⟨rfl, rfl⟩

end VersionedCell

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

/-- A position tagged with its lineage identifier. Positions are comparable
only within the same lineage, modeling a fibered preorder over lineages. -/
@[ext]
public structure WithLineage (Lineage : Type u) (Pos : Type v) where
  /-- Lineage identity distinguishing independent histories. -/
  lineage : Lineage
  /-- Position inside that lineage's preorder. -/
  pos : Pos
  deriving DecidableEq, Repr

/-- Alias for the position field, matching promotion-position terminology. -/
public abbrev WithLineage.offset {Lineage : Type u} {Pos : Type v}
    (w : WithLineage Lineage Pos) : Pos :=
  w.pos

/-- `a` covers `b` when both lie on the same lineage and `b.pos ≤ a.pos`. -/
@[expose] public def WithLineage.Covers {Lineage : Type u} {Pos : Type v} [LE Pos]
    (a b : WithLineage Lineage Pos) : Prop :=
  a.lineage = b.lineage ∧ b.pos ≤ a.pos

public instance {Lineage : Type u} {Pos : Type v} [DecidableEq Lineage] [LE Pos]
    [DecidableRel (α := Pos) (· ≤ ·)] (a b : WithLineage Lineage Pos) :
    Decidable (a.Covers b) :=
  inferInstanceAs (Decidable (a.lineage = b.lineage ∧ b.pos ≤ a.pos))

/-- Coverage on `Nat` positions is transitive within a lineage. -/
public theorem WithLineage.Covers.trans_nat {Lineage : Type u}
    {a b c : WithLineage Lineage Nat} (ab : a.Covers b) (bc : b.Covers c) :
    a.Covers c :=
  ⟨ab.1.trans bc.1, Nat.le_trans bc.2 ab.2⟩

end Hydra.Semantics.FencedCell
