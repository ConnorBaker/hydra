module

public import HydraFoundationAlgebras.WithReceipts

/-! Keyed two-stage delivery ledger core types and state transitions. -/

namespace Hydra.Semantics.TwoStageLedger.Keyed

universe u v w

open _root_.Hydra.Semantics.WithReceipts (Map)

/-- Outcome of recording an entry or acknowledging it with a receipt. -/
public inductive WriteResult where
  /-- The operation first recorded this binding or receipt. -/
  | recorded
  /-- This exact value already has a durable record. -/
  | replayed
  /-- A durable binding or receipt differs from the supplied value. -/
  | conflict
  /-- The acknowledgement has no recorded occurrence. -/
  | unknown
  deriving DecidableEq, Repr

/-- One committed binding and any receipt already accepted for it. -/
@[ext]
public structure Entry (Value : Type u) (Receipt : Type v) where
  /-- Immutable binding for the entry's key. -/
  binding : Value
  /-- The exact accepted acknowledgement, if one was recorded. -/
  receipt : Option Receipt
  deriving DecidableEq, Repr

/-- Reference representation of the immutable entry at each key. -/
public abbrev State (Key : Type u) (Value : Type v) (Receipt : Type w) :=
  Key → Option (Entry Value Receipt)

section Model

variable {Key : Type u} {Value : Type v} {Receipt : Type w}

/-- Update one entry in a keyed two-stage ledger without importing `Mathlib`. -/
@[expose] public def updateEntry [DecidableEq Key]
    (state : State Key Value Receipt) (key : Key) (value : Option (Entry Value Receipt)) :
    State Key Value Receipt :=
  fun other => if other = key then value else state other

/-- Record a binding at `key` if that slot is fresh, or classify against the existing entry. -/
@[expose] public def State.record [DecidableEq Key] [DecidableEq Value]
    (state : State Key Value Receipt) (key : Key) (binding : Value) :
    WriteResult × State Key Value Receipt :=
  match state key with
  | none => (.recorded, updateEntry state key (some ⟨binding, none⟩))
  | some entry => (if entry.binding = binding then .replayed else .conflict, state)

/-- Acknowledge a binding at `key` with `receipt`, preserving the first accepted receipt. -/
@[expose] public def State.acknowledge [DecidableEq Key] [DecidableEq Value] [DecidableEq Receipt]
    (state : State Key Value Receipt) (key : Key) (binding : Value) (receipt : Receipt) :
    WriteResult × State Key Value Receipt :=
  match state key with
  | none => (.unknown, state)
  | some entry =>
    if entry.binding ≠ binding then (.conflict, state)
    else match entry.receipt with
      | none => (.recorded, updateEntry state key (some ⟨entry.binding, some receipt⟩))
      | some prior => (if prior = receipt then .replayed else .conflict, state)

/-- Project acknowledged entries to a `WithReceipts.Map`. -/
@[expose] public def State.receipts (state : State Key Value Receipt) :
    Map Key Value Receipt :=
  fun key => match state key with
    | some ⟨binding, some receipt⟩ => some ⟨binding, receipt⟩
    | _ => none

end Model

end Hydra.Semantics.TwoStageLedger.Keyed
