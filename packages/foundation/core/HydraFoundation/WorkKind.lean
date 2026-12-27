module

public import Lean.Data.Json

/-!
# Shared work kind axis

Canonical classification of work items as either evaluation or realization,
shared across placement snapshots, phase telemetry profiles, planning, and
admission reporting without identity conversion shims.
-/

namespace Hydra

open Lean (FromJson Json ToJson fromJson? toJson)

/-- The kind of work being planned, metered, or admitted. The same worker can
host both evaluation and realization. -/
public inductive WorkKind where
  /-- Discovering work by evaluating inputs. -/
  | evaluation
  /-- Producing selected outputs of a derivation. -/
  | realization
  deriving DecidableEq, Repr, Hashable

@[expose] public def WorkKind.beq : WorkKind → WorkKind → Bool
  | .evaluation, .evaluation | .realization, .realization => true
  | _, _ => false

public instance : BEq WorkKind := ⟨WorkKind.beq⟩

public instance : LawfulBEq WorkKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

public instance : ToJson WorkKind where
  toJson
    | .evaluation => .str "evaluation"
    | .realization => .str "realization"

public instance : FromJson WorkKind where
  fromJson?
    | .str "evaluation" => .ok .evaluation
    | .str "realization" => .ok .realization
    | _ => .error "expected work kind realization or evaluation"

/-- Decode a `"kind"` field from a JSON object. When `"kind"` is absent,
default to `.realization` for legacy records; when present (including explicit
`null`), decode strictly via `FromJson WorkKind`. -/
public def WorkKind.fromObject (json : Json) : Except String WorkKind := do
  let some value := (← json.getObj?).get? "kind" | return .realization
  fromJson? value

end Hydra
