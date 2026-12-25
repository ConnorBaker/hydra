module

public import Lean.Data.Json

/-! Applicability of a forecast to a hard planning observation. A grid
origin alone supplies no expiry. Only an explicit deadline activates a
wall-clock check, independent of the grid spacing or number of slots. -/

namespace Hydra.Scheduler

/-- Optional correlation and time restrictions supplied with a forecast. -/
public structure ForecastGuard where
  /-- Exact parent snapshot identifier, before planner-specific suffixes. -/
  snapshotId : Option String
  /-- Planning grid origin in milliseconds since the Unix epoch. -/
  originMs : Option Nat
  /-- Exclusive end of the operator-specified validity window. -/
  validUntilMs : Option Nat
  deriving DecidableEq, Repr

namespace ForecastGuard

open Lean (Json fromJson? toJson)

/-- Optional half-open UTC validity window `[originMs, validUntilMs)`. -/
public structure ValidityWindow where
  /-- Planning grid origin in milliseconds since the Unix epoch. -/
  originMs : Option Nat
  /-- Exclusive end of the operator-specified validity window. -/
  validUntilMs : Option Nat
  deriving DecidableEq, Repr

/-- Extract the optional validity window from a `ForecastGuard`. -/
@[expose] public def validityWindow (g : ForecastGuard) : ValidityWindow :=
  ⟨g.originMs, g.validUntilMs⟩

/-- A supplied identity must be nonblank and an explicit validity interval
must have both endpoints in strictly increasing order. -/
public def validate (g : ForecastGuard) : Except String Unit := do
  if g.snapshotId.any (·.trimAscii.isEmpty) then throw "blank forecast snapshotId"
  if let some deadline := g.validUntilMs then
    let some start := g.originMs | throw "forecast validUntilMs requires originMs"
    unless start < deadline do throw "forecast validUntilMs must be later than originMs"

/-- Read a forecast document or a producer configuration with a separate
grid origin. An explicit null is invalid even on an optional field. -/
public def parse (json : Json) (gridOrigin : Option Nat := none) : Except String ForecastGuard := do
  let fields ← json.getObj?
  let snapshotId ← (fields.get? "snapshotId").mapM (fromJson? (α := String))
  let origin ← (fields.get? "originMs").mapM (fromJson? (α := Nat))
  if gridOrigin.isSome && origin.isSome then throw "supply originMs only in the grid"
  let validUntilMs ← (fields.get? "validUntilMs").mapM (fromJson? (α := Nat))
  let g : ForecastGuard := ⟨snapshotId, gridOrigin <|> origin, validUntilMs⟩
  g.validate
  return g

/-- Optional fields to add to a report that already carries its grid origin. -/
public def fields (g : ForecastGuard) : List (String × Json) :=
  g.snapshotId.toList.map (fun id => ("snapshotId", toJson id)) ++
  g.validUntilMs.toList.map (fun stop => ("validUntilMs", toJson stop))

/-- Check the exact hard snapshot and any explicit half-open UTC window.
Offline forecasts without a deadline do not consult the supplied time. -/
@[expose] public def accepts (g : ForecastGuard) (snapshotId : String) (nowMs : Nat) : Bool :=
  g.snapshotId.all (fun id => !id.trimAscii.isEmpty && id == snapshotId) &&
    g.validUntilMs.all (fun stop => g.originMs.any (fun start => start ≤ nowMs && nowMs < stop))

/-- An absent clock reading can only authorize a timeless comparison. -/
@[expose] public def acceptsAt? (g : ForecastGuard) (snapshotId : String) (nowMs : Option Nat) : Bool :=
  (g.validUntilMs.isNone || nowMs.isSome) && g.accepts snapshotId (nowMs.getD 0)

/-- A forecast with an explicit deadline must match every supplied
restriction, including its inclusive start and exclusive end. -/
public theorem accepts_expiring_iff (g : ForecastGuard) (snapshotId : String) (nowMs stop : Nat)
    (expires : g.validUntilMs = some stop) :
    g.accepts snapshotId nowMs = true ↔
      (∀ id, g.snapshotId = some id → id.trimAscii.isEmpty = false ∧ id = snapshotId) ∧
      ∃ start, g.originMs = some start ∧ start ≤ nowMs ∧ nowMs < stop := by
  cases g with
  | mk id start deadline =>
    cases expires
    cases id <;> cases start <;> simp [accepts]

end ForecastGuard
end Hydra.Scheduler
