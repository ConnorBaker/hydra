module

public import Hydra.Web.Jobsets.Durable
import all Hydra.Web.Jobsets.Durable
public import Hydra.Completion.Sql
import Hydra.Controller.JobsetRunRegistrySql

/-! Decode a retained registration in its selected scope. Both SQL registries
return the original submission and extended launch binding. -/

namespace Hydra.Web.Jobsets.CatalogSql

open Hydra.Jobset Hydra.Completion

/-- Preserve the registered offer roster alongside the ordinary receipt. -/
public def parseRun (scope : Scope) (encoded : String) : IO (DurableReceipt × ByteArray) := do
  let some entry ← Controller.JobsetRunRegistrySql.parseLatest encoded
    | throw (IO.userError "missing catalog registration")
  let run ← readReceipt scope entry
  unless entry.2.request == (Lean.toJson run.force).compress.toUTF8 do
    throw (IO.userError "unexpected catalog submission")
  return (run, entry.2.binding)

/-- The authority's entry for one registered request. No assignment
identifies a live worker or establishes a launch. -/
@[expose] public def work (key : Key) (entry : Authorized.Entry) : Work :=
  let request := some (WorkKey.mk key.request.toNat key.generation.toNat)
  match entry with
  | .unknown => { request }
  | .pending current => { request, status := some .pending, assigned := some current.isSome }
  | .terminal _ result =>
    let status := match result with
      | .succeeded => WorkStatus.succeeded
      | .failed => .failed
      | .cancelled => .cancelled
    { request, status := some status }

/-- A pending assignment is reported exactly when a pending entry has an
assignment. Terminal decisions may still hold a reservation. -/
public theorem work_assigned (key : Key) (entry : Authorized.Entry) :
    (work key entry).assigned = some true ↔ ∃ n, entry = .pending (some n) := by
  cases entry with
  | pending current => cases current <;> simp [work]
  | _ => simp [work]

/-- Shared check for both reserved backends. A winning assignment may
be present even after the worker released its charge. -/
public def matchesGrant (entry : Authorized.Entry) (g : GrantObservation) : Bool :=
  match entry with
  | .pending (some n) | .terminal n _ => n == g.assignment
  | _ => false

public theorem matchesGrant_iff (entry : Authorized.Entry) (g : GrantObservation) :
    matchesGrant entry g = true ↔ entry = .pending (some g.assignment) ∨
      ∃ outcome, entry = .terminal g.assignment outcome := by
  cases entry with
  | pending n => cases n <;> simp [matchesGrant]
  | _ => simp [matchesGrant]

private def invalid := IO.userError "inconsistent grant observation"

private def natural (text : String) : IO Nat := do
  let some n := text.toNat? | throw invalid
  unless toString n == text do throw invalid
  return n

private def identifier (text : String) : IO UInt64 := do
  let n ← natural text
  if h : n < UInt64.size then return UInt64.ofNatLT n h
  throw invalid

/-- Decode the winning operation, claimant, assignment and reservation
flag from the authority observation. A missing winner must agree with
the entry. Both providers bind the winner to the key in their query. -/
public def observe (key : Key) (entry : Authorized.Entry) (row : String) : IO Work := do
  let observed := work key entry
  if row == "-" then
    match entry with
    | .unknown | .pending none => return observed
    | _ => throw invalid
  let [op, claimant, assignment, held] := row.splitOn ":" | throw invalid
  unless held == "0" || held == "1" do throw invalid
  let g : GrantObservation :=
    ⟨← identifier op, ← identifier claimant, ← natural assignment, held == "1"⟩
  unless matchesGrant entry g do throw invalid
  return { observed with grant := some g }

end Hydra.Web.Jobsets.CatalogSql
