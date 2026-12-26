module

public import HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.Durable
public import HydraCompletionSql.Codec
import HydraRegistryStorage.JobsetRunRegistry

/-! Decode a retained registration in its selected scope. Both SQL registries
return the original submission and extended launch binding. -/

namespace Hydra.Web.Jobsets.CatalogSql

open Hydra.Jobset Hydra.Completion

/-- Preserve the registered offer roster alongside the ordinary receipt. -/
public def parseRun (scope : Scope) (encoded : String) : IO (DurableReceipt × ByteArray) := do
  let some entry ← Controller.JobsetRunRegistrySql.parseLatest encoded
    | throw (IO.userError "missing catalog registration")
  let run ← readReceipt scope entry
  unless entry.2.request == run.request do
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

/-- Shared check for both reserved backends. A winning assignment may
be present even after the worker released its charge. -/
public def matchesGrant (entry : Authorized.Entry) (g : GrantObservation) : Bool :=
  match entry with
  | .pending (some n) | .terminal n _ => n == g.assignment
  | _ => false

private def invalidMsg : String := "inconsistent grant observation"

private def invalid := IO.userError invalidMsg

private def identifier (text : String) : IO UInt64 := do
  let n ← Hydra.Sql.parseNatIO invalidMsg text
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
  let isHeld ← Hydra.Completion.Sql.parseBoolIO "1" "0" invalidMsg held
  let g : GrantObservation :=
    ⟨← identifier op, ← identifier claimant, ← Hydra.Sql.parseNatIO invalidMsg assignment, isHeld⟩
  unless matchesGrant entry g do throw invalid
  return { observed with grant := some g }

end Hydra.Web.Jobsets.CatalogSql
