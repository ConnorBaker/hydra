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

end Hydra.Web.Jobsets.CatalogSql
