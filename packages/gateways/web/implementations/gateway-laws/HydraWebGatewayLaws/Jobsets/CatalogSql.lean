module

public import HydraWeb.Jobsets.CatalogSql
import all HydraWeb.Jobsets.CatalogSql

namespace Hydra.Web.Jobsets.CatalogSql

open Hydra.Jobset Hydra.Completion

/-- A pending assignment is reported exactly when a pending entry has an
assignment. Terminal decisions may still hold a reservation. -/
public theorem work_assigned (key : Key) (entry : Authorized.Entry) :
    (work key entry).assigned = some true ↔ ∃ n, entry = .pending (some n) := by
  cases entry with
  | pending current => cases current <;> simp [work]
  | _ => simp [work]

public theorem matchesGrant_iff (entry : Authorized.Entry) (g : GrantObservation) :
    matchesGrant entry g = true ↔ entry = .pending (some g.assignment) ∨
      ∃ outcome, entry = .terminal g.assignment outcome := by
  cases entry with
  | pending n => cases n <;> simp [matchesGrant]
  | _ => simp [matchesGrant]

end Hydra.Web.Jobsets.CatalogSql
