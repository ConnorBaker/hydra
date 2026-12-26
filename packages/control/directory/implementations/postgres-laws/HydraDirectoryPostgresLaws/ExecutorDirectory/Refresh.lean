module

public import HydraFoundationProof.WP
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
import all HydraDirectoryPostgres.ExecutorDirectory.Refresh

/-! From a successful postgres directory refresh to the exact role comparison. -/

namespace Hydra.Controller.ExecutorDirectory.Postgres

open Hydra.Sql.Postgres (Transaction)
open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A positive comparison obtained the affirmative writer response to this
exact role, revision, instance and endpoint statement. -/
public theorem refreshed {execute id claimant expected worker address s t}
    (ok : refresh execute id claimant expected worker address s = .ok true t) :
    ∃ sql u, refreshStatement id claimant expected worker address s = .ok sql u ∧
      execute sql false u = .ok "t" t := by
  apply Triple.of_ok ok; unfold refresh; vcgen
  unfold Hydra.Sql.parseBoolIO Hydra.Sql.parseBool at *; simp_all; grind

end

end Hydra.Controller.ExecutorDirectory.Postgres
