module

public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraDirectoryPostgres.ExecutorDirectory
import all HydraDirectoryPostgres.ExecutorDirectory
public import HydraFoundationProof.WP
import all HydraDirectoryPostgres.ExecutorDirectory.Refresh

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
  apply Triple.of_ok ok
  unfold refresh
  vcgen
  all_goals try grind

end

end Hydra.Controller.ExecutorDirectory.Postgres
