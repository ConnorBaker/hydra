module

public import HydraSqlSQLite.Client
import all HydraSqlSQLite.Client
import HydraFoundationProof.WP

namespace Hydra.Sql.SQLite

open Hydra.WP Std.WP

set_option experimental.vcgen true in
/-- A nonempty reply from an existing file requires both the result and the
trailing completion marker in one successful exchange. -/
public theorem queryLines_returned_iff (exe db : System.FilePath) (sql text : String)
    (nonempty : text ≠ "") (s t : ST.Internal.Void IO.RealWorld) :
    queryLines exe db sql false s = .ok text t ↔
      ∃ output, linesInput exe db sql s = .ok output t ∧ markedReply output text := by
  refine Triple.iff_ok ?_
  unfold queryLines markedReply run linesInput
  vcgen <;> grind

end Hydra.Sql.SQLite

namespace Hydra.Completion.Sql

export Hydra.Sql (readOnlySQLite)

end Hydra.Completion.Sql
