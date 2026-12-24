module

public import HydraWebGatewayLaws.Jobsets.ShardReattachment
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
public import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart

/-!
# Web shard runtime refinement

Re-exports the shard runtime modules whose component theorems are pinned
directly by Blueprint claim `web-shard-runtime-refinement`:
- `Hydra.Web.Jobsets.Sharded.resolved`
- `Hydra.Web.Jobsets.Sharded.observed`
- `Hydra.Controller.ShardAuthority.Delegation.Joint.protected_recovery`

(The former 3-block disjoint wrapper `web_shard_runtime_refinement` was removed
so independent gateway relocation, protected shard recovery, and shared pool
capacity claims are pinned directly without stapling unrelated states.)
-/
