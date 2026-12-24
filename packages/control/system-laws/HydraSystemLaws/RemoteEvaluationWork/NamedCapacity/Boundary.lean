module

public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
public import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
public import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
public import HydraQueuePostgresLaws.NamedEvaluationConsumer

/-!
# Managed evaluator execution boundary

Re-exports the boundary modules whose component theorems are pinned directly
by Blueprint claim `managed-evaluator-execution-boundary`:
- `Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Sent.command`
- `Hydra.Evaluator.ManagedIets.Detached.Authority.two_owners`
- `Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred`

(The former 3-group disjoint wrapper `execution_boundary_refinement` was
removed so independent detached-owner, PostgreSQL turnover, and gRPC overlap
claims are pinned directly without stapling unrelated states.)
-/
