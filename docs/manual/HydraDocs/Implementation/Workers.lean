import HydraQueueLaws.DurableQueue.RealizationEnrollment
import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraNixExecution.ExecutionAuthority
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraElasticityPostgresLaws.Managed.RosterExpansion
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraElasticity.WarmPool.BlockingReason
import HydraCompletionApi.BlockingReason
import HydraEvaluationLaws.IetsStats
import HydraNixExecutionLaws.InputRetention
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraNixExecution.LaunchScope.Preparation
import HydraNixExecutionRecovery.Boundary
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecutionLaws.NixExecutionBoundary.Service
import HydraElasticityLaws.Protocol.WarmPool.Fleet
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecovery.Recovery.Core
import HydraWorkerLaws.RemoteExecution
import HydraWorkerLaws.SupervisedExecution
import HydraCompletionSQLite.ResourceReserved
import HydraAdmission.AdmissionLoop
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
import HydraAdmission.LiveAdmission
import HydraQueueSQLite.NamedRealizationConsumer
import HydraCompletionPostgresLaws.Store
import HydraSystemLaws.Placement.Pause
import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
import HydraElasticityLaws.WarmPool.Contraction
import HydraElasticityLaws.HostCapacity
import HydraElasticityKubernetesLaws.WarmPool.Readiness
import HydraElasticitySystemdLaws.WarmPool
import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
import HydraAdmission.SweepWake
import HydraElasticity.WarmPool
import HydraElasticityKubernetes.WarmPool
import HydraSystemLaws.WarmPool.Kubernetes.Readmission
import HydraElasticityLaws.WarmPool.Pressure
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraWorkerRecovery.Recovery.Admission
import HydraElasticityLaws.Protocol.WarmPool
import HydraWorker.WorkerDispatch
import HydraQueueRpcLaws.WorkerDispatch.Retirement
import HydraPlacementRpc.Grpc
import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import VersoBlueprint
import VersoManual
import HydraWorkerLaws.ExecutionAuthority.Observation
import HydraWorkerServerLaws.Grpc
import HydraAdmissionLaws.LiveAdmission
import HydraElasticityPostgresLaws.Managed.Registration
import HydraQueueLaws.DurableQueue.RegistrationAdmission
import HydraQueuePostgresLaws.Enrollment
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedRealizationConsumer

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Queue and worker execution" =>

A grant can survive controller loss. The {ref "worker-control-protocol"}[worker protocol] separates completion from release.

# Queue admission and execution
%%%
tag := "queue-admission-adapters"
%%%

:::group "queue-admission-implementation"
Queue admission and execution
:::

:::definition "durable-queue-admission" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, queue-recording-forecast, postgres-named-capacity-ledger, grpc-snapshot-planner") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.DurableQueue.run, Hydra.Scheduler.Grpc.planRemoteBefore")
Recovers pending journal preparations before planning fresh batches across interleaved evaluation and realization registrations, supporting inline or bounded remote gRPC planning (`planRemoteBefore`), named capacity vectors, and file-backed wake hints (`SweepWake.Gate`).
:::

:::theorem "fresh-admission-after-error" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, sqlite-report-admission") (lean := "Hydra.Controller.AdmissionLoop.recoverPending_covers, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.allows_iff, Hydra.Controller.NamedEvaluationMaterialization.Postgres.accepted")
Initial recovery covers every pending call and isolates authorization errors from subsequent distinct generations; realization eligibility checks provisioned routes, outputs, and supported systems (`allows_iff`), while PostgreSQL admission locks winning `pending` evaluations before stream sealing (`Postgres.accepted`).
:::

:::definition "headless-named-realization-consumer" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, postgres-named-capacity-ledger, named-authority-exchange, grpc-method-lookup") (lean := "Hydra.Completion.ResourceReservedSQLite.heldRound, Hydra.Controller.NamedRealizationConsumer.runFile, Hydra.Agent.ExecutionAuthority.openManagedWorkerAt")
Pages through held grants with pinned lineage and active scopes, dispatches matching claimants to direct or managed worker authorities, checks observed outputs before proposing completion, and retires unused or stale grants while keeping consumed permissions charged until verified quiescence.
:::

:::theorem "sqlite-held-service" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, scheduler-progress, worker-control-exchange") (lean := "Hydra.Controller.DurableQueue.HeldRound.run_ok, Hydra.Controller.NamedRealizationConsumer.poll_ok_iff, Hydra.Controller.NamedRealizationConsumer.Dispatch.Issued.eligibility_correspondence")
Bounded held rounds consider every row in the cursor window (`run_ok`, revisiting within page budgets under faithful cursor updates). Dispatches preserve the first winning grant and match registration key, cited report, origin metadata, and launch claim (`eligibility_correspondence`); completion and retirement require post-commit dispatch readback superseding the pending assignment (`poll_ok_iff`).
:::

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

:::theorem "joint-worker-command" (parent := "worker-control-implementation") (uses := "nix-static-terminal, nix-retention-registry, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.Joint.accepted_iff, Hydra.Agent.Grpc.Joint.Installed.accepted, Hydra.Agent.Grpc.Joint.Aliases.fenced")
Static joint commitments succeed iff claimant, expected selection, and command validation match (`accepted_iff`, `Installed.accepted`); sharing one terminal history across listener aliases fences new permission insertions once the terminal decision is read (`Aliases.fenced`).
:::

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-port, worker-control-session, nix-exact-publication-selection") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.Grpc.registerControl, Hydra.Controller.WorkerDispatch.Client.advance")
Checks pinned lineage, active scope, claimant, and launch descriptor/scope before maintaining a per-worker cache over Bind/Observe/Start/Complete/Revoke/ConfirmQuiescence/Settle and pairing controller sends with canonical gRPC echoes.
:::

:::theorem "worker-cache-start" (parent := "worker-control-implementation") (uses := "grpc-worker-control, named-authority-exchange, nix-realization-agent") (lean := "Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.start, Hydra.Agent.Grpc.interpreted_completion, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_paired")
Fresh journaled starts require two pending reads around prelaunch checks followed by atomic claim acquisition (`ManagedLaunch.start`); evidenced completions bind captured NAR/closure receipts to committed ledger bytes (`interpreted_completion`), and positive `settled` replies witness Bind, Revoke, quiescence confirmation, and a single ledger release (`retire_paired`).
:::

:::theorem "controller-worker-trace-refinement" (parent := "worker-control-implementation") (uses := "sqlite-held-service, worker-cache-start, managed-worker-recovery-traces, worker-control-exchange") (lean := "Hydra.Controller.NamedRealizationConsumer.TraceRefinement.start_paired_trace, Hydra.Controller.NamedRealizationConsumer.TraceRefinement.retirement_paired_trace, Hydra.Controller.NamedRealizationConsumer.TraceRefinement.supervised_quiescence_covers_effect")
Paired traces attribute each Start, Observe, and Settle exchange to the exact dispatch handle, scope, and worker; supervised fence and join receipts keep fenced physical histories empty at every later settlement cut (`supervised_quiescence_covers_effect`), while remote execution enforces pre-Start grant ordering and closed-admission drain (`RemoteExecution.History.quiet`).
:::

:::definition "managed-worker-recovery" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-settlement-quiescence, completion-store-interface, postgres-named-capacity-ledger") (lean := "Hydra.Agent.ExecutionAuthority.ManagedExecution, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.NixExecutionBoundary.execute")
Atomically binds each consumed launch permission to a unique occurrence, runs sandboxed `nix` helpers inside transient `systemd` build cgroups (or local subreaping managers) guarded by exclusive hard-link fences, persists immutable version-2 terminal transcripts after whole-group exit, and sweeps unsettled rows at startup.
:::

:::theorem "managed-nix-lifetime" (parent := "worker-control-implementation") (uses := "worker-cache-start, managed-worker-recovery, worker-settlement-quiescence") (lean := "Hydra.Agent.SupervisedExecution.checked_quiet_at_effect, Hydra.Agent.NixExecutionBoundary.completed_admission, Hydra.Usage.Pause.cpu_arbitration_refinement")
Every live execution traces to a unique prior permission issue; exclusive hard-link decisions block delayed handoffs after retirement (`completed_admission`), matching supervisor fences release only that run’s hold (`checked_quiet_at_effect`), local input retention pins derivations through quiescence (`retainsLocalInputs_of_localStore`), and CPU arbitration bounds watchdog pause/resume leases (`cpu_arbitration_refinement`).
:::

# Scaling a pool of named workers
%%%
tag := "pool-scaling-adapters"
%%%

:::group "warm-pool-implementation"
Worker pool scaling
:::

:::definition "warm-pool-controller" (parent := "warm-pool-implementation") (uses := "headless-named-realization-consumer, postgres-named-capacity-ledger, warm-pool-fleet-turn, destination-publication-authority") (lean := "Hydra.Controller.WarmPool.reconcile, Hydra.Controller.WarmPool.Postgres.Managed.openLedger, Hydra.Controller.WarmPool.Kubernetes.provider")
Reconciles desired worker replicas per claimant from baseline policy, held charges, and pressure signals under epoch-fenced launch gates, Kubernetes UID/resourceVersion preconditions, or locked systemd actuator journals (`ScopedPool.openWorker`).
:::

:::theorem "warm-pool-turns" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-fleet-turn, worker-settlement-quiescence, named-authority-exchange") (lean := "Hydra.Controller.WarmPool.Kubernetes.readmission, Hydra.Controller.WarmPool.Postgres.expandClaimants_rejects_overlap, Hydra.Controller.SchedulerPostgresHost.Group.activateGroupMemberOutcome_refines")
Turns preserve active service and gate idle contraction on uninterrupted grace and atomic close at the cumulative grant count; readmission fences delayed zero-replica patches (`readmission`), online fleet expansion rejects overlap/duplicates (`expandClaimants_rejects_overlap`), blocking-reason diagnostics are sound and complete (`diagnose_isEmpty_iff_admissible`), and host-group activation advances `openingSeq` and invalidates stale tokens across close/reopen (`activateGroupMemberOutcome_refines`).
:::
