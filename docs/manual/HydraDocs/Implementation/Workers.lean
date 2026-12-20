import HydraQueuePostgresLaws.JointRealizationConsumer
import HydraQueueSQLite.JointRealizationConsumer
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Joint
import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
import HydraWorkerServer.Grpc.Joint
import HydraSystemLaws.Store.NamedReceipt.Guard
import HydraNixExecution.Agent
import HydraNixExecution.ActivityCache
import HydraWorkerRpcLaws.Grpc.Activities.Exchange
import HydraWorkerRpcLaws.Grpc.Joint
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Replacement
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import HydraSystemLaws.Queue.WorkerDispatch.NamedObservation
import HydraNixExecution.ExecutionAuthority
import HydraWorker.ExecutionAuthority.Completion
import HydraWorker.ExecutionAuthority.CompletionHistory
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerLaws.ExecutionAuthority.Deferred
import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraWorker.ExecutionAuthority.Observation
import HydraWorkerLaws.ExecutionAuthority.Origin
import HydraWorkerLaws.ExecutionAuthority.Prelaunch
import HydraWorkerLaws.ExecutionAuthority.Reconciliation
import HydraWorkerLaws.ExecutionAuthority.Retirement
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraWorkerLaws.ExecutionAuthority.Terminal
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc
import HydraWorkerServer.Grpc.Completion
import HydraWorkerServer.Grpc
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpcLaws.Grpc.RouteCheck
import HydraNixExecution.LaunchDescriptor
import HydraNixExecutionLaws.LaunchDescriptor
import HydraWorker.LaunchDescriptor.Core
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraNixExecution.LaunchScope
import HydraNixExecutionLaws.LaunchScope
import HydraNixExecution.LaunchScope.Preparation
import HydraWorker.NamedAuthority
import HydraWorker.NamedAuthority.Completion
import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpcLaws.NamedAuthority.Grpc
import HydraWorkerRpc.NamedAuthority.Managed
import HydraWorkerRpcLaws.NamedAuthority.Managed.Codec
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraNixExecution.NamedAuthority
import HydraWorker.NamedAuthority.Worker
import HydraNixExecution.NativeResult
import HydraNixExecutionLaws.NativeResult
import HydraNixExecution.NixExecutionBoundary.Admitted
import HydraNixExecutionRecovery.Boundary
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecution.NixExecutionBoundary.Result
import HydraNixExecutionLaws.NixExecutionBoundary.Result
import HydraNixExecutionLaws.NixExecutionBoundary.Core
import HydraNixLaws.Direct
import HydraStoreNixLaws.DerivationReplica
import HydraElasticityRpcLaws.Planning.Baseline.Grpc
import HydraElasticityLaws.WarmPool.Fleet
import HydraNixExecutionLaws.NixExecutionBoundary.Retirement
import HydraNixExecutionLaws.NixExecutionBoundary.InputRetention
import HydraWorkerLaws.ExecutionAuthority.ReportCut
import HydraNixExecutionLaws.NixExecutionBoundary.Joined
import HydraNixExecutionLaws.NixExecutionBoundary.Positive
import HydraNixExecutionLaws.NixExecutionBoundary.Replay
import HydraNixExecutionLaws.NixExecutionBoundary.Service
import HydraNixExecutionLaws.NixExecutionBoundary.Admitted
import HydraNixExecutionLaws.NixExecutionBoundary.Lifetime
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecovery.Recovery.Core
import HydraWorkerRecoveryPostgres.Evidence
import HydraWorkerRecoveryPostgres.Service
import HydraWorkerRecoveryPostgres.Routing
import HydraWorkerLaws.RemoteExecution
import HydraWorkerLaws.RemoteExecution.Launch
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorker.ReservationScope.Core
import HydraWorkerLaws.SupervisedExecution
import HydraWorkerRecovery.WorkerInstance
import HydraCompletionApi.Reserved
import HydraCompletionPostgres.Launch
import HydraCompletionPostgres.ResourceReserved.Launch
import HydraCompletionPostgresLaws.ResourceReserved.Launch
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraAdmission.AdmissionLoop
import HydraAdmission.AdmissionReport
import HydraQueueSQLite.DurableQueue
import HydraQueue.DurableQueue.Capacity.Observation
import HydraQueue.DurableQueue.RegistrationBinding
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLite.DurableQueue.Pins
import HydraQueueSQLiteLaws.DurableQueue.Pins.Core
import HydraQueueNix.DurableQueue.RealizationEligibility
import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueueSQLite.DurableQueue.HeldRound
import HydraQueuePostgres.Enrollment
import HydraQueuePostgres.RegistrationPage
import HydraQueuePostgres.RegistrationPage.Cursor
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.Runtime.RegistrationAdmission.ManagedWarm.Dispatch
import HydraQueuePostgres.NamedEvaluationConsumer
import HydraQueuePostgres.NamedEvaluationMaterialization.Early
import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import HydraQueuePostgres.NamedRealizationConsumer
import HydraQueuePostgres.NamedRealizationConsumer.Execution
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.NamedRealizationConsumer.Round
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgres.HeldRound
import HydraQueuePostgres.HeldRound.Cursor
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Cold
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmission.LiveAdmission
import HydraQueue.NamedRealizationConsumer
import HydraQueue.NamedRealizationConsumer.Route
import HydraQueueSQLite.NamedRealizationConsumer
import HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
import HydraQueueNixLaws.NamedRealizationConsumer.Replay
import HydraQueueSQLiteLaws.NamedRealizationConsumer.Selected
import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
import HydraPlanning.Planning
import HydraElasticityRpc.Planning.Baseline.Grpc
import HydraSystemLaws.Planning.Baseline.Grpc.Exchange
import HydraPlanning.Planning.Baseline.Json
import HydraPlanning.Planning.Baseline.Producer
import HydraElasticityRpc.Planning.Baseline.Relay
import HydraElasticity.Planning.Baseline.Relay.Core
import HydraElasticityFiles.Planning.Baseline.Relay
import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Pressure
import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
import HydraPlanningSystemd.SystemdBaseline
import HydraAdmission.RetiringAdmission
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraAdmission.SweepWake
import HydraElasticity.WarmPool
import HydraElasticityScheduler.WarmPool.Command
import HydraElasticity.WarmPool.Fleet
import HydraElasticityLaws.WarmPool.History
import HydraElasticityLaws.WarmPool.Contraction
import HydraElasticityLaws.WarmPool.Incarnation
import HydraElasticity.WarmPool.Host
import HydraElasticity.WarmPool.Lifecycle
import HydraElasticityLaws.WarmPool.Lifecycle
import HydraSemantics.FencedCell
import HydraElasticitySystemd.WarmPool
import HydraElasticity.WarmPool.Inspection
import HydraElasticityKubernetes.WarmPool
import HydraElasticityKubernetesLaws.Directory.WarmPool.Kubernetes.Incarnation
import HydraElasticityKubernetesLaws.Directory.WarmPool.Kubernetes.Launch
import HydraSystemLaws.WarmPool.Kubernetes.Readmission
import HydraElasticityKubernetesLaws.Directory.WarmPool.Kubernetes.Rebind
import HydraElasticityKubernetesLaws.WarmPool.Readiness
import HydraElasticity.WarmPool.Pressure
import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
import HydraSystemLaws.WarmPool.Postgres.Start
import HydraElasticityLaws.WarmPool.Pressure.Verified
import HydraElasticityPostgres.WarmPool
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Election
import HydraElasticityPostgres.Managed.Intake
import HydraElasticityPostgres.Managed.Intake.Lease
import HydraElasticityPostgres.Managed.Worker
import HydraElasticityPostgres.Managed.Registration
import HydraWorkerRecovery.Recovery.Admission
import HydraElasticitySQLite.WarmPool
import HydraElasticitySQLite.WarmPool.Inspection
import HydraElasticityLaws.WarmPool.Verified
import HydraWorker.WorkerDispatch
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraQueueLaws.WorkerDispatch.GrantStart
import HydraQueueRpcLaws.WorkerDispatch.GrpcHistory
import HydraQueueRpcLaws.WorkerDispatch.Retirement
import HydraSystemLaws.Queue.NamedRealizationConsumer.TerminalRetirement
import HydraWorkerLaws.WorkerDispatch.Interval
import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraQueueRpcLaws.WorkerDispatch.GrpcObservation
import HydraWorkerLaws.WorkerDispatch.Observation
import HydraPlacementRpc.Grpc
import HydraPlacementLaws.Visits
import HydraSystemLaws.Placement.Pause.Watchdog
import HydraStore.DerivationReplica
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import HydraWorkerRpcLaws.Grpc.Revoke
import HydraWorkerRpcLaws.Grpc.Routes
import HydraPlacementLaws.Contention
import HydraQueueNixLaws.DurableQueue.EligibilityCheck
import HydraSystemLaws.Queue.DurableQueue.EligibilityLaunch
import HydraSystemLaws.Queue.NamedRealizationConsumer.Start
import HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import HydraQueueSQLiteLaws.DurableQueue.RegistrationService.Retry
import HydraQueueLaws.DurableQueue.ReportAssociation
import HydraQueueSQLiteLaws.DurableQueue.ReportGrant
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import HydraWeb.Jobsets.NamedResult
import VersoBlueprint
import VersoManual
import HydraPlacementRpcLaws.Grpc
import HydraPlanningSystemdLaws.SystemdBaseline
import HydraWorkerLaws.ExecutionAuthority.Completion
import HydraWorkerLaws.ExecutionAuthority.Observation
import HydraWorkerLaws.NamedAuthority.Completion
import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission
import HydraNixExecutionLaws.NamedAuthority
import HydraWorkerServerLaws.Grpc
import HydraWorkerServerLaws.Grpc.Completion
import HydraWorkerServerLaws.Grpc.Joint
import HydraAdmissionLaws.AdmissionLoop
import HydraAdmissionLaws.LiveAdmission
import HydraAdmissionLaws.SweepWake
import HydraElasticityLaws.WarmPool.Host
import HydraElasticityPostgresLaws.Managed.Intake
import HydraElasticityPostgresLaws.Managed.Intake.Lease
import HydraElasticityPostgresLaws.Managed.Registration
import HydraElasticitySystemdLaws.WarmPool
import HydraQueueLaws.DurableQueue.RegistrationBinding
import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import HydraQueuePostgresLaws.Enrollment
import HydraQueuePostgresLaws.HeldRound
import HydraQueuePostgresLaws.HeldRound.Cursor
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Early
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ScheduledObservation
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.Execution
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgresLaws.NamedRealizationConsumer.Round
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgresLaws.RegistrationAdmission.Identity
import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.RegistrationPage
import HydraQueuePostgresLaws.RegistrationPage.Cursor
import HydraQueueSQLiteLaws.DurableQueue.HeldRound
import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
import HydraCompletionSqlLaws.Codec

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Queue and worker execution" =>

:::table +header
* * Operation
  * Implementation
  * Limit
* * Admit work
  * {bpref "durable-queue-admission"}[Durable queue]
  * Registered offers
* * Plan placement
  * {bpref "remote-queue-placement"}[gRPC planner]
  * Ledger rechecks capacity
* * Report admission
  * {bpref "scheduler-admission-reporting"}[Admission reports]
  * Proposal, authority decision and local receipt settlement are distinct.
* * Dispatch
  * {bpref "headless-named-evaluation-consumer"}[Evaluation] and {bpref "headless-named-realization-consumer"}[realization] consumers
  * Held assignments
* * Start work
  * {bpref "grpc-worker-control"}[Worker control]
  * Local cache per worker
* * Recover a launch
  * {bpref "managed-worker-recovery"}[Managed journal]
  * Exact occurrence
* * Settle work
  * {bpref "supervised-executor-settlement"}[Executor fence]
  * All delegated work
* * Scale workers
  * {bpref "warm-pool-controller"}[Pool controller]
  * Fixed roster
:::

A grant can survive controller loss. The {ref "worker-control-protocol"}[worker protocol] separates completion from release. The {ref "check-worker-recovery"}[replacement tests] exercise recovery of the original assignment.

# Queue admission and execution
%%%
tag := "queue-admission-adapters"
%%%

:::group "queue-admission-implementation"
Queue admission and execution
:::

The {ref "named-queue-deployment"}[scheduled gateway] registers triggers and observes runs. The {ref "headless-admission-deployment"}[queue] admits evaluations and realizations. The optional {bpref "named-report-checkpoint"}[report sweep] in `hydra-scheduler execute-evaluations` registers selected outputs from {ref "evaluation-dispatch-adapters"}[evaluation reports].

:::definition "scoped-grant-admission-loop" (parent := "queue-admission-implementation") (uses := "prepared-reserved-grant") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.AdmissionLoop.reconcilePass, Hydra.Controller.AdmissionLoop.run, Hydra.Controller.AdmissionLoop.runPass")
At startup and each wake, read pending proposals first. An unreadable inventory aborts the sweep. Recover exact receipts. Confirmed absence permits resubmission under authorization through commit. Exclude initially pending generations from fresh proposals for this sweep.

Each batch considers at most one fresh offer per remaining generation. Only a policy deferral before submission permits replanning that generation. Attempts and authorization errors block it for the sweep. Concurrent controllers require unique operations and grant checks. Conflicting receipts or claimant mismatches keep proposals pending. {bpref "prepared-placement-policy-change"}[Temporary ineligibility] differs from {bpref "retiring-live-admission"}[confirmed retirement]. Started executions still require settlement.
:::

:::theorem "pending-grant-sweep" (parent := "queue-admission-implementation") (uses := "scoped-grant-admission-loop") (lean := "Hydra.Controller.AdmissionLoop.recoverPending_covers, Hydra.Controller.PreparedGrant.recoverReceipt_recorded")
Before fresh planning, `reconcilePass` passes the initial journal inventory to `recoverPending`. If that sweep returns without cancellation, its log contains a recovery result for every call in the inventory, including read errors. If the journal still holds the exact pending call and the authority returns a recorded comparison, recovery attempts to save that receipt and reports the settlement result separately.

In `lean-tests/control/LiveAdmission.lean`, SQLite rejects the settlement twice. Each restart sees the same grant, leaves the original operation pending and defers a competing proposal that arrives during receipt lookup. After writes resume, the next restart settles that grant. An arrival after the inventory read can require another sweep. The sweep cannot guarantee that calls return, future sweeps run or settlement succeeds. These remain assumptions for {bpref "scheduler-progress"}[progress].
:::

:::theorem "fresh-admission-after-error" (parent := "queue-admission-implementation") (uses := "scoped-grant-admission-loop, pending-grant-sweep") (lean := "Hydra.Controller.AdmissionLoop.after_authorization_error")
Start a pass with no pending proposals and at least two planning batches. Suppose the first batch offers a single call and authorization throws. The loop marks that entire request generation unavailable for the second planning read. If the read offers one different generation and its authorization runs the supplied action and returns the result, the pass reports both the first error and the second preparation result. Assume the cancellation checks along this path permit each step.

An authorization error can follow a committed grant. Live admission reads capacity again before planning the next batch. The second call needs its own authorization, and a submission can fail or leave a pending preparation.
:::

:::proof "fresh-admission-after-error"
Unfold the first two iterations of `reconcilePass`. The first error adds its generation to the attempted set and requests another batch. The denied-call list stays empty. The second call passes the generation checks. Its submission ends the loop with the state left by `PreparedGrant.run`.

In `lean-tests/control/LiveAdmission.lean` the first evaluation always encounters an authorization error. Stopping at that error would leave the single free slot unused on every identical first-fit sweep. The new batch omits both placements of that evaluation. Across three SQLite openings the planner refuses the new batch twice, then selects a realization. Unavailable forecast advice leaves that selection intact. The realization alone gets a grant.

In a separate run the first evaluation commits before the reply is lost and authorization throws. The second batch sees the hold. Reopening recovers the original receipt without a second grant attempt. Neither case establishes service under a persistent planner refusal or a blocked call.
:::

:::definition "scheduler-admission-reporting" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, scoped-grant-admission-loop, phase-advice-effect") (lean := "Hydra.Controller.Planning.OfferedRefinement, Hydra.Controller.Planning.candidates, Hydra.Controller.Planning.BoundSelection, Hydra.Controller.Planning.Observation, Hydra.Controller.Planning.Observation.phaseAdvice, Hydra.Controller.AdmissionReport.Session.observePlanning, Hydra.Controller.AdmissionReport.Session.finish")
Placement reports include limits, holds, elapsed planning time, comparison, local validation and bound proposals. Ready counts cover the parent snapshot. Remote windows can be smaller. Omission implies neither ineligibility nor progress.

Inline `forecastConfigured` includes manual, recorded, transfer and live advice. External planning always reports `remote`. Both validate the hard plan first. File adapters, live probes and `Measured.refine` report `phaseAdvice` only for nonempty selections bound to original calls. Initial failure, empty batches, failed binding or disabled advice omit it. Transport failure without a second plan gives `unavailable`, including malformed replies.

The packaged `hydra-scheduler reconcile` command supplies worker locality probes. Using `Measured.refine` requires a Lean caller to supply the live comparison callback.

Admission reports separate authority disposition from caller receipt settlement. Operation identity joins proposal, submission and recovery across sweeps and restarts. Output failure can lose reports. Dispatch, execution and release need separate evidence.
:::

:::definition "live-first-grant-admission" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, scoped-grant-admission-loop, pending-grant-sweep") (lean := "Hydra.Controller.LiveAdmission.evaluations, Hydra.Controller.LiveAdmission.realizations, Hydra.Controller.LiveAdmission.observeOffersUsing, Hydra.Controller.LiveAdmission.runUsing, Hydra.Controller.LiveAdmission.run")
Each sweep recovers preparations and checks exact placements against durable evaluation and realization registrations. Each replan excludes deferred calls, rereads holds and assignments and validates a new batch. Held completions consume capacity. Inventory bounds the batch count. The caller authorizes eligibility. The authority checks named charges, capacity and expected assignment at reservation.

In SQLite tests, a concurrent hold fills the pool between batches. After release, two denied evaluation offers leave room for a realization in the same sweep. A separate four-sweep fixture gives first fit and HiGHS the same evaluation and realization offers in fresh scheduler processes. A competing hold between planning and reservation causes the same capacity refusals. With either planner, reconciliation recovers the original journal entry and admits a fresh pair after release. {bpref "scheduler-progress"}[Progress under churn] remains open.
:::

## Checking eligibility before placement

:::theorem "named-realization-eligibility" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, provisioned-worker-launch-scope") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.Policy.allows_iff")
Checking system compatibility only at launch can charge a slot needed by a compatible route.

For realization keys, success iff the descriptor selects a provisioned claimant, profile and route and its resolver returns a checked observation between the specified IO states. The graph must declare the output and require a supported system. Evaluation keys bypass this check.
:::

:::definition "named-realization-eligibility-adapter" (parent := "queue-admission-implementation") (uses := "named-realization-eligibility") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.read, Hydra.Controller.DurableQueue.RealizationEligibility.Selection, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.select, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.withResolver, Hydra.Agent.LaunchScope.Launch.inspect")
Optional filtering precedes planning. Authorization rechecks exact calls, including unanswered preparations. Recorded grants bypass rechecking. Unavailable evidence can block preparations. Workers verify launches independently at origin.
:::

:::theorem "shared-derivation-entry" (parent := "queue-admission-implementation") (uses := "named-realization-eligibility-adapter") (lean := "Hydra.Agent.ObservedDerivation, Hydra.Agent.ObservedDerivation.same_entry")
At one metadata client and logical store directory, equal replies and derivation basenames identify the same checked entry. Each selected output still needs a declaration and agreement on mutually known paths. Checking `out` leaves `dev` unresolved.
:::

:::definition "batch-derivation-reads" (parent := "queue-admission-implementation") (uses := "shared-derivation-entry, live-first-grant-admission") (lean := "Hydra.Agent.DerivationReader, Hydra.Agent.readDerivationBatch, Hydra.Agent.LaunchScope.Launch.inspectUsing, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.forOffers, Hydra.Controller.LiveAdmission.runUsing")
Each batch, including a replan, opens a reader with a fixed Nix executable. Sequential requests sharing metadata client, logical store directory and derivation path reuse a parsed reply. Failed reads, malformed documents and missing derivations force rereads. Route, output and system checks remain per offer.

Reuse assumes immutable metadata. The theorem assumes equal replies and imposes no reader lifetime. Submission uses the original resolver afresh. Custom resolvers control their own reads.
:::

:::theorem "named-realization-citation-check" (parent := "queue-admission-implementation") (uses := "batch-derivation-reads, named-realization-eligibility") (lean := "Hydra.Controller.DurableQueue.hasExactOffer, Hydra.Controller.DurableQueue.RealizationEnrollment.Citation, Hydra.Controller.DurableQueue.RealizationEnrollment.citation, Hydra.Controller.DurableQueue.RealizationEnrollment.Citation.matchesWork, Hydra.Controller.DurableQueue.RealizationEnrollment.filter, Hydra.Controller.DurableQueue.RealizationEnrollment.exact_offer_iff, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.cited, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.rechecked")
For a named registration with a decoded `headlessReport`, a first grant proposal passes the filtered offer check exactly when its operation, claimant and charged descriptor match a registered alternative and its launch matches the citation. The checks compare the segmented job name, ordinal, output, derivation, origin store and unique selected entry, including a path that is still unknown.

If the batch check and authorization both succeed for the same realization call and policy, they select the same launch request, scope and metadata client. The two derivation observations can differ.
:::

The SQLite fixture offers `out` and `dev` for a citation selecting `dev`. Only `dev` earns a grant. An unanswered preparation for `out` stays pending on a paged retry. Direct registrations without this citation retain their own selection identities.

:::theorem "named-realization-producer-citation" (parent := "queue-admission-implementation") (uses := "named-realization-citation-check") (lean := "Hydra.Controller.DurableQueue.RealizationEnrollment.cites, Hydra.Controller.DurableQueue.RealizationEnrollment.Attributed, Hydra.Controller.DurableQueue.RealizationEnrollment.attributed, Hydra.Controller.DurableQueue.PostgresEnrollment.checkedRealization")
A successful PostgreSQL realization enrollment check reads the retained intent by key. Its evidence supplies the named alternative with the exact operation, claimant and charged worker descriptor. When that evidence carries `firstEvaluation`, the decoder also recovers the charged evaluator descriptor and compares the `headlessReport` against it. The cited invocation and attempt are the producer’s decimal coordinates. The journal authority and decoded binding agree with that producer too. The binding includes the evaluator’s operation token and profile bytes.

In `lean-tests/control/SuccessorSelection.lean`, a successor at attempt one supplies a valid offer under its original parent at attempt zero. Changing only the cited invocation, attempt, authority or binding removes that offer. Substituting the predecessor’s charged descriptor also fails. A managed or predecessor marker requires the independent producer evidence.
:::

A standalone SQLite citation can identify invocation 57 under logical parent 1, as in `lean-tests/gateways/RemoteEvaluationAdmission.py`. The parent alone cannot establish the producer. Authenticate the retained descriptor, grant operation and assignment, and original report independently.

:::theorem "registration-binding-at-submission" (parent := "queue-admission-implementation") (uses := "durable-queue-admission") (lean := "Hydra.Controller.DurableQueue.RegistrationOrigin, Hydra.Controller.DurableQueue.RegistrationSourceView, Hydra.Controller.DurableQueue.RegistrationAuthorization, Hydra.Controller.DurableQueue.RegistrationBinding, Hydra.Controller.DurableQueue.RegistrationBinding.permitted, Hydra.Controller.DurableQueue.RegistrationBinding.verify, Hydra.Controller.DurableQueue.RegistrationBinding.verified, Hydra.Controller.DurableQueue.SQLiteIdentity.openBinding, Hydra.Controller.DurableQueue.SQLiteIdentity.observe, Hydra.Controller.DurableQueue.SQLiteIdentity.authorize, Hydra.Controller.DurableQueue.ReportGrant.opened")
After matching enrollment and before preparing a proposal, the scheduler checks the evaluation and realization identities it captured at startup. Successful verification observes that pair at the source, then reads the same pair and original activation at the ledger. An existing source pin must survive. A source opened without a pin may gain one only for the scheduler’s own activation.

The SQLite opener supplies the registration file for the first read and the ledger file and reservation lineage for the second. The ledger checks its lineage in the same transaction as the reverse binding and worker scope. The two files have separate reads. Protect the opened histories, append-only registrations and proposal journal through grant commit. A copy retaining all identities still needs writer fencing.

In `lean-tests/gateways/DurableQueueIdentity.lean`, the original scoped queue admits its proposal. Replacing a file at the same path between planning and submission can change one registration identity, the reverse binding, the reservation lineage or the worker activation, or remove the pin. Each case prevents preparation and reservation.
:::

:::theorem "joint-report-registration" (parent := "queue-admission-implementation") (uses := "named-report-checkpoint, report-materialization-contract") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Joint.project, Hydra.Controller.NamedEvaluationMaterialization.Joint.rendered, Hydra.Controller.NamedEvaluationMaterialization.Joint.openRounds, Hydra.Controller.NamedEvaluationMaterialization.Joint.read, Hydra.Controller.NamedEvaluationMaterialization.Joint.Checked, Hydra.Controller.NamedEvaluationMaterialization.Joint.read_checked")
For an explicit family in a protected SQLite evaluator enrollment, a successful joint read observes one matching intent and key at the original attempt and segmented job name. Its citation uses the checkpointed first positive answer and the registered evaluator grant. The selected rows give every requested name in order and preserve its unique reported path or absence of a literal. The saved coverage includes this exact registration and key.
:::

:::proof "joint-report-registration"
Invert the checked read through the queue pin, registered evaluator schedule, enrollment check, parent inventory and first answer. Compare the reconstructed citation with the registered bytes, then check that the checkpoint covers the same key. The projection requires exactly one row per requested name. Other declared outputs remain in the original report.

In `lean-tests/gateways/RegistrationPages.lean`, interrupt the checkpoint after registering `dev,out` on a job with a third output. Reading fails until replay restores coverage for the same key. Removing a requested output yields no partial registration. Changing the key, ordinal, selection, enrollment or coverage prevents confirmation. Injecting a scalar offer leaves its proposal pending under both ordinary and paged recovery.

*Open obligation.* Protect the evaluator, registry and ledger across the separate reads. This check concerns one recorded attempt and its schedule. It gives no new authority to dispatch the family. The {bpref "joint-scheduler-visit"}[explicit scheduler visit] additionally requires a protected target in the original policy.
:::

:::theorem "joint-scheduler-visit" (parent := "queue-admission-implementation") (uses := "joint-report-registration, joint-worker-command") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Joint.readJob_checked, Hydra.Controller.DurableQueue.RegistrationAdmission.guardGrant_checked, Hydra.Controller.JointRealizationConsumer.reconcile, Hydra.Controller.JointRealizationConsumer.Binding.verify, Hydra.Controller.JointRealizationConsumer.execute, Hydra.Controller.JointRealizationConsumer.Client.call, Hydra.Controller.JointRealizationConsumer.Client.correlated, Hydra.Controller.JointRealizationConsumer.Client.Committed, Hydra.Controller.JointRealizationConsumer.Client.Handoff, Hydra.Controller.JointRealizationConsumer.Client.Settled, Hydra.Controller.JointRealizationConsumer.Client.visit_settled, Hydra.Controller.JointRealizationConsumer.Client.Historical, Hydra.Controller.JointRealizationConsumer.Client.visit_historical")
A scheduler visit reporting settlement or historical evidence recovered one original winning grant. The fresh branch observed that dispatch held and runnable, then proposed the exact selection returned ready. The recovery branch read the recorded success directly. Both branches reread the same success in the ledger and checked the worker’s historical reply against that reference.

*Settlement.* The visit observed the hold, requested retention, saved the returned successor and read it back before seeking settlement. The worker returned a settled outcome. A final read observed the same success and the original hold absent.

*Historical evidence.* The visit observed the hold absent and read the exact saved successor for that dispatch and reference. The successor passed the caller’s retention predicate. This can happen after a lost settlement reply or when another caller settles between a fresh commitment and the hold check. These observations identify neither the settling party nor current artifact availability.
:::

:::proof "joint-scheduler-visit"
Invert the visit through the grant receipt, readiness or terminal read, and the common historical check. The checked port matches each reply with its command. Split on the original hold. While held, an unknown or busy settlement cannot establish the last step. With the hold absent, the caller validates the saved successor without requesting fresh retention. A missing or mismatched record cannot support historical replay.

The SQLite adapter rechecks the protected registration and projects the same typed job for its single placement. Its dedicated evidenced unit pool binds back to the source histories. The existing planner charges one unit per family and the authority rechecks capacity when granting. The registration check runs before preparation and again before grant, including on pending retries. No scalar grant enters this path.

In `lean-tests/gateways/RegistrationPages.lean`, mismatched source pins, a wrong successor key, interrupted receipt persistence and a peer claiming settlement while the hold remains all fail. A controlled peer hides commit, retention and settlement replies. Repeated visits preserve the original reference and successor.

The {ref "check-joint-scheduler"}[packaged scheduler check] staged a protected evaluator report. The scheduler obtained one realization grant, reached settlement through the systemd worker and recovered the same reference and successor after worker restart.

*Open obligation.* The theorem concerns observations of the supplied ports. Establish correspondence to the protected histories, authenticated peer, immutable registry and live store across calls. Keep the original source, target pins and writer authority stable through each effect. A copy of the same history requires independent fencing. This single enrollment visit gives no automatic discovery, fairness, generated-chain support or remote publication.
:::

:::theorem "joint-scheduler-projection" (parent := "worker-control-implementation") (uses := "joint-scheduler-visit, joint-observation-exchange, authority-call-retry, joint-worker-command") (lean := "Hydra.Controller.JointRealizationConsumer.Projection.Link, Hydra.Controller.JointRealizationConsumer.Projection.Paired, Hydra.Controller.JointRealizationConsumer.Projection.Exchange, Hydra.Controller.JointRealizationConsumer.Projection.Paired.exchange, Hydra.Controller.JointRealizationConsumer.Projection.Exchange.served, Hydra.Controller.JointRealizationConsumer.Projection.Exchange.readback, Hydra.Controller.JointRealizationConsumer.Projection.Winner, Hydra.Controller.JointRealizationConsumer.Projection.Commit, Hydra.Controller.JointRealizationConsumer.Projection.settled, Hydra.Controller.JointRealizationConsumer.Projection.historical, Hydra.Controller.JointRealizationConsumer.Projection.Cut, Hydra.Controller.JointRealizationConsumer.Projection.cuts, Hydra.Controller.JointRealizationConsumer.Projection.visit_missing, Hydra.Controller.JointRealizationConsumer.Projection.hidden_commit, Hydra.Controller.JointRealizationConsumer.Projection.recovered, Hydra.Controller.JointRealizationConsumer.Projection.replay, Hydra.Controller.JointRealizationConsumer.Projection.held_replay, Hydra.Controller.JointRealizationConsumer.Projection.crossed, Hydra.Controller.JointRealizationConsumer.Projection.distinct_read")
Pair each checked scheduler reply with the installed worker invocation for its exact request. A settled or historical visit then gives both projected roles for each call in order, on the handle reconstructed from one winning receipt. The worker’s historical reply uses its own protected terminal record and successful ledger read. The caller checks its ledger independently.

A missing commitment reply after readiness leaves the visit unobserved. Given a separately witnessed worker acceptance, a cut before application and a cut after that application have the same caller labels. On a successful retry under the same route, retain the original winning assignment and successful decision through the first ledger read. The visit recovers the same handle and reference and proceeds directly to a new historical read. A held retry continues through retention and settlement. A retry observing no hold checks the saved successor.
:::

:::proof "joint-scheduler-projection"
Apply the {bpref "joint-observation-exchange"}[exchange projection] to each checked call using the paired service execution as the reply relation. Thread the scheduler’s state through these exchanges and the intervening ledger and receipt checks. A reply citing a different logical request fails. Two different historical references could each pass a permissive checker, but one ledger read cannot return both.

For an attempted commitment, project both connection traces after hiding the application step. Supplying the installed acceptance identifies an invocation of guarded completion, which may itself have replayed a prior decision. A missing reply alone cannot establish that the worker received a request. For either retry outcome, the preserved terminal read excludes the pending branch. The new read has its own session.

*Open obligation.* Authenticate each pairing, including invocation freshness on identical requests. Preserve the grant, terminal and registry histories across replacements. Establish physical quiescence separately and keep the successor active through settlement and use. The final hold observation alone gives neither guarantee.
:::

:::theorem "report-association-eligibility" (parent := "queue-admission-implementation") (uses := "named-report-receipt-origin, named-realization-citation-check") (lean := "Hydra.Controller.DurableQueue.ReportAssociation.Producer, Hydra.Controller.DurableQueue.ReportAssociation.Lookup, Hydra.Controller.DurableQueue.ReportAssociation.Faithful, Hydra.Controller.DurableQueue.ReportAssociation.First, Hydra.Controller.DurableQueue.ReportAssociation.Eligible, Hydra.Controller.DurableQueue.ReportAssociation.eligible, Hydra.Controller.DurableQueue.ReportAssociation.crossed_assignment")
Take one indexed registration receipt for a job’s first answer at its name. Require a positive answer and a faithful decoding of the derivation and complete output list. Supply a protected association from the realization authority’s child request and generation to the original evaluator authority, comparison and assignment. A later lookup must return that association and read a valid extension of the registry that recorded the receipt.

An eligible proposal then names the same registered intent, including the original ordinal and evidence. A single offered operation, claimant and charged descriptor supplies the selected output, cited origin store and reported path constraint. Change only the evaluator assignment while keeping every byte of the intent and proposal. The work comparison still passes. The original lookup cannot confirm the changed assignment.

The two authorities can use independent keys. A provider must authenticate their association and preserve the registration history. Eligibility alone neither reserves capacity nor authorizes Start.
:::

:::theorem "registered-report-grant" (parent := "queue-admission-implementation") (uses := "named-report-append-retry, named-realization-citation-check, registration-binding-at-submission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.receipts, Hydra.Controller.DurableQueue.ReportGrant.Submitted, Hydra.Controller.DurableQueue.ReportGrant.Continued, Hydra.Controller.DurableQueue.ReportGrant.Submitted.receipt")
The completed registration loop supplies one ordered parent receipt per due selection using the actual prior answers. It needs no checkpoint acknowledgment. Take a parent intent and its key from those receipts. Consider a submission for that realization key that reports a granted assignment in the paged named queue without withdrawals. Assume the registry reflects its replies, the lookup after the route check reads a valid continuation of that history, and the retained evidence decodes with its report citation.

The scheduler reread the exact intent, including its ordinal and evidence, by key. A registered alternative supplied the proposed operation, claimant and charged descriptor, with the cited job, output and derivation. The route check passed, as did any configured eligibility check and the ledger check. Preparation returned pending, the reservation succeeded and the authority returned that assignment for the same proposal. A grant can replay a previous comparison.

In the native scheduler fixture a one-entry registration page leads to a realization grant while the report checkpoint still awaits retry. Replaying a longer report page preserves the key, assignment, launch descriptor and resource demand.
:::

Pair the observations with the actual registration and admission calls. Registry continuity, the original producer and the report’s provenance require independent evidence. The proposal alone identifies neither a physical worker nor an execution.

:::theorem "registered-direct-launch" (parent := "queue-admission-implementation") (uses := "registered-report-grant, named-staged-task, worker-footprint-selection") (lean := "Hydra.Controller.DurableQueue.ReportGrant.Submitted.staged, Hydra.Controller.DurableQueue.ReportGrant.checked_path, Hydra.Controller.DurableQueue.ReportGrant.measured_route")
Take a {bpref "registered-report-grant"}[registered grant] with eligibility enabled. Pair its exact key, operation, claimant, assignment and charged descriptor with a fresh successful Start on a named worker using `selectWork`, `checkLaunches`, a bound instance and dynamic direct staging. The provisioned profile resolves the work on that worker.

The policy’s configured resolver returned a checked observation for the registered selection and metadata client. After checking the dispatch was current, the worker staged the cited derivation. The receiving observation matched the advertised table at receipt. The worker checked the selection again at its configured origin, found the exact local entry still pending, acquired the instance claim and posted the selected action. Each observed system passed its own allowlist. The observations need not agree on the system or the full derivation. Where the report and a declaration both supply a path, they agree. An unknown report path leaves room for different literal declarations.

An earlier successful direct footprint for this proposal identifies the same selection and logical receiving store even if the scheduler policy, worker table or cache changes. Its byte count concerns that earlier observation only. Neither the grant nor the Start needs a measured cost.
:::

Replacing the worker store under one selector can leave the scheduler’s separate metadata check passing. Conversely, a direct copy can populate the receiver before the worker rejects an unsupported system. A derivation query alone cannot establish physical registration, particularly with a separate evaluation store.

:::theorem "registered-worker-start" (parent := "queue-admission-implementation") (uses := "registered-direct-launch, headless-named-realization-consumer, named-worker-selected-client, named-worker-control-projection") (lean := "Hydra.Controller.NamedRealizationConsumer.poll_started, Hydra.Controller.NamedRealizationConsumer.recovered_start, Hydra.Controller.NamedRealizationConsumer.scope_does_not_fix_history")
The SQLite realization visit recovers the exact grant and checks its held charge, descriptor and current dispatch. A successful advance reporting a fresh Start contains a successful Bind and a checked pending observation of that handle. The configured claimant selects the transport, and the controller rereads the protected history and scope before sending Start.

Pair that send with the installed gRPC callback in the same reservation history. The callback checked the claimant and descriptor and the worker returned `started` for that exact handle. A journaled worker also supplies the acquisition and handoff. When the proposal and worker meet the {bpref "registered-direct-launch"}[staging proof] premises, this Start supplies its launch observation. If the next dispatch read still matches and the advance found no local result, the row task returns normally.

Two distinct histories can both pass the local check for the same scope and claimant. Supply the common history and exact delivery independently. The worker checks the charged launch. The {bpref "named-realization-producer-citation"}[producer comparison] takes place during admission where the registration also supplies evaluator work.
:::

:::theorem "managed-group-dispatch" (parent := "queue-admission-implementation") (uses := "managed-group-admission, postgres-placement-set-observation") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.checkedOwner, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.Winner, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.transfer, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.Delivered, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.command_checked, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.Delivered.scheduled, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.Active, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.active_dispatch")
When a {bpref "managed-group-admission"}[grouped visitor] reports active work, it recovered the original grant receipt and sent a bind for the winning operation at assignment zero. Each command that returns a worker reply checks the original registration, placement identifier and worker name again. With the scheduled callback installed, the evaluator inspection returned the same selected intent and child key as the {bpref "postgres-placement-set-observation"}[grouped read]. Exactly one enrolled alternative has the dispatched operation.
:::

:::proof "managed-group-dispatch"
Follow the grant lookup through the completion read and connection to the bind. For each answered command, follow the enrollment read through authentication and the grouped comparison. Match the charged row to the unique winning index, then follow the owner check and a separate pending winner read to the transport. Terminal shortcuts and superseded holds need no bind.

In `ManagedWarmGroup.lean`, both charged winners reach the simulated listener. After connection, changing the operation, actor or execution occurrence blocks the next command before transport. Restoring the original values lets it through. The test uses PostgreSQL launch permissions and substitutes the evaluator and listener. Separate calls can see different actors. The proof does not authenticate a network peer or establish physical execution.
:::

:::theorem "named-realization-eligibility-correspondence" (parent := "queue-admission-implementation") (uses := "registered-worker-start, managed-group-dispatch") (tags := "open-obligation")
*Open obligation.* Authenticate the registration for the key, its cited evaluator grant and report, and the metadata used for the worker origin. Supply binding continuity between admission and grant recovery, and tie the paired callback to the physical worker. Establish stable capabilities through commit, fresh authorization across replans and retention from receipt to use. A successful check alone cannot guarantee reachability or build features.

For {bpref "managed-group-dispatch"}[grouped PostgreSQL dispatch], establish that the evaluator inspection and the destination reads refer to the protected histories at deployment. Relate the checked command to the actual serving instance and its launch claim, including attempts that lose their replies.
:::

## From proposals to durable grants

:::definition "retiring-live-admission" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, sqlite-prepared-placement-retirement, prepared-placement-policy-change") (lean := "Hydra.Controller.RetiringAdmission.run")
For each pending operation, confirmed absence permits an authorized permanent withdrawal. Exact retirement excludes it from pending and fresh offers. Other live preparations still block the generation. A lost reply blocks it for this sweep. Later sweeps read the retained fence.

Settle any returned comparison as a receipt, preserving the assignment and hold of a concurrent winner. Until typed archival, every sweep rereads retired entries and tombstones. SQLite cases cover temporary deferral, lost retirement replies, two pending operations per generation and a grant between lookup and retirement.
:::

:::definition "durable-queue-admission" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, retiring-live-admission, phase-advice-fallback, phase-forecast-feed, phase-forecast-guard") (lean := "Hydra.Controller.DurableQueue.refineForecastAt, Hydra.Controller.DurableQueue.refineForecast, Hydra.Controller.DurableQueue.withForecast, Hydra.Controller.DurableQueue.planLocal, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.runFile, Hydra.Controller.DurableQueue.SQLiteIdentity.bind, Hydra.Controller.DurableQueue.SQLiteIdentity.checkLedger")
Enrollment fixes eligible workers and grant inputs. By default, the queue interleaves evaluation and realization registrations. Each process starts with evaluation and alternates which class goes first. With `registrationPageSize`, each pass takes fresh work from one source. Replay rechecks scope before preparation or submission.

SQLite binds both registration role identities before admission. Moving the database preserves access. Replacing it with independent registrations fails even at the same path and numeric keys. Unbound requests or preparations require migration.

Independent ledgers may share an unpinned headless source under its deployment policy. The {bpref "web-named-queue"}[scheduled gateway] pins its source to one named ledger. After reading enrollment, every submitting scheduler rechecks the pin, including a unit scheduler opened before activation. On one protected, append-only history, first activation requires both enrollment tables to be empty under its write lock. Observing an enrollment rules out a later first activation.

Optional unit-pool withdrawals identify complete first-grant calls. Pending calls block alternatives until confirmed retirement. Defer fresh matches before preparation. Deny mismatched payloads. Missing enrollment leaves preparations live. Once initialized, retirement requires the typed adapter across restarts, even with an empty policy.

Inline and remote planners require a valid hard plan. Select at most one of `forecast`, `recordingForecast`, `localityForecast`, `workerLocality` or a library comparison. Advice requires every alternative’s vector for each selected request. Check request, alternative, kind and any machine. Missing kind defaults to realization in raw forecasts. Duplicate pairs or unreadable files disable comparison.

For nonempty plans the manual {bpref "phase-forecast-guard"}[forecast guard] checks any identifier against the original hard snapshot. Remote windows and forecast projections have separate identifiers. Expiring files require nondecreasing wall times inside the validity interval before and after comparison. Missing times, malformed guards or mismatches preserve the first plan. In the `DurableQueue.lean` fixture, a clock moving from 19 to 10 milliseconds within `[10, 20)` gives `unavailable`. Two readings of 19 allow the proposed placement change. These checks compare samples within one planner call. They cannot detect changes between samples or across calls.

The queue adds forecast dimensions and calls the same planner. Failure, partial answers or changed selection order preserve the first plan. The authority rechecks capacity and assignment. Dispatch and settlement consume recorded admissions separately.

Three executable invocations recover the ledger, change placement under advice, enforce quota and admit after release despite unavailable advice. Overlapping registration keys fail startup before opening the authority.
:::

:::definition "named-capacity-observation" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, named-capacity-headroom") (lean := "Hydra.Controller.DurableQueue.Capacity.observeNamed")
The planner reads named limits and current holds from the supplied reservation store. It aligns each offered demand to the returned resource order. An omitted dimension contributes zero. The writer rechecks the original descriptor and capacity at grant time.

`NamedAdmission.lean` runs the admission loop against the {bpref "postgres-named-capacity-ledger"}[PostgreSQL store] and {bpref "postgres-grant-proposal-journal"}[caller journal] in one database. Two other databases in the same PostgreSQL instance supply independent {bpref "sql-realization-registry"}[registration histories]. After an immediate restart the loop settles a committed grant whose reply was lost. A second call stopped after reservation but before comparison. The fixture defers it under changed demand and retries it with its original enrollment.

Both registration sources allocated the same invocation and realization keys. One offered the same exact call for a different job. Matching the offer cannot authenticate the source. Deployment must protect the source binding as well as the journal and grant history. This fixture exercises no worker activation or writer promotion.
:::

:::theorem "postgres-named-enrollment" (parent := "queue-admission-implementation") (uses := "registration-binding-at-submission, named-realization-citation-check, named-capacity-observation") (lean := "Hydra.Controller.PostgresRealizationRegistration.byKeyUsing, Hydra.Controller.DurableQueue.PostgresEnrollment.Entry, Hydra.Controller.DurableQueue.PostgresEnrollment.lookup, Hydra.Controller.DurableQueue.PostgresEnrollment.Entry.offers, Hydra.Controller.DurableQueue.PostgresEnrollment.matchesOffer, Hydra.Controller.DurableQueue.PostgresEnrollment.check, Hydra.Controller.DurableQueue.PostgresEnrollment.checked, Hydra.Controller.DurableQueue.PostgresEnrollment.evaluationWork, Hydra.Controller.DurableQueue.PostgresEnrollment.identified, Hydra.Controller.DurableQueue.PostgresEnrollment.checkedEvaluation")
An explicit evaluation placement can offer a well-formed descriptor for another invocation. Before any registry read the adapter checks that the decoded work names the expected registered attempt and the grant key. First evaluation grants require a positive evaluation invocation and generation zero. Realization checks keep their separate selection contract.

A PostgreSQL point read compares the original jobset scope, submission, producer binding and attempt or the exact selected intent, including its parent attempt and evidence. The caller retains that expectation independently of the first grant proposal. On success one alternative supplies the placement ID, worker, operation, claimant and charged descriptor. The source and ledger checks follow in order.

The reader must guard the dedicated registry history in the query transaction. Its origin must match the history observed by the binding and both authorizations must remain stable through any effect. The check establishes enrollment only. Winning the grant, retaining a report checkpoint and permission to launch require separate evidence.

Before and after restart, `NamedAdmission.lean` checks both registries on fixed connections. It rejects a different producer authority, a changed selection with identical grant arguments, and a changed startup pair. The pairing observations are synthetic. Deployment still needs protected PostgreSQL source and ledger identities.
:::

:::definition "headless-named-capacity-admission" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, named-capacity-observation, sqlite-named-capacity-ledger") (lean := "Hydra.Controller.DurableQueue.Capacity.Mode.bind, Hydra.Controller.DurableQueue.Capacity.Mode.descriptor")
Replace `slots` with `resourceLimits` entries (`name`, `maximum`). Supply each placement’s `descriptor` and `demand` entries (`name`, `units`). Omitted dimensions cost zero. The binding codec recovers the original work while preserving the exact charged descriptor under the grant operation.

SQLite pins accounting mode before admission. Unit ledgers may stay unchanged. Mode or limit changes require a separate history and migration of claims. Named admission supports inline and remote planning. The remote race test stalls two schedulers at empty capacity. Evaluation and realization compete across workers for one quota. The test interrupts winner settlement, recovers cold and retries after release.

Physical bounds need execution and settlement evidence beyond ledger charges. The {bpref "headless-named-evaluation-consumer"}[evaluator] and {bpref "headless-named-realization-consumer"}[realization consumer] share this ledger. The {bpref "web-named-queue"}[gateway] observes decisions. Named withdrawal and writer promotion remain open.
:::

## Paging through registrations and waking the queue

:::definition "remote-planning-windows" (parent := "queue-admission-implementation") (uses := "grpc-snapshot-planner, snapshot-restricted-placements") (lean := "Hydra.Scheduler.Grpc.selectWindow, Hydra.Scheduler.Grpc.planRemoteBefore")
Windows include the parent resources and whole requests with offers. Count encoded envelope and entry bytes before sending. Report individually oversized requests as waiting and continue with others.

Without registration paging, scan generation IDs cyclically by strict successor, even if the anchor disappears. Keep selected requests in snapshot order. Each window has its own correlation ID. Relabeling a validated plan to its parent preserves the capacity check. Recheck against the original offers.
:::

:::definition "durable-window-cursor" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, remote-planning-windows") (lean := "Hydra.Controller.DurableQueue.WindowCursor, Hydra.Controller.DurableQueue.SQLiteCursor.openScope")
Without registration paging, SQLite binds one anchor per unordered evaluation scope set to registration identities and pool. Advance on the first valid window reply per sweep, even an empty plan. Invalid or unavailable replies leave it fixed. Revision comparison rejects stale writes after wrap.

Forecast comparison keeps window membership, byte limits and absolute deadline but uses a distinct ID. It cannot advance the cursor. Oversize forecasts and timeouts preserve the first plan. Local file reads can exhaust the deadline. Transport limits exclude local IO and observation callbacks.

The cursor records consideration before grants. Ungranted work can recur after wrap. Recover receipts first. Assignment and capacity remain authoritative. Progress requires assumptions on eligibility and planner availability.
:::

:::definition "bounded-registration-pages" (parent := "queue-admission-implementation") (uses := "durable-window-cursor, validated-placement-candidates, jobset-recovery-no-skip") (lean := "Hydra.Controller.DurableQueue.SQLiteCursor.openRegistrationPages, Hydra.Controller.SQLiteJobsetRunRegistry.byInvocation, Hydra.Controller.SQLiteRealizationRegistration.page, Hydra.Controller.SQLiteRealizationRegistration.byKey, Hydra.Controller.DurableQueue.run, Hydra.Controller.SQLiteJobsetRunRegistry.latestInvocation, Hydra.Controller.SQLiteRealizationRegistration.lastRequest")
With `registrationPageSize`, each fresh SQLite sweep visits one source. Each evaluation scope and the realization registry have separate anchors and round cuts. An indexed read fixes the last key per round. Read at most one bounded page through it. Save next source, anchors and cuts under one revision. Legacy cursors finish their suffix through the latest key.

The wire planner considers a key-ordered prefix including reported oversize rows. Resume at the unsent suffix. Pending proposals use exact enrollment and scope lookups. Page size limits neither bytes nor recovery.

Append-only sources, fixed scopes, preserved cuts and committed nonempty prefixes finish each round despite appends. Deferred rows recur. {bpref "jobset-recovery-no-skip"}[Fixed cuts] cover consideration. Grants require eligibility, capacity and authority progress.
:::

:::theorem "postgres-registration-page" (parent := "queue-admission-implementation") (uses := "bounded-registration-pages, registration-binding-at-submission") (lean := "Hydra.Controller.PostgresJobsetRunRegistry.latestInvocationUsing, Hydra.Controller.PostgresJobsetRunRegistry.pageThroughUsing, Hydra.Controller.PostgresRealizationRegistration.inRange, Hydra.Controller.PostgresRealizationRegistration.pageThroughUsing, Hydra.Controller.DurableQueue.RegistrationReader, Hydra.Controller.DurableQueue.RegistrationReader.sources, Hydra.Controller.DurableQueue.RegistrationSource, Hydra.Controller.DurableQueue.RegistrationSource.turn, Hydra.Controller.DurableQueue.RegistrationSource.fresh, Hydra.Controller.DurableQueue.RegistrationSource.retained, Hydra.Controller.DurableQueue.RegistrationPage, Hydra.Controller.DurableQueue.registrationPage, Hydra.Controller.DurableQueue.boundedRegistrations, Hydra.Controller.DurableQueue.boundedRegistrations_exact, Hydra.Controller.DurableQueue.PostgresRegistration.reader, Hydra.Controller.DurableQueue.PostgresRegistration.page, Hydra.Controller.DurableQueue.PostgresRegistration.checked")
SQLite and PostgreSQL share the scheduler’s source order, round bounds and enrollment projection. A fresh turn reads a high-water mark. An unfinished turn reads the retained suffix without refreshing its cut. The common bounds check requires a strictly ordered reply within the role’s request range, limited to the configured page size of 1 through 256. It keeps exactly the returned rows above the anchor and through the inclusive cut.

The PostgreSQL statements restrict the page to both bounds before decoding. The evaluation queries require a dedicated invocation namespace and the requested scope. The realization queries check the allocator interval even on an empty source. A successful named page returns the shared turn’s work after the registration source and ledger authorization checks.

In `NamedAdmission.lean`, interleaved scopes give sparse invocation pages. Bounded rows agree with point lookups. Corrupting the next selection leaves the earlier cut readable and fails the extended read. The fixture supplies positions and synthetic binding observations on fixed connections before and after restart.

Require faithful snapshots of protected append-only histories and an immutable roster. The caller must guard each query in its own transaction and supply the same histories to the binding checks. This page supplies work for consideration. The registration cursor below handles persistence. Deployment must still authenticate the supplied pairing and authorize admission.
:::

:::theorem "postgres-registration-cursor" (parent := "queue-admission-implementation") (uses := "postgres-registration-page, durable-window-cursor") (lean := "Hydra.Controller.DurableQueue.PostgresCursor.Stream, Hydra.Controller.DurableQueue.PostgresCursor.Scope, Hydra.Controller.DurableQueue.PostgresCursor.provision, Hydra.Controller.DurableQueue.PostgresCursor.statement, Hydra.Controller.DurableQueue.PostgresCursor.snapshot, Hydra.Controller.DurableQueue.PostgresCursor.observe, Hydra.Controller.DurableQueue.PostgresCursor.update, Hydra.Controller.DurableQueue.PostgresCursor.advance, Hydra.Controller.DurableQueue.PostgresCursor.observed, Hydra.Controller.DurableQueue.PostgresCursor.advanced, Hydra.Controller.DurableQueue.PostgresCursor.interrupted, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Identity, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.identity, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.key, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.valid, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.same, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.same_policy, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.roster, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.decode, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.width, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.envelope, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.unpack, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.Scope.cursor, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.provision, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.observe, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.advance, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.page, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.observed, Hydra.Controller.DurableQueue.PostgresRegistration.Cursor.compared")
The PostgreSQL registration and held-grant scans share a revision comparison in separate tables. Equal validated registration keys fix the sorted evaluation roster, final realization interval, original registration histories, activation and source pin requirement. The key also includes the ordinary pool binding and ledger identity. Every positive revision stores the full key with the canonical position. The decoder checks the width, next source, role ranges and anchor against cut in every column.

The scheduler sees the unwrapped position. Its callback retains the original stored marker and revision, rechecks the registration binding and submits the next marker for this scope. A returned Boolean requires the matching transaction reply. A lost reply can follow commit, so reopen the cursor before retrying. Only a higher revision indicates a lost comparison.

In `NamedAdmission.lean` two writers compete on an empty turn. After two more complete rotations the same marker returns at revision twelve. A delayed comparison loses and restart recovers the committed position after a dropped reply. The fixture resumes the saved suffix and rejects a different roster of equal width, a malformed inactive column and a missing cursor.

Provision one fixed roster on a protected ordinary ledger. Require faithful transactions, legal writers and stable source and ledger histories. The fixture supplies synthetic binding observations. The caller must pair the reader with the authenticated sources and supply the actual considered prefix to the callback. Cursor movement gives no grant permission.

For a valid registration scope, equal key bytes also fix the optional managed admission policy. The original `registration-v1` encoding omits that field. The `managed-realization-v2` key includes the worker, claimant, launch profile, sorted distinct systems and logical metadata origin. Only the dedicated managed realization roster permits this policy.
:::

:::theorem "postgres-registration-admission" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, postgres-registration-cursor, postgres-named-enrollment, postgres-grant-proposal-journal") (lean := "Hydra.Controller.PostgresGrantProposalJournal.recoverWith, Hydra.Controller.DurableQueue.advancePage, Hydra.Controller.DurableQueue.RegistrationAdmission.Port, Hydra.Controller.DurableQueue.RegistrationAdmission.Port.authorize, Hydra.Controller.DurableQueue.RegistrationAdmission.Port.guarded, Hydra.Controller.DurableQueue.RegistrationAdmission.runOnce, Hydra.Controller.DurableQueue.RegistrationAdmission.Port.granted, Hydra.Controller.DurableQueue.RegistrationAdmission.Port.authorized, Hydra.Controller.DurableQueue.PostgresAdmission.Expected, Hydra.Controller.DurableQueue.PostgresAdmission.Expected.served, Hydra.Controller.DurableQueue.PostgresAdmission.atKey, Hydra.Controller.DurableQueue.PostgresAdmission.port, Hydra.Controller.DurableQueue.PostgresAdmission.command, Hydra.Controller.DurableQueue.PostgresAdmission.ledger, Hydra.Controller.DurableQueue.PostgresAdmission.executed, Hydra.Controller.DurableQueue.PostgresAdmission.granted, Hydra.Controller.DurableQueue.PostgresAdmission.journalName, Hydra.Controller.DurableQueue.PostgresAdmission.provision, Hydra.Controller.DurableQueue.PostgresAdmission.runOnce, Hydra.Controller.DurableQueue.PostgresAdmission.opened")
One local named pass reopens the registration cursor, proposal journal and ordinary pool. The full cursor identity names its caller scope, including the sorted roster and both registration origins. Provision that scope explicitly before use. The prefixed name must fit 16384 UTF-8 bytes. A missing scope fails recovery.

The shared admission loop recovers recorded comparisons before reading fresh work. A missing receipt can lead to a pending retry outside the next page. The caller supplies independent expectations for both fresh and pending calls. Each expectation names the original run or selected intent, placement and worker. The first check precedes preparation. After reservation the adapter checks again before calling the grant authority. Success at this boundary requires the original entry, matching alternative, permitted source and ledger authorization in order. An evaluation must belong to a served scope.

The ledger transaction checks and locks the registration cursor row for journal and store operations. The journal also checks the retained name and local scope identifier. The store owns the capacity comparison. SQLite and this pass share the planner completion callback. A cursor can advance before a later grant fails. A stopped pass alone establishes no grant.

In `NamedAdmission.lean` a switch after reservation exposes another selection offering the identical call. The proposal remains pending without a grant. After restart the ledger refuses a changed roster binding at submission. A concurrent writer cannot replace the locked row during grant. Dropping the committed reply leaves a receipt that settles on the next pass without charging again.

The fixture supplies synthetic binding observations. Deployment must authenticate and retain the expected entries, stable paired histories and eligibility through commit. The ledger lock does not cover a separate source writer. A source switch after the final read can escape these checks. Require a protected journal and ledger, faithful transactions and legal writers. This pass supplies no worker dispatch or settlement authority.
:::

:::theorem "postgres-registration-enrollment-recovery" (parent := "queue-admission-implementation") (uses := "postgres-registration-admission") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.encode, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.decode, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.provision, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.ledger, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.insert, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.retain, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.statement, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.recover, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.port, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.runOnce, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.retained, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.representable, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.unique, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.compared, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.granted, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.recovered, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.original")
For a dedicated ordinary ledger, provision its sole registration roster and empty caller journal before installing retained enrollment once. Installation locks the roster exclusively and refuses existing proposals. Each subsequent journal and store transaction checks the mode under a shared roster lock. An upgraded caller that supplies expectations externally cannot reuse the enrolled journal.

Before admission, a trusted principal supplies an independently authenticated original registration, placement and worker for each first grant. Confirmation requires a point check and a writer acknowledgement. The writer compares canonical evidence at the caller, request, generation and operation under the caller lock. It refuses to fill a missing record for an existing proposal. The evidence includes the exact scope, claimant and descriptor. An evaluation carries the jobset scope, input, binding and attempt. It does not authenticate a trigger token. A realization carries the selection, segmented job name, origin attempt, ordinal and evidence bytes.

Recovery reads the retained entry for both checks, including retries outside the fresh page. Assume the reader returns the protected bytes from confirmed enrollment. A successful guarded grant then uses the same original expectation in the {bpref "postgres-registration-admission"}[point comparison and grant]. A recorded receipt can still settle without another grant. The reader never enrolls a missing entry.

In `NamedAdmission.lean` a lost enrollment acknowledgement permits exact replay. A competing job offers the identical call and worker. Its own reader accepts that offer, yet it cannot replace the retained job before or after restart. A pending call without evidence stays pending even when its source offers a match.

This requires faithful transactions, an intact schema, an exclusive protected history and upgraded legal writers. Exclude old binaries, unguarded access, schema loss and rollback. The principal must obtain the original entry from an authenticated registration history. Deployment must keep that source and its authorization stable through each separate ledger commit. The fixture supplies the original entries and synthetic route observations.
:::

:::theorem "postgres-registration-source-identity" (parent := "queue-admission-implementation") (uses := "postgres-registration-enrollment-recovery") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.Identity.Config, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.freshOrigin, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.provisionSource, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.command, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.read, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.ledgerCommand, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.scope, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.provisionLedger, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.provisionCaller, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.provisionEnrollment, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.retain, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.recover, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.port, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.runOnce, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.executed, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.authorized, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.point, Hydra.Controller.DurableQueue.PostgresAdmission.Identity.granted")
The ordinary PostgreSQL adapter takes separate connections for a dedicated registration source and its named ledger. Generate two distinct random role identifiers before the first registration. Keep these and the original ledger lineage outside the two endpoints. On the source, install the pair and a direct ledger pin only with unused dedicated evaluation and realization allocators. The pin makes no claim about worker activation.

On the empty ledger, install one marked registration cursor whose full key binds that ordered pair, lineage, pool and roster. Provision the caller and then its retained enrollment separately. Interrupted setup can leave earlier steps committed. Verify them against the original configuration before continuing. Recovery never creates a missing source, cursor, caller or enrollment. The mode check in the upgraded scheduler rejects an unguarded admission handle. Its transaction setting distinguishes the adapter paths and carries no authority against arbitrary writers.

Each guarded source read includes the pair, pin and allocator checks in the query transaction. This includes high-water and empty-page reads. A returned grant through the {bpref "postgres-registration-enrollment-recovery"}[retained port] requires a recovered entry and a matching guarded point lookup. It then requires a source check and a reverse roster comparison on the ledger before the underlying grant. These results describe executed statements under faithful transaction semantics.

In `NamedAdmission.lean` a third database retains the original configuration across immediate restart. Two sources have different role identities with the same ledger pin and an identical grant offer. Exchanging them after reservation fails at the guarded point read. The original source permits recovery and the grant. The fixture also rejects swapped role IDs, an advanced empty allocator, a different roster and an unguarded caller.

The {ref "postgres-ordinary-admission-deployment"}[ordinary PostgreSQL issuer] reopens the pool with its configured history. In `NamedReconcile.lean`, a login without schema creation or enrollment writes first observes policy deferral. After independent retention, the client drops a successful grant reply. Across immediate PostgreSQL restart, recovery settles the proposal with the original dispatch and one unchanged charge. A stale source identifier, a read-only source alias and a different roster fail without advancing the cursor or changing the proposal and grant rows. The issuer performs no worker action.

Authenticate each endpoint and preserve the original configuration, schema and nonforking histories. Only upgraded legal writers may use them. Preserve these bindings through each effect. A switch after a successful read can escape detection. Separate transactions do not certify a simultaneous observation or coordinate a cross-host commit.
:::

:::theorem "postgres-held-evaluation" (parent := "queue-admission-implementation") (uses := "postgres-registration-source-identity, postgres-held-round, headless-named-evaluation-consumer, authority-indexed-evaluator") (lean := "Hydra.Controller.NamedEvaluationConsumer.Postgres.role, Hydra.Controller.NamedEvaluationConsumer.Postgres.validate, Hydra.Controller.NamedEvaluationConsumer.Postgres.provision, Hydra.Controller.NamedEvaluationConsumer.Postgres.select, Hydra.Controller.NamedEvaluationConsumer.Postgres.visit, Hydra.Controller.NamedEvaluationConsumer.Postgres.visitWithPolicy, Hydra.Controller.NamedEvaluationConsumer.Postgres.runOnce, Hydra.Controller.NamedEvaluationConsumer.Postgres.runOnceWithPolicy, Hydra.Controller.NamedEvaluationConsumer.Postgres.selected, Hydra.Controller.NamedEvaluationConsumer.Postgres.visited, Hydra.Controller.NamedEvaluationConsumer.Postgres.sealed_visit, Hydra.Controller.NamedEvaluationConsumer.Postgres.refused, Hydra.Controller.NamedEvaluationConsumer.Postgres.reopened")
This adapter runs one bounded evaluation round on an ordinary named ledger with retained enrollment. Provision the held cursor for the configured protected authorities and claimants. The adapter checks the source and reverse binding, opens the cursor and pool through one ledger adapter and runs the common round. The round rechecks the binding after all visits. A failed visit can advance the marker and still fail the pass.

For a first grant, selection requires assignment zero, the registered invocation and generation, a protected endpoint for the descriptor authority and the same claimant. Rejected selection stops the visit before any registry, store or evaluator effect. A successful visit rechecks retained enrollment before passing the unchanged call and assignment to the common evaluator consumer. Start requires its own grant receipt and dispatch checks. Waiting for quiescence can also return successfully.

`runOnceWithPolicy` uses one policy mode for the round. A row incompatible with that mode fails its visit. The explicit mode requires the accepted failure rule on each enrolled row. The legacy round accepts rows without a rule field.

In `NamedAdmission.lean`, a changed registration source fails before Start. An injected refusal leaves the protected journal empty and the grant charged. After immediate PostgreSQL restart and reopening the packaged evaluator, the client drops the successful Start reply. A later visit observes the completed producer and its single report. Negative quiescence retains the charge. Positive fixture evidence permits successful resolution and release. The next round sends no Start.

Separate registered generations supply the same managed command failure at the protected reader. The fixture writes the joined seals and supplies each exact granted row directly to the visitor. Negative quiescence preserves the pending assignment and charge. Confirmed quiescence permits one-shot settlement or explicit abstention according to the {bpref "retained-evaluator-failure-policy"}[accepted rule]. Revisit preserves the result. A different source, malformed field or altered policy binding cannot reach the callback.

The fixture uses a local protected SQLite evaluator journal and a test quiescence decision. Deployment must authenticate and preserve each registration, ledger and evaluator history, keep the roster stable and provide truthful physical evidence. This first-grant adapter does not cover replacement, prelaunch cancellation, a full report sweep or realization worker activation and recovery.
:::

:::theorem "postgres-first-report-admission" (parent := "queue-admission-implementation") (uses := "postgres-held-evaluation, postgres-named-report-checkpoint, postgres-registration-enrollment-recovery") (lean := "Hydra.Controller.PostgresRealizationRegistration.ensureUsing, Hydra.Controller.NamedEvaluationMaterialization.Selection, Hydra.Controller.NamedEvaluationMaterialization.verifySelections, Hydra.Controller.NamedEvaluationMaterialization.Render, Hydra.Controller.NamedEvaluationMaterialization.renderEvidence, Hydra.Controller.NamedEvaluationMaterialization.Postgres.writerStatement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.preflight, Hydra.Controller.NamedEvaluationMaterialization.Postgres.preflight_checked, Hydra.Controller.NamedEvaluationMaterialization.Postgres.originalPage, Hydra.Controller.NamedEvaluationMaterialization.Postgres.acceptStatement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.accept, Hydra.Controller.NamedEvaluationMaterialization.Postgres.accepted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.finish, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.policy, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.cursor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.classify, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.prepare, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.validateOffer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.needsAppendUsing, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.needsAppend, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.retained, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.deliver, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.Recorded, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.delivered, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.prepared, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.Observed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.observed")
One protected evaluation can supply a realization candidate before it seals. Install one fixed rule and placement for an ordinary Iets stream. This visit selects a positive answer at ordinal zero with the requested segmented name and output. Verify the registered attempt, retained grant and assignment, profile, authority, enrollment and selections before polling. The shared selection check assumes distinct name and output pairs. This adapter uses one pair. SQLite validates uniqueness when opening its consumer.

A successful visit pairs the protected page with an intent carrying the exact producer coordinates, raw line and charged descriptor. The renderer supplies the worker launch format. The adapter checks the selected output, stores, profile, placement and canonical demand before registration. The guarded registry call must acknowledge the child before any new checkpoint append. Checkpoint readback compares the original first row independently of a later marker. The visit then retains the corresponding child enrollment. Admission still needs its own planning pass and successful capacity comparison.

When an append is needed, the ordinary and managed paths check the checkpoint writer before requesting registration. The grant-bound query runs on the write route. It checks the transaction mode, report column types, presence of a stored predecessor column and column permissions for the cursor and rows. An affirmative reply records one observation. The schema, writer privileges and protected history must remain stable through the subsequent operations. The query cannot establish correct generation expressions, indexes, constraints or commit behavior.

A new selection requires an acknowledged acceptance on the evaluator ledger. The transaction locks the generation row used by grant replacement, compares its winning operation and checks the exact checkpoint predecessor. It stores the original rows, ordinal, marker and rendered citation in the cursor’s pending field. This commit admits the selection while leaving the frontier unchanged. The same winner can drain reports after settlement and release. A delayed open page can still be accepted after failure or cancellation when the winner is unchanged. The gate checks the observed page and winner, without requiring a successful terminal decision.

Only the same pending bytes can replay after replacement. A retry of an accepted open selection strips a later seal after comparing the original open bytes. The acceptance transaction checks those bytes again before registration. After the registry confirms the child key, the append compares and clears the pending bytes while storing the original row and frontier. Unrelated rows and seal-only appends require the current winner and an empty pending field. In `NamedCheckpoint.lean` the predecessor still holds a slot after replacement and restart. Its open selection replays, but a modified line, citation, new report or later seal fails.

A lost child reply can leave an intent ahead of the checkpoint. A lost checkpoint reply requires reading back the same bytes. Ordinary sealed delivery without an accepted open selection and replay after checkpoint progress require the original registration. Protect the journal, renderer, selection policy and both ledger histories through retry. The proof checks the writer response and order of calls. It assumes faithful transaction execution and commit acknowledgements. Ordinary delivery still requires the producer journal. For a scheduled managed selection, {bpref "managed-warm-selection-recovery"}[explicit recovery] can finish from the retained registries and ledgers without consulting the producer journal.

Before enabling new writes, stop older writers and drain in-flight calls. Reconcile registrations that lack checkpoints against their original histories. On the indexed schema add a nullable `pending bytea` column without a default to `report_cursor` and grant the writer read and update access. The writer must also be able to lock the generation in `recoverable_requests` with `FOR UPDATE`. Older completed checkpoints remain readable. Never restart a writer that can bypass pending acceptance.

In `NamedAdmission.lean`, the packaged evaluator runs a test producer that waits after one positive report. Switching sources at registration fails. A changed raw line conflicts after the registry reply is lost. After the checkpoint reply is lost, readback rejects that changed line. An identical retry recovers the original child. An ordinary planner pass grants the child with the parent still charged. A subsequent protected read observes no terminal marker. Releasing the producer and settling its grant preserves the child on replay. A separate worker check follows that replay.

This first-row adapter supplies neither a general report sweep nor worker recovery. It requires a caller to supply the original grant and route.
:::

:::theorem "postgres-managed-report-enrollment" (parent := "queue-admission-implementation") (uses := "postgres-first-report-admission, report-association-eligibility, postgres-registration-enrollment-recovery, nix-evaluator-report") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.ledger, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.prepareAgainst, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.confirm, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early.classifyAt, Hydra.Controller.NamedEvaluationMaterialization.Postgres.latestStatement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.priorStatement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.resume, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.appendFrom, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.Ledger, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.Link, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.classify, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.deliver, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.recover, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.Confirmed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.recovered")
One ordinary evaluator can enroll the first answer at a configured name with a separate managed warm pool. Install the evaluator’s checkpoint policy with both registration rosters, the worker’s wire history, scope and claimant, and one placement. Supply the route and native ledger pin from the same authenticated fleet. The evaluator grant and protected reader must agree before polling. The managed intent includes the parent request and generation, the original comparison, assignment, journal authority, selected ordinal and exact selected line.

Each visit requests one report. A diagnostic or missing output at the selected name blocks transfer. For another name, compare against its earliest retained answer using the shared report table. Compatible duplicates preserve the first answer. A conflict blocks advancement. Store each unrelated row and its frontier together. The next visit resumes there, with no cumulative report limit. Once the selected row is retained, visits repeat its ordinal even after further producer reports.

New PostgreSQL report tables store the Lean encoding of the segmented name alongside the original bytes in the same append. Each nonzero ordinal references its predecessor. The digest index narrows the search for a prior answer. Compare the exact name bytes, decode the report and check its ordinal and raw bytes against a separate point read. This depends on faithful index writes and protected history. The child citation alone does not establish the preceding sequence. Existing ordinal-zero checkpoints remain readable and replayable. Stop older writers before changing formats. The selection policy does not fence older binaries. Provision the indexed schema before new writes or migrate offline while preserving the original history. No visit resets or migrates an old ledger.

Only the destination registers the child. After confirmation, read back the evaluator checkpoint and retain the candidate under the managed proposal. Recovery takes the original grant and a child key. It reads the checkpoint without polling the evaluator. A successful result pairs the reconstructed intent with the retained enrollment, the current registration at that key and one complete charged offer. This correspondence still requires protected histories, faithful database replies and the configured renderer.

In the managed branch of `NamedAdmission.lean`, hide the registration reply while the producer is open. Seal the stream and restart PostgreSQL before retrying. Recover the same child after releasing the evaluator. Reconstructing the same raw report, ordinal and work with a different producer history pin conflicts with the first registration. A changed assignment, generation or worker audience cannot recover the child. The evaluator’s registry has no selection for that attempt and the warm pool holds no charge.

A third trigger seals before transfer. After PostgreSQL and evaluator restart and release of the parent grant, the fixture checks the completed singleton, transfers the child and recovers the identical proposal on retry. The checkpoint check refuses a count that excludes the selected ordinal or a failed outcome before registration. After progress it refuses a changed count and a destination read that hides the registration. Before fresh registration the fixture hides the name, predecessor and pending columns. The transfer stops before requesting child registration, leaves the attempt inventory empty and preserves the frontier. The existing ordinal-zero child still replays and recovers. Restoring those columns in the fixture allows the fresh transfer.

In the `managed-prefix` branch two matching diagnostics precede the selected answer at ordinal two. Removing the winner after preflight blocks the registration call. Losing the acceptance reply also prevents registration on that visit. After restart the retry preserves the open selection without attaching the later seal. A missing frontier row, a mismatched indexed name and conflicting diagnostic each prevent advancement. The producer closes with a conflicting derivation at ordinal three. The shared classifier detects that conflict after accepting ordinal two. A third trigger resumes at ordinal one after restart and records the four-report seal. A changed marker leaves the frontier and destination intact. The next visit transfers ordinal two with the same citation as an open read. A prior child registration survives a lost acknowledgement, the trailing conflict and restart. Replay recovers the original child and refuses a hidden registration after progress. Planning, worker authorization, Start and publication remain separate.
:::

:::theorem "postgres-scheduled-report-enrollment" (parent := "queue-admission-implementation") (uses := "postgres-managed-report-enrollment, postgres-named-grant-decision") (lean := "Hydra.Controller.PostgresJobsetRunRegistry.recoverWith, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.Trigger, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.registry, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.lookup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.lookedUp, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.proposal, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.proposed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.enroll, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.observe, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.observed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.deliver, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.delivered")
A trusted registration writer reopens an installed dedicated trigger registry. The adapter checks the authorized source and ledger at opening and guards every source transaction with the original registration identities and allocation. The caller supplies the original trigger snapshot, protected journal route and ledger pins. An exact lookup at the scope and retry token must reproduce the submitted request, complete launch bytes and allocated attempt.

For one scheduled evaluator placement and one selected output, the proposal uses the invocation and generation of that attempt. Its operation, claimant, charged descriptor, placement and worker come from the sole decoded offer. A positive observation pairs that comparison’s first grant with the retained enrollment. Delivery passes that grant to the managed destination. This establishes historical attribution. Cancellation fencing and evidence of evaluator quiescence remain separate obligations.

The managed branch of `NamedAdmission.lean` registers three jobset triggers with distinct producer operations. A changed force request conflicts. Crossed triggers, scopes, attempts and launch bytes fail enrollment. Switching sources at registration fails even after a successful open. While the evaluator is open, hide one child registration reply and recover the other managed enrollment. After seal and PostgreSQL restart, replay the triggers without resolving new producer inputs. Recover the first child and recheck it after evaluator release. None of these attempts has an ordinary realization registration.
:::

:::theorem "postgres-scheduled-history-observation" (parent := "queue-admission-implementation") (uses := "postgres-scheduled-report-enrollment, managed-warm-historical-observation") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.Identity.observeEnrollment, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.proposalAt, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled.proposedAt, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.History, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Reader, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Reader.results, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.evaluation, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Granted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.granted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspect, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Associated, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspected")
Supply the original trigger, journal identity, claimant, pinned histories and selection policy. Read the exact registration, decoded evaluator placement, first winning comparison and retained enrollment without a Start endpoint. Recovery checks the dedicated registry allocation under its shared advisory lock. The observer rejects every request for a writable transaction.

For one selected realization, read the destination registrations for that attempt and then the grant-bound checkpoint. An empty destination read describes only that instant. A single child must reproduce the entire selection from the last retained row at its exact ordinal and pass the managed enrollment, by-key and decision checks. Extra registrations or a registered child without a confirmed enrollment fail the observation. These ordered reads assume continuous protected histories and immutable registrations. They confer no permission to repair a missing enrollment.

In the managed branch of `NamedAdmission.lean`, read an enrolled child while the evaluator is still open and another after PostgreSQL restart and evaluator release. Require the exact original request and refuse identical report bytes at another ordinal. Disconnecting the realization registry leaves the evaluator grant observable but prevents confirmation of the child.
:::

:::theorem "postgres-child-worker-binding" (parent := "queue-admission-implementation") (uses := "postgres-first-report-admission, postgres-named-grant-decision, worker-grpc-observation") (lean := "Hydra.Completion.Postgres.Evidence.Activation, Hydra.Completion.Postgres.Evidence.Input, Hydra.Completion.Postgres.Evidence.Input.reserve, Hydra.Completion.Postgres.Evidence.Input.grant, Hydra.Completion.Postgres.Evidence.Input.receipt, Hydra.Completion.Postgres.Evidence.Input.dispatch, Hydra.Completion.Postgres.Evidence.Activation.install, Hydra.Completion.Postgres.Evidence.Activation.reopen, Hydra.Completion.Postgres.Evidence.Activation.retain, Hydra.Controller.NamedRealizationConsumer.Postgres.Target, Hydra.Controller.NamedRealizationConsumer.Postgres.Target.activation, Hydra.Controller.NamedRealizationConsumer.Postgres.installOrigin, Hydra.Controller.NamedRealizationConsumer.Postgres.installWorker, Hydra.Controller.NamedRealizationConsumer.Postgres.project, Hydra.Controller.NamedRealizationConsumer.Postgres.decision, Hydra.Controller.NamedRealizationConsumer.Postgres.check, Hydra.Controller.NamedRealizationConsumer.Postgres.input, Hydra.Controller.NamedRealizationConsumer.Postgres.reserve, Hydra.Controller.NamedRealizationConsumer.Postgres.recheck, Hydra.Controller.NamedRealizationConsumer.Postgres.bindWorker, Hydra.Controller.NamedRealizationConsumer.Postgres.projected, Hydra.Controller.NamedRealizationConsumer.Postgres.checked, Hydra.Controller.NamedRealizationConsumer.Postgres.reserved, Hydra.Controller.NamedRealizationConsumer.Postgres.bound, Hydra.Controller.NamedRealizationConsumer.Postgres.rechecked")
On an unused ordinary named ledger, pin one worker and claimant to a dedicated managed PostgreSQL slot pool. Give that destination a fresh random worker token. Protect the original pool identifiers, issuer policy and token outside both databases. Activate the destination only against the original binding. Setup may stop between those two commits. The installer refuses to replace an existing binding. This separate issuer uses the managed worker’s existing activation format without initializing a gateway.

A successful visit compares the independently supplied selection to the retained enrollment and the current registration. The guarded named decision must show the pending, charged first assignment. Preserve the key, operation and exact inner launch descriptor for local work. The managed pool charges a slot to claimant zero. It retains the full named proposal and selection together with this translation before reservation. After checking the named grant again, recover the destination handle by its exact comparison receipt and require a matching current dispatch.

The controller sends Bind and Observe for that same handle under the pinned token. After observing the worker, recheck the original enrollment, named charge and destination dispatch. A pending snapshot can survive cancellation in the worker cache. These ordered checks give observations at separate cuts. They confer no continuing permission to start or release.

Keep the named hold until matching physical closure. Require a sole trusted issuer, unchanged authenticated endpoints, unique tokens across all histories, protected schema, nonforking durable histories and faithful SQL and RPC execution through every effect. A second pool with the same token and dispatch can give the same worker reply. The guarded input exposes reservation, grant, receipt and dispatch only for its bound comparison. The issuer must protect access to the original pool. The two ledgers cannot atomically validate one another.

In `NamedAdmission.lean`, restart PostgreSQL after activation, then lose a successful Bind reply from the packaged managed worker. Its replacement recovers the pending binding. Cancel the slot after another Bind and reject the cached pending reply. Both charges remain held and no launch permission has been consumed. This optional adapter stops before Nix preparation, Start, result transfer and settlement. The default scheduler remains unchanged.
:::

:::theorem "postgres-child-settlement" (parent := "queue-admission-implementation") (uses := "postgres-child-worker-binding, worker-grpc-observation") (lean := "Hydra.Completion.Postgres.Evidence.Input.authority, Hydra.Completion.Postgres.Evidence.Input.read, Hydra.Completion.Postgres.Evidence.Input.held, Hydra.Controller.NamedRealizationConsumer.Postgres.enrollment, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Job, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Policy, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Job.openInput, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.recover, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.original, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.drained, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Closed, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.closed, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.settle, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.retirement, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.retirement_ready, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.retirement_wait, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.afterRetire, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.afterRetire_ready, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.drive, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.visit, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.recovered, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.quiet, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.closure, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Opened, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.settled, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.Started, Hydra.Controller.NamedRealizationConsumer.Postgres.Execution.started")
After binding the first managed slot, the controller can advance the installed worker and settle the original named grant. Keep the named charge throughout execution. The worker owns the managed permission, execution boundary, evidence and slot release. The controller rechecks the original enrollment, charged comparison and current slot on the Start and Complete command paths. An earlier successful Bind and pending Observe cannot replace that last check.

Recover the managed comparison at assignment zero, including after the active dispatch disappears. Require a terminal success at that assignment, checked result bytes for the exact destination handle, a retired claim with positive quiescence for its occurrence, and absence of that slot from the held inventory. A successful source settlement reads this evidence before submitting success, observes the original terminal winner before releasing its charge and confirms the released success afterward. A lost reply at either source mutation permits the same protected comparison to be recovered. Historical bytes stay at the destination.

After requesting retirement, read the protected destination hold again. With a remaining hold, an observed phase awaiting quiescence or a busy settlement means pending work. A refused, missing or contradictory reply makes this visit unavailable. If the worker concurrently released the hold, proceed to the independent checks above even after a lost reply. A recovered release requires no live worker. The native fixture scripts retirement replies against the actual retained grant and verifies that both charges remain.

The checks occur on separate histories. Require the original protected routes and one authorized issuer throughout. Exclude competing releases, replacements and cancellations between verification and the corresponding effect. Credential checks, actual SQL and transport correspondence, and truthful occurrence closure remain deployment premises. Require an accurate preparation check and receipt decoder. No authority to release follows from a missing reply or from an empty worker cache.

The optional one-host `postgres-named-child` check uses a real local derivation reported by a controlled open producer. It gives the packaged managed worker a local launch scope and runs the stock Nix tools under systemd. The driver checks an initially absent output, wrong-system refusal, the terminal native receipt and the actual output bytes. It cuts replies after committing source success and release, then asks for the same historical receipt and drain evidence with the worker transport unavailable. This local scope requires no transfer between stores. The observation establishes no continued retention after collection. The normal scheduler and existing guest variants keep their defaults.

At revision `b275261dbe6c3da7c26015bfdb7615210be806f0` the guest passed in 40.23 seconds through cleanup. Run the same check from the repository root with `nix build -L --no-link .#checks.x86_64-linux.postgres-named-child`.
:::

:::theorem "postgres-held-realization" (parent := "queue-admission-implementation") (uses := "postgres-held-round, postgres-child-settlement") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.Round, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.role, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.Wake, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.job, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.visit, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.verify, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.openSource, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.runOnce, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.Prepared, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.verified, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.visited, Hydra.Controller.NamedRealizationConsumer.Postgres.Round.reopened")
Provision a realization cursor alongside the other ordinary held cursors. Bind the origin to one destination through its immutable `worker_destination` row. The claimant roster identifies the cursor. Each visit must still check the returned grant. A successful visit recovers the configured worker from the stored enrollment, projects the first assignment for the exact claimant and reads the original charged winner at assignment zero.

For pending work, retain the exact worker input and recover its original grant receipt. Only an absent comparison permits the reservation path, which checks the origin again. A retained grant can lead to historical recovery after slot release. A successful terminal origin takes only the settlement path. The caller supplies the authenticated transport, preparation and result checks. Keep the protected histories and exclusive issuer assumptions of {bpref "postgres-child-settlement"}[child settlement] through every effect, including input retention.
:::

:::proof "postgres-held-realization"
Trace the endpoint checks before the bounded page and after the joined visits. Use the {bpref "postgres-held-round"}[held round] for the revision comparison. Split an individual successful visit on the original decision and the retained comparison. A failed visit can still advance the marker. Unavailable endpoint verification after the joins prevents that advance.

The native `NamedAdmission.lean` fixture restarts PostgreSQL, loses the committed cursor reply on an unrelated grant for the same claimant and rejects its stale predecessor. The next child obtains a slot. Withdrawing the registration reader after failed preparation keeps that marker unchanged. Reopening and wrapping recover the same dispatch. A cancelled slot refuses a further visit and leaves the origin charged. The one-host guest exercises execution and settlement directly. This library round leaves service selection and cross-writer recovery open.
:::

:::definition "postgres-realization-command" (parent := "queue-admission-implementation") (uses := "postgres-held-realization") (lean := "Hydra.Controller.NamedRealizationConsumer.Route.valid, Hydra.Completion.ResourceReservedPostgres.reopen, Hydra.Completion.Postgres.Evidence.reopenManagedPool")
Run `nix run .#hydra-scheduler-postgres -- execute-realizations CONFIG --once` for one page on a provisioned fixed route. The standard scheduler retains its SQLite configuration. The PostgreSQL command reopens both ledgers without creating schemas. Keep the original pins in a protected JSON file independent of the three libpq services.

* Give `registry`, `ledger` and `workerLedger` each a `service` and an absolute `serviceFile`. Pin the registration pair with `evaluationOrigin` and `realizationOrigin`, and provide the original array of `evaluationScopes`.
* Supply `ledgerHistory`, `pool` and `resourceLimits` for the ordinary named issuer. Each limit has a `name` and numeric `maximum`. Set `realizationBatch` between 1 and 1024.
* Supply `workerHistory`, `workerPool`, numeric `workerSlots`, `worker` and the activated `token`. Each history is 32 lowercase hex digits. Each origin and token is 64 lowercase hex digits. Give `route` the original named `claimant` as a decimal string, an IPv4 or DNS `host`, numeric `port` and optional positive `timeoutMs` (default 5000). Keep this endpoint authenticated and dedicated to the pinned worker. The managed slot uses claimant zero.
* Supply the launch `profile` and an array of eligible `systems`. Stage the derivation in the local Nix store at both roles before use. The controller checks the derivation, selected output name and eligible system before requesting execution. Each role needs the same interpretation of `local` and `/nix/store` for the work.

The {bpref "postgres-held-realization"}[round] recovers each grant and its enrolled selection. Repeat visits for pending work. A successful process exit can mean an empty page. With a retained worker slot, stopping or busy retirement prints a pending message and allows the pass to finish. Refusals and unavailable replies produce a nonzero exit after the other visits join. A refusal can leave a committed cursor advance.

This issuer settles only successful children. The command distinguishes waiting for a result from waiting for settlement after a confirmed completion. A reported local failure, missing confirmation of a proposed success, or a durable failed or cancelled destination makes the visit fail. The scheduler leaves the original charge in place. Revisit the exact grant after a lost reply. A failed child needs separate authorized recovery that accounts for the original permission and physical quiescence. This command supplies no failure policy. The PostgreSQL worker does not offer the named SQLite worker’s `terminalJoinedFailure` option.

`NamedAdmission.lean` injects an active worker’s negative local reply, checks that no effect command followed, and reads back both pending grants and both holds. `NamedRound.lean` checks an empty turn and crossed configuration, then recovers two refusals after PostgreSQL restart with a login lacking schema creation privileges. The worker endpoint is unused in these cases.

The packaged command supplies gzip for compressed gRPC replies without inheriting the caller’s search path. The separate one-host guest uses the installed scheduler and an already bound worker. After PostgreSQL restart one process rejects an unrelated row. The next recovers the child and requests Start. Before the fixture continues, it reads the consumed permission for the exact dispatch. Repeating Start cannot acquire a new permission. Direct recovery checks the output, matches the recorded occurrence at drain and settles the original charge across two lost replies.

At revision `bff4d6906a1067a1875c3e4ba84a43204f357485` the guest passed in 32.99 seconds through cleanup. Run `nix build -L --no-link .#checks.x86_64-linux.postgres-named-child-scheduler`.

The one-host replay check starts a fresh installed `--once` process for each visit after the worker binds the child. Each process uses the same saved configuration and original worker endpoint. In this run the scheduler requested Start, reported active work and later confirmed completion while settlement was pending. A database trigger refused the exact named release before it took effect. The fixture read back the committed source success with its charge still held. It independently checked the worker’s result, retirement and drain evidence for the same occurrence and verified that the worker slot was free.

The fixture then stopped the worker, verified its endpoint was unavailable and removed the trigger. A replacement scheduler recovered the success and released the charge offline. The saved cursor wrapped to the unrelated held request. The fixture checked the scoped marker and revision after initial dispatch and after each subsequent visit.

At revision `73325ce314e7c89d4a1513b1fef465bfd9297a90` the guest passed in 45.37 seconds through cleanup. Run `nix build -L --no-link .#checks.x86_64-linux.postgres-named-child-scheduler-replay`.

The one-host interrupted variant restarts PostgreSQL before Start. A trigger delays the worker’s claim for operation 81 at generation and assignment zero. The installed scheduler exits after the gRPC deadline while the same PostgreSQL backend still holds the trigger’s lock. Both the named grant and the managed worker slot remain pending and charged. No claim has committed. Once the fixture opens the gate, the original worker commits the claim and reports the dispatch active before any replacement scheduler starts.

The fixture counts one matching claim insertion attempt through retirement. It checks that the native receipt belongs to the original dispatch and that the local Nix output contains exactly `named-child-result`. The worker releases its slot with drain evidence for the same occurrence. A trigger blocks the named release after success commits. With the worker offline and the trigger removed, a fresh scheduler process releases the named charge. The receipt and drain evidence remain unchanged. This fixed-writer check leaves {bpref "postgres-worker-launch-refinement"}[continuity across writer changes] open.

At revision `7549ca41f4578e7f69f9dcece14a716dde063d2c` the guest passed in 39.95 seconds through cleanup. Run `nix build -L --no-link .#checks.x86_64-linux.postgres-named-child-scheduler-interrupted`.

Deployment still requires authenticated services, stable histories and whole-occurrence quiescence. Automatic failover remains open.
:::

:::theorem "sqlite-registration-rotation" (parent := "queue-admission-implementation") (uses := "bounded-registration-pages") (lean := "Hydra.Controller.DurableQueue.PagePosition, Hydra.Controller.DurableQueue.freshCut, Hydra.Controller.DurableQueue.registrationBounds, Hydra.Controller.DurableQueue.PagePosition.openAt, Hydra.Controller.DurableQueue.PagePosition.advance, Hydra.Controller.DurableQueue.RegistrationService.submit, Hydra.Controller.DurableQueue.RegistrationService.last, Hydra.Controller.DurableQueue.RegistrationService.submit_eq, Hydra.Controller.DurableQueue.RegistrationService.Frame, Hydra.Controller.DurableQueue.RegistrationService.Frame.cuts, Hydra.Controller.DurableQueue.RegistrationService.Frame.bounds, Hydra.Controller.DurableQueue.RegistrationService.Frame.marker, Hydra.Controller.DurableQueue.RegistrationService.Frame.attempts, Hydra.Controller.DurableQueue.RegistrationService.Wins, Hydra.Controller.DurableQueue.RegistrationService.Wins.callback, Hydra.Controller.DurableQueue.RegistrationService.Wins.rotation, Hydra.Controller.DurableQueue.RegistrationService.Wins.next, Hydra.Controller.DurableQueue.RegistrationService.restart_reset")
Set `registrationPageSize` to one and plan locally. Fix one ledger, its sorted evaluation scopes and its final realization source. Start counting winning revisions at a turn of source zero. On an empty or singleton page the local callback attempts exactly the encoded next marker. A successful comparison gives the same state transition for that callback. A normal callback return alone can hide a lost comparison.

Assume a faithful sequence of decoded reads, successful comparisons and exact marker recovery. Each source gets one turn per rotation, even across empty neighbors. Its next turn uses its own last considered request and saved upper key. Repeatedly restoring the initial cursor instead can keep a second source waiting forever. The provider must establish the common history and that even empty pages reach the callback.
:::

:::theorem "local-registration-visits" (parent := "queue-admission-implementation") (uses := "sqlite-registration-rotation, paged-first-fit-progress") (lean := "Hydra.Controller.DurableQueue.RegistrationService.local_eq, Hydra.Controller.DurableQueue.RegistrationService.Frame.Prefix, Hydra.Controller.DurableQueue.RegistrationService.Wins.batch_visit, Hydra.Controller.DurableQueue.RegistrationService.Wins.registered_visit")
On a local planning turn, the cursor callback submits the last fetched registration key even when every offer was filtered out. An empty source submits zero. The snapshot cannot shorten this local prefix.

Fix an immutable registration at zero-based rank `k` on one source. Use the {bpref "sqlite-registration-rotation"}[winning marker history] with a fixed roster. Count genuine registrations through each key, starting at zero for the sentinel. On each turn of the watched source require a nonempty consecutive prefix through at most the saved cut, with the exact upper key at the last rank. Refresh only after completing the round, preserving its prefix and covering `k`. These assumptions allow different page sizes and gaps in the request identifiers.

Supply successful comparisons and restored positions through the next source read after the {bpref "paged-first-fit-progress"}[initial delay]. Within that delay in source turns, a fetched row has rank `k` and the full page callback has the winning comparison’s state transition. To identify the registration itself, require actual source page reads whose returned rows match the immutable registration array at each reported rank, including generation, kind and placements. Counting keys alone would give an invented key 31 the same rank as key 30 in a history of 10, 30 and 50. The bound counts committed turns. It gives no deadline for services to answer, no win for an individual contender and no guarantee of capacity or grant.

In `ManagedWarmAdmission.lean`, PostgreSQL retains the third key as the cut while the worker is closed. After the first two rows, a fourth arrives. A fresh pass finishes the original suffix and rejects a stale comparison. With only the fourth registration eligible, the next pass wraps and grants the late request. Replay preserves its sole charge and the other three generations remain unknown.
:::

:::theorem "local-registration-retry" (parent := "queue-admission-implementation") (uses := "local-registration-visits, fresh-admission-after-error, paged-first-fit-progress") (lean := "Hydra.Controller.DurableQueue.RegistrationService.Retry.Ready, Hydra.Controller.DurableQueue.RegistrationService.Retry.Turn, Hydra.Controller.DurableQueue.RegistrationService.Retry.Visit, Hydra.Controller.DurableQueue.RegistrationService.Retry.answer, Hydra.Controller.DurableQueue.RegistrationService.Retry.retry, Hydra.Controller.DurableQueue.RegistrationService.Retry.after_failure")
Consider two serviced local turns on the same fresh registration with one placement and an empty pending journal. Each checked snapshot contains exactly that bound offer, which fits. The first cursor update raises an error. The actual admission pass reports a candidate read failure before preparing the proposal. A false comparison would be a different case because the callback discards its Boolean result.

Assume the driver handles that report and later reopens the same history. Supply the second visit, a winning comparison, completed cursor bookkeeping, continuing authorization, successful preparation and reservation, and an uncancelled pass. At the protected comparison require an unused operation, an unassigned pending generation and one free unit. The adapter must return the reference transition on that state and settle its recorded response. The theorem derives the local first-fit choice, exact submission and settled assignment zero.

The two-turn projection assumes actual source reads, faithful offer capture and callback results, and corresponding authority calls. Relating those observations to one ordered production history remains open. This covers no arbitrary interruption, commit ambiguity, worker launch or wall-clock bound. The {bpref "local-registration-visits"}[visit bound] counts winning turns and cannot supply a missing service response.

In the cold control of `ManagedWarmWorkerService.lean`, a PostgreSQL trigger aborts cursor updates before commit. A sequence counts at least two attempts by one continuous scheduler. The cursor, proposals, assignment and charge remain untouched. Removing the trigger lets the same process settle the original first grant while the worker is still cold. A fresh invocation recovers the single charge without starting work.
:::

:::theorem "one-row-registration-service" (parent := "queue-admission-implementation") (uses := "sqlite-registration-rotation, paged-first-fit-progress") (lean := "Hydra.Controller.DurableQueue.RegistrationService.Frame.page, Hydra.Controller.DurableQueue.RegistrationService.Frame.indexed, Hydra.Controller.DurableQueue.RegistrationService.Extends, Hydra.Controller.DurableQueue.RegistrationService.Wins.step, Hydra.Controller.DurableQueue.RegistrationService.Frame.funded, Hydra.Controller.DurableQueue.RegistrationService.Window, Hydra.Controller.DurableQueue.RegistrationService.Window.visit, Hydra.Controller.DurableQueue.RegistrationService.Window.selection, Hydra.Controller.DurableQueue.RegistrationService.moving_cut")
Count registrations through each key, with zero reserved for the beginning. Watch a registered row at zero-based rank `k`. Each indexed read on that source returns the next row through the cut and identifies the upper key exactly at its rank. A fresh cut after wrapping must include the target and preserve the earlier prefix.

These reads and the saved markers imply the page steps of the {bpref "paged-first-fit-progress"}[first-fit bound]. Supply winning revisions through the next source observation after the bound. Within the initial delay in source turns a row at rank `k` is visited, despite later arrivals. Continually extending the current cut can miss a row behind the anchor indefinitely in the unbounded rank model.

Assume the rank uniquely identifies the immutable registration on this source. Whenever visited during the window, its eligible alternatives must enter a validated singleton request with room for one alternative. The local first-fit incumbent selects its exact generation and kind. Later advice, authority contact, grant, expiry and physical service remain separate.
:::

The {bpref "snapshot-planner-equivalence"}[indexed planner equality] transfers its conclusions to that implementation.

:::theorem "first-fit-contention" (parent := "queue-admission-implementation") (uses := "paged-first-fit-progress") (lean := "Hydra.Scheduler.Visits.Watch.request, Hydra.Scheduler.Visits.Watch.alone, Hydra.Scheduler.Visits.Competes, Hydra.Scheduler.Visits.competes_of_miss, Hydra.Scheduler.Visits.recurring_or_contention, Hydra.Scheduler.Visits.recurring_of_turnover, Hydra.Scheduler.Visits.Contention.starves, Hydra.Scheduler.Visits.Contention.rotating")
Keep the cursor steps and submission rule. Suppose the target fits against existing holds alone throughout recurring visit windows. Each miss on such a visit selects an earlier request charging a resource also needed by a fitting target offer. If all such competing IDs across snapshots form a finite pool, either the target is selected arbitrarily late or one ID recurs on arbitrarily late misses. If each ID in the pool eventually leaves the selections for this source, the target recurs.

In valid two-request snapshots with one free unit, a first request taking that unit can starve the second on every visit. The first ID can stay fixed or change to a fresh ID each turn. The latter uses only the snapshot contract. A fixed journal prefix may exclude it. Selection alone gives no grant.
:::

:::theorem "maximum-count-contention" (parent := "queue-admission-implementation") (uses := "maximum-cardinality-advice, snapshot-placement-validation") (lean := "Hydra.Scheduler.Visits.Contention.alone_of_exhausts, Hydra.Scheduler.Visits.Contention.maximum_excludes_full")
Suppose every offer charges a positive amount of one shared resource. A validated plan selecting an offer that uses all remaining capacity must select it alone. If two requests fit together, every maximum-count reply excludes that offer. A request with only such offers is omitted at every visit satisfying these conditions, even when listed first.

`lean-tests/compute/SchedulerHighs.lean` repeats three observations with three CPU units and six memory units free. The first request needs all of both. Two fresh requests together use the same amounts. First fit selects the first request each time. HiGHS returns the feasible pair each time. The fixture supplies the same available capacity at each observation. It checks selection only. The {bpref "scheduler-progress"}[progress obligation] still needs a policy for service under sustained competition.
:::

:::theorem "missed-page-budget" (parent := "queue-admission-implementation") (uses := "paged-first-fit-progress") (lean := "Hydra.Scheduler.Visits.batch, Hydra.Scheduler.Visits.Checked, Hydra.Scheduler.Visits.misaligned")
Even turns visit the target with the unit held. Odd turns visit an empty row with the unit free. Visits and capacity recur but first fit always selects nothing. The example assumes empty-plan validation on both snapshots, checked executably for both work classes.
:::

:::definition "registration-wake" (parent := "queue-admission-implementation") (uses := "bounded-registration-pages") (lean := "Hydra.Controller.SweepWake.Gate, Hydra.Controller.SweepWake.disabled, Hydra.Controller.SweepWake.watch, Hydra.Controller.SweepWake.file, Hydra.Controller.DurableQueue.Config.wakeOnRegistrationChange, Hydra.Controller.DurableQueue.run")
Optional `wakeOnRegistrationChange` compares local registration file modification times before inventory and at wait. Changes coalesce into one skipped sleep. Coarse timestamps and changes during sleep can hide writes. Unrelated writes can trigger scans. Sampling requires continuous mode, distinct registration and ledger path strings and opt-in.

Hints carry no work or authority. Recovery, ledger and cursor checks still run. Continued scans require passes, metadata reads and timed waits to finish. Workers poll separately.
:::

:::theorem "registration-wake-bound" (parent := "queue-admission-implementation") (uses := "registration-wake") (lean := "Hydra.Controller.SweepWake.skip, Hydra.Controller.SweepWake.unavailable, Hydra.Controller.SweepWake.pause, Hydra.Controller.SweepWake.pause_exact, Hydra.Controller.SweepWake.skipped, Hydra.Controller.SweepWake.bounded")
For each sample pair and prior flag, waiting returns the policy flag. Missing samples retain the delay. Skips preserve the input world. Otherwise the delay supplies the output world. Carrying this flag through any finite sequence preserves at least half the delays rounded down, even under constant change.

The bound assumes serial sampling and flag propagation. Elapsed time and grant latency remain unbounded.
:::

:::definition "remote-queue-placement" (parent := "queue-admission-implementation") (uses := "durable-window-cursor, validated-placement-candidates") (lean := "Hydra.Controller.DurableQueue.RemotePlanner, Hydra.Controller.DurableQueue.PlannerSweep, Hydra.Scheduler.Grpc.planRemoteBefore")
Each exchange uses a dedicated native gRPC connection. With the full inventory, a snapshot can include both work classes. One monotonic sweep deadline covers dialing, handshake and RPC. After deferral, retry remaining eligible window offers with refreshed holds. Require one HTTP 200 and one `content-type` in initial headers, one framed message and one successful gRPC trailer status. Accept `application/grpc` or `application/grpc+proto` before parameters.

Validate the whole plan against the snapshot and recover exact calls before ledger adjudication. An invalid, unavailable or empty first plan yields no fresh candidates. Failed advice preserves the first plan. Prepared operations recover independently.
:::

## Revisiting held grants

Apply the {bpref "held-grant-revisit"}[revisit bound] to successful cursor advances in order. The scan needs exact pages in database order, continued progress and a target that stays visible as above. It bounds neither elapsed time nor retries and says nothing about the contents of a grant with that key.

:::definition "held-grant-rounds" (parent := "queue-admission-implementation") (uses := "held-grant-revisit, worker-ledger-continuity, sqlite-named-capacity-ledger, durable-window-cursor") (lean := "Hydra.Completion.ResourceReservedSQLite.heldPage, Hydra.Completion.ResourceReservedSQLite.heldRound, Hydra.Controller.DurableQueue.WindowCursor.withPage")
The shared page operation reads at the observed anchor. Both consumers call the continuation after joining their per-row tasks. Realization rechecks the pinned authority before reading and again before advancing. Without a marker there is no write. A failed revision comparison leaves the winning cursor intact. A failed IO call can leave advancement uncertain.

Both named consumers pin held-grant reads and cursor updates to the ledger history. Evaluation has one cursor per roster of authority and claimant pairs. Realization has a separate cursor per set of claimants. The upgrade starts v2 cursors from the beginning, leaves v1 cursor rows intact and preserves existing grants.

Each round scans the role’s request range through the highest held request ID seen at the start. Pages sort request IDs numerically, then generations and operations as text. After attempting a page, even if individual calls fail, the consumer saves the last tuple and upper bound together if the cursor revision still matches. An empty suffix starts a fresh round even if the grant at the upper bound disappeared.

Without that limit, a higher request arriving before each one-row pass can keep the scan from returning to the first grant. Higher IDs now wait for a later round. New grants in the remaining range can still join this one. Overlapping consumers can attempt the same page. A {bpref "held-grant-revisit"}[revisit] guarantees neither dispatch nor release.
:::

:::theorem "held-round-consideration" (parent := "queue-admission-implementation") (uses := "held-grant-rounds, postgres-held-page") (lean := "Hydra.Controller.DurableQueue.HeldRound.Role, Hydra.Controller.DurableQueue.HeldRound.Grant, Hydra.Controller.DurableQueue.HeldRound.Source, Hydra.Controller.DurableQueue.HeldRound.consider, Hydra.Controller.DurableQueue.HeldRound.run, Hydra.Controller.DurableQueue.HeldRound.run_ok, Hydra.Controller.DurableQueue.HeldRound.SQLite.grant, Hydra.Controller.DurableQueue.HeldRound.SQLite.read, Hydra.Controller.DurableQueue.HeldRound.SQLite.openSource, Hydra.Controller.DurableQueue.HeldRound.SQLite.openSource_ok, Hydra.Controller.DurableQueue.HeldRound.SQLite.read_ok, Hydra.Controller.DurableQueue.HeldRound.Postgres.grant, Hydra.Controller.DurableQueue.HeldRound.Postgres.read, Hydra.Controller.DurableQueue.HeldRound.Postgres.read_ok")
A successful scheduler round considered the rows returned at the observed cursor and completed the caller’s check after consideration. With a marker it attempted a comparison at that revision, which may have lost. A successful one-shot round also requires consideration to report no failed visit.

Both named SQLite consumers use this round. Opening supplies the roster’s observer and a read at the same ledger and role range. The read preserves the ordered calls, assignments and marker from the fixed-bound SQLite scan. The ordinary named PostgreSQL reader projects the same grant type from its checked page and returns its native continuation. In `HeldPage.lean`, an unavailable visit advances the SQLite cursor. After restart the next grant is found both before and after releasing the previous one.

The source must supply faithful ordered pages, valid markers and revision checks on a protected ledger. The grant type indexes the callback by role and ledger handle. It cannot authenticate a source or authorize dispatch. The PostgreSQL adapter below supplies the roster cursor, upper bound and wrap policy for ordinary named grants. Report sweeps run independently.
:::

:::theorem "held-cursor-after-refusal" (parent := "queue-admission-implementation") (uses := "held-round-consideration, maximal-held-service") (lean := "Hydra.Controller.DurableQueue.HeldRound.run_joined")
Consider a page with a marker after all visits have joined. If verification fails, the round returns that error before comparing revisions. Otherwise the observed cursor attempts the comparison, even when a visit failed. A comparison error propagates. After either a winning or a losing reply, the loop can continue. In one-shot mode a failed visit produces an error after that reply.

Count winning revisions across the consumers sharing this cursor. A local loss alone supplies no winning page or service evidence. A blocked visit can delay the next page indefinitely. Progress requires the joins, diagnostics and checks to return, recurring wins while pending and eligibility through the revisit window. The evaluation loop also waits for its report task before polling again.

In `HeldPage.lean`, SQLite supplies two rows for each role. One task waits while its peer runs. Failed verification leaves the original position. With a batch of one, a refused visit still saves a marker before the one-shot error. Reopening finds the second row and the stale comparison loses.
:::

:::theorem "postgres-held-round" (parent := "queue-admission-implementation") (uses := "held-round-consideration, postgres-held-page") (lean := "Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.Scope, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.provision, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.token, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.decode, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.update, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.advance, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.statement, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.snapshot, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.observe, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.page, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.read, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.openSource, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.observed, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.advanced, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.interrupted, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.page_ok, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.retained, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.failed_suffix, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.opened, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.considered")
Provision the ordinary named ledger once with its complete set of roster cursors. Each scope fixes the ledger identity, pool and limits, role, sorted roster and request interval. Reopening reads the existing revision and marker. A marker carries the entire scope, the last grant position and the round’s upper request bound. A nonempty suffix returns at that bound. A failed suffix propagates the error. An empty suffix permits a new maximum and page, each read at its own snapshot.

For a successful round the checked observer supplies the predecessor used by the scheduler’s comparison after consideration and verification. With no marker the round finishes without a cursor write. Otherwise the adapter requires an acknowledgement for its exact update. The statement locks the scoped row, compares the old revision and marker, and increments the revision with the new marker. Only a higher observed revision reports a lost comparison. A transaction error remains an error even if the write committed. Observe again before retrying.

In `HeldPage.lean` two writers use one revision. A committed marker survives a lost reply and restart, a delayed writer loses after wrap to the same position and a suppressed update yields an error. A later higher request waits for wrap. The fixture rejects missing and crossed cursors.

Require faithful SQL results and schema, protected cursor and reservation history, legal writers, and an independently retained ledger identity. A marker cannot authenticate the page that produced it. The result gives no progress bound across rosters. PostgreSQL dispatch, settlement and report integration require their own authority bindings.
:::

:::theorem "held-grant-progress" (parent := "queue-admission-implementation") (uses := "held-grant-rounds, held-grant-revisit") (lean := "Hydra.Completion.ResourceReservedSQLite.heldUpper, Hydra.Completion.ResourceReservedSQLite.markerFields, Hydra.Completion.ResourceReservedSQLite.markerText, Hydra.Completion.ResourceReservedSQLite.held_step, Hydra.Completion.ResourceReservedSQLite.finite_anchors, Hydra.Completion.ResourceReservedSQLite.held_progress")
The scan reaches the target tuple within the page bound under the following conditions. Start at a saved marker. A successful `heldRound` keeps the upper bound on a nonempty suffix. On an empty suffix it reads a new maximum and, when a grant remains in range at that read, requests a fresh page. It pairs the last returned tuple with the bound used for that page.

Apply the {bpref "held-grant-revisit"}[page bound] to consecutive winning revisions for one ledger, roster and range. Require exact ordered pages, positive limits and faithful transfer of each saved marker. Include the target request when determining each new maximum. Keep the target visible at the separate fresh read and whenever it is ahead of the cursor within the current bound. Require successful progress through the page budget or the first hit.

A returned page contains the target request, generation and operation. The order key must distinguish that tuple. A projection to request 8 alone would conflate operations 2 and 10. The theorem assumes the SQL observations and cursor handoff. It guarantees no assignment identity or worker action.
:::

:::theorem "held-evaluation-start" (parent := "queue-admission-implementation") (uses := "headless-named-evaluation-consumer, managed-start-recovery, grant-receipt-replay, evaluation-start-session") (lean := "Hydra.Controller.NamedEvaluationConsumer.Target, Hydra.Controller.NamedEvaluationConsumer.selectEndpoint, Hydra.Controller.NamedEvaluationConsumer.task, Hydra.Controller.NamedEvaluationConsumer.Observed, Hydra.Controller.NamedEvaluationConsumer.Target.Opportunity, Hydra.Controller.NamedEvaluationConsumer.finish, Hydra.Controller.NamedEvaluationConsumer.Target.Issued, Hydra.Controller.NamedEvaluationConsumer.Target.Opportunity.issued, Hydra.Controller.NamedEvaluationConsumer.Target.Issued.submit, Hydra.Controller.NamedEvaluationConsumer.no_dispatch, Hydra.Controller.NamedEvaluationConsumer.awaiting, Hydra.Controller.NamedEvaluationConsumer.unavailable, Hydra.Controller.NamedEvaluationConsumer.begin_exception, Hydra.Controller.NamedEvaluationConsumer.Target.no_start, Hydra.Controller.NamedEvaluationConsumer.Target.no_remote")
Take a recorded evaluation grant and the protected client selected for its descriptor. Require the same authority and claimant, an open settlement check, a receipt lookup on an extension of that history and an exact pending dispatch at the subsequent read. The adapter must return a typed result for this Start.

The held task submits the original attempt, profile, binding and operation to that client. Each invocation projects to the caller’s submission on the same request. A typed failure still counts as a submission and fails the task. Even an adapter that always returns an error can satisfy this law. It proves neither network delivery nor physical launch. Replacement can race after the dispatch read.

A missing route, a substituted journal reader that cannot launch, a failed authority check or an IO exception gives no such observation. Waiting for quiescence and finding no current dispatch can both return success without Start.
:::

:::theorem "held-evaluation-service" (parent := "queue-admission-implementation") (uses := "held-grant-progress, held-evaluation-start, grant-receipt-replay") (lean := "Hydra.Controller.NamedEvaluationConsumer.Sweep, Hydra.Controller.NamedEvaluationConsumer.Sweep.delay, Hydra.Controller.NamedEvaluationConsumer.Sweep.Wins, Hydra.Controller.NamedEvaluationConsumer.Sweep.Authentic, Hydra.Controller.NamedEvaluationConsumer.Sweep.Read, Hydra.Controller.NamedEvaluationConsumer.Sweep.Wins.exact, Hydra.Controller.NamedEvaluationConsumer.configure, Hydra.Controller.NamedEvaluationConsumer.Actor, Hydra.Controller.NamedEvaluationConsumer.Sweep.Service, Hydra.Controller.NamedEvaluationConsumer.Sweep.recurring")
Apply the {bpref "held-grant-progress"}[revisit bound] from a saved evaluation cursor, with requests from zero through the evaluation maximum and batches of 1 through 32. Require every returned grant to agree with its receipt on one extending history. The first matching page within the bound contains the complete original request and assignment.

Assume arbitrarily late winning windows with {bpref "held-evaluation-start"}[Start service] on the first target page. An actor must run that row with the configured route and observe both the receipt and the current dispatch in order after the page snapshot. Actors can overlap and use different store clients on that pinned ledger. They share the target’s protected endpoint. The same caller submission then recurs across invocations.

If visits fall on even turns and service only on odd turns, both recur without a single joint opportunity. The provider must establish the winning reads, shared history, task execution and joint opportunities. Fairness from submission remains open under {bpref "scheduler-progress"}[scheduler progress].
:::

:::theorem "sqlite-held-first-page" (parent := "queue-admission-implementation") (uses := "held-grant-progress") (lean := "Hydra.Completion.ResourceReservedSQLite.held_initial, Hydra.Completion.ResourceReservedSQLite.Window, Hydra.Completion.ResourceReservedSQLite.Cold, Hydra.Completion.ResourceReservedSQLite.Cold.read, Hydra.Completion.ResourceReservedSQLite.Cold.page, Hydra.Completion.ResourceReservedSQLite.Cold.Stable, Hydra.Completion.ResourceReservedSQLite.Cold.Stable.first, Hydra.Completion.ResourceReservedSQLite.Cold.Stable.offered, Hydra.Completion.ResourceReservedSQLite.Cold.finish, Hydra.Completion.ResourceReservedSQLite.Cold.finish_empty, Hydra.Completion.ResourceReservedSQLite.Cold.finish_compared")
Start a named realization sweep with no saved marker. Number the distinct held grants in SQL order from zero. For a positive batch size `b`, the visitor first receives the complete grant at position `k` on call `1 + k / b` using integer division. The configured consumer accepts batches from 1 through 32.

Assume successful observations and pinned reads through that call, an in-range first maximum, exact pages of one stable inventory and faithful marker decoding. Without a maximum or with one below the lower bound, the initial read returns an empty page and no marker. Keeping just the target charged does not preserve its rank. With a batch of two, insert requests 11 and 12 after reading 9 and 10 from the inventory 9, 10, 99. Request 99 now arrives on call three with the same maximum.

For consecutive winning calls, keep the same ledger, claimant roster and range. Require the visitor to finish each preceding page, the revision comparison to win and the next observation to read back that exact marker. The proof needs only the marker equality across calls. It does not order the IO histories. Without a marker the continuation skips the write. Even a lost comparison runs the continuation, and repeatedly reading an unchanged cursor can repeat a page indefinitely.

The bound counts offers to a visitor. It gives no time bound, eligibility, worker contact or new grant.
:::

:::theorem "sqlite-held-submission" (parent := "queue-admission-implementation") (uses := "sqlite-held-first-page, headless-named-realization-consumer") (lean := "Hydra.Completion.ResourceReservedSQLite.Cold.submit, Hydra.Completion.ResourceReservedSQLite.Cold.Stable.scheduled")
Under the {bpref "sqlite-held-first-page"}[first scan assumptions], take all pages through the last nonempty page of a nonempty roster. The named realization visitor submits a dedicated task for every row before waiting on that page. Read the row from each pair of row and task handle passed to the wait loop. Concatenating these lists in page order gives the original roster exactly, even if every task fails.

A fixed eligibility filter therefore selects the same rows in the same order. Live dispatch and hold checks can change. The proof assumes successful observations and reads on each call, with exact marker readback between pages. It leaves the wait loop and cursor comparison to the caller and proves neither worker contact nor admission of fresh requests.
:::

:::theorem "sqlite-held-service" (parent := "queue-admission-implementation") (uses := "held-grant-progress, headless-named-realization-consumer, watched-dispatch-decision, recoverable-completion-store") (lean := "Hydra.Completion.ResourceReservedSQLite.Scan, Hydra.Completion.ResourceReservedSQLite.Scan.delay, Hydra.Completion.ResourceReservedSQLite.Scan.Wins, Hydra.Completion.ResourceReservedSQLite.Scan.Authentic, Hydra.Completion.ResourceReservedSQLite.Scan.Read, Hydra.Completion.ResourceReservedSQLite.Scan.Wins.exact_row, Hydra.Completion.ResourceReservedSQLite.RecordedGrant.selection, Hydra.Completion.ResourceReservedSQLite.Scan.pages, Hydra.Completion.ResourceReservedSQLite.Scan.Wins.contact, Hydra.Completion.ResourceReservedSQLite.Scan.continuing, Hydra.Completion.ResourceReservedSQLite.changed_expectation")
Start with a recorded grant. Require every returned row to agree with its receipt along one ordered completion history. Within the SQLite revisit bound, a successful pinned read then returns the exact original request and assignment. Changing only the expected prior assignment preserves the tuple and every field of the pending dispatch but makes replay conflict.

For a first assignment, require the descriptor to identify the watched work and the successfully opened client roster to include its claimant. While the dispatch stays pending forever, assume arbitrarily late winning windows with worker service through the revisit bound and a policy-accepted report that remains available once observed. This supplies the {bpref "watched-dispatch-decision"}[continuing polling premise].

The adapter must justify SQL observations, cursor order, history and work attribution, and actual polling at the protected authority. A configured route can fail. The consumer can advance its cursor even when a worker task fails.
:::

:::theorem "sqlite-held-roster" (parent := "queue-admission-implementation") (uses := "sqlite-held-service, held-roster-persistence") (lean := "Hydra.Completion.ResourceReservedSQLite.Scan.Authentic.row, Hydra.Completion.ResourceReservedSQLite.Scan.stable_roster, Hydra.Completion.ResourceReservedSQLite.descriptor_alias")
Watch finitely many live first assignments on one scan. Require successful pinned reads and full receipts for all returned rows on one protected SQLite history, including the commit turns. Two descriptors can project to the same work and ordering tuple while replay of the second conflicts.

Give each claimant a route. For each perpetually pending dispatch require arbitrarily late winning windows with service through its revisit bound and a retained acceptable report. Under the serialized polling and terminal history premises, each decision has a read containing its exact original grant on the commit turn. From a common cut onward the abstract authority retains every decision.

The provider must justify winning cursor updates, relate the SQLite receipts to that authority and explain how concurrent worker completions fit the serialized steps. This supplies provider evidence for the {bpref "scheduler-progress"}[generic progress obligation]. Physical settlement remains separate.
:::

:::theorem "sqlite-held-pairs" (parent := "queue-admission-implementation") (uses := "sqlite-held-service") (lean := "Hydra.Completion.ResourceReservedSQLite.Scan.Matching, Hydra.Completion.ResourceReservedSQLite.Scan.Wins.paired, Hydra.Completion.ResourceReservedSQLite.alternating_pair, Hydra.Completion.ResourceReservedSQLite.Scan.recurring_pairs")
Consider two {bpref "sqlite-held-service"}[winning scan windows] on one protected history. Fix a first assignment, its work interpretation and its configured route. Require the ordered page keys to agree at corresponding offsets through the first target page in either window. The cuts may differ. Arrivals beyond that prefix can join the second round.

Both windows reach the same exact grant at the same offset within the smaller revisit bound. For every offset through that bound, suppose at least one of the two corresponding calls has service for this worker, including verification and delivery. One of the two visits then makes contact.

For example, service alternating on winning reads covers matching windows starting an odd number of reads apart. Arbitrarily late such pairs give arbitrarily late contacts. With an even separation the two visits can both miss service. The {ref "check-paired-held-visits"}[SQLite check] follows old and new holds across three rounds. Maintaining suitable windows, receiving a report and establishing physical execution remain separate obligations.
:::

## Dispatching a named realization

:::definition "headless-named-realization-consumer" (parent := "queue-admission-implementation") (uses := "headless-named-capacity-admission, held-grant-rounds, worker-ledger-continuity, controller-worker-dispatch, durable-worker-launch-permission") (lean := "Hydra.Controller.NamedRealizationConsumer.runFile, Hydra.Controller.NamedRealizationConsumer.attach, Hydra.Controller.NamedRealizationConsumer.Ledger.verify, Hydra.Controller.NamedRealizationConsumer.advance, Hydra.Controller.WorkerDispatch.ScopedTransport.viaGrpc, Hydra.Completion.ResourceReservedSQLite.openPinnedStore, Hydra.Controller.DurableQueue.SQLiteCursor.openRealizationSweep, Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret, Hydra.Controller.WorkerDispatch.Client.advance, Hydra.Controller.WorkerDispatch.Client.retire, Hydra.Agent.Recovery.prepareNamedSQLite, Hydra.Agent.Recovery.openNamedSQLite, Hydra.Agent.ReservationScope.openNamedSQLite, Hydra.Agent.ReservationScope.readNamedSQLite, Hydra.Completion.ResourceReservedSQLite.exactCharges, Hydra.Agent.ExecutionAuthority.openNix")
`hydra-scheduler execute-realizations` pages through all realization holds and looks up each claimant’s route. Recover the original grant and assignment. For current dispatches, compare worker results with the derivation, output name and any known path before proposing success. Unconfirmed commands may leave held work for retry. Diagnostics cannot establish permission use. Retire stale grants. The journal fences unused permission. Consumed permission can outlive its caller.

Provision the launch journal and reservation identity before admission. First activation requires no holds. Read lineage and active scope together before opening both handles. Match their histories and pin page and cursor. Each SQLite send checks both values transactionally and carries the original scope. Local unused retirement checks scope at write. Workers check history, scope and claimant. Local and delegated direct claims check charges transactionally. Decision and release need separate evidence. `trustDirectSuccess` requires success to cover all physical work. Worker loss after claim can strand charges.

{bpref "held-grant-rounds"}[Held rounds] revisit charged work. {bpref "bounded-registration-pages"}[Registration cuts] cover fresh admission only. Publication requires separate evidence.

:::

:::theorem "named-recovered-proposal" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer") (lean := "Hydra.Controller.NamedRealizationConsumer.Replay.matchesOutput, Hydra.Controller.NamedRealizationConsumer.Replay.scripted, Hydra.Controller.NamedRealizationConsumer.Replay.active_proposes")
A scripted worker returns an active snapshot with a matching derivation, output name and pinned output path. For any supplied grant, the dispatch client using the named consumer’s comparison proposes that recovered output without issuing a new start. The worker replies with an abstention. This checks the client branch only. The script supplies no evidence of grant authority or of a committed result.
:::

:::theorem "named-output-start-boundary" (parent := "queue-admission-implementation") (uses := "named-recovered-proposal, request-freshness-distinction") (lean := "Hydra.Controller.NamedRealizationConsumer.Replay.start_not_determined")
The named comparison permits reuse. Consider a request that also requires input and execution start at or after time 2. Fix matching work and output evidence and input observed at 2. Starting at 2 passes. Starting at 1 or lacking start evidence fails. No classifier of just the expected work and output evidence can match both decisions.

To {bpref "request-policy-refinement"}[support such a policy] on replay, establish the original execution bound independently or withhold success. A planner’s choice supplies no start evidence.
:::

:::definition "named-sqlite-unused-settlement" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, unused-retirement-history, held-release-effect") (lean := "Hydra.Agent.Recovery.settleUnusedNamedSQLite")
When a visit finds a superseded or terminal dispatch, the named SQLite consumer can settle a retired-unused hold with the old worker offline. It checks the protected reservation history, active scope, exact dispatch and charge, unused retirement and absence of a managed occurrence under one write lock. The update releases the matching hold. A repeat leaves the hold released.

The SQLite `runFile` path also works when the old claimant is absent from a nonempty roster. Generic `advance` still uses worker settlement. The deployment must retain one history that accounts for every start and retirement. The adapter check needs a refinement to the protected history model. Claimed work still needs settlement evidence.
:::

:::definition "worker-activity-read" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, grpc-method-lookup") (lean := "Hydra.Agent.ExecutionAuthority.NixSelection.run, Hydra.Agent.ActivityCache.Cache.record, Hydra.Agent.Grpc.Activities.register, Hydra.Web.Jobsets.NamedResult.Result.withActivities, Hydra.Web.Jobsets.NamedResult.Result.withActivities_preserves")
On a direct named worker with ordinary control, enable `recordActivities` to retain build, substitution and copy starts from the Nix build command that returned the selected output. A stop records closure only. A successful output alone supplies no steps.

The process keeps the latest `activityCacheEntries` captures (default 32). It skips traces over 4096 rows or the wire budget. Restart or eviction can lose a trace. Keep one ledger history and reservation scope for the cache lifetime.

With `resultWorkers` and `readActivities` enabled in `namedQueue`, the gateway finishes primary reads before spending a separate one-second page budget on diagnostics. It asks the same claimant for the exact dispatch and observed output. A returned list can be empty. A failed read preserves the checked result. Only its activities can change.
:::

:::theorem "worker-activity-exchange" (parent := "worker-control-implementation") (uses := "joint-observation-exchange, worker-activity-read") (lean := "Hydra.Agent.Grpc.Activities.Exchange.lookup_iff, Hydra.Agent.Grpc.Activities.Exchange.decode_iff, Hydra.Agent.Grpc.Activities.Exchange.Answers, Hydra.Agent.Grpc.Activities.Exchange.Faithful, Hydra.Agent.Grpc.Activities.Exchange.Paired, Hydra.Agent.Grpc.Activities.Exchange.Delivered, Hydra.Agent.Grpc.Activities.Exchange.delivered_iff, Hydra.Agent.Grpc.Activities.Exchange.attributed")
Pair the optional activity fetch with the designated worker’s successful handler on the same request and reply bytes. Assume successful decoding preserves the echoed query and supported rows. A list returned by the client then gives a completed projected exchange and an accepting caller trace for that scope, dispatch and output evidence. Both client clock readings precede the deadline.

The worker read its pinned history and the requested active scope, matched the claimant and allowed the descriptor. Its subsequent cache snapshot supplied the first exact dispatch and evidence match. Even an empty list requires a hit.
:::

After eviction, an earlier reply still decodes for the identical query. A new lookup can fail. Cache keys omit the scope, so attributing capture to a particular activation requires a stable association between the cache and that activation. These diagnostics establish neither execution nor current output availability.

:::theorem "recovered-dispatch-interval" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, worker-dispatch-observation, grant-receipt-replay, execution-settlement-history") (lean := "Hydra.Completion.GrantRecovery.State.pending_of_later, Hydra.Controller.WorkerDispatch.recovered_interval, Hydra.Controller.WorkerDispatch.lagging_assignment")
Suppose a grant history records an operation for a key. If the dispatch for that operation is pending at a later cut, it was pending at every intervening cut.

Suppose the named realization consumer recovers a grant, reads the winner and finds the recovered dispatch pending and held. Assume the receipt, winning operation and record, and pending dispatch reflect three ordered cuts of one grant history. Require an execution history that agrees on the initial assignment for this key and records the final hold.

The winner must be the recovered dispatch. The execution history holds the assignment throughout the interval. Without initial agreement, even a safe execution history can acquire the hold only at the end.
:::

The {bpref "assignment-grant-recovery"}[recovery theorem] uses a protected history and a current hold observed at the dispatch decision. Deployment must preserve those observations across replacement. Workers still check launch permission at use.

:::theorem "interrupted-grant-handoff" (parent := "queue-admission-implementation") (uses := "prepared-grant-recovery, authority-handoff-history, worker-dispatch-observation") (lean := "Hydra.Controller.WorkerDispatch.retry_then_recover, Hydra.Controller.WorkerDispatch.replay_after_takeover")
Suppose a prepared submission returns an error after a confirmed reserve. Associate those calls with an order that protects the unanswered comparison under a fresh operation. Interpret a successful retry through the original wrapper and a subsequent receipt lookup at ordered, authorized snapshots. The lookup may use another store after handoff.

The retry recovers the first recorded comparison without changing grant state. The separate lookup reports its recorded rejection or rebuilds the full dispatch that was pending just after the grant. Interruption alone cannot distinguish commitment from failure before comparison.

In the counterexample, the promoted journal includes a replacement from the same claimant for the same work. Lookup and replay still return assignment zero. Assignment one is pending and the old resolution is stale.
:::

:::theorem "named-start-grant-interval" (parent := "queue-admission-implementation") (uses := "interrupted-grant-handoff, recovered-dispatch-interval, named-instance-claim, named-authority-served-claim, execution-settlement-history") (lean := "Hydra.Controller.WorkerDispatch.start_interval")
Take the issued dispatch and its protected lookup from {bpref "interrupted-grant-handoff"}[grant recovery]. Pair a direct worker’s fresh Start with the exact named claim handler. Require an admitted writer after the lookup and a legal execution history aligned with the journal at issue and claim. At acquisition the key must still have that pending assignment number and its charge.

The dispatch, including operation and descriptor, was current at every journal prefix from issue through acquisition. The charge was present at every intermediate execution state. A superseded or completed dispatch at lookup therefore excludes a fresh Start under these conditions. A claim acquired earlier can still have a delayed reply.

The adapter must authenticate and correlate the calls, justify the common histories and enforce the atomic claim checks. Physical execution and retirement require separate evidence.
:::

:::theorem "recovered-worker-report" (parent := "queue-admission-implementation") (uses := "worker-dispatch-observation, grant-receipt-replay, worker-report-authority-cut") (lean := "Hydra.Completion.GrantRecovery.State.issued_of_record, Hydra.Controller.WorkerDispatch.recovered_issue, Hydra.Controller.WorkerDispatch.recovered_report, Hydra.Controller.WorkerDispatch.same_guard_different_dispatch")
Suppose a worker recovers a grant and the lookup reflects a receipt at a cut reachable from empty. An explaining history has a cut at or before recovery with both the complete original request and its pending dispatch. Every extension replays that comparison without changing authority.

For an ordinary report on that handle at a later cut in the same history, the guard returns `committed` iff the full dispatch is still pending at the guard. It returns `stale` iff a newer assignment has taken over, including one that has already resolved.

Two histories from empty can agree on the generation, claimant and assignment yet differ in operation and descriptor. The second guard can commit using those three fields from the first. Deployment must justify the common order, caller authentication and report policy. Receipt recovery alone supplies no current launch permission.
:::

:::theorem "named-queue-pin-observation" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer") (lean := "Hydra.Controller.DurableQueue.Pins.decode, Hydra.Controller.DurableQueue.Pins.decode_ok")
Acceptance entails distinct valid registration role IDs matching the ordered ledger binding. History and scope come from one valid row. A supplied source pin must equal scope. Substituting a different history fails.
:::

`hydra-scheduler named-pins QUEUE_JSON` checks initialized pool limits, binding and identities in one ledger transaction. The separate registration read assumes trusted schemas and stable authoritative paths. Replacement can combine states that never coexisted. Copies preserve pins without fencing writers.

:::theorem "named-route-verification" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, worker-route-validation") (lean := "Hydra.Agent.ReservationScope.observePinnedSQLite, Hydra.Controller.NamedRealizationConsumer.verifySQLite, Hydra.Controller.NamedRealizationConsumer.Answers, Hydra.Controller.NamedRealizationConsumer.same_snapshot")
Fix a ledger snapshot. Assume each handle check succeeds iff the same binary identity test passes. Require the pinned query to return a row iff identity passes and the original route query returns that row. Across all initial IO states, SQLite and separate generic checks then agree on success. Both reject undecodable rows.

Acceptance implies neither a shared snapshot across mutable opens nor continued route validity through receipt.
:::

### Who authorizes a direct worker?

:::theorem "named-worker-claim-source" (parent := "queue-admission-implementation") (uses := "named-authority-port") (lean := "Hydra.Agent.WorkerInstance, Hydra.Agent.WorkerInstance.parse, Hydra.Agent.NamedAuthority.ClaimSource, Hydra.Agent.NamedAuthority.ClaimSource.command, Hydra.Agent.NamedAuthority.UsesJournal, Hydra.Agent.NamedAuthority.UsesJournal.withLaunchCheck, Hydra.Agent.NamedAuthority.openWorker_uses_journal, Hydra.Agent.NamedAuthority.openNix_uses_journal")
Opening a direct worker, including Nix, installs the supplied route, call and claim source without managed claims. Local launch checks preserve the journal. Ordinary claims identify the dispatch. Bound claims add the configured instance.
:::

Dropping the instance preserves the dispatch completion guard. The adapter and wire accept 1–128 case-sensitive ASCII letters, digits, dots, underscores or hyphens. Deployment must supply the worker’s own ID and authenticate calls independently.

:::definition "named-direct-authority" (parent := "queue-admission-implementation") (uses := "sqlite-named-capacity-ledger, worker-ledger-continuity, named-route-verification, named-authority-port, named-authority-served-claim, named-authority-lost-claim, named-authority-receipt") (lean := "Hydra.Agent.Recovery.DirectJournal, Hydra.Agent.Recovery.DirectJournal.scope, Hydra.Agent.Recovery.DirectJournal.journal, Hydra.Agent.Recovery.openDirectNamedSQLite, Hydra.Agent.NamedAuthority.Route.observe, Hydra.Agent.NamedAuthority.serve, Hydra.Agent.NamedAuthority.Route.journal, Hydra.Agent.ExecutionAuthority.openDirectWorker, Hydra.Agent.NamedAuthority.openWorker, Hydra.Agent.NamedAuthority.openNix")
A remote authority owns SQLite access. It checks history, scope and claimant and uses the original dispatch throughout. The direct journal omits managed methods. Permission, claim and retirement check the exact grant, active scope and absence of a managed record for this assignment. Retirement must exclude competing managed claims transactionally. Earlier reads can go stale.

Completion requires `claimed` or `retired-claimed`. Release also accepts `retired-unused`. Narrower ledger calls rely on immutable exact launch records in one protected history.

Only a {bpref "named-authority-lost-claim"}[fresh claim reply] permits launch. Lost claims can strand charges. Failed releases leave settlement uncertain. Protect route and caller, reserve the claimant for direct work and justify whole-attempt quiescence. Managed recovery needs its own boundary.
:::

:::definition "named-authority-handler" (parent := "queue-admission-implementation") (uses := "named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Grpc.register, Hydra.Agent.NamedAuthority.Grpc.handle, Hydra.Agent.NamedAuthority.Grpc.client")
The handler rejects a request that fails decoding before calling the authority. A callback error or a reply of the wrong kind returns `unavailable` after the call. A claim may already have consumed permission.
:::

:::theorem "named-authority-receipt" (parent := "queue-admission-implementation") (uses := "named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Grpc.decodeReply_exact")
Decoder acceptance implies a decoded route and command, a matching answer and canonical reply bytes echoing the entire request.
:::

A bound claim uses operation 8 (`CLAIM_AT`) with instance field 8. Legacy operation 4 omits it. An optional field on 4 could be ignored. An old handler rejects 8. Decoding reconstructs the command and checks canonical encoding.

The client draws 32 bytes per invocation, including retries. `NamedAuthorityGrpc.lean` checks 21 result tags and rejects receipts with a changed token or a crossed descriptor for claim, resolve and release. A simulated error after claim yields unavailable with an empty body. Retry with a new token observes `alreadyClaimed`.

:::theorem "named-authority-native-resolve" (parent := "queue-admission-implementation") (uses := "named-authority-receipt, named-authority-handler, named-authority-served-completion, named-worker-completion-exchange") (lean := "Hydra.Agent.NamedAuthority.Grpc.configured, Hydra.Agent.NamedAuthority.Grpc.Received, Hydra.Agent.NamedAuthority.Grpc.client_received, Hydra.Agent.NamedAuthority.Grpc.invoke, Hydra.Agent.NamedAuthority.Grpc.Paired, Hydra.Agent.NamedAuthority.Grpc.resolve_injective, Hydra.Agent.NamedAuthority.Grpc.Paired.resolve, Hydra.Agent.NamedAuthority.Grpc.proposal, Hydra.Agent.NamedAuthority.Grpc.retained")
A direct named Nix worker keeps the native guard through launch preparation. Pair its successful Resolve call with the installed Invoke callback that answered this request. The checked body identifies the exact resolution result for the worker’s proposal. The authority checked the route and a claimed or retired-claimed launch record for the full dispatch before calling the ledger on that assignment and decision.

Given the recorded grant and a reachable protected history that interprets this ledger call as a commit, each legal continuation retains the original grant receipt and terminal decision. An agreeing resolution replays and a different decision conflicts. This route stores an outcome without artifact bytes.
:::

:::proof "named-authority-native-resolve" (uses := "named-authority-exchange")
Invert the client’s challenge draw, request check and bounded exchange. Use the attributed bytes at the registered callback. The five canonical resolution replies have distinct final tags. Project the typed call and apply the direct journal and grant history laws.

In `NamedAuthorityGrpc.lean`, a repeated challenge admits two different receipts for the same command. A fresh challenge excludes the old bytes, but a locally encoded answer still passes. In `NamedAuthority.lean`, a loopback worker proposes failure through a substituted resolver that reports commitment without writing. The exact claim and route pass, yet a second SQLite connection sees pending work. Restoring the real resolver allows success to commit, replay and conflict with failure.

The {bpref "completion-session-refinement"}[deployment] must authenticate this invocation and preserve one history. The {bpref "guarded-outcome-refinement"}[outcome policy] must justify the worker’s classification.
:::

:::theorem "managed-authority-receipt" (parent := "queue-admission-implementation") (uses := "unary-reply-session") (lean := "Hydra.Agent.NamedAuthority.Managed.Command.accepts, Hydra.Agent.NamedAuthority.Managed.decodeRequest_exact, Hydra.Agent.NamedAuthority.Managed.decodeReply_exact, Hydra.Agent.NamedAuthority.Managed.decodeReply_answered")
For one accepted `ManagedAuthority.Invoke`, the canonical reply echoes the request, including the route and 32-byte challenge, and answers that operation. The projected authority call has that request and the single accepted response. Crossing a retirement with an approval fails even for the same grant. The SQLite inventory adapter checks that each bounded page advances in persisted cursor order. Lexical ordering of those coordinates carries no scheduling priority.

The caller must generate fresh challenges and authenticate the route. Decoding cannot establish execution of the request, an honest authority or progress after a disconnect.
:::

:::theorem "managed-admission-rpc" (parent := "queue-admission-implementation") (uses := "unary-reply-session, warm-managed-admission, postgres-warm-managed-launch") (lean := "Hydra.Agent.NamedAuthority.ManagedAdmission.At, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeAt_exact, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.decodeReply_answered, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.handle_invalid, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.handle_unobserved, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.handle_emitted, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.register, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.clientAt, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.client, Hydra.Controller.WarmPool.Postgres.Managed.reopenAdmission")
The opened port is indexed by wire history, scope and claimant. Registration takes that index from the port. The decoder checks incoming route bytes and supplies the dispatch's claimant equality to the port. The PostgreSQL adapter checks its native pool history separately when opening that port.

`ManagedAdmission.Invoke` pairs the configured route, admitted instance, full dispatch and occurrence with a fresh request challenge. Claim returns a comparison receipt. A launchable read returns either absence or the exact occurrence indexed by the command. Invalid requests stop before the authority call. A successful handler response identifies the actual port invocation. A callback error leaves the outcome unobserved. The client checks the canonical echo before its request and reply projections terminate.

`ManagedAdmissionGrpc.lean` connects the registered gRPC listener to the protected PostgreSQL writer. A closed gate and an obsolete instance receive refusal. A crossed route and a legacy command cannot invoke the port. Dropping the reply after a committed claim leaves the hold and original instance in the writer. A later invocation rejects the old reply. Exact retry observes the consumed permission. Retirement removes the launchable observation and keeps its historical binding.

Run `nix run .#hydra-managed-admission-postgres -- CONFIG` to serve this port for one configured claimant. The JSON file supplies `postgres` (`service` and absolute `serviceFile`), native `history`, `wireHistory`, `scope`, `pool`, `resourceLimits`, the provisioned `claimants` roster, the chosen `claimant`, numeric `host` and `port`. Supply claimant IDs as decimal strings. Startup checks the existing managed pool and binds the listener to its wire history, scope and claimant.

The `managed-admission-service` check starts the packaged listener against an empty writer and verifies that startup fails without creating the authority schema. With a provisioned two-claimant fleet it checks startup and request scope, claims and reads back the configured claimant's exact occurrence, and verifies that a second roster member cannot claim through that listener.

The PostgreSQL 17 Nix smoke at `9f29db33` passed with the installed `b614330e` listener, whose registration takes the route as a separate argument.

Pair deployment responses with their invocations and authenticate the instance and route. The port supports admission and readback. Completion and physical entry have separate contracts.
:::

:::definition "managed-authority-execution" (parent := "queue-admission-implementation") (uses := "managed-authority-receipt, named-authority-receipt, managed-nix-claim-entry") (lean := "Hydra.Agent.NamedAuthority.Managed.openWorker, Hydra.Agent.NamedAuthority.Managed.serve, Hydra.Agent.NamedAuthority.Managed.read, Hydra.Agent.NamedAuthority.Managed.winner, Hydra.Agent.ExecutionAuthority.openManagedWorkerAt")
One protected listener per claimant serves `NamedAuthority.Invoke` for route checks, permission reads, current dispatch, retirement, resolution and release. It rejects direct launch claims. The managed exchange binds the claim to a physical occurrence, reads the execution identity, records quiescence, scans held work, retires eligible claims and reads winning evidence. Only a fresh acquisition authorizes handoff. A lost acquisition reply can leave a charged, unstarted attempt. Neither a lookup nor another claim supplies fresh permission.

After a used permission, release requires recorded quiescence for the retired dispatch. A worker replacement needs the same ledger history, authority scope and physical boundary. Protect these histories and exclude writable copies. The {bpref "worker-execution-refinement"}[physical execution correspondence] remains open.
:::

:::theorem "named-direct-completion" (parent := "queue-admission-implementation") (uses := "named-direct-authority, worker-guarded-completion") (lean := "Hydra.Agent.ExecutionAuthority.Worker.UsesExecutionAt, Hydra.Agent.ExecutionAuthority.Worker.UsesExecutionAt.withLaunchCheck, Hydra.Agent.NamedAuthority.Route.execution, Hydra.Agent.NamedAuthority.openWorker_uses_execution, Hydra.Agent.NamedAuthority.openNix_uses_execution, Hydra.Agent.NamedAuthority.complete_resolve")
Direct workers install per-dispatch guards preserved by launch checks. A returned guard receipt comes from a typed call with the original operation, descriptor, key, claimant, assignment and decision. IO errors give no conclusion. Attribution and effect depend on transport and ledger.
:::

:::theorem "worker-sqlite-advance-projection" (parent := "queue-admission-implementation") (uses := "named-route-verification, worker-advance-projection") (lean := "Hydra.Controller.WorkerDispatch.Projected.pinnedRead, Hydra.Controller.WorkerDispatch.Projected.SQLiteClient, Hydra.Controller.WorkerDispatch.Projected.sqlite_client, Hydra.Controller.WorkerDispatch.Projected.sqlite_observed_scope, Hydra.Controller.WorkerDispatch.Projected.sqlite_advance_projection")
Assume store and journal share SQLite path, pin and verification actions. Each command returning a reply starts with a pinned read of expected history and valid active scope together. Transport starts in that read’s final IO state with the command and scope.

On a snapshot advance this read supplies the route for the {bpref "worker-advance-projection"}[projected Observe exchange]. The caller must still match the send to a worker invocation.
:::

:::theorem "named-worker-selected-client" (parent := "queue-admission-implementation") (uses := "worker-sqlite-advance-projection, fixed-executor-admission") (lean := "Hydra.Controller.NamedRealizationConsumer.Config.client_at, Hydra.Controller.WorkerDispatch.Projected.sqlite_recovered_send")
In a successfully opened client table, every configured claimant selects the connector value for its own row. The positive port survives conversion to 16 bits and the effective timeout is positive.

Recover the grant using the original proposal’s winning receipt. Take the transport selected by its claimant and a reply to a command on that handle through the SQLite client. The command passes from the joint pin check to that transport with the checked scope, original key, operation, claimant, assignment and descriptor. The receipt can be historical. These observations alone establish neither current launch permission nor the peer’s identity.
:::

In `lean-tests/gateways/NamedRealizationScope.lean`, swap the endpoints for claimants four and five and reopen the consumer. Each sweep sends Bind then Observe for the same grant and activation. Claimant four’s configured destination changes between sweeps. The test uses recording transports. Agreement with {bpref "fixed-executor-admission"}[directory admission] requires a shared roster.

:::theorem "named-worker-ordinary-observation" (parent := "queue-admission-implementation") (uses := "named-worker-selected-client, named-worker-control-projection, worker-advance-projection") (lean := "Hydra.Controller.WorkerDispatch.Projected.ordinary_observation, Hydra.Controller.WorkerDispatch.Projected.ObservationLink, Hydra.Controller.WorkerDispatch.Projected.ordinary_advance, Hydra.Controller.WorkerDispatch.Projected.ordinary_sqlite_advance")
For a successful snapshot from the ordinary named worker, pair the scoped transport response with its installed Control invocation. The deployment supplies a common ledger domain, and the independently selected history identifier must match the worker’s pin. The callback’s route read ends at the input to the interpreter’s observation of the exact handle. The named client’s route read precedes submission, including when the installed SQLite adapter reads the joint pin and scope.

The caller and worker admit the projected Observe at this phase. A different history identifier fails the matching guard. A managed result recovered after a cache miss uses a separate source. Adjacency with Bind or Start, continuity across repeated observations and physical execution evidence require separate proofs.
:::

The {ref "named-result-handoff"}[named result handoff] covers protection after realization.

:::theorem "named-held-completion" (parent := "queue-admission-implementation") (uses := "recovered-worker-report, named-worker-selected-client") (lean := "Hydra.Agent.Grpc.ordinaryControl, Hydra.Agent.Grpc.ordinary_decided, Hydra.Controller.NamedRealizationConsumer.Service.Visit, Hydra.Controller.NamedRealizationConsumer.Service.Visit.AtCut, Hydra.Controller.NamedRealizationConsumer.Service.propose, Hydra.Controller.NamedRealizationConsumer.Service.active, Hydra.Controller.NamedRealizationConsumer.Service.terminal, Hydra.Controller.NamedRealizationConsumer.Service.Visit.Confirmed, Hydra.Controller.NamedRealizationConsumer.Service.Visit.confirmed, Hydra.Controller.NamedRealizationConsumer.Service.callback_only")
Recover the full grant from a pinned SQLite client’s ledger. Require a matching charged winner and current dispatch. Bind the handle and observe an active result accepted by the named output check. At Complete the ordinary worker must independently observe a bundle with the echoed evidence. Its installed guard returns a receipt. Pair the handler’s reply with the selected client’s call.

Place the lookup and guard in one reachable completion history. The exact dispatch must remain pending at the guard. Interpret the guard’s answer there and include its effect before the next sample. The receipt must be a first commit. The client advances without another Start and receives the commit through its checked route. Every extension retains success at the original assignment and replays the exact grant.

A scripted client can return the same commit while the ledger stays pending. Such a trace cannot have this interpretation. The deployment must justify task scheduling, peer identity, route admission, charge observations and ledger correspondence. The proof stops at the client advance. It requires neither a successful retirement nor a return from the containing sweep.
:::

:::theorem "named-held-retirement" (parent := "queue-admission-implementation") (uses := "named-held-completion, named-hidden-completion") (lean := "Hydra.Controller.NamedRealizationConsumer.poll, Hydra.Controller.NamedRealizationConsumer.poll_ok_iff, Hydra.Controller.NamedRealizationConsumer.Service.Visit.return_iff, Hydra.Controller.NamedRealizationConsumer.Service.Visit.still_current, Hydra.Controller.NamedRealizationConsumer.Service.Visit.after_commit, Hydra.Controller.NamedRealizationConsumer.TerminalRetirement.Visit, Hydra.Controller.NamedRealizationConsumer.TerminalRetirement.continueAt, Hydra.Controller.NamedRealizationConsumer.TerminalRetirement.after_commit, Hydra.Controller.NamedRealizationConsumer.TerminalRetirement.still_stopping")
Continue the {bpref "named-held-completion"}[ordinary completion exchange] through the SQLite task for that row. Apply the configured client lookup and both local checks to the original grant. After the active reply, read dispatch again. Observing the same assignment and full dispatch raises an error. If this read reflects the sampled successor of the served commit, no pending dispatch remains.

The task returns successfully exactly when that second read succeeds with a different answer from the original dispatch and retirement on the checked client returns either `settled` with either Boolean or `unconfirmed` with a present phase. A task return alone establishes neither settlement nor a successful sweep.

`NamedRealizationScope.lean` runs five SQLite sweeps with a scripted transport over one claimed handle. An invented commit leaves dispatch current and the sweep fails. A real resolution followed by an active phase succeeds with the charge held. On later visits a missing phase fails, an invented `settled false` succeeds without release, and journal retirement plus release removes the hold. Check scope, handle, command order, decision, launch journal and charge after each sweep. The script supplies worker replies without exercising a remote worker.

A later visit can instead begin after a {bpref "named-hidden-completion"}[hidden commit]. With the original receipt, an exact remaining charge and a consumed launch read at the specified cuts, the named entry point recovers the same grant and continues with the checked retirement client. Retirement sends Bind, Revoke and ConfirmQuiescence on a stopping reply. Settlement requires a quiescent or settled reply.

`NamedCompletionCut.lean` uses the installed scoped callback and the named SQLite authority. The named entry point reports a failed visit after the caller discards the committed reply. After reopening the ledger, changing activation after Bind prevents forwarding Revoke. A stopping reply leaves the hold charged. An explicit positive observation permits one exact release while the result remains terminal and the sibling hold stays charged. Following release the held visit refuses before sending another command.
:::

:::theorem "named-held-service" (parent := "queue-admission-implementation") (uses := "sqlite-held-pairs, named-held-completion") (lean := "Hydra.Controller.NamedRealizationConsumer.Service.recorded")
Start with a pending first assignment and its retained comparison. Count winning scan reads. Interpret the rows and {bpref "named-held-completion"}[served visits] in one extending history. Until a served visit, preserve that dispatch. This excludes independent cancellation, replacement and a hidden commit that removes the dispatch without a corresponding visit.

If it stayed pending forever, require arbitrarily late {bpref "sqlite-held-pairs"}[matching scan pairs] an odd distance apart with alternating availability. Eventually every available read of this pending row must yield a served visit, including the charged winner, matching worker result and answered guard. Some such visit commits and every later sample retains the decision and grant. This conditional result supplies no offer, physical execution, release or publication guarantee.
:::

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

## Serving a static named selection

:::theorem "joint-worker-command" (parent := "worker-control-implementation") (uses := "nix-static-terminal, nix-retention-registry") (lean := "Hydra.Protocol.WorkerControl.Joint.Command, Hydra.Protocol.WorkerControl.Joint.Port.call, Hydra.Protocol.WorkerControl.Joint.accepted_iff, Hydra.Agent.Grpc.Joint.check_exact, Hydra.Agent.Grpc.Joint.policy, Hydra.Agent.Grpc.Joint.client, Hydra.Agent.Grpc.Joint.register, Hydra.Agent.Grpc.Joint.Installed.perform, Hydra.Agent.Grpc.Joint.Installed.accepted, Hydra.Store.Retention.Registry.withAttached_guarded")
The projected exchange accepts a commitment only for the claimant, expected selection and successful validation of that command. A checked wire reply echoes the full invocation. A successful installed commit also checks the configured route and allowed descriptor, executes the activation check, reads the exact protected reference, binds the dispatch and completes the same occurrence with those expected bytes.

A successful guarded retention handoff checks the ordered artifacts, active binding and exact ordinary attachment before invoking its continuation under the registry lock.
:::

:::proof "joint-worker-command"
Invert the accepted projection, canonical response check and installed commitment separately. Apply the {bpref "nix-static-terminal"}[completion result] to the installed session. For the handoff, invert the retained guard and the second binding read within its protected interval.

The v2 listener runs no inventory sweep. A fresh retention request requires the committed selection and all provisional registrations. If one link is missing, recovery can remove remaining links only with an active successor. Settlement checks the same successor and absence of provisional links before asking for quiescence and releasing capacity. Historical reads require no live roots.

The managed evidence fixture changes the scope, claimant, assignment, sibling selection, path constraint and terminal length. It exercises restart, settlement before retention, partial handoff with and without a successor, a wrong attachment and historical replay after release.

*Open obligation.* Pair each delivery to the actual authenticated execution and justify the immutable authority, writer exclusion, coherent store and lock behavior through process recovery. A refused or lost response can follow a prior effect. The lock ends before subsequent use. Supply protection over the whole required interval and justify release separately. Automated scheduling, generated chains and remote publication remain outside this listener.
:::

:::theorem "joint-worker-alias-fence" (parent := "worker-control-implementation") (uses := "joint-worker-command, worker-completion-history, routed-worker-quiescence, evidenced-terminal-history") (lean := "Hydra.Agent.Grpc.Joint.Aliases, Hydra.Agent.Grpc.Joint.Aliases.Shared, Hydra.Agent.Grpc.Joint.Aliases.closed, Hydra.Agent.Grpc.Joint.Aliases.fenced, Hydra.Agent.Grpc.Joint.Aliases.Drained, Hydra.Agent.Grpc.Joint.Aliases.quiet, Hydra.Agent.Grpc.Joint.Installed.accepted_fence, Hydra.Agent.Grpc.Joint.Aliases.delayed_permission, Hydra.Agent.Grpc.Joint.Aliases.missed_scope, Hydra.Agent.Grpc.Joint.Aliases.copied_writer")
A successful installed static commit reads the original exact decision. Place that read in one retained completion history shared by both listener addresses. Each new permission for the original dispatch must correspond to a successful insertion while the dispatch is pending. Under these premises the terminal read prevents any later insertion for that dispatch. Each first start must exercise an already counted permission for the same occurrence, including delegated work. A delayed reply can still lead to a start using an earlier permission.

To establish quiescence, independently observe empty inventories that together cover the whole occurrence domain. They may be observed at different post-read cuts. The fence preserves each empty observation until the settlement effect. An omitted scope or a writable ledger copy invalidates the argument.

Two interpreted gRPC listeners shared one SQLite ledger and execution directory. The loopback test used stock Nix with a process-manager stand-in and recorded one manager invocation. In a separate SQLite control, a synthetic success preceded delivery of the original claim reply. Release failed while that permission remained outstanding.
:::

## Checking a named worker route

:::theorem "worker-route-check" (parent := "worker-control-implementation") (uses := "named-authority-exchange") (lean := "Hydra.Agent.Grpc.RouteCheck.matchesRoute, Hydra.Agent.Grpc.RouteCheck.matchesRoute_iff")
The route comparison succeeds exactly when the worker pins the requested history, its configured claimant matches and the authority reports that history with the requested active scope. A replacement ledger at the same address can fail this check.
:::

:::definition "worker-route-response" (parent := "worker-control-implementation") (uses := "worker-route-check") (lean := "Hydra.Agent.Grpc.RouteCheck.handle, Hydra.Agent.Grpc.RouteCheck.register, Hydra.Agent.Grpc.RouteCheck.client, Hydra.Agent.Grpc.RouteCheck.accepts")
Enable `enableRouteCheck` on a trusted named worker listener. The packaged command `hydra-realization-worker --check-route FILE` takes a JSON object with the worker’s `host`, numeric `port`, `timeoutMs` from 1 to 60000, decimal string `claimant` and the provisioned `history` and `scope` as 64 lowercase hexadecimal digits each.

The client draws a fresh 32-byte challenge. The worker accepts only a verification request and reads the route without claiming work. Only an exact worker receipt before the deadline yields `responded: true` and exit 0. A generic health check or an authority reply cannot supply that receipt. A missing response leaves the route unconfirmed.

A configured route can outlast a listener. Retained results can outlast a worker. A response establishes neither job eligibility nor future availability. Freshness and trusted delivery remain assumptions.

The Nix worker wrapper supplies gzip and passes its own absolute path to the managed launcher. A detached executor can use the same tools when the manager starts it with a clean environment. The direct worker image provides gzip in its own closure.

`WorkerGzip.lean` checks the generated wrapper and the worker’s managed launch path independently. With an empty input PATH, the foreground route check decodes a loopback peer’s compressed reply. The worker then starts a detached executor through a simulated manager with no inherited PATH. The executor decodes the peer’s dynamic-Huffman reply and rejects the fixture’s mismatched execution identity. The scoped check used the pinned Lean interpreter for the service entry point.
:::

## Checking a launch before claiming it

:::definition "exact-worker-launch-descriptor" (parent := "worker-control-implementation") (uses := "unit-reserved-completion-store") (lean := "Hydra.Agent.LaunchDescriptor.Expected, Hydra.Agent.LaunchDescriptor.encode, Hydra.Agent.LaunchDescriptor.decode, Hydra.Agent.LaunchDescriptor.resolve")
Before Bind or claim, ordinary and managed workers check the configured profile against a versioned selection. Untagged legacy aliases remain valid. Malformed tags and unsupported versions fail.
:::

:::theorem "exact-worker-launch-selection" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor") (lean := "Hydra.Agent.LaunchDescriptor.resolve_exact")
Successful exact resolution returns the alias’s configured work with matching derivation, output name and every specified store selector, directory and output path.
:::

:::theorem "native-evidenced-result" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor, nix-realization-observations, reserved-evidence-store, sqlite-reserved-evidence") (lean := "Hydra.Agent.NativeResult.capture, Hydra.Agent.NativeResult.read, Hydra.Agent.NativeResult.Receipt.known_output, Hydra.Agent.Grpc.Completion.capture_closure, Hydra.Agent.Grpc.registerEvidenced")
Native completion checks echoed derivation, name and learned path against the held launch result. It verifies the target NAR and closure under a coherent store view. Receipts bind grant, target, path, NAR hash and size. Lean checks derivation, name and any known descriptor path.

A fresh exact launch writes version 2. The same observation supplies both root identity and a SHA-256 digest of the complete recursive metadata table. The digest occupies 64 lowercase hexadecimal characters regardless of closure size. Provision descriptors and result fields so the entire receipt fits the 16,384-byte SQL limit. Oversize receipts have no version 1 fallback. Deploy version 2 readers before enabling new writers.

The ledger commits the first accepted receipt with success. Exact replay returns it. Changed results conflict. Other grants fail binding. A historical observation leaves destination retention open.
:::

:::theorem "named-native-evidenced-result" (parent := "worker-control-implementation") (uses := "native-evidenced-result, worker-native-completion") (lean := "Hydra.Agent.NativeResult.DescriptorMode, Hydra.Agent.NativeResult.captureIn, Hydra.Agent.NativeResult.Receipt.named_output, Hydra.Agent.Grpc.Completion.read_unique, Hydra.Agent.Grpc.interpreted_completion")
Named reservation mode keeps the version 1 root receipt. The worker checks the exact launch selected inside the demand descriptor. Its receipt binds the full dispatch, including the demand. Successful interpretation in this mode either reads the original checked receipt for the echoed evidence or submits newly captured evidence to the completion guard. The same artifact may satisfy another demand's work selection. Its receipt remains specific to the original demand.
:::

:::proof "named-native-evidenced-result"
`lean-tests/gateways/NamedNativeResult.lean` realizes a built-in derivation in a private Nix store. The typed client calls Control under an active SQLite scope and the assigned claimant. The bare descriptor listener leaves a pending named reservation unchanged. The named listener verifies the output, commits the exact NAR receipt and replays it from an empty worker cache. Changing the submitted output or the handle's demand fails the evidence or receipt check. A bare descriptor listener refuses the retained named receipt.
:::

:::theorem "provisioned-worker-launch-scope" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor, iets-derivation-correspondence") (lean := "Hydra.Agent.LaunchScope.resolve_exact, Hydra.Agent.LaunchScope.Launch.same_work, Hydra.Agent.LaunchScope.Launch.prepare")
Dynamic descriptors specify both stores, directory, derivation and output. Any two accepting scopes agree on addresses and work. Preflight checks the origin derivation’s required system against eligible systems. Launch still requires the hold. Unknown paths stay unresolved at admission and require retained result evidence after success.
:::

:::definition "fresh-scoped-worker-start" (parent := "worker-control-implementation") (uses := "provisioned-worker-launch-scope, durable-worker-launch-permission, nix-verified-derivation-replica, nix-advertised-staging-closure") (lean := "Hydra.Agent.ExecutionAuthority.Worker.withLaunchCheck, Hydra.Agent.ExecutionAuthority.Worker.start, Hydra.Store.DerivationReplica.observeAndStage, Hydra.Agent.LaunchScope.Preparation.LaunchCache, Hydra.Agent.LaunchScope.Preparation.scopeFor, Hydra.Agent.LaunchScope.Preparation.endpoints, Hydra.Agent.LaunchScope.Preparation.prepareLaunch, Hydra.Agent.LaunchScope.Preparation.preflight, Hydra.Agent.LaunchScope.Preparation.checkLaunches")
Status-only workers may mix scopes and profiles. Evidenced workers require scopes alone. Version 1 descriptors need explicit routes. Fresh scoped starts check origin outside the lock before consuming permission. Supersession blocks a durable claim. Existing starts and observations use the retained handle.

Managed dynamic scopes require two `local` selectors and `/nix/store`. With `derivationCache` each check verifies the cache’s derivation closure once, potentially downloading archives even on local hits. After copy or reuse, verify local contents and compare full metadata. Nix enforces trust. Deployment must ensure evaluator agreement and availability through use. Concurrent staging may repeat before guarded launch.

Direct named workers may use the {bpref "advertised-derivation-staging"}[advertised closure] with one receiving store as origin and target. Check local derivation, output and system. Launch needs no further explicit cache copy. Source archives may already be absent. Workers can stage repeatedly for a current dispatch and still lose permission.
:::

:::theorem "worker-prelaunch-check" (parent := "worker-control-implementation") (uses := "worker-cache-start, fresh-scoped-worker-start") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Probed, Hydra.Agent.ExecutionAuthority.Worker.Rechecked, Hydra.Agent.ExecutionAuthority.Worker.Handoff.checked, Hydra.Agent.ExecutionAuthority.Worker.Probed.failed")
With a launch check, handoff requires two exact pending reads around a current-dispatch observation and a positive check. The second read holds the claim lock. Callback errors propagate before this Start can claim.
:::

Concurrent Starts can both check outside the lock. After one posts, the other may return `existing`. Staging can precede instance refusal or recur after a lost claim reply.

:::definition "worker-ledger-continuity" (parent := "worker-control-implementation") (uses := "worker-route-validation, unit-reserved-completion-store") (lean := "Hydra.Completion.LedgerLineage, Hydra.Completion.SQLiteHistory.pin, Hydra.Completion.SQLiteHistory.queryPinned, Hydra.Agent.ExecutionAuthority.openWorker, Hydra.Agent.ExecutionAuthority.Worker.ledgerIdentity, Hydra.Agent.ReservationScope.prepareSQLite, Hydra.Agent.ReservationScope.observeSQLite, Hydra.Agent.ReservationScope.permitsWorker_iff")
SQLite pins family and persistent ID in separate status-only, evidenced and named capacity namespaces. Opening requires matching reservation and launch handles. A missing ID in an existing lineage table fails.

Each scoped command reads lineage and activation together. Require the cached lineage and, on active routes, the submitted token and claimant. Before activation scalar routes require an empty token and skip claimant comparison. Activation preserves history.

Recheck pinned identity in every reservation and launch transaction. Copies can retain identity. Deployments must fence former writers, preserve one writable history and identify respondents. Unpinned adapters need independent continuity evidence.
:::

## Binding a dispatch and starting work

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-port, worker-control-session, worker-ledger-continuity, unit-reserved-completion-store, nix-derivation-handoff, exact-worker-launch-descriptor") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.ExecutionAuthority.Worker.start, Hydra.Agent.ExecutionAuthority.Worker.confirmQuiescence, Hydra.Agent.ExecutionAuthority.Worker.settle, Hydra.Agent.Grpc.register, Hydra.Agent.Grpc.registerControl, Hydra.Agent.Grpc.callVia, Hydra.Agent.Grpc.callOn, Hydra.Controller.WorkerDispatch.Client.viaGrpc")
Native `Control` binds in a local cache. Fresh Start rechecks the hold and records one action. Exact retries observe it while active there. Another cache can remain pending. A shared {bpref "durable-worker-launch-permission"}[journal] can exclude duplicate starts.

Before sending, the client decodes its request and compares the complete command, dispatch and scope. Before returning OK, the handler checks that its encoded reply decodes to the interpreter’s result for that request. A malformed observation or oversized reply can therefore yield `UNAVAILABLE` after the action. Require successful gRPC trailers and exact dispatch, command and scope echoes. Completion uses canonical generated requests. Compare the entire encoded reply, including submitted evidence at every status. Missing or changed echoes leave completion uncertain. Workers propose guarded completion for one output matching their recorded result.

The handler returns `NOT_FOUND` for a rejected launch selection and `FAILED_PRECONDITION` for a scope or claimant mismatch before executing the command. These refusals carry no dispatch echo. The client relies on the configured endpoint to reserve those statuses for these checks. Other transport failures leave the effect unknown.

Quiescence queries the execution verifier for the caller’s handle. The default packaged Nix verifier declines after launch. Results therefore leave launched holds charged. Unused permissions permit revocation and settlement. Restart and external effects need further {bpref "worker-execution-refinement"}[correspondence].
:::

:::theorem "worker-control-decode-rejection" (parent := "worker-control-implementation") (uses := "grpc-worker-control, grpc-method-lookup") (lean := "Hydra.Agent.Grpc.Routes.Malformed, Hydra.Agent.Grpc.Routes.Rejects, Hydra.Agent.Grpc.Routes.rejects, Hydra.Agent.Grpc.Routes.ordinary_rejects, Hydra.Agent.Grpc.Routes.evidenced_rejects")
For either worker table, if the control decoder rejects the sole message, the handler at the Control path returns an empty payload and `invalidArgument` before any route read, history read or worker action.
:::

`WorkerCompletionEcho.lean` tests the decoder separately. Before range checks on the original varints, adding 2⁶⁴ to Start or Settled preserved its decoded value. The adapter also rejects malformed UTF-8 and empty evidence submessages. Reordered fields and explicit scalar defaults remain valid outside canonical completion.

:::theorem "worker-reply-session" (parent := "worker-control-implementation") (uses := "grpc-worker-control, unary-reply-observation") (lean := "Hydra.Controller.WorkerDispatch.Client.Accepts, Hydra.Controller.WorkerDispatch.Client.viaGrpc_request, Hydra.Controller.WorkerDispatch.Client.viaGrpc_answered, Hydra.Controller.WorkerDispatch.Client.checked_reply")
An accepted worker reply comes from the callback on the encoded command at the client’s IO boundaries. Its status is OK and the reply checker accepts the payload for this dispatch, command and scope.

For each complete response that yields this callback result through {bpref "unary-reply-observation"}[unary validation], the projected exchange admits exactly that payload under the client’s checks. Deployment must link the response to this invocation. A replay can pass the same checks.
:::

:::theorem "named-worker-control-projection" (parent := "worker-control-implementation") (uses := "worker-reply-session, worker-cache-start, managed-retired-observation, worker-settlement-effect") (lean := "Hydra.Controller.WorkerDispatch.Client.NamedControl.Listener, Hydra.Controller.WorkerDispatch.Client.NamedControl.Listener.control, Hydra.Controller.WorkerDispatch.Client.NamedControl.Listener.Installed, Hydra.Controller.WorkerDispatch.Client.NamedControl.Listener.installed, Hydra.Controller.WorkerDispatch.Client.NamedControl.Permitted, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.control, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.bind, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.start, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.observe, Hydra.Controller.WorkerDispatch.Client.NamedControl.Paired.settle, Hydra.Controller.WorkerDispatch.Client.NamedControl.settlement_without_pairing")
For an ordinary or managed named worker, Health, footprint probes, route checking and the optional activity reader preserve the installed Control callback. For a nonempty scope, pair the scheduler transport’s successful typed reply with that invocation. The interpreter receives the exact request after reading the active scope, matching the worker’s history pin and claimant, and checking the descriptor. Both projected roles end the exchange and the caller retains its reply.

Bind recovers or inserts an exact cache attachment on success. A fresh Start on a journaled worker identifies the claim and handoff. An Observe returning a snapshot reads a matching cache entry or, on an ordinary miss in the managed interpreter, recovers the result of the exact retired claim from the journal and execution boundary. A cache hit can itself recover a result through its attachment. Settle identifies the exact worker call. A transport that supplies plausible replies without invoking a worker can satisfy the caller’s retirement sequence. Actual delivery, continuity across invocations and physical quiescence require separate evidence.
:::

:::theorem "worker-refusal-attribution" (parent := "worker-control-implementation") (uses := "worker-reply-session, grpc-method-lookup") (lean := "Hydra.Controller.WorkerDispatch.Client.Refusal.RoundTrip, Hydra.Controller.WorkerDispatch.Client.Refusal.Paired, Hydra.Controller.WorkerDispatch.Client.Refusal.Declined, Hydra.Controller.WorkerDispatch.Client.Refusal.paired_refusal")
The client checked that the encoded command decodes to its original request. Assume delivery to the designated Control invocation. Pair the returned status with that invocation. The refusal then identifies the failed scope or launch guard before the worker action. An identical retry can reach the command after activation, so an earlier refusal with the same status needs separate attribution.
:::

In a loopback test a simulated worker returned both committed and conflict. Selecting the first reply made the client report a commit. Checking the whole response leaves the outcome unknown on fresh and {bpref "unary-reused-connection"}[reused connections]. A callback that supplies only a payload must establish reply cardinality itself.

:::definition "controller-worker-dispatch" (parent := "worker-control-implementation") (uses := "worker-control-port, read-only-grant-receipt") (lean := "Hydra.Controller.WorkerDispatch.current, Hydra.Controller.WorkerDispatch.recover, Hydra.Controller.WorkerDispatch.Client.advance, Hydra.Controller.WorkerDispatch.Client.retire")
Observe a current grant or recover its exact proposal receipt after completion or supersession. Advance binds that handle, starts pending work and proposes success only for policy-approved local reports. After an uncertain command, reroute to the same authority and retry that grant.

Retirement reattaches, revokes and checks quiescence. Only observed quiescent or settled phases permit settlement requests. Workers recheck the hold at effect. Deployment supplies endpoint and execution scope.
:::

:::theorem "worker-advance-observation" (parent := "worker-control-implementation") (uses := "controller-worker-dispatch, worker-dispatch-observation, worker-control-session") (lean := "Hydra.Agent.Control.Snapshot.replyFitsPhase, Hydra.Controller.WorkerDispatch.Sent, Hydra.Controller.WorkerDispatch.CheckedBeforeObservation, Hydra.Controller.WorkerDispatch.Proposal, Hydra.Controller.WorkerDispatch.advance_observed_iff, Hydra.Controller.WorkerDispatch.advance_local_reply")
`Client.advance` returns a given positive snapshot and its Start and completion replies exactly when the corresponding checked calls succeed in order for the same handle. Bind precedes Observe. A checked pending observation triggers Start and another Observe, including when Start declines. A checked observation in any other phase supplies the final snapshot directly.

Each observation checks the reported phase. A local result on the first pending reply stops the invocation before Start, even if the next reply would pass. Only final local success reaches policy. Acceptance sends the same evidence for completion and returns its reply. The IO trace includes the states before and after each adapter and policy call.
:::

Establishing a {bpref "worker-control-session"}[local session] still requires phase continuity. An adapter can acknowledge Bind then report `held`. The native worker {bpref "worker-cache-start"}[creates a pending entry] without an action and {bpref "worker-cache-observation"}[skips managed result recovery] while pending.

:::theorem "worker-cache-observation" (parent := "worker-control-implementation") (uses := "grpc-worker-control") (lean := "Hydra.Agent.ExecutionAuthority.Worker.observe, Hydra.Agent.ExecutionAuthority.Worker.CacheRead, Hydra.Agent.ExecutionAuthority.Worker.observe_cache, Hydra.Agent.Grpc.Interpreted, Hydra.Agent.Grpc.interpreted_observation")
The ordinary Observe interpreter preserves handle, phase and worker observation IO boundaries. Absence stays absent. Failure becomes an indication. Successful bundles require selected evidence.

A returned observation requires verification and a locked read pairing the exact handle with that phase. Managed recovery may supply results afterward. The phase can change before delivery.
:::

:::theorem "managed-retired-observation" (parent := "worker-control-implementation") (uses := "worker-cache-observation, managed-nix-result-recovery") (lean := "Hydra.Agent.Grpc.registerScopedControl, Hydra.Agent.Grpc.managedControl, Hydra.Agent.Grpc.managed_after_miss, Hydra.Agent.ExecutionAuthority.Worker.observeRetired, Hydra.Agent.ExecutionAuthority.Worker.RetiredRead, Hydra.Agent.ExecutionAuthority.Worker.observeRetired_source, Hydra.Agent.NixExecutionBoundary.FreshAttachment, Hydra.Agent.NixExecutionBoundary.FallbackSample, Hydra.Agent.NixExecutionBoundary.Readback, Hydra.Agent.NixExecutionBoundary.retired_readback, Hydra.Agent.NixExecutionBoundary.retired_observation")
After the ordinary interpreter returns an empty Observe, a positive managed fallback projects the result of a separate read. Its winner lookup returned the exact dispatch for the key. The launch journal returned a retired claim and the managed journal identified the original boundary and occurrence with retained quiescence evidence. The worker initialized a private attachment in the quiescent phase and observed a successful bundle there. No binding enters the serving cache.

For the Nix adapter, assume the first locked read after verification sees the private attachment as initialized. Then the reply reports the quiescent phase. Between the two managed permission reads the worker samples that attachment. Both permissions identify the same execution. Only the first must contain a quiescence reference. The reply carries the derivation, name and path of the sole output obtained by checking the retained report against the resolved selection and configured protection flag.

The named managed listener supplies the scoped successful-dispatch query. Require one protected history across the reads, a trusted executor and delivery from the intended listener. Quiescence leaves release unconfirmed. A retained report gives historical work only. Current usability needs a store check and receiver publication needs its own observation.

`NamedObservationSQLite.lean` reopens the worker after settlement. A superseded assignment has the same reported result but fails the winner check. The winning report can also be read before settlement without releasing the hold.

A worker bound before retirement can report the same output as active while the fallback reports it as quiescent. This is why the ordinary miss matters. With SQLite unchanged, the fixture masks the returned quiescence reference on one read at a time. Masking it on the first read prevents recovery. Masking it on the second still allows recovery, but changing the second execution identity prevents it.
:::

:::theorem "worker-grpc-observation" (parent := "worker-control-implementation") (uses := "worker-advance-projection, worker-cache-observation") (lean := "Hydra.Controller.WorkerDispatch.GrpcObservation.via_observation, Hydra.Controller.WorkerDispatch.GrpcObservation.matched_interpreter, Hydra.Controller.WorkerDispatch.GrpcObservation.paired")
Scoped Observe snapshots come from unary calls with identical scope, handle, snapshot and IO boundaries. Linking each call to a matching server interpretation after activated route validation supplies the projected worker observation. Equal replies alone cannot identify invocations.
:::

:::theorem "worker-cache-start" (parent := "worker-control-implementation") (uses := "grpc-worker-control, durable-worker-launch-permission") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Journaled, Hydra.Agent.ExecutionAuthority.Worker.opened, Hydra.Agent.ExecutionAuthority.Worker.openedManaged, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.opened, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.withLaunchCheck, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.start, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.wrong_handle, Hydra.Agent.ExecutionAuthority.Worker.Attachment, Hydra.Agent.ExecutionAuthority.Worker.bind, Hydra.Agent.ExecutionAuthority.Worker.bind_attachment, Hydra.Agent.ExecutionAuthority.Worker.Missing, Hydra.Agent.ExecutionAuthority.Worker.start_read, Hydra.Agent.ExecutionAuthority.Worker.StartRead, Hydra.Agent.ExecutionAuthority.Worker.Handoff.pending, Hydra.Agent.ExecutionAuthority.Worker.Acquired, Hydra.Agent.ExecutionAuthority.Worker.Handoff, Hydra.Agent.ExecutionAuthority.Worker.start_handoff, Hydra.Agent.ExecutionAuthority.Worker.start_pending")
Bind finds the exact handle or inserts pending, active or quiescent state. A replacement can recover a managed claim as active without fresh launch. Start rereads the cache. A missing handle yields unavailability.

With a journal, `started` requires successful verification and fresh launch checking. Under lock the worker found the exact pending handle, acquired the dispatch claim, submitted the action to Lean and recorded task and active phase there. The managed constructor installs the journal and boundary together. The claim and submitted action name the same full dispatch and execution occurrence. A preflight check preserves this binding.

The journal must grant fresh permission only to the original dispatch for a given key and assignment. Under this premise a changed operation, claimant or descriptor cannot start, even if the numeric occurrence stays the same. `ManagedWorkerRecovery.lean` exercises these collisions against SQLite and binds two workers before one claims the launch. It also checks that both ledger verifiers run before boundary pinning and that a missing managed journal prevents pinning.
:::

Replies can be lost and tasks still queued. Exclusion requires journal coverage across all potential claimants.

## From an observed result to a completion decision

:::theorem "worker-result-origin" (parent := "worker-control-implementation") (uses := "worker-cache-start, worker-cache-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Carries, Hydra.Agent.ExecutionAuthority.Worker.AtSample, Hydra.Agent.ExecutionAuthority.Worker.submitted, Hydra.Agent.ExecutionAuthority.Worker.Sampled, Hydra.Agent.ExecutionAuthority.Worker.Recovered, Hydra.Agent.ExecutionAuthority.Worker.Recovered.calls, Hydra.Agent.ExecutionAuthority.Worker.Origin, Hydra.Agent.ExecutionAuthority.Worker.start_origin")
Suppose a worker with a journal returns `started` and later observes success for that handle. Assume the first exact cache match still carries the recorded action, possibly at another position. If the phase also persisted, it is active.

Either the task supplied the sampled result or an unfinished or failed sample led to managed recovery. Journal lookup and recovery then use the claimed execution identity.
:::

Lean compares tasks by result. Runtime must preserve actual task identity and sample readiness faithfully. Neither result source certifies quiescence.

:::theorem "worker-guarded-completion" (parent := "worker-control-implementation") (uses := "worker-cache-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.complete, Hydra.Agent.ExecutionAuthority.Worker.UsesExecution, Hydra.Agent.ExecutionAuthority.Worker.ordinary_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.managed_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.Guard, Hydra.Agent.ExecutionAuthority.Worker.Guard.call, Hydra.Agent.ExecutionAuthority.Worker.complete_proposed")
Ordinary and managed ledger constructors install execution authority for every handle. A returned guard receipt follows an exact local observation, classification to the proposed decision and authority response for that decision, key, claimant and assignment. The sampled phase can change before decision.
:::

Classifiers may decide on local errors. Authorities can refuse superseded assignments. Receipts imply neither execution success nor settlement.

:::theorem "worker-report-authority-cut" (parent := "worker-control-implementation") (uses := "worker-guarded-completion, recoverable-completion-store") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Report.after_dispatch, Hydra.Agent.ExecutionAuthority.Worker.Report.stale_iff_replaced, Hydra.Agent.ExecutionAuthority.Worker.Report.after_hidden_commit, Hydra.Agent.ExecutionAuthority.Worker.Report.of_served, Hydra.Agent.ExecutionAuthority.Worker.Report.split_history")
Start from the exact pending dispatch in one recoverable-grant history. Its ordinary report is stale exactly when a higher assignment has taken over, even if the successor has resolved. For the existing assignment, reporting commits a pending decision or compares with the terminal outcome. An earlier commitment without a delivered reply leaves only replay or conflict for that dispatch.

The serving result uses an exact typed invocation and an interpretation of its observed ledger call in the chosen authority state. Independent histories can both issue assignment zero to different claimants. Matching numbers or terminal bytes cannot identify the history.
:::

:::theorem "worker-native-completion" (parent := "worker-control-implementation") (uses := "worker-guarded-completion, native-evidenced-result") (lean := "Hydra.Agent.Grpc.Completion.read_encode, Hydra.Agent.Grpc.Completion.capture_echo, Hydra.Agent.Grpc.Completion.Fresh, Hydra.Agent.Grpc.Completion.Source, Hydra.Agent.Grpc.Completion.fresh_proposal, Hydra.Agent.Grpc.InterpretedCompletion, Hydra.Agent.Grpc.interpreted_completion")
Evidenced native `committed` and `alreadyCommitted` replies bind the exact handle receipt to submitted evidence.

Reading existing success requires the exact encoding and returns `alreadyCommitted`. Otherwise observe a successful bundle, capture the matching receipt and propose its bytes through the guard. A concurrent winner can also yield `alreadyCommitted`.
:::

:::theorem "worker-completion-history" (parent := "worker-control-implementation") (uses := "worker-native-completion") (lean := "Hydra.Agent.ExecutionAuthority.CompletionHistory.Step, Hydra.Agent.ExecutionAuthority.CompletionHistory.retained, Hydra.Agent.ExecutionAuthority.CompletionHistory.positive_read, Hydra.Agent.ExecutionAuthority.CompletionHistory.unchecked_writer, Hydra.Agent.Grpc.Completion.Aligned, Hydra.Agent.Grpc.Completion.Source.agrees_with_commit")
Reservation, grant and resolution preserve existing success bytes. If the interpreter’s read or guard and a successful commit for that key extend to a common state by these transitions, a positive reply’s receipt encodes exactly the committed bytes.

For one claimant, assignment one can supersede zero and commit arbitrary bytes naming zero. Zero’s proposal then returns stale.
:::

Attribution requires every writer to bind evidence to its own grant. Historical replay can survive collection.

:::theorem "worker-control-replay" (parent := "worker-control-implementation") (uses := "worker-reply-session, worker-refusal-attribution, worker-control-decode-rejection, worker-native-completion, worker-completion-history") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.Listener, Hydra.Controller.WorkerDispatch.Client.Completion.Listener.run, Hydra.Controller.WorkerDispatch.Client.Completion.Permitted, Hydra.Controller.WorkerDispatch.Client.Completion.invoked, Hydra.Controller.WorkerDispatch.Client.Completion.Emitted, Hydra.Controller.WorkerDispatch.Client.Completion.checked_reply, Hydra.Controller.WorkerDispatch.Client.Completion.Emitted.source, Hydra.Controller.WorkerDispatch.Client.Completion.Paired, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.emitted, Hydra.Controller.WorkerDispatch.Client.Completion.Committed, Hydra.Controller.WorkerDispatch.Client.Completion.BeforeRetry, Hydra.Controller.WorkerDispatch.Client.Completion.Published, Hydra.Controller.WorkerDispatch.Client.Completion.Emitted.published, Hydra.Controller.WorkerDispatch.Client.Completion.historical")
Look up Control on an evidenced worker with health and optional footprint probes. For an isolated emission, supply faithful decoding of the exact Complete request. The handler’s own check establishes reply decoding. A successful typed retry on that same request supplies the request check for both invocations. A successful handler response under a nonempty scope identifies the route read, pinned history, activation, claimant, accepted descriptor and interpreter call.

Suppose the first handler emitted a response checked as `committed`, even if the controller never received it. Place that invocation’s guard at a ledger state with the full dispatch pending. Include the successful resolution and its legal suffix through the retry’s initial decision read. The starting ledger and its correspondence to that guard are premises.

Pair a positive typed retry with its actual handler on the same dispatch, evidence, activation and history pin. The worker cache may have changed. The answer must be `alreadyCommitted` from a historical read of the first captured receipt’s exact bytes. This uses the order of the read after the first commit. A shared future state would still allow a proposal that raced with the first commit.

The transport must attribute the response to this attempt. The result gives no launch, quiescence or settlement guarantee.
:::

In `lean-tests/control/WorkerDispatch.lean`, a direct SQLite commit seeds a checked receipt. The test withholds the first decoded `alreadyCommitted` answer above the transport. A new connection to a replacement worker with an empty cache recovers the same receipt. A foreign scope or claimant fails before lookup. Another assignment gets `unknown` and a changed output gets `conflict`. The test checks every historical read byte for byte and verifies the hold remains charged. Changing only the stored NAR identity could leave the echoed output and status unchanged.

:::theorem "worker-terminal-readback-projection" (parent := "worker-control-implementation") (uses := "worker-control-replay, named-native-evidenced-result, worker-reply-session, unary-reply-observation") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.Listener.runIn, Hydra.Controller.WorkerDispatch.Client.Completion.terminalReply, Hydra.Controller.WorkerDispatch.Client.Completion.interpreted_terminal, Hydra.Controller.WorkerDispatch.Client.Completion.terminal_replay_iff, Hydra.Controller.WorkerDispatch.Client.Completion.terminal_other_dispatch, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.terminal_projection")
Pair the typed response under a nonempty scope with its actual Control invocation. The installed listener, interpreter and receipt check use the same descriptor mode. Exact mode requires the bare launch descriptor. In {bpref "named-native-evidenced-result"}[named mode] the receipt binds the outer demand as well as the selected work.

When the pinned decision read returns a terminal success, the interpreter returns at the end of that read. It skips fresh local observation, artifact capture and the resolution guard. An unreadable receipt or one for another dispatch yields `unknown`. For a valid receipt, changed evidence yields `conflict` and matching evidence yields `alreadyCommitted`.

The projected caller keeps the reply for that exact request and both roles end the exchange. Two valid receipts can agree on the output and differ in their NAR hashes, producing the same status. The decision provider supplies the actual read and the transport supplies its invocation association. The provenance of the committed bytes and physical quiescence require separate evidence.
:::

:::theorem "worker-control-start-retry" (parent := "worker-control-implementation") (uses := "worker-control-replay, worker-cache-start, worker-reply-session") (lean := "Hydra.Controller.WorkerDispatch.ScopedTransport.endpointCall, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.interpreted, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.scheduler, Hydra.Controller.WorkerDispatch.Client.Completion.start_retry, Hydra.Agent.ExecutionAuthority.Worker.StartAction, Hydra.Agent.ExecutionAuthority.Worker.active_retry")
Pair a successful scheduler call under a nonempty scope with the evidenced listener invocation that answered it. The scheduler samples a deadline for that call and passes it to the configured endpoint with the system resolver. The listener checks the route and descriptor before interpreting the same command. Its checked reply supplies a singleton for the projected exchange. Establish physical response attribution, wire cardinality and agreement with the controller’s ledger pin separately.

Suppose a journaled worker emitted a checked `started` reply, possibly lost. Pair a successful retry for the same dispatch and scope with a worker carrying the same ledger pin. Both routes read the same identity and activation. The first worker acquired permission and handed off the launch. If the retry reads an active phase and checks its local action, it returns `existing` when present and `unavailable` when absent. Ordering the visits and excluding other launch attempts require the shared history.
:::

In `WorkerCompletionEcho.lean` the installed Control route uses a scripted interpreter. A captured Start reply still passes on an identical retry after the interpreter returned `existing`. Changing the assignment rejects it. The test also exercises both guard refusals, invalid observations and a valid completion echo.

:::theorem "worker-controller-replacement" (parent := "worker-control-implementation") (uses := "worker-dispatch-observation, worker-advance-observation, worker-control-start-retry, worker-terminal-readback-projection, worker-result-origin, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.Client.Replacement.Started, Hydra.Controller.WorkerDispatch.Client.Replacement.Calls, Hydra.Controller.WorkerDispatch.Client.Replacement.Linked, Hydra.Controller.WorkerDispatch.Client.Replacement.Selected, Hydra.Controller.WorkerDispatch.Client.Replacement.after_recovery")
A journaled evidenced listener emitted a checked `started` response for the exact dispatch. The first controller may have lost it. Suppose its replacement recovers the winning proposal from an evidenced store and immediately advances that grant through gRPC. Consider a positive completion without another Start.

Pair each call with its actual invocation on that listener under the same nonempty activation and history pin. Supply faithful Start decoding, retention of the launched action and phase until Observe, agreement between the Bind and Observe samples and a terminal success at Complete’s decision read.

All four route reads then identify the same history and activation. The launch used a pending permission. Bind and Observe sample an active cache. The selected result comes from the submitted task or managed recovery. The replacement accepts the same derivation, output name and path it submits. Complete returns `alreadyCommitted` from the exact stored receipt for that assignment. The proposal’s descriptor selects that work, the historical target and store directory. The projected worker session remains active at logical completion.
:::

This projection needs an ordered history of the actual invocations, faithful task identity and readiness, and one protected authority across the two clients. It supplies no fresh observation of the NAR, post-completion phase, quiescence or release. The policy callback and other callers can have independent effects. The provenance of the original terminal decision remains a separate obligation.

In `WorkerDispatch.lean`, a loopback worker executes one fixture action. The caller drops the checked Start response and seeds a checked SQLite success separately. After reopening the store and connecting again, the replacement recovers the original proposal. Its final advance sends exactly Bind, Observe and Complete. It reads the historical bytes once and the hold remains charged. A cold ordinary cache on that same launch journal cannot bind the consumed grant, yet direct Complete can still replay its receipt.

:::theorem "worker-ordered-replacement" (parent := "worker-control-implementation") (uses := "worker-controller-replacement, worker-cache-traces, worker-scoped-trace, worker-completion-history") (lean := "Hydra.Agent.ExecutionAuthority.Worker.CacheImage, Hydra.Agent.ExecutionAuthority.Worker.Posted, Hydra.Agent.ExecutionAuthority.Worker.BindInput, Hydra.Agent.ExecutionAuthority.Worker.ObserveInput, Hydra.Agent.ExecutionAuthority.Worker.Posted.rebound, Hydra.Agent.ExecutionAuthority.Worker.Posted.observed, Hydra.Agent.ExecutionAuthority.Worker.Posted.carries, Hydra.Controller.WorkerDispatch.Client.Replacement.calls, Hydra.Controller.WorkerDispatch.Client.Replacement.Invocation, Hydra.Controller.WorkerDispatch.Client.Replacement.Invocation.heard, Hydra.Controller.WorkerDispatch.Client.Replacement.Probe, Hydra.Controller.WorkerDispatch.Client.Replacement.Ordered, Hydra.Controller.WorkerDispatch.Client.Replacement.Ordered.linked, Hydra.Controller.WorkerDispatch.Client.Replacement.stable, Hydra.Controller.WorkerDispatch.Client.Replacement.deliveries, Hydra.Controller.WorkerDispatch.Client.Replacement.lost_reply, Hydra.Controller.WorkerDispatch.Client.Replacement.Ordered.scoped")
Consider the same journaled listener, history pin, nonempty activation and positive replacement advance. Supply the ordered handler log for this dispatch from a checked successful Start through the replacement’s Bind, Observe and Complete. Allow any finite sequence of checked positive Bind and Observe attempts in between. Pair the replacement calls with their actual invocations. Record reply delivery separately.

Suppose every sampled Bind and Observe lock reads the entire ordered cache image written by Start. At Complete, supply a decision read from a legal history extending a commit of the exact dispatch receipt. The commit can come from another caller. These inputs establish the cache continuity and terminal read needed for {bpref "worker-controller-replacement"}[replacement recovery].

Start consumes pending permission. All route reads identify the pinned history and activation. Every positive observation samples active, and Complete answers `alreadyCommitted`. Given a pending initial phase and a destination that stays in this history, the scoped worker session projects to the commands in log order, including every retry. Its final modeled phase is active.
:::

:::proof "worker-ordered-replacement"
Invert the controller return and the checked listener responses. Recover the Start write and look up the first matching entry in the same array at each lock. This forces an existing active binding and preserves the launched task. Use decision retention at the final read. Lift each handler step into the scoped session and project to its destination. A dropped reply leaves the heard replies unchanged when compared with omitting the invocation, yet changes the length of the worker log.

The adapter must still supply truthful order, delivery, physical task identity and history continuity. Equality at sampled locks allows a writer to restore the same image between reads. Logical Complete supplies no new physical observation. The loopback test discards checked Start and active Observe replies, checks the intervening Bind and Observe request pairs, then checks the final three requests, single launch, receipt read and retained charge.
:::

## Retiring an assignment and checking controller calls

:::theorem "worker-retirement-observation" (parent := "worker-control-implementation") (uses := "worker-pending-retirement, managed-worker-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.DeferredRevoke, Hydra.Agent.ExecutionAuthority.Worker.revoke_pending, Hydra.Agent.ExecutionAuthority.Worker.PendingConfirmation, Hydra.Agent.ExecutionAuthority.Worker.QuietRead, Hydra.Agent.ExecutionAuthority.Worker.RetirementRoute, Hydra.Agent.ExecutionAuthority.Worker.confirm_pending_quiescent")
Managed Revoke returning pending requires an exact pending cache entry and a claimed journal dispatch. Quiescence remains unknown.

Pending to quiescent via ConfirmQuiescence requires the configured execution identity. The journal either already recorded quiescence or accepted boundary evidence for that identity after retirement reported a claim.
:::

Journal and boundary must preserve the occurrence. Even stored evidence must cover all physical work before release.

:::theorem "worker-deferred-revoke-order" (parent := "worker-control-implementation") (uses := "worker-retirement-observation, worker-shared-start, worker-cache-traces, worker-pending-retirement, worker-grpc-observation") (lean := "Hydra.Agent.Grpc.InterpretedCommand.revoke, Hydra.Agent.ExecutionAuthority.Caches.Shared.ReflectsRetirement, Hydra.Agent.ExecutionAuthority.Caches.StaleReply, Hydra.Agent.ExecutionAuthority.Caches.Shared.after_pending_revoke")
A pending Revoke on a pinned managed worker reports a prior claim. Suppose the shared permission history reflects that claim immediately before the journal retirement. Every fresh Start reflected for the same ledger and dispatch acquired permission earlier. Execution and replies can still follow Revoke.

Consider a continuous sequence on the same cache starting in the pending phase at or after that cut. Successful Bind calls can only rebind the pending entry, a Start result on that entry can only be unavailable and positive observations report pending. Restoring a snapshot taken before the claim permits a fresh Start even with the same ledger identity. Delivery, endpoint alignment and physical quiescence remain separate obligations.
:::

:::theorem "worker-advance-commit" (parent := "worker-control-implementation") (uses := "worker-advance-observation, worker-result-origin, worker-native-completion, worker-control-exchange") (lean := "Hydra.Agent.Grpc.InterpretedCommand, Hydra.Agent.Grpc.InterpretedCommand.bind, Hydra.Agent.Grpc.InterpretedCommand.start, Hydra.Agent.Grpc.InterpretedCommand.observation, Hydra.Controller.WorkerDispatch.GrpcHistory.Accepted, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_accepted, Hydra.Controller.WorkerDispatch.GrpcHistory.Calls, Hydra.Controller.WorkerDispatch.GrpcHistory.Served, Hydra.Controller.WorkerDispatch.GrpcHistory.Continuous, Hydra.Controller.WorkerDispatch.GrpcHistory.Committed, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_committed, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_projection")
Advance returning a snapshot, `started` and `committed` binds one handle, observes pending, starts, observes a result and submits policy-approved evidence from that result for completion.

Match replies to one journaled worker’s native interpreter. Preserve the launched action and phase through both the result read and completion’s own read. Both then show active success with equal selected evidence, possibly different bundles. Completion captures its own receipt. The guard returns `committed` for that encoding.

With pinned ledger identity the projection covers Observe, Start, Observe and Complete from the first pending sample. Bind has unknown initial phase. The final active sample occurs inside completion, before commit.
:::

Separate interpreter IO boundaries imply neither worker order nor persistence. Completion read and guard need a common history.

:::theorem "worker-settlement-effect" (parent := "worker-control-implementation") (uses := "worker-retirement-observation, worker-control-session") (lean := "Hydra.Agent.ExecutionAuthority.Worker.SettlementGate, Hydra.Agent.ExecutionAuthority.Worker.SettlementEffect, Hydra.Agent.ExecutionAuthority.Worker.settlement_effect, Hydra.Agent.ExecutionAuthority.Worker.Released, Hydra.Agent.ExecutionAuthority.Worker.SettlementEffect.released_now, Hydra.Agent.ExecutionAuthority.Worker.ReleasesTo, Hydra.Agent.ExecutionAuthority.Worker.ReleasesTo.opened, Hydra.Agent.ExecutionAuthority.Worker.ReleasesTo.managed, Hydra.Agent.ExecutionAuthority.Worker.ReleasesTo.withLaunchCheck, Hydra.Agent.ExecutionAuthority.Worker.Released.at_ledger")
A worker returning `settled` ran any configured ledger verification and found the exact handle under the cache lock. A settled entry returns false immediately. A quiescent entry passes any configured terminal failure check and calls release. Either Boolean return installs a settled entry before unlock.

A true receipt identifies the release callback on the full handle and the session step from quiescent to settled. The ordinary and managed ledger constructors pass only the key and assignment to the ledger. The provider must preserve their meaning across replacements.
:::

:::theorem "worker-retirement-calls" (parent := "worker-control-implementation") (uses := "worker-settlement-effect, worker-advance-observation, grpc-worker-control") (lean := "Hydra.Controller.WorkerDispatch.GrpcHistory.BeforeSettlement, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_sent, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_iff, Hydra.Controller.WorkerDispatch.GrpcHistory.interpreted_settlement, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_paired, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_cut, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_cut_released")
Retirement returns a particular settlement response exactly when the send adapter returns four successive replies on the same handle. Bind succeeds, Revoke returns a phase, ConfirmQuiescence reports quiescent or settled and Settle returns that response. A command failure at Settle also follows the first three replies.

Pair the last send with its evidenced interpreter invocation. A paired `settled` receipt identifies the worker’s cache action. For an unobserved reply, independent evidence of a paired positive invocation and the configured ledger identifies the successful ledger release. The client error alone leaves that effect unknown. Earlier replies still need independent attribution.
:::

In `lean-tests/control/WorkerDispatch.lean`, lose the positive settlement reply after SQLite releases the hold. Returning that same reply on retry passes the client check without another Settle invocation. A genuine retry reads the cached negative receipt. Interrupt the release callback just after SQLite commits instead and the retry calls release again, receiving false.

:::theorem "managed-retirement-release" (parent := "worker-control-implementation") (uses := "worker-retirement-calls, managed-nix-retirement") (lean := "Hydra.Agent.Grpc.managedControl, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_managed")
For a retirement returning `settled true`, match the last two sends to their actual calls on one ordinary managed worker. Assume that a confirmed settled entry remains settled through the settlement read. The controller then saw quiescence. The worker read the quiescent entry under lock, passed its configured settlement gate and received true from the ledger for that key and assignment.

Confirmation either read cached quiescence or obtained the journal evidence for this dispatch and boundary. Attribute cached evidence separately. A stored receipt needs an honest earlier issuer. Preserve the grant and the order of both invocations in one protected history. A shared route token cannot establish that order. A stale cache can confirm settled while a second cache releases a charge restored from an earlier snapshot.
:::

In `NamedObservationSQLite.lean`, an admitted command remains charged while waiting for a join and again when SQLite ignores the quiescence write. Suppressing the release after recording the join gives an uncertain Settle. Retry from cached quiescence releases once. A different consumed claim retires before admission and its delayed handoff fails.

:::theorem "postgres-managed-supervisor-effects" (parent := "worker-control-implementation") (uses := "postgres-warm-supervisor, worker-prelaunch-check, worker-retirement-observation, worker-settlement-effect") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.Backs, Hydra.Controller.WarmPool.Postgres.Managed.Resolved, Hydra.Controller.WarmPool.Postgres.Managed.RetiredRelease, Hydra.Controller.WarmPool.Postgres.Managed.Effects, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.worker_opened, Hydra.Controller.WarmPool.Postgres.Managed.Effects.settled, Hydra.Controller.WarmPool.Postgres.Managed.Effects.wrong_claimant, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.Retains, Hydra.Controller.WarmPool.Postgres.Managed.Effects.after_replacement, Hydra.Controller.WarmPool.Postgres.Managed.Effects.shifted_occurrence, Hydra.Controller.WarmPool.Postgres.Managed.Effects.proposed")
Opening the {bpref "postgres-warm-supervisor"}[PostgreSQL supervisor] supplies the worker, history label, native verifier and completion reader. With the installed preflight wrapper, a fresh `started` reply requires a successful check and an acquired admission claim for the supervisor instance, full dispatch and boundary occurrence before task handoff. Another claimant cannot obtain that reply. An existing task supplies no such fresh claim.

Assume the replacement journal preserves the identity of the acquired claim for this dispatch across both openings on the same route. The actors and local caches may differ. A positive quiescence confirmation either read a quiescent cache entry or read a permission matching both boundary identities. Changing the occurrence leaves only the cached case. The completion guard checks permission presence alone. A successful proposal returns the receipt from the corresponding resolution call. Positive settlement rereads retired claimed or retired unused state before releasing the same assignment.

The two successful calls impose no chronological order between invocations. Establish shared protected history, instance authentication, transaction outcomes and physical coverage separately. In particular, historical reads need no current writer permission and unused retirement supplies no evidence of a launch.
:::

:::theorem "controller-worker-trace-refinement" (parent := "worker-control-implementation") (uses := "joint-scheduler-projection, worker-grpc-observation, worker-advance-commit, named-worker-control-projection, named-worker-ordinary-observation, worker-control-start-retry, worker-controller-replacement, worker-ordered-replacement, worker-control-replay, worker-terminal-readback-projection, worker-retirement-calls, managed-retirement-release, managed-settlement-progress, worker-cache-traces, worker-cache-uncertain-start, worker-shared-start, worker-retirement-observation, worker-deferred-revoke-order, worker-completion-history, worker-ledger-continuity, worker-scoped-trace, worker-control-exchange, managed-worker-recovery-traces, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Relate commands and replies, including effects with lost replies, to one dispatch and occurrence. Preserve scope across controller replacement. Establish phase continuity per cache, effect destinations and one shared launch history. Show quiescence covers physical work at settlement and logical reports leave physical phase unchanged. For {bpref "managed-settlement-progress"}[eventual settlement], justify visits that reach the authority with the matching attachment and the availability of whole-attempt evidence. Cut tests leave trace refinement and endpoint selection open.

For the {bpref "joint-scheduler-projection"}[joint scheduler projection], establish the invocation pairings and link the observed grant, worker replies, saved successor and final release observation to the same protected histories. Authenticate the serving worker and establish that the successor protects the selected family through settlement and use.
:::

:::proof "controller-worker-trace-refinement" (uses := "postgres-managed-supervisor-effects, managed-retired-observation, managed-nix-result-recovery, managed-worker-terminal-page, nix-joined-failure-record, nix-positive-taskless-recovery, nix-taskless-replay, worker-reply-session, worker-refusal-attribution, supervised-confirmation-trace, worker-reattached-settlement")
*Proof plan.* The {bpref "worker-dispatch-observation"}[grant lookup] identifies the returned handle. Match {bpref "worker-advance-observation"}[controller calls] to {bpref "worker-cache-observation"}[worker reads]. Attribute each {bpref "worker-reply-session"}[checked reply] and {bpref "worker-refusal-attribution"}[refusal] to its serving invocation. For {bpref "worker-control-start-retry"}[Start retries], identify the listener and link each action read to that cache’s history. For a {bpref "worker-controller-replacement"}[replacement advance], establish the {bpref "worker-ordered-replacement"}[ordered cache and decision reads] or justify continuity across further writes. For {bpref "worker-control-replay"}[completion retries], establish delivery and the order of decision reads relative to earlier commits. Record each cache’s initial phase and intervening commands. A pending cache can reply after another starts the same dispatch. Phase checks restrict individual replies. The adapter proof must relate them to one reachable history. For missing replies consider both effect and no effect before retry.

For a {bpref "supervised-confirmation-trace"}[paired confirmation], distinguish a fresh join from a retained receipt or cached phase. On {bpref "worker-reattached-settlement"}[reattachment], trace retained evidence to the earlier write and justify physical coverage through the independent settlement effect.

For PostgreSQL, discharge the {bpref "postgres-managed-supervisor-effects"}[supervisor history premise] across writer changes. For managed Nix, tie the retained transcript to the original occurrence and exact binding. Treat recovered output as historical and confirm quiescence separately for settlement. Other executors need a {bpref "remote-execution-boundary"}[boundary covering their work].
:::

## Recovering a launch after worker replacement

:::definition "durable-worker-launch-permission" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-replacement-settlement, launch-recovery-journal-interface") (lean := "Hydra.Agent.Recovery.openSQLite, Hydra.Agent.Recovery.openEvidenceSQLite")
Optional SQLite journaling consumes the exact held permission once before Nix. Replacements refuse consumed permissions and preserve charges. Unused retirement records a durable launch fence for settlement. Launchers must share journal and profile bindings. Consumption leaves process start uncertain. After loss, reclaim only with whole-attempt quiescence.

Status-only and evidenced pools have separate journals, each bound to its pool’s grants and holds. Provision matching execution scopes per pool.
:::

:::definition "managed-worker-recovery" (parent := "worker-control-implementation") (uses := "durable-worker-launch-permission, worker-replacement-settlement") (lean := "Hydra.Agent.ExecutionAuthority.ManagedExecution, Hydra.Agent.ExecutionAuthority.openManagedWorker, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.ExecutionBoundary.Boundary.pinLedger, Hydra.Agent.ExecutionBoundary.Boundary.requireLedger, Hydra.Agent.ExecutionBoundary.Boundary.managed, Hydra.Agent.ExecutionBoundary.Boundary.retire, Hydra.Agent.Recovery.openNamedSQLite, Hydra.Agent.Recovery.prepareNamedSQLite")
Managed claims atomically bind permission to an immutable occurrence. Recover its handle even after decision or supersession. Refuse Start. Retain trusted evidence covering the whole occurrence and excluding later starts before releasing its hold. Reopening replays confirmation or settlement without restarting.

The SQLite launch claim consumes permission and binds the managed execution on one pinned connection. It sends the commit separately so a binding error stops the transaction before commit. The fixture forces a duplicate occurrence and an insert abort. Both SQLite 3.53.3 and 3.54.1 preserve the existing claim and leave the rejected grant available for an exact new claim. This check covers new writes. Recovery of a previously orphaned claim and a lost commit reply require separate evidence.

The SQLite journal installs a transaction guard for each managed execution. Clearing the exact grant’s charge requires retired-claimed permission and recorded quiescence. Direct and unused grants follow their own settlement paths. On an existing database, reopen the launch journal or prepare named launches to install the guard before relying on it. The executor and worker still establish what the recorded evidence covers and when policy permits settlement.

Before work, `ledger.json` pins boundary scope and ledger origin. Reject preexisting unbound decision and quiescence files. External coordination records absent lineage explicitly. This cannot distinguish PostgreSQL writers. Preserve logical authority across promotion.

The protected file namespace arbitrates launch and prevention. Record completion after the executor joins all work. Executor loss can strand holds indefinitely. Storage and host failure, daemon builds and remote Nix execution need {bpref "worker-execution-refinement"}[further correspondence].
:::

:::definition "supervised-executor-settlement" (parent := "worker-control-implementation") (uses := "managed-worker-recovery") (lean := "Hydra.Agent.SupervisedExecution.Binding, Hydra.Agent.SupervisedExecution.Executor, Hydra.Agent.SupervisedExecution.Executor.managed, Hydra.Agent.SupervisedExecution.check")
An independent executor receives boundary, occurrence and complete grant. Closing blocks further starts and returns a stable fence. Join must cite that fence and binding and cover delegated work. Validate both replies before recording quiescence. Unavailability, missing observations or mismatches leave holds charged. Result and completion are separate.
:::

:::theorem "supervised-executor-checked-evidence" (parent := "worker-control-implementation") (uses := "supervised-executor-settlement, routed-worker-quiescence") (lean := "Hydra.Agent.SupervisedExecution.check_exact, Hydra.Agent.SupervisedExecution.checked_quiet_at_effect")
Accepted observations agree on execution, grant and returned fence. Quiet persists to later settlement if the authenticated observation covers all attributed work and the fence excludes new work. Physical interpretation rests with the executor.
:::

:::theorem "supervised-confirmation-trace" (parent := "worker-control-implementation") (uses := "supervised-executor-checked-evidence, worker-retirement-calls, worker-retirement-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.RetirementRoute.confirmed, Hydra.Agent.SupervisedExecution.Executor.Observed, Hydra.Agent.SupervisedExecution.Executor.observed, Hydra.Agent.SupervisedExecution.Executor.Evidence, Hydra.Agent.SupervisedExecution.Executor.confirmed, Hydra.Controller.WorkerDispatch.GrpcHistory.interpreted_confirmation, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_supervised")
When retirement returns a settled reply, pair the preceding ConfirmQuiescence send with its evidenced interpreter invocation on the same handle. Assume the managed route uses the supervisor’s identity for that handle and its quiescence callback. Confirmation reported settled or quiescent. A quiescent reply read a quiescent cache entry or consulted the managed journal for the exact occurrence.

The journal either supplied retained evidence or had no evidence yet. In the latter case, retirement found a claim, the supervisor returned a fence and a matching join for the complete binding, and the journal accepted the resulting receipt. The IO equations leave delivery, journal continuity and coverage of delegated work open. Pair Settle separately, including when another worker handles it.
:::

:::proof "supervised-confirmation-trace"
Project the controller sends and the worker’s confirmation handler call. Split on the initial cache phase and then on the journal read. For a fresh confirmation, follow the returned fence reference into the join call and apply the binding check before recording the receipt.

In `ExecutionBoundary.lean` two replacements bind while work is active. After one confirms, the other still refuses settlement. With the supervisor unavailable, it rejects a substituted occurrence, recovers the matching record and repeats confirmation from its cache. Only a later settlement releases the hold.
:::

## Accounting for remote execution

:::definition "remote-execution-boundary" (parent := "worker-control-implementation") (uses := "supervised-executor-checked-evidence, worker-replacement-settlement") (lean := "Hydra.Agent.RemoteExecution.attempt, Hydra.Agent.RemoteExecution.Adopts, Hydra.Agent.RemoteExecution.History, Hydra.Agent.RemoteExecution.History.Frozen, Hydra.Agent.RemoteExecution.History.Drain, Hydra.Agent.RemoteExecution.Calls")
Public names may change on reconnect. Recover occurrence and grant. Check live work at the requested scope and epoch. Within one history, key and assignment identify the reservation. Count independent runs or exercisable starts once despite overlapping authorities. Close route admission and obtain fenced empty observations for every retained route before retirement.
:::

:::theorem "remote-run-accounting" (parent := "worker-control-implementation") (uses := "remote-execution-boundary, worker-start-replay, authority-history-safety") (lean := "Hydra.Agent.RemoteExecution.adopts_iff, Hydra.Agent.RemoteExecution.lost_start, Hydra.Agent.RemoteExecution.charged")
Given an exact scoped observation, adoption succeeds iff name resolution, binding and epoch agree and the item is live in scope. Consuming pending permission retains the hold despite reply loss. Aliases in one phase history preclude a second fresh Start even across intervening events. In safe histories, distinct outstanding attempts per independent run imply holds and capacity compliance for every finite selection of their charges.
:::

:::theorem "remote-executor-retirement" (parent := "worker-control-implementation") (uses := "remote-execution-boundary, routed-worker-quiescence") (lean := "Hydra.Agent.RemoteExecution.History.covers, Hydra.Agent.RemoteExecution.History.quiet, Hydra.Agent.RemoteExecution.calls_of_quiesce, Hydra.Agent.RemoteExecution.managed_quiet, Hydra.Agent.RemoteExecution.late_authority, Hydra.Agent.RemoteExecution.same_reference")
Supervised quiescence passes the close reference to join and checks both replies. Suppose recorded routes cover all outstanding items. If matching calls establish closed admission, local fences and empty observations by receipt, later settlement sees no live work or launch rights. Observation cuts may differ.

Open admission lets a second route start after the first drains. Reusing occurrence and join references can yield identical receipts for different bindings even when exchanging their original evidence fails.
:::

:::theorem "named-staged-task" (parent := "worker-control-implementation") (uses := "named-staged-start, named-direct-authority, remote-execution-boundary") (lean := "Hydra.Agent.LaunchScope.Preparation.selectWork, Hydra.Protocol.NamedAuthority.select_dynamic, Hydra.Protocol.NamedAuthority.Submitted, Hydra.Protocol.NamedAuthority.Submitted.handoff, Hydra.Protocol.NamedAuthority.Returned, Hydra.Protocol.NamedAuthority.Submitted.returned_iff, Hydra.Protocol.NamedAuthority.staged_task, Hydra.Protocol.NamedAuthority.Submitted.realized, Hydra.Protocol.NamedAuthority.Submitted.failed")
Consider the remote named worker with an instance-bound claim, a dynamic launch scope and direct cache staging. Use the worker service’s selector and preflight check on the same named descriptor. A fresh Start stages and prepares a launch, obtains the exact instance claim reply, then posts the Nix action for that launch and dispatch. This holds even if the controller misses the Start reply.

Given a return from that action, the configured realization call returned the same bundle or IO error. Activity capture can add IO around the call. A claim alone leaves submission uncertain. Submission leaves task execution, physical store identity and quiescence open.
:::

:::proof "named-staged-task"
Follow the two pending reads around staging. The dynamic lookup during action selection uses the same descriptor and provisioned scope as preparation. Invert worker construction to identify the posted action. Trace its return through both branches of activity capture.

The SQLite fixture in `NamedAuthority.lean` uses a controlled action. Losing the claim reply after commit leaves the cache pending with no task. In a separate grant, a crossed operation fails before consumption. Hide the outer Start reply after successful handoff and pause the action across instance replacement. Only the original worker sees an existing task. The hold survives until the action returns and that worker confirms and settles under its direct trust policy.
:::

:::theorem "worker-reattached-settlement" (parent := "worker-control-implementation") (uses := "worker-settlement-effect, supervised-confirmation-trace, remote-executor-retirement") (lean := "Hydra.Agent.ExecutionAuthority.Worker.BindMiss, Hydra.Agent.ExecutionAuthority.Worker.Attachment.miss, Hydra.Agent.ExecutionAuthority.Worker.Restore, Hydra.Agent.ExecutionAuthority.Worker.RetirementRoute.restored, Hydra.Agent.ExecutionAuthority.Worker.SettleRead, Hydra.Agent.ExecutionAuthority.Worker.RetirementRoute.reattached, Hydra.Agent.RemoteExecution.reattached_quiet")
A managed worker binds an absent entry. Suppose Settle reads the phase that Bind installed and returns `settled`. Then Bind restored quiescence from retired unused permission or an exact managed occurrence with a retained reference. With the ledger release adapter, Settle called release on the key and assignment for either Boolean result.

For consumed permission, require the journal read to come from an earlier successful supervisor observation and recording for this dispatch and occurrence. If the matched fence and join establish drain across all routes by a given cut, outstanding work and start rights are absent thereafter. Applying this at release requires ordering the ledger effect at or after that cut. The retained string and local IO boundaries alone cannot establish provenance or ordering.
:::

:::proof "worker-reattached-settlement"
Follow the verified cache miss through the permission reads. The restored phase excludes a settled cache hit. Phase continuity and the settlement effect force a quiescent insertion. For a claimed grant, recover the exact identity and retained reference, then apply the remote drain theorem to the supplying observation.

In `ExecutionBoundary.lean` the supervisor goes offline after recording the join. A different occurrence fails to bind. A second generation with identical dispatch fields keeps its hold while the first settles. Reattaching after release returns `settled false` through the ledger. Repeating on that cache returns the same value without another release call. Retiring the unused second generation requires no managed join.
:::

:::definition "remote-launch-history" (parent := "worker-control-implementation") (uses := "remote-execution-boundary, operator-executor-registration, authority-history-safety") (lean := "Hydra.Agent.RemoteExecution.Launch.Cut, Hydra.Agent.RemoteExecution.Launch.Issued, Hydra.Agent.RemoteExecution.Launch.Move, Hydra.Agent.RemoteExecution.Launch.Aligned")
Count independent launches across every route of one ledger, including delayed starts. Keep the same physical identity from permission through execution. Charge its delegated work within that allocation. Serialize each new permission at a held attempt with a registered route and a protected binding. Fix the association of key and assignment to boundary, occurrence and full dispatch across recovery.

Require a checked authority step per effect. A new physical action needs its own prior right and enters the active phase. Retained rights remain pending. Surviving work stays active or stopping. These conditions concern physical effects, even when submission or acknowledgment is uncertain.
:::

:::theorem "remote-launch-charges" (parent := "worker-control-implementation") (uses := "remote-launch-history, remote-run-accounting") (lean := "Hydra.Agent.RemoteExecution.Launch.Aligned.covers, Hydra.Agent.RemoteExecution.Launch.Move.aligned, Hydra.Agent.RemoteExecution.Launch.aligned, Hydra.Agent.RemoteExecution.Launch.before_start, Hydra.Agent.RemoteExecution.Launch.capacity, Hydra.Agent.RemoteExecution.Launch.aliases")
From an empty physical inventory, every new physical action has an earlier registered issue in the history. The action passes the current assignment, hold, authorization, eligibility and input checks and consumes the permission. Two exact adoption samples at the same cut and epoch for one allocation identify the same physical occurrence and retained binding.

From a safe ledger, every overlapping run or unused right has a distinct hold and every finite selection fits capacity. This includes launches sharing a logical request or descriptor.
:::

:::proof "remote-launch-charges"
Trace the permission back to its issue in the prefix ending just before use. At issue, the held phase excludes every outstanding occurrence at that assignment. One transition issues at most one right. Starting moves that same occurrence into the live inventory. Apply the authority start guard and sum the distinct charges.

In `NamedAuthority.lean`, two caches bind one grant at the same instance through independently opened SQLite handles. After a lost outer Start reply, the original cache returns `existing` and its peer refuses a second Start. Replace the instance and start a second generation with identical dispatch fields. Both controlled actions pause. With two earlier holds, the four CPU charges exclude a further grant. Settling the first generation leaves the second busy and charged until its own confirmation and settlement.
:::

:::theorem "postgres-masked-start" (parent := "worker-control-implementation") (uses := "worker-control-start-retry, postgres-managed-supervisor-effects") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.MonitoredStart, Hydra.Controller.WorkerDispatch.Client.Completion.StartCuts, Hydra.Controller.WorkerDispatch.Client.Completion.MonitoredStart.started, Hydra.Controller.WorkerDispatch.Client.Completion.MonitoredStart.retried, Hydra.Controller.WarmPool.Postgres.Managed.Effects.interrupted_start, Hydra.Controller.WarmPool.Postgres.Managed.Effects.recovered_start")
A named Start can give the caller the same error before submission and after acceptance. In the second case, pair the call with the serving listener and independently decode its hidden reply. A fresh acceptance on the installed PostgreSQL supervisor requires the current dispatch, a successful launch check, the worker instance’s acquisition of that occurrence and handoff to a task. An immediate retry checks its own route. An active cache answers according to whether it has the action.

Recover the original proposal before the call. If a replacement reads the same winning assignment for that proposal after the cut, it recovers the same generation, operation, claimant, assignment and descriptor. Under the supervisor’s retained admission history, a successful permission read for that dispatch identifies the original occurrence.

The ManagedWarmStart loopback fixture gates a synthetic action. It observes no claim before submission, reopens the journal after the hidden acceptance and checks the charge and occurrence without a join. A different operation can share the numeric occurrence and still fail both Start and permission lookup. Retrying the original finds one active task. Peer attribution, continuity across writer changes and physical execution remain separate obligations.
:::

:::theorem "remote-executor-correspondence" (parent := "worker-control-implementation") (uses := "remote-launch-charges, remote-executor-retirement, operator-executor-registration, named-staged-task, managed-warm-ordered-entry, postgres-masked-start") (tags := "open-obligation")
*Open obligation.* Bind grant to run before Start. Arbitrate across aliases. Register routes before granting authority. Charge independent overlapping runs separately. Authenticate scoped samples covering delegated work and delayed starts. Preserve fences through replacement. Claims leave activity uncertain. Hold through drain and durable confirmation. Recover by full binding after lost replies or cleanup.

The {bpref "postgres-masked-start"}[accepted Start] reaches task handoff even when the reply is lost. The {bpref "managed-warm-ordered-entry"}[completed executor path] orders a successful admission read before the manager call. Derive the {bpref "remote-launch-history"}[history] from actual effects. Prove the protected association existed before use. A retained record alone cannot date its creation. Require one serialized authority across aliases. Copies with identical pins can each issue independently. Establish registration at issue and justify the route through use. A directory update can leave earlier work running at a replaced endpoint.
:::

### What evidence can remote adapters supply?

The pinned providers illustrate the {bpref "remote-executor-correspondence"}[open correspondence problem].

Tribuchet re-adopts by agent identity and saved run. Reconnection can change hub build ID while preserving physical `RunId`. Deduplication omits client limits. Tests permit worker takeover after a grace period. [Run identity](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L50-L83) [Deduplication key](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/submit.rs#L164-L186) [Re-adoption](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume.rs#L98-L135) [Reroute fixture](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/tests/reconnect.rs#L35-L70)

Start can precede the resume record. Connection loss can produce a recorded failure. Results persist before cleanup and can expire unclaimed. Replay leaves old-route activity and start permission unresolved. [Start and resume ordering](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L144-L202) [Result and cleanup ordering](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L398-L471) [Result expiry](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery.rs#L44-L77)

A Tribuchet adapter could carry executor bindings via sandbox leases, `Adopt` and `Status`. Retirement needs pre-Start grant binding, fences against delayed starts and whole-work evidence surviving cleanup. In builder RPC mode the agent hands off its listening socket without retaining a copy. Builder exit alone cannot cover this delegated authority. [Sandbox agent protocol](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/proto/agent.proto#L63-L140)

nix-grpc-store inventories running builds and expected starts. Admission and revocation use the derivation path. The `BuildDerivationRequest.assign_id` field serves only to correlate logs. Exact Hydra grant receipts need additional executor state beyond inventory and cancellation. Store queries independently observe artifacts. [Build request](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L51-L64) [Worker inventory](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L210-L237) [Admission and revocation](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/coordinator.cc#L76-L123)

## Recovering holds through PostgreSQL

:::definition "scoped-worker-recovery-sweep" (parent := "worker-control-implementation") (uses := "managed-worker-recovery") (lean := "Hydra.Agent.Recovery.ManagedBinding, Hydra.Agent.Recovery.ManagedScan, Hydra.Agent.Recovery.ManagedJournal.unsettled, Hydra.Agent.Recovery.ManagedJournal.retireUnsettled, Hydra.Agent.ExecutionAuthority.Worker.recoverUnsettled, Hydra.Agent.ExecutionAuthority.Worker.reconcileManagedPage")
From startup, page through held managed claims in one protected scope. Each committed snapshot supplies exact grants and occurrences. Recheck them before retiring retired, superseded or resolved work. Current unretired dispatches require verified joined command failure. Exact durable quiescence permits at most one release. Ordinary and unused permissions lack managed bindings.

Inventory failure preserves the cursor. A failed observation preserves its hold without blocking the page. After exhaustion, revisit active work if the authority and boundary recover and the scan reaches it.
:::

:::theorem "managed-reconciled-settlement" (parent := "worker-control-implementation") (uses := "scoped-worker-recovery-sweep, worker-settlement-effect, managed-worker-recovery-traces") (lean := "Hydra.Agent.ExecutionAuthority.Worker.PagePosition, Hydra.Agent.ExecutionAuthority.Worker.Reconciled, Hydra.Agent.ExecutionAuthority.Worker.reconciled_page, Hydra.Agent.ExecutionAuthority.Worker.Reconciled.retained")
Open a managed worker and install its launch check. A positive release in a successful sweep identifies a row in the selected journal, the preceding and following calls on the page, and the full dispatch with its matching occurrence. Retirement returned true or a joined failure was recovered after retirement returned false. Binding succeeded, confirmation returned and the verified settlement invoked the installed release callback with that dispatch. Confirmation alone need not have supplied the quiescence evidence.

Supply one ordered recovery history for the full handle, boundary, occurrence and epoch. Pair this callback at its exact input and output with its settlement transition. Every finite continuation retains the same exact quiescence evidence and excludes another fresh release or Start, even across supervisor loss. The deployment must establish this pairing, including any provider projection to key and assignment, arbitration across aliases, complete inventory and physical closure. A surviving supervisor still needs access to the authority, repeated service and a responsive boundary.
:::

:::proof "managed-reconciled-settlement"
The local SQLite control in `lean-tests/compute/ManagedWorkerRecovery.lean` changes only the occurrence on a superseded row. The worker refuses it before retirement. Two workers retry the original after a boundary fault and release once. A delayed copy of the old page observes an already released hold. The exact evidence and the successor's distinct charge survive.
:::

:::definition "postgres-managed-worker-launches" (parent := "worker-control-implementation") (uses := "sql-unit-reserved-grants, scoped-worker-recovery-sweep, launch-recovery-journal-interface") (lean := "Hydra.Agent.RecoveryPostgres.openWith, Hydra.Agent.RecoveryPostgres.openService, Hydra.Agent.RecoveryPostgres.readClaim")
The PostgreSQL completion adapter opens the managed unit pool and journal together, independently of ordinary slots. Claim locks generation and held grant and records single-use permission for a unique occurrence. Refuse claims without managed occurrences. Settlement requires retired unused permission or exact retained quiescence. Separate clients can recover the journal.

The worker adapter supplies the protected libpq service shared with the detached Nix executor. Before handoff, the executor checks pool, quota, grant and occurrence without schema initialization. Writer changes require {bpref "postgres-worker-launch-refinement"}[correspondence].

This pool records status. The {bpref "postgres-evidenced-launch-authority"}[managed evidence pool] can retain exact result references in the guarded success transaction and keep settlement in the same history.
:::

:::definition "postgres-evidenced-detached-read" (parent := "worker-control-implementation") (uses := "postgres-evidenced-launch-authority, managed-local-nix-execution") (lean := "Hydra.Agent.RecoveryPostgres.detachedEvidence, Hydra.Completion.Postgres.Evidence.Detached.verify, Hydra.Completion.Postgres.Evidence.Detached.readClaim, Hydra.Completion.Postgres.Evidence.Detached.readLaunchable")
The fixed-service reader pins the original lineage, pool, quota and managed mode in its transactions. A historical claim can remain available after resolution or replacement. Current launch eligibility requires the exact claimed operation, a pending held assignment and an occurrence still eligible for entry. The reader leaves schema initialization to the original authority. The protected local boundary arbitrates entry against retirement.
:::

:::definition "postgres-routed-launch-authority" (parent := "worker-control-implementation") (uses := "postgres-routed-transaction, postgres-managed-worker-launches, promotion-route-authority") (lean := "Hydra.Agent.RecoveryPostgres.Routing.Provider.openStore, Hydra.Agent.RecoveryPostgres.Routing.ExternalConfig.resolve, Hydra.Agent.RecoveryPostgres.LaunchAuthority, Hydra.Agent.RecoveryPostgres.LaunchAuthority.routed, Hydra.Agent.RecoveryPostgres.LaunchAuthority.externalRoute, Hydra.Agent.RecoveryPostgres.openWith, Hydra.Agent.RecoveryPostgres.Routing.openPool, Hydra.Agent.NixExecutionBoundary.LaunchLedger.readClaim")
Capacity, completion and launch share one opaque launch authority. Its routed constructors use the same scope for the retained pool binding and the writer gate checked in each transaction. Each external transaction also checks the configured data cluster identity. The caller supplies the locator for the configured route authority and its libpq client.

The promoter and workers share the route ledger provider in `HydraCompletionRouting.Provider`. Its public name retains `Hydra.Agent.RecoveryPostgres.Routing` for compatibility. Opening the route ledger leaves data writer selection and launch journal access to worker recovery.

Detached executors resolve the serialized provider to local SQLite or shared named PostgreSQL and read the claim and pool without initialization.

Initial configuration transactionally binds fixed mode or exact routing scope and external provider. Fixed and locally routed pools retain bindings and accept older detached descriptors. Changing the mode, scope or stored PostgreSQL route identity blocks reopening and detached confirmation. Use mode-aware adapters and one retained route authority per scope.
:::

:::definition "postgres-managed-named-launch" (parent := "worker-control-implementation") (uses := "postgres-named-capacity-ledger, postgres-held-page, postgres-managed-worker-launches, postgres-evidenced-launch-authority") (lean := "Hydra.Completion.ResourceReservedPostgres.Mode, Hydra.Completion.ResourceReservedPostgres.Launch.Pool, Hydra.Completion.ResourceReservedPostgres.Launch.openWith, Hydra.Completion.ResourceReservedPostgres.Launch.Pool.store, Hydra.Completion.ResourceReservedPostgres.Launch.Pool.journal, Hydra.Completion.ResourceReservedPostgres.Launch.Pool.capacity, Hydra.Completion.ResourceReservedPostgres.Launch.Pool.winnerWhileHeld, Hydra.Completion.ResourceReservedPostgres.Launch.Pool.readLaunchable")
This adapter places the named grant, resource charges, managed launch and evidence-bearing decision in one PostgreSQL history. First provisioning fixes ordinary or managed mode. Each operation checks the pool, ordered limits, mode and ledger identity. The {bpref "postgres-held-page"}[held reader] takes the same mode, including on empty pages.

Use one protected writer with durable commits at READ COMMITTED. Restrict schema changes to the matching provider. A legacy client cannot open the tagged managed binding, but an obsolete schema installer with sufficient privileges can still add a status-only resolution function before it discovers the mismatch.

Only fresh acquisition permits a new launch. A current claim read identifies a pending, held and unretired occurrence. The execution boundary must still coordinate entry and retirement. Authenticate claimants and verify success references and whole-attempt quiescence independently. Resolving a generation leaves its resource vector charged. Release requires unused retirement or retirement of a claimed occurrence with retained drain evidence.
:::

:::theorem "postgres-named-launch-replies" (parent := "worker-control-implementation") (uses := "postgres-managed-named-launch") (lean := "Hydra.Completion.ResourceReservedPostgres.Launch.same_history, Hydra.Completion.ResourceReservedPostgres.Launch.Returned, Hydra.Completion.ResourceReservedPostgres.Launch.ClaimReply, Hydra.Completion.ResourceReservedPostgres.Launch.acquired, Hydra.Completion.ResourceReservedPostgres.Launch.ReplayReply, Hydra.Completion.ResourceReservedPostgres.Launch.replay, Hydra.Completion.ResourceReservedPostgres.Launch.SettlementReply, Hydra.Completion.ResourceReservedPostgres.Launch.released")
The managed journal and reservation store expose one ledger identity. Fresh permission requires the acquisition reply for the exact dispatch, boundary and occurrence. A successful replay sends the supplied result bytes for that generation, claimant and assignment and receives the already committed reply. A positive release reports one updated row for the specified generation and assignment.
:::

:::proof "postgres-named-launch-replies"
Follow the actual operations through input encoding, transaction submission and reply decoding. These implications stop at the pinned transaction port. They require separate database and execution correspondence.

In `NamedLaunchPostgres.lean`, lose both acquisition and success replies after commit. Restart PostgreSQL immediately. Recover the claimed occurrence, retained bytes, held page and full resource charges. Reject changed result bytes, the wrong claimant and drain evidence for a different occurrence. Release once and reuse the capacity for another generation. Retire its unused permission before a delayed claim. Exercise both opening orders and refuse status-only resolution on the managed history.
:::

:::theorem "postgres-worker-launch-refinement" (parent := "worker-control-implementation") (uses := "postgres-named-launch-replies, postgres-named-grant-decision, postgres-routed-launch-authority, fenced-route-refinement, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Relate grants, claims, occurrences and settlements to one authoritative PostgreSQL history. Across writer changes require a common fence, preserved applied prefix and exclusion of consumed permissions despite partial replies. Relate the {bpref "postgres-named-grant-decision"}[decision and comparison read] to that same history. Permission to launch requires the separate claim. Fixed-writer tests assume retained storage and trusted evidence.
:::

## Running Nix under local supervision

:::definition "managed-local-nix-execution" (parent := "worker-control-implementation") (uses := "managed-worker-recovery, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.NixExecutionBoundary.supports, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.NixExecutionBoundary.buildCommand, Hydra.Agent.NixExecutionBoundary.buildHelper?, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.NixExecutionBoundary.LaunchLedger.readClaim")
A transient systemd executor checks the exact grant, work, existing boundary, ledger binding and durable claim. SQLite verifies lineage during claim lookup without initialization. After file handoff a separate build service runs local Nix without remote builders, substitution or build hooks. Builders use the build-user sandbox, private network and protected cgroups. Record quiescence only after systemd confirms an empty dispatched build cgroup. Prelaunch rejection or uninterpretable joined reports can yield quiescence alone.

Linux packages pin a companion helper. Standalone workers retain a helper entry with identical commands and output pipe. Require a complete matching unit response, child exit and captured output. Ambiguity can leave admission unresolved without permitting relaunch.

Trust the manager, kernel cgroup ownership, sandbox and protected journal. Service failure, executor loss or manager unavailability can prevent terminal receipts. Daemon and remote work require evidence from their controlling authority. Host and storage failure remain open.
:::

:::theorem "managed-nix-service-report" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution") (lean := "Hydra.Agent.NixExecutionBoundary.buildService, Hydra.Agent.NixExecutionBoundary.buildProgram, Hydra.Agent.NixExecutionBoundary.buildArguments, Hydra.Agent.NixExecutionBoundary.ManagerReply, Hydra.Agent.NixExecutionBoundary.ServiceInput, Hydra.Agent.NixExecutionBoundary.JoinedWrite, Hydra.Agent.NixExecutionBoundary.completed_service, Hydra.Agent.NixExecutionBoundary.same_unit")
When the detached `execute` entry point returns `completed`, the configured manager invocation requested `--wait` and `ExitType=cgroup`. The helper arguments select the corresponding build command. The manager exited successfully and its output decoded to the expected unit, a zero Nix exit code and the returned report. The executor wrote that report in a version-two join record for the decoded dispatch in the reopened boundary.

*Counterexample.* Within one boundary, keep request, generation and assignment fixed. Changing operation, claimant and descriptor leaves the build unit name unchanged. Matching the unit cannot authenticate the invocation. The provider must establish that the manager ran the designated helper, waited for the entire group and covered any delegated work. A completed execution alone supplies no settlement receipt.
:::

:::theorem "managed-nix-child" (parent := "worker-control-implementation") (uses := "managed-nix-service-report") (lean := "Hydra.Agent.NixExecutionBoundary.localBuild, Hydra.Agent.NixExecutionBoundary.buildCommand_child, Hydra.Agent.NixExecutionBoundary.ManagerReply.child")
Suppose the manager reply came from the selected helper invocation. In all four combinations of build mode and output root, the helper requested the configured executable through `IO.Process.output` with the local store, empty builders and substituters, substitution disabled, empty build hooks, sandboxing without fallback and Nix cgroup management disabled. Its reply carries the child’s exit code and stdout. Changing only the unit name leaves the child command unchanged. Pairing requires evidence linking the manager command and reply to the helper invocation.

These options constrain the request. The provider must establish that Nix honored them, that every descendant remained covered and that no delayed start escaped the fence.
:::

:::proof "managed-nix-child"
Follow the helper dispatch and invert the successful process call. A nonzero child status can also produce a report.

*Counterexample.* In `ManagedNixHandover.lean`, replace Nix with a command that leaves a descendant with redirected streams. Omit the service manager. The helper returns zero status and captured stdout. Interrupt the action without recording a join. After reopening, the local gate refuses a repeat launch and supplies no quiescence receipt. Only then signal the descendant to write a marker.
:::

:::theorem "managed-nix-retirement" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, worker-retirement-observation, remote-executor-retirement") (lean := "Hydra.Agent.NixExecutionBoundary.Observed, Hydra.Agent.NixExecutionBoundary.Observed.classify, Hydra.Agent.NixExecutionBoundary.observed_of_retire, Hydra.Agent.NixExecutionBoundary.observed_of_open, Hydra.Agent.NixExecutionBoundary.Issued, Hydra.Agent.NixExecutionBoundary.Logged, Hydra.Agent.NixExecutionBoundary.observed_of_quiet, Hydra.Agent.NixExecutionBoundary.confirmed, Hydra.Agent.NixExecutionBoundary.confirmed_quiet, Hydra.Agent.NixExecutionBoundary.unissued")
The journal argument applies to uncached confirmations from pending, active or stopping. With fresh evidence, the journal reports a claim and accepts the adapter receipt. Prior receipts require independent attribution to that adapter, handle and identity. An arbitrary journal string can pass the read check.

After any prevention attempt the adapter rereads the decision. Success requires prevention or admission with successful join verification for this grant. Legacy admissions may carry bare join markers. Neither outcome requires a build result.

Relate journal and directory aliases to one physical history. If confirmation covers closed admission and fenced empty observations on every route, including delegation and delayed starts, no later cut has live work or launch rights. Release remains separate.
:::

:::theorem "managed-nix-decision-fence" (parent := "worker-control-implementation") (uses := "managed-nix-retirement, managed-nix-result-recovery") (lean := "Hydra.Agent.NixExecutionBoundary.ObservedAt, Hydra.Agent.NixExecutionBoundary.DecisionFence, Hydra.Agent.NixExecutionBoundary.Linked.hardLink, Hydra.Agent.NixExecutionBoundary.Refused.outcome, Hydra.Agent.NixExecutionBoundary.Observed.fences, Hydra.Agent.NixExecutionBoundary.Observed.fences_retry")
Place a positive retirement read and a delayed handoff in one protected history. The read sees the decision occupying its name for the full dispatch. Require the delayed target to remain occupied, including across aliases, and a successful hard link to require an absent target.

Admission needs a hard link to publish its decision. The delayed attempt reaches refusal or error before entering the action. Another binding is covered when it resolves to a protected target. Earlier and delegated work still require drain evidence.
:::

:::theorem "managed-nix-before-admission" (parent := "worker-control-implementation") (uses := "managed-nix-decision-fence, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.NixExecutionBoundary.unconfirmed, Hydra.Agent.NixExecutionBoundary.confirmed_active")
A replacement can observe an active binding with a consumed permission and no recorded quiescence. If retirement reports a claim and the boundary returns no evidence, confirmation returns active. If confirmation returns quiescent through the managed Nix adapter, the worker retired the claim, obtained a matching receipt for the exact dispatch and recorded it. Under the {bpref "managed-nix-decision-fence"}[protected decision assumptions], the delayed original handoff cannot enter. A prior admission still requires a truthful whole-action join.
:::

:::proof "managed-nix-before-admission"
Follow the active read through the journal lookup. The missing receipt forces a fresh observation. Project its winning decision and apply exclusive publication to the delayed executor.

In `ExecutionBoundary.lean`, pause the worker after Start consumes permission. The default sweep preserves the current claim. After guarded cancellation, return no evidence from the boundary and then refuse the journal write for prevention. Each time SQLite refuses a competing grant. Reopen the worker and journal, recover the same prevention decision and release once. Grant the competing request before resuming the original action. Its handoff fails before entry.

A boundary that never replies can stall the sweep. Neither elapsed time nor worker loss authorizes release. Recovery of this cancelled dispatch leaves {bpref "recoverable-dispatch-refinement"}[eventual dispatch] open.
:::

:::theorem "managed-nix-claim-entry" (parent := "worker-control-implementation") (uses := "managed-nix-service-report, managed-nix-decision-fence") (lean := "Hydra.Agent.NixExecutionBoundary.ClaimRead, Hydra.Agent.NixExecutionBoundary.ClaimRead.sqlite, Hydra.Agent.NixExecutionBoundary.ClaimRead.remote, Hydra.Agent.NixExecutionBoundary.completed_admission_with_reader, Hydra.Agent.NixExecutionBoundary.ClaimedJoin, Hydra.Agent.NixExecutionBoundary.ClaimedJoin.entry, Hydra.Agent.NixExecutionBoundary.completed_admission")
For the remote named adapter a completed invocation requires protection, matching history and claimant, and an observation of the exact dispatch from the supplied reader at the configured route. This implication assumes no specific network implementation.

A detached `execute` returning `completed` checked the decoded ledger origin and observed the claimed identity for the same dispatch. Its local admission won an exclusive link. The executor wrote the manager’s reported result beside that decision for the work in the handoff. A prior retirement for this dispatch rules out such entry if the retirement and admission share the protected decision history.

A SQLite claim can remain readable after settlement. In `lean-tests/gateways/ExecutionBoundary.lean`, record prevention, release the hold and call the detached entry. A changed claimant fails lookup. The original handoff at the intact decision fails before checking the derivation. With copied metadata in separate directories or the decision moved aside, the same lookup succeeds and the handoff reaches the derivation check. The fixture supplies a nonexistent executable. The check fails and the local gate records a join while the ledger still reports prevention.

These controls track admission and recorded outcomes. The provider must still justify the physical history, containment and drain of all earlier and delegated work.
:::

:::theorem "managed-warm-detached-entry" (parent := "worker-control-implementation") (uses := "managed-admission-rpc, postgres-warm-managed-launch, managed-nix-claim-entry, managed-nix-decision-fence") (lean := "Hydra.Agent.NixExecutionBoundary.AdmittedInput, Hydra.Agent.NixExecutionBoundary.AdmittedRead, Hydra.Agent.NixExecutionBoundary.AdmittedRead.port, Hydra.Agent.NixExecutionBoundary.completed_admitted_entry, Hydra.Agent.NixExecutionBoundary.executeAdmitted, Hydra.Agent.NixExecutionBoundary.openAdmittedExecution")
A completed detached invocation yields its original worker instance, the remote route in its handoff and the local decision and completion trace. When the execution payload decodes to the handoff's route, that trace includes a positive managed admission read for the original instance and the exact local occurrence. This read supplies no quiescence evidence. Retirement and entry compete for the same decision in the original protected directory.
:::

:::proof "managed-warm-detached-entry"
`lean-tests/gateways/ManagedWarmEntry.lean` uses the PostgreSQL managed provider and a gRPC loopback. Pause the detached entry after its positive read. Retire the claim, publish prevention and record it in PostgreSQL. Replace the worker instance, then resume the paused entry. The local decision refuses entry and the charge remains held.

In the reverse order, start the instrumented command through the worker's detached entry. The replacement is refused while the command is active. Let the command return a failure and record the whole-action join, then replace the worker instance. Both charges remain held.

The fixture uses a capture manager and an instrumented command. The claim-to-handoff activation of the dedicated warm worker is described in {bpref "managed-warm-worker-service"}[the worker service]. Deployment-scale containment still needs separate evidence.
:::

:::theorem "managed-warm-named-executor" (parent := "worker-control-implementation") (uses := "managed-warm-detached-entry, managed-nix-service-report") (lean := "Hydra.Agent.NixExecutionBoundary.Admitted.Ledger, Hydra.Agent.NixExecutionBoundary.Admitted.openExecution, Hydra.Agent.NixExecutionBoundary.Admitted.execute, Hydra.Agent.NixExecutionBoundary.Admitted.Input, Hydra.Agent.NixExecutionBoundary.Admitted.PayloadInput, Hydra.Agent.NixExecutionBoundary.Admitted.completed_entry")
The standalone managed warm executor decodes only the instance-bound remote named handoff. It uses the original actor and occurrence to read the configured admission route. A completed invocation follows the same exclusive local decision and writes the protected join for that occurrence. The proof records the original envelope, the shared executor’s decoded route and dispatch, and the admission read for them. Identifying the two sets of decoded fields uses the Lean JSON round trip.

`ManagedWarmEntry.lean` compares the full protected handoff produced by the two openers byte for byte. It exercises a delayed positive read, retirement before entry, and a running action that blocks replacement until it joins. The shared build helper executes the local build. The standalone executor and warm supervisor use the shared boundary modules without importing the local database recovery adapters.
:::

:::theorem "managed-warm-ordered-entry" (parent := "worker-control-implementation") (uses := "managed-warm-named-executor, managed-nix-decision-fence") (lean := "Hydra.Agent.NixExecutionBoundary.Admitted.ordered_entry, Hydra.Agent.NixExecutionBoundary.PublishedDecision, Hydra.Agent.NixExecutionBoundary.BuildEntry, Hydra.Agent.NixExecutionBoundary.BuildEntry.rooted, Hydra.Agent.NixExecutionBoundary.BuildEntry.linked, Hydra.Agent.NixExecutionBoundary.managedBuild, Hydra.Agent.NixExecutionBoundary.LinkEffect, Hydra.Agent.NixExecutionBoundary.BuildEntry.distinct_targets")
For a completed instance-bound executor, the positive admission read names the original worker and occurrence and the payload’s exact dispatch. Its return state feeds the decision lookup. The exclusive link publishes the full admission. After staging cleanup the executor checks the derivation, reserves the output root for that occurrence and invokes the configured manager. In scoped mode the invocation runs `join` with the selected helper and no inherited environment. The manager’s checked result supplies the successful report.

To compare two admissions of the same dispatch, map both decision paths into one physical namespace. Give their link operations distinct positions in a serial order. Each success requires an empty target and occupies it. If occupation persists through the other position, two admissions require different physical targets. This reasoning permits overlapping callers. IO states alone give no order across callers.

In `ExecutionBoundary.lean` two callers read one pending SQLite claim before either attempts entry. Pause each winner before join. Two paths into one directory admit one action. Copying just the scope and ledger pins before publication admits two simultaneous actions against one charge. A changed descriptor with the same numeric occurrence fails the admission check in both cases.

The deployment must connect the returned read to its protected writer, the manager to the physical build, and all aliases to the retained target. Relating the original envelope to the decoded payload still uses the JSON round trip. A lost manager reply, a delegated build and a crash before the protected join remain outside this result.
:::

:::theorem "managed-nix-disposition" (parent := "worker-control-implementation") (uses := "managed-nix-claim-entry, routed-worker-pre-entry-retry") (lean := "Hydra.Agent.NixExecutionBoundary.PendingRoute, Hydra.Agent.NixExecutionBoundary.retry_before_entry, Hydra.Agent.NixExecutionBoundary.PendingRoute.routed, Hydra.Agent.NixExecutionBoundary.Entered, Hydra.Agent.NixExecutionBoundary.Entered.interrupted, Hydra.Agent.NixExecutionBoundary.JoinRecorded, Hydra.Agent.NixExecutionBoundary.Entered.returned")
A detached executor returning `retryPendingRoute` decoded the handoff, checked its ledger origin at the reopened boundary and returned at the pending observation for that dispatch. Only a routed PostgreSQL ledger can produce this disposition. The invocation has yet to seek local admission.

Once the exclusive decision succeeds, an IO error thrown by the action propagates directly without a join write by the wrapper. If the action returns a value, including a failure value, the wrapper returns it exactly when the subsequent boundary check and version-two record write succeed. The record carries the action’s optional bytes. Protect this namespace from the action itself and account separately for uncertainty during publication.
:::

:::theorem "managed-nix-lifetime" (parent := "worker-control-implementation") (uses := "managed-nix-disposition, managed-nix-child, remote-launch-charges, managed-nix-retirement, worker-settlement-effect, supervised-executor-checked-evidence, remote-executor-retirement") (lean := "Hydra.Agent.NixExecutionBoundary.ManagerReply.authorized, Hydra.Agent.NixExecutionBoundary.descendant_held, Hydra.Agent.NixExecutionBoundary.settle_with_peer")
Pair the manager reply to the helper invocation and its exact child call to the first live transition for that occurrence and binding. In a {bpref "remote-launch-history"}[launch history] from empty inventory, that child has a prior registered issue, a protected grant binding and a checked start consuming its right. The child’s status and stdout agree with the reply, including nonzero status.

At any cut of such a history from a safe ledger, suppose outstanding work or delayed starts in the bound physical inventory keep the occurrence outstanding. Any surviving item then witnesses a held charge and rules out a valid drain at or before this cut. For a local join, require the trusted manager to observe the entire fenced group empty. Cover delegated work and any pending starts outside that group separately.

Now suppose two runs overlap and the worker reports a fresh settlement for the first. Require the worker’s release route to target the reservation ledger. Pair the resulting ledger call with an earlier accepted supervisor callback and a transition removing that hold in the same launch history. Interpret authenticated fence and join calls as a drain covering all routes by the release effect. At that effect, require a surviving item for the second binding and include its occurrence in the outstanding inventory.

The first phase just before release was quiescent. At release its physical inventory is empty. The two runs had distinct held assignments at overlap, and the second still has its own hold and journal entry. No fence can make the first join pass the supervisor’s check for the second binding.
:::

:::proof "managed-nix-lifetime"
Use the paired helper call to locate the guarded start and trace the permission back through the same ledger. Apply the charge invariant to the covered occurrence. A prior drain would force the entire physical inventory empty at the chosen cut.

In `ExecutionBoundary.lean`, the controller dies after a detached executor launches two children. While the delegated child still waits, a replacement starts the same dispatch in another generation. The test observes two exact SQLite holds. After the first executor waits for both children, a fresh worker receives the first supervisor’s accepted join under a fence for the second generation. The fence reference matches, but the binding differs. Confirmation stays active. Settling the first and replaying settlement leave only the second charge. A reopened worker settles it after its own child exits successfully and the executor records the join.

This fixture controls the receipt source and child list. Deployment must authenticate the supervisor, preserve the ledger and execution namespace, trace recovered evidence to the paired callback and cover all consuming descendants.

*Counterexample.* Repeat the interrupted {bpref "managed-nix-child"}[child test] with an executable that exits 19. This time the test adapter returns a failure value and retained bytes immediately. After reopening, the boundary recovers those bytes and issues a join receipt. The surviving descendant still writes its marker afterward. This control omits the manager and demonstrates why the wrapper must receive a truthful whole-action join.
:::

The Nix adapter supplies evidence for {bpref "worker-execution-refinement"}[execution correspondence]. The {bpref "named-start-grant-interval"}[grant interval] ties a Start claim to the dispatch. The {bpref "nix-positive-taskless-recovery"}[positive recovery] and {bpref "nix-joined-failure-record"}[joined failure] rules reconcile taskless observations. The {bpref "nix-taskless-claim-order"}[claim order] requires one protected permission history. The {bpref "managed-nix-decision-fence"}[decision fence] blocks delayed entry while its target stays occupied. The {bpref "managed-nix-claim-entry"}[entry check] connects the ledger observation, exclusive admission and same-work join to the {bpref "managed-nix-service-report"}[manager reply]. The deployment must connect these records to physical execution and preserve quiescence across replacement, including earlier and delegated work.

### CPU arbitration and managed builder routes

The {ref "cpu-arbitration-deployment"}[Linux arbiter] requires exactly two registered managed services. Wrappers lock private registrations and put nonces in unit descriptions. Check invocation, monotonic start and cgroup identity. A demand process suggests holding one follower or clearing. Missing threads, changed incarnation or ambiguous membership invalidate sample history.

One `systemctl` call reads both unit IDs. Reject duplicate or incomplete records. Samples remain successive. A peer can disappear after checking. Elapsed profiles lack the aligned cumulative pause readings for {bpref "paused-accounting"}[duration accounting].

A transient service opens the follower’s freezer control file, rechecks both targets and spends the invocation’s opportunity before attempting pause. On clear, pipe loss or timeout, it requests thaw through the same descriptor to exclude replacements. Clearing the request cannot establish resumption.

:::theorem "watchdog-release-window" (parent := "worker-control-implementation") (uses := "paused-resumption, paused-forecast") (lean := "Hydra.Usage.Pause.Watchdog.Decision, Hydra.Usage.Pause.Watchdog.Accepted, Hydra.Usage.Pause.Watchdog.Accepted.unique, Hydra.Usage.Pause.Watchdog.Accepted.withdrawn, Hydra.Usage.Pause.Watchdog.Limits, Hydra.Usage.Pause.Watchdog.Window, Hydra.Usage.Pause.Watchdog.Window.stop, Hydra.Usage.Pause.Watchdog.Window.limit, Hydra.Usage.Pause.Watchdog.Window.Within, Hydra.Usage.Pause.Watchdog.Window.confirmed, Hydra.Usage.Pause.Watchdog.Window.exposure, Hydra.Usage.Pause.Watchdog.exposure, Hydra.Usage.Pause.Watchdog.Accepted.single, Hydra.Usage.Pause.Watchdog.Accepted.resume, Hydra.Usage.Pause.Watchdog.Accepted.eligible, Hydra.Usage.Pause.Watchdog.blocked_issue")
Fix one preserved registration and a serialized history of decisions under the lease lock. Only the first spend can act. If it aborts before issuing a freeze, no extension of that history can issue one.

For an attempted freeze, supply a complete trace on one monotonic clock through the final restore attempt. Bound the delay from the last check through issue and acknowledgement by `issue`. Let `stop` be the earlier of the original deadline and observable withdrawal. Allow a wakeup delay, an upper bound per restore attempt, a delay between attempts and a bound on failures. The last attempt finishes by

```
max (checked + issue) stop + wake + attempt + failures * (retry + attempt)
```

Assume every physical suspension tick follows a tick in this opportunity’s exposure within a bounded lag. At the displayed limit plus that lag, the occurrence has disappeared or regained eligibility with the hold intact, given the managed session and recovery premises of {bpref "paused-resumption"}[resumption]. With an independently aligned suspension count, the elapsed sample exceeds eligible time by at most the interval from the last check to the limit plus lag.
:::

:::proof "watchdog-release-window"
Find the first marker write in the history. The last check precedes the deadline. At the poll, waiting at most the remaining time gives the later of poll time and `stop` as the wakeup target. Induct over retry completions and apply the single-opportunity bounds. An empty exposure permits no suspension under the response premise.

The {ref "check-cpu-arbitration"}[Linux tests] distinguish request cleanup from physical response. In `subprojects/hydra-cpu-arbitration/test.py`, the clock advances 2.25 seconds inside a freeze write with the controller pipe still open. The age reported for the preceding check is zero. The next poll waits zero and cleanup clears the request. A two-second lease alone cannot bound suspension. Pipe loss can shorten the wait only once observable. The watchdog also retries failed restores with 20 ms sleeps and no fixed retry limit.
:::

:::theorem "watchdog-restore-progress" (parent := "worker-control-implementation") (uses := "watchdog-release-window, paused-resumption") (lean := "Hydra.Usage.Pause.Watchdog.Reply, Hydra.Usage.Pause.Watchdog.Restore, Hydra.Usage.Pause.Watchdog.Due, Hydra.Usage.Pause.Watchdog.Progress, Hydra.Usage.Pause.Watchdog.Progress.finishes, Hydra.Usage.Pause.Watchdog.Progress.resume, Hydra.Usage.Pause.Watchdog.retries_forever")
Start with a possibly incomplete restore trace on the original control object. Use the {bpref "watchdog-release-window"}[same clock and limits]. Cleanup becomes due by the later of the poll and `stop`, immediately on issue failure. Assume independent watchdog scheduling, bounded service for every due attempt and a natural rank initially at most `failures` that decreases on each retry. A clear or disappearance reply arrives by the stated limit.

Assume clear ends all outstanding requests for this occurrence without rearming, each physical suspension has a request within the preceding lag, and disappearance means the bound occurrence has left the live inventory. At the limit plus lag, under the managed session and inventory premises, the occurrence is absent or it is live, unpaused and still charged with no second start in the session. This gives eligibility. CPU scheduling remains external.
:::

:::proof "watchdog-restore-progress"
Induct on the remaining failure budget. Each retry spends one attempt and one delay. Even prompt attempts on the correct object can retry forever without a decreasing rank. On clear, a suspension after the cutoff would require a request at or after the clear. A live occurrence rules out settlement by inventory coverage.

The Linux adapter test injects 130 failed writes and 2.6 seconds of simulated sleeps after replacing the path. The pinned open file alone clears. Reusing its descriptor number for the replacement redirects the clear. A false `ENODEV` reports disappearance with the original request still set. The {ref "check-cpu-arbitration"}[guest at `b053eea2`] observed the charged child answer after thaw and the spent registration survive service replacement. Those observations supply no uniform scheduling, provider or physical response bound.
:::

:::theorem "watchdog-sample-bound" (parent := "worker-control-implementation") (uses := "watchdog-restore-progress, paused-forecast") (lean := "Hydra.Usage.Pause.Watchdog.Progress.eligible, Hydra.Usage.Pause.Watchdog.wrong_pin")
Use the partial restore trace and timing premises of {bpref "watchdog-restore-progress"}[restore progress]. Fix one original freezer object and its execution. No request for this execution precedes the last freshness check. A confirmed clear excludes requests from that instant onward. Disappearance excludes physical suspension of this execution from that instant onward. Each suspended tick requires a preceding or simultaneous request within the response lag.

Supply an accepted elapsed sample on the same clock. Require its counter difference to count exactly the suspended ticks of this execution inside the sample. Then elapsed time exceeds eligible time by at most the {bpref "watchdog-release-window"}[release limit] minus the check time plus the lag. The caller need not supply a completed restore trace.
:::

:::proof "watchdog-sample-bound"
Progress supplies a final reply on the original object. After a clear, every request predates the reply. In the disappearance case, every suspended tick predates the reply, so its witnessing request does too. Apply the single interval bound to those earlier requests. The supervisor must link the grant, object lifetime and sample incarnation. The watchdog cannot establish that link from a descriptor number. A timely clear on a replacement object satisfies progress for the replacement alone.

*Counterexample.* Omit the lower bound on requests. In a three-tick sample let only tick one be requested and suspended. Check and clear at tick two with zero delays and lag. The duration split gives two eligible ticks, but the calculated allowance for suspension is zero.
:::

:::theorem "watchdog-spent-issuer" (parent := "worker-control-implementation") (uses := "watchdog-restore-progress, watchdog-release-window") (lean := "Hydra.Usage.Pause.Watchdog.Target, Hydra.Usage.Pause.Watchdog.Spent, Hydra.Usage.Pause.Watchdog.Spent.accepted, Hydra.Usage.Pause.Watchdog.Spent.append, Hydra.Usage.Pause.Watchdog.Spent.unique, Hydra.Usage.Pause.Watchdog.Spent.changed_descriptor, Hydra.Usage.Pause.Watchdog.outstanding, Hydra.Usage.Pause.Watchdog.Spent.original, Hydra.Usage.Pause.Watchdog.Spent.resume, Hydra.Usage.Pause.Watchdog.lost_watchdog")
Keep a single serialized history for the original registration across arbiter replacement. The first spend fixes its position, exact dispatch, boundary occurrence, recovery epoch, invocation and open control object. Even identical timestamps give no later issuer. Changing the launch descriptor while keeping all other coordinates cannot recover the spend.

Require the protected launcher to associate that grant with the invocation. The Linux unit name encodes the boundary scope, request, generation and assignment. Obtain the operation, claimant and descriptor separately from the protected record. Preserve the wrapper lock and nonce, spent marker, manager invocation, group identity and exclusive open handle through their required lifetimes. A descriptor number can be reused for another open object. Two manager reads cannot rule out a change after the last check.

Attribute physical suspension only to recent requests from permitted issuers. After replacement, a clear need only end the original issuer’s requests. Under the {bpref "watchdog-restore-progress"}[restore, disappearance and inventory premises], at or after the original deadline plus issue, wake, restore, retry and physical response allowances, the occurrence is absent or live and unpaused with the session hold intact. The deadline alone gives no physical bound.
:::

:::proof "watchdog-spent-issuer"
A later spend would need the earlier one to be a skip. Appending replacement decisions preserves every earlier position. Thus the original issuer accounts for every permitted request. Its last freshness check precedes the deadline, and withdrawal can only shorten the wait. Apply restore progress on that same open object.

The Linux adapter test kills a watchdog holding the lease after an acknowledged write to a mock freezer file. The spent registration survives but the request stays set. Even after an independent clear, another watchdog cannot reissue. Rolling back the marker on the same locked registration permits a second issue. This differs from loss of the arbiter while the watchdog remains scheduled. A spent marker cannot substitute for cleanup.
:::

:::theorem "cpu-arbitration-refinement" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, paused-resumption, paused-forecast, watchdog-release-window, watchdog-restore-progress, watchdog-sample-bound, watchdog-spent-issuer") (tags := "open-obligation")
*Open obligation.* Tie registration and cgroup lifetime to a grant across replacement. Preserve one spent marker per invocation and exclusive control of its pinned freezer handle. Establish the {bpref "watchdog-release-window"}[runtime bounds], independent watchdog progress under controller failure and bounded physical thaw or disappearance. Include suspended work in recovery. Align meter intervals before attribution. Even a correct pause can delay peers through a store lock.
:::

:::definition "kubernetes-managed-builder-endpoints" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, exact-worker-launch-selection, controller-worker-dispatch") (lean := "Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.ExecutionBoundary.Boundary.retire")
Each selectorless Kubernetes Service routes native control through an EndpointSlice to one node. The provisioned stock-Nix worker keeps protected state and its build cgroup there. A signed HTTP cache supplies derivation and recursive inputs before admission. Separate services can target different nodes.

Kubernetes identifies the endpoint. The host build cgroup establishes quiescence. Automatic host replacement needs coverage of original execution and outstanding launch rights.
:::

:::definition "routed-worker-pre-entry-retry" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, postgres-routed-launch-authority") (lean := "Hydra.Agent.RecoveryPostgres.Routing.LaunchObservation, Hydra.Agent.RecoveryPostgres.Routing.observeLaunch, Hydra.Agent.RecoveryPostgres.readLaunchableWith, Hydra.Agent.NixExecutionBoundary.ExecutionDisposition")
A still-pending route at observation expiry permits systemd restart of the same unit after backoff. Preserve handoff, grant and occurrence. Once published, check the exact current held unretired claim under the writer gate. The filesystem arbitrates entry against retirement separately.

Retry unreachable published databases or closed gates within the read budget. Exhaustion returns an ordinary error. Missing or malformed routing, cancellation, ineligible claims and post-admission failures give no restart disposition. Lost-unit recovery remains open.
:::

### Recovering the selected output or a failure

:::theorem "managed-nix-floating-selection" (parent := "worker-control-implementation") (uses := "derivation-json-observations") (lean := "Hydra.Agent.NixExecutionBoundary.BuildMode.floating_requires_declaration")
Floating mode requires lookup of the observed derivation by requested basename and a floating output declaration with hash algorithm and method. An unknown path alone is insufficient.
:::

:::definition "managed-nix-result-recovery" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, exact-worker-launch-selection, nix-realization-agent, managed-nix-floating-selection, managed-nix-cold-result-interpretation") (lean := "Hydra.Agent.NixExecutionBoundary.BuildMode.ofDeclaration, Hydra.Agent.NixExecutionBoundary.runBuildCommand, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.NixExecutionBoundary.Result.Payload.interpret, Hydra.Agent.ExecutionBoundary.Boundary.runRetaining, Hydra.Agent.ExecutionBoundary.Boundary.recoverResult, Hydra.Agent.ExecutionAuthority.Worker.observe")
Capture the store’s derivation document before build. For floating outputs enable `ca-derivations` even with unknown path. After cgroup join, check the selected output and commit the transcript in the immutable terminal record. Replacement checks journal occurrence, scope, full grant and work. Replay document and report offline. Missing, stale or malformed transcripts yield no result. Legacy markers can still establish quiescence.

Historical results support guarded completion. Release needs independent quiescence. Current usability and retention require store evidence.
:::

:::theorem "managed-nix-cold-result-interpretation" (parent := "worker-control-implementation") (uses := "cold-worker-result-correspondence, nix-realization-agent") (lean := "Hydra.Agent.NixExecutionBoundary.Result.Payload.check_recovers_bundle, Hydra.Agent.NixExecutionBoundary.Result.observed_nix_result, Hydra.Agent.NativeResult.evidenceOf_exact")
Successful cold interpretation gives an accepted bundle for the retained document and report. The live evidence projection returns its derivation and sole output. Deployment must connect the protected record and resolved selection to the original occurrence.
:::

:::definition "managed-nix-joined-failure" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, managed-nix-result-recovery, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.NixExecutionBoundary.runBuildCommand, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.ExecutionAuthority.ManagedExecution.recoverJoinedFailure, Hydra.Agent.ExecutionAuthority.Worker.reapJoinedFailures, Hydra.Agent.ExecutionAuthority.Worker.withTerminalJoinedFailure, Hydra.Agent.ExecutionAuthority.Worker.reconcileManagedPage, Hydra.Agent.ExecutionAuthority.Worker.settle")
Record a nonzero helper-observed Nix exit with occurrence and work after systemd confirms an empty cgroup. Default retirement and `reapJoinedFailures` leave the generation undecided. Reuse capacity after quiescence confirmation. Retired grants cannot relaunch. Further attempts require policy.

With `ledger.terminalJoinedFailure`, managed `named-sqlite` workers permit bounded `reconcileManagedPage` to propose failure only for a current held assignment of the configured claimant with matching nonzero exit, occurrence and work. All workers must count even infrastructure exits as terminal. IO errors, lost replies, missing or contradictory records and quiescence alone cannot justify failure.

Charge consumed claims through observed decision or supersession and independent quiescence. Revocation or reply loss alone cannot release capacity. SQLite tests inject retained records and interrupt resolution before and after commit. {bpref "controller-worker-trace-refinement"}[Native correspondence] remains open.
:::

:::theorem "managed-worker-terminal-page" (parent := "worker-control-implementation") (uses := "managed-nix-joined-failure, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.ExecutionAuthority.Worker.terminal_page")
A returned settled row matches an inventoried occurrence and the configured claimant. If its dispatch still matches at recheck, the handler observes the matching permission and joined-failure response, proposes guarded failure, obtains a committed or replayed decision and proceeds through retirement. The flag reports whether the final retirement call returned a new release.
:::

:::theorem "nix-joined-failure-record" (parent := "worker-control-implementation") (uses := "managed-worker-terminal-page, managed-local-nix-execution") (lean := "Hydra.Agent.NixExecutionBoundary.joined_failure_of_open, Hydra.Agent.ExecutionAuthority.Worker.FailureReceipt.nix")
An affirmative configured Nix callback requires a canonical failure record with a matching occurrence and a nonzero 32-bit exit code. The adapter resolves the selected work and the failure trace links that resolution to the exact guarded proposal. The conclusion concerns observed record bytes and ordered calls. Actual shutdown requires trustworthy quiescence evidence.
:::

:::theorem "nix-positive-taskless-recovery" (parent := "worker-control-implementation") (uses := "managed-nix-result-recovery, managed-nix-cold-result-interpretation, exact-worker-launch-selection") (lean := "Hydra.Agent.NixExecutionBoundary.occurrence_alias, Hydra.Agent.NixExecutionBoundary.recorded, Hydra.Agent.NixExecutionBoundary.success_of_open, Hydra.Agent.NixExecutionBoundary.taskless_completion")
For a supplied Start and completion that share the full dispatch, journal and execution identity, link the claim and task handoff to the taskless worker’s observed permission, retained success record, named output, artifact capture and exact guarded receipt. The numeric occurrence alone can be reused across distinct claimants, operations or work descriptors. The Nix record check compares the full admitted binding.

The traces expose successful calls and matching identities. Establish chronology, physical launch, journal continuity and trustworthy measurements separately.
:::

:::theorem "nix-taskless-claim-order" (parent := "worker-control-implementation") (uses := "nix-positive-taskless-recovery, worker-shared-start") (lean := "Hydra.Agent.NixExecutionBoundary.ClaimHistory, Hydra.Agent.NixExecutionBoundary.ClaimHistory.Fresh.before, Hydra.Agent.NixExecutionBoundary.ClaimHistory.Fresh.unique, Hydra.Agent.NixExecutionBoundary.reset_reacquires, Hydra.Agent.NixExecutionBoundary.ordered_taskless_completion")
Place the fresh Start claim and the permission read for a taskless positive proposal in one authority history for the exact dispatch. The claim fills an empty row. The read returns the row at its position. Later rows preserve the execution identity and may change quiescence evidence.

The acquisition position is unique and precedes the read. The launcher and recovery adapter agree on the execution identity. Erasing the row permits an earlier read and a later fresh claim with the same identity. The deployment must justify the transaction positions. Handler return order and physical execution require separate evidence.
:::

:::theorem "nix-taskless-replay" (parent := "worker-control-implementation") (uses := "nix-positive-taskless-recovery, evidenced-worker-session, worker-native-completion, worker-completion-history") (lean := "Hydra.Agent.NixExecutionBoundary.replay_iff, Hydra.Agent.NixExecutionBoundary.taskless_replay, Hydra.Agent.NixExecutionBoundary.replay_after_takeover")
Take an evidenced completion whose initial read returns pending. The worker has no local task, recovers through the configured Nix adapter and returns `committed`. Require one authority history explaining the issued dispatch, the installed guard call and a later read. The receipt ties the recovered bundle to the terminal session for the full dispatch. The later read retains exactly those bytes.

Suppose the receipt decodes back to itself. A replacement interpreter using that terminal read for the same key returns `alreadyCommitted` exactly for the original handle and evidence echo, even after loss of the first reply. A fresh proposal can also race with another writer. A successor that commits the old grant’s receipt can produce `alreadyCommitted` for the old handle on a historical read, while a retry through the old guard returns `stale`. Historical replay alone leaves writer attribution open.
:::

# Scaling a pool of named workers
%%%
tag := "pool-scaling-adapters"
%%%

:::group "warm-pool-implementation"
Worker pool scaling
:::

Scheduling assigns work to stable worker identities, including workers with no Pod. Scaling follows grants. Optional pressure rules can start a standby before assignment.

:::definition "warm-pool-controller" (parent := "warm-pool-implementation") (uses := "headless-named-realization-consumer") (lean := "Hydra.Controller.WarmPool.Worker, Hydra.Controller.WarmPool.Demand, Hydra.Controller.WarmPool.Ledger, Hydra.Controller.WarmPool.View, Hydra.Controller.WarmPool.Provider, Hydra.Controller.WarmPool.Idle, Hydra.Controller.WarmPool.Action, Hydra.Controller.WarmPool.reconcile")
Serialize turns per fixed worker. Request one replica for baseline workers and all charged assignments, including obsolete holds. Others may contract after idle grace. A grant while closed creates demand next turn. Scaling never settles work. The ledger names the admitted instance per claimant. The provider reports readiness separately.
:::

:::theorem "warm-pool-turns" (parent := "warm-pool-implementation") (uses := "warm-pool-controller") (lean := "Hydra.Controller.WarmPool.running, Hydra.Controller.WarmPool.scaledDown, Hydra.Controller.WarmPool.activated, Hydra.Controller.WarmPool.lostDown")
Contraction reads charges and replica version, closes at that grant count and conditionally requests zero. With matching idle history, losing the reply to a one-to-zero change returns an error without reopening. The write can still commit.

`running` means one desired replica serving the gate’s exact instance. Activation conditionally requests one even when already desired. A later read must show a changed version and one desired replica. Reopen for its exact ready instance. Readiness can change. Commit reasoning adds one writer per identity, single-use versions, fresh reads after writes and stable gates across restarts.
:::

:::theorem "warm-pool-idle" (parent := "warm-pool-implementation") (uses := "warm-pool-turns") (lean := "Hydra.Controller.WarmPool.Carries, Hydra.Controller.WarmPool.Origin, Hydra.Controller.WarmPool.Carries.origin, Hydra.Controller.WarmPool.grace, Hydra.Controller.WarmPool.uninterrupted, Hydra.Controller.WarmPool.continuous, Hydra.Controller.WarmPool.missedBurst")
Start empty and carry successful turns forward. Contraction requires a nonbaseline worker, an uncharged observation followed by a clock sample, full elapsed grace and atomic close at that cumulative grant count. Positive grace excludes reusing samples across count changes, worker changes or clock regression.

Two idle reads can hide a grant and release. Equal counts in an append-only distinct assignment history exclude intervening grants. Persistent settlement of all initial assignments then excludes intervening charges. Require ordered authoritative reads and close, an advancing monotonic clock and exact accounting. Reset on error, restart or authority change. Zero desired replicas give no termination deadline.
:::

:::definition "warm-worker-launch-gate" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, named-direct-authority, named-worker-claim-source") (lean := "Hydra.Controller.WarmPool.SQLite.openLedger, Hydra.Agent.Recovery.openDirectNamedSQLite, Hydra.Agent.Recovery.DirectJournal.claimAt")
SQLite closes transactionally at the claimant’s supplied cumulative grant count with no holds. Superseded, terminal and zero-unit grants can retain holds. Later grants can queue. Closed gates store SQL null, open gates exact instance bytes. Enrollment preserves bindings.

Warm authorities require claims bound to an instance. Atomically check instance, active scope and exact charged assignment at insertion. Ordinary journals cannot bypass enrollment. Switching A to B blocks even delayed A claims while preserving earlier permissions. B can consume unused authorization for the original assignment.

To fence orphaned reopen commands, read the retained counter then transactionally compare and advance it with selected claimant ownership. Stale enrollment fails. Lost replies may hide committed replacement. Each gate read, close and reopen checks current enrollment transactionally. Holds, gates and unrelated owners survive. The SQLite predicates live in `HydraWorkerRecoverySQLite.Recovery.WarmSQLite`.

Explicitly requiring assigned holds enables the claimant and hold partial index. Count released assignments too, or a grant and release between idle reads disappears.
:::

:::definition "postgres-warm-pool-ledger" (parent := "warm-pool-implementation") (uses := "warm-pool-idle, postgres-named-capacity-ledger") (lean := "Hydra.Controller.WarmPool.Postgres.Config, Hydra.Controller.WarmPool.Postgres.provision, Hydra.Controller.WarmPool.Postgres.openLedger, Hydra.Controller.WarmPool.Postgres.observeRoute")
This adapter supplies the scaler’s ledger on one protected ordinary PostgreSQL pool. Provision a fixed roster with no holds and closed gates. Retain the native pool UUID, canonical limits, deployment scope and an independently provisioned worker history. Each new scaler compares and advances the epoch while preserving admitted instances. Serialize turns within an epoch.

A delayed activation can undo a later close if both use the same epoch. The ordinary and managed PostgreSQL ledgers serialize ledger calls until each gate update count is checked. A failed gate transaction or a missing or malformed update count disables that ledger for every claimant. A confirmed zero count leaves it usable, as does an observation failure. Stop the old turns and enroll a replacement before resuming. A delayed transaction that takes the pool lock after replacement fails the epoch check. This guard covers ledger calls only. Provider operations and companion intake commands need their own ordering.

Grant, release and gate decisions lock the same pool row. Under `READ COMMITTED` the next statement sees grants committed while the scaler waited. Close requires the observed cumulative count of successful assignments and no remaining hold, including superseded and zero-unit assignments.

At `2139380d`, `WarmLedgerPostgres.lean` passed on PostgreSQL 17.12 and 18.7 across immediate restart. A close blocked behind an uncommitted grant refused closure after commit. A complete grant and release between observations also defeated the earlier close. Replacement preserved the fresh worker identity and rejected a delayed enrollment and stale gate writes.

The worker protocol uses 32 bytes of history alongside the 16-byte native database UUID. Keep the worker history unique across independent authorities. `observeRoute` checks the submitted history, scope and claimant against the configured listener and retained fleet. It reports the admitted instance at that read or no instance for a closed gate. Older fleets without a worker history require offline migration. The adapter refuses to assign one on restart.

The two-database fixture crosses histories while keeping the scope, limits and roster unchanged. A read waiting behind gate closure must return no instance. The read supplies neither caller authentication nor launch permission.

The scaler alone cannot authorize launch or safe contraction. Every launch writer must atomically check the admitted instance, scope and exact held dispatch when consuming permission. Outstanding permissions and executing attempts must stay charged through retirement and drain. Contraction also requires ordered, versioned replica writes. Worker enforcement and promotion across writers remain open.
:::

:::theorem "warm-managed-admission" (parent := "warm-pool-implementation") (uses := "warm-pool-idle") (lean := "Hydra.Agent.Recovery.Admission, Hydra.Agent.Recovery.Admission.decideClaim, Hydra.Agent.Recovery.Admission.acquired_iff, Hydra.Agent.Recovery.maySettle, Hydra.Agent.Recovery.consumed_settlement, Hydra.Agent.Recovery.RetainedManagedClaim, Hydra.Agent.Recovery.mayRebind, Hydra.Agent.Recovery.rebind_foreign_closure, Hydra.Agent.Recovery.rebind_of_closure")
Classify one exact dispatch. Only a fresh insertion receipt naming the caller’s instance yields permission. A retry or a later read cannot supply this receipt. For a consumed permission, settlement requires retirement and authenticated drain evidence for its original execution occurrence. Changing the admitted instance requires matching closure for every retained occurrence of a different instance. An occurrence of the same instance cannot lend closure evidence to another. Reasserting the current gate preserves admission. The adapter must establish the origin of every receipt.
:::

:::definition "postgres-warm-managed-launch" (parent := "warm-pool-implementation") (uses := "warm-managed-admission, postgres-warm-pool-ledger, postgres-managed-named-launch") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.provision, Hydra.Controller.WarmPool.Postgres.Managed.openLedger, Hydra.Controller.WarmPool.Postgres.Managed.reopen, Hydra.Controller.WarmPool.Postgres.Managed.Pool, Hydra.Controller.WarmPool.Postgres.Managed.Pool.claimAt, Hydra.Controller.WarmPool.Postgres.Managed.Pool.readInstance, Hydra.Controller.WarmPool.Postgres.Managed.Pool.admission, Hydra.Controller.WarmPool.Postgres.Managed.Pool.readLaunchableAt, Hydra.Agent.NamedAuthority.ManagedAdmission")
Provision a fresh, dedicated PostgreSQL named pool with closed gates and managed settlement. Existing ordinary and generic managed pools keep their modes. The warm schema omits the generic claim function. On one protected writer, each transaction locks the pool and checks the retained fleet. A claim also locks the request generation and slot. A fresh statement inserts the admitted instance and execution identity only for the exact held pending winner. The insertion returns the instance. Gate change uses the same pool lock and waits for each retained claim of a different instance to record exact retirement and quiescence. A gate may reopen after closure while the charge still awaits settlement.

The worker-facing port joins the route, admitted instance and original dispatch to an execution occurrence. An entry read verifies that the current admitted instance originally consumed this permission. The exact pending winner must still hold its charge and remain unretired. A positive read carries equality to the supplied execution occurrence. An original instance remains visible in historical inventory after replacement even when the entry read returns no occurrence. A positive entry read still requires the executor’s local guard.

In `WarmLedgerPostgres.lean` on PostgreSQL 17.12 and 18.7, replacement committed ahead of a blocked old claim, which came back refused. In reverse order the original claim committed and lost its reply. The waiting rebind failed, same-instance activation succeeded, and the old claim stayed charged. Restart retained the original instance and occurrence even behind a simulated older gate change. The worker filesystem gate supplied exact prevention and subsequently rejected the delayed action. A second case refused rebind during an active local action and rejected closure evidence for another occurrence under the same instance. The joined record permitted rebind before release. The entry fixture checks crossed route, instance, generation, assignment, descriptor and occurrence. It observes a fresh claim and preserves the historical instance after cancellation. A read blocked behind the retirement transaction sees no launchable occurrence after commit. The ordinary fixture still reopens an occupied claimant.

Trust the schema and give database access to the authority or trusted supervisor. Authenticate the worker, route and globally unique execution occurrence. The supervisor must validate irrevocable closure and whole-attempt drain for the original instance before recording evidence. The SQL comparisons and trigger require correspondence with the receipt rules. Physical entry still needs independent arbitration against replacement and drain.
:::

:::definition "postgres-warm-scaler" (parent := "warm-pool-implementation") (uses := "postgres-warm-managed-launch, postgres-warm-pool-ledger, warm-pool-fleet-turn") (lean := "Hydra.Controller.WarmPool.Scaler, Hydra.Controller.WarmPool.Storage, Hydra.Controller.WarmPool.Postgres.Managed.storage, Hydra.Controller.WarmPool.Postgres.Managed.inspect, Hydra.Controller.WarmPool.Postgres.Managed.openLedger, Hydra.Controller.WarmPool.Prepared.run, Hydra.Controller.WarmPool.Prepared.inspect")
A plain managed scaler must never displace the intake owner. Its PostgreSQL acquisition checks the retained pool, roster and absence of controlled intake and lease tables under the pool lock before advancing the epoch. A separate read-only statement checks those bindings and reads each claimant’s epoch, admitted instance, successful grant count and held demand in configuration order at one snapshot.

A transient provider error discards idle evidence and the continuous lane retries. An uncertain PostgreSQL gate write disables the shared handle. The lane reports the failure and exits, and the supervisor cancels and joins the remaining lanes. A local usability check cannot establish current ownership. A replacement must explicitly enroll again. `WarmLedgerPostgres.lean` exercises a lost reply after commit, compares the retained gate before replacement and checks that neither a controlled nor a leased fleet loses its epoch to a plain scaler.
:::

:::definition "postgres-warm-scaler-command" (parent := "warm-pool-implementation") (uses := "postgres-warm-scaler, warm-pool-deployment-install, kubernetes-warm-worker-scaling") (lean := "Hydra.Controller.WarmPool.runPrepared, Hydra.Controller.WarmPool.inspectPrepared, Hydra.Controller.WarmPool.Kubernetes.takeover")
Run `nix run .#hydra-managed-warm-scaler-postgres -- CONFIG --inspect` to read the configured fleet and its Deployments without acquiring an epoch. The PostgreSQL snapshot and later provider reads can differ. Use `--once` on an ordinary fleet for one mutating sweep or omit both flags for continuous reconciliation. Keep the same `postgres` service and absolute `serviceFile`, native `history`, `wireHistory`, `scope`, `pool` and `resourceLimits` as the plain managed installation. Supply `intervalMs`, `graceMs`, optional `parallelism` and `pressure`, a `kubernetes` object with absolute client and kubeconfig paths and namespace, and `workers` with distinct claimant, Deployment name and UID plus a baseline flag. Use absolute paths for kubeconfig credential helpers as well.

Stop earlier writers and automatic retries before migration. Each mutating invocation can acquire at most one epoch and installs it on the complete pinned roster before releasing any lane. A lost installation reply or partial rollout ends the invocation. Preserve installed labels, investigate the failure and restart against both retained histories. Keep automatic retries disabled on the ordinary fleet. The database check for a writable server does not establish latest ancestry. Exclude rollback, split brain and other scale writers independently. Delayed Pod effects and physical drain remain separate obligations.

`ManagedWarmScaler.py` uses the managed refresh fixture’s held assignment and a simulated Kubernetes client. It rejects a controlled installation, loses an ownership reply after applying the metadata update and checks that a fresh invocation advances the label and epoch and requests one replica from zero while preserving the charge and admitted worker.

A local PostgreSQL 17.12 continuity check kept the same interpreted scaler process across physical standby promotion with a simulated Kubernetes client. It resumed polling after promotion. While the primary was stopped, the scaler required a writable session and skipped the read-only standby. The epoch, gate version, admitted worker and charge stayed fixed, and grant replay recovered the same receipt.

The separate `kubernetes-warm-postgres-scaler` VM fixture exercises a planned promotion during steady observation. It requires replay through the primary’s recorded WAL position, blocks restart of the stopped writer and checks the same scaler invocation, epoch, Deployment owner, Pod UID, admitted gate version, charged assignment and directory revision after promotion. It then rejects an older scaler, retires unused work and tests route refresh through the original Service after Pod replacement. The previous UID must fail both refresh and launch claim. The Pod answers only the route challenge. This fixture does not exercise a build, automatic writer selection under partition or recovery from an uncertain gate mutation. The integrated VM run remains pending.
:::

:::definition "postgres-warm-scaler-election" (parent := "warm-pool-implementation") (uses := "postgres-warm-scaler, warm-pool-deployment-install") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Election.provision, Hydra.Controller.WarmPool.Postgres.Managed.Election.acquire, Hydra.Controller.WarmPool.Scaler.completed, Hydra.Controller.WarmPool.Prepared.run")
On a fresh election fleet the protected writer retains the epoch and a progress counter. A candidate samples both, waits locally and can advance both together only if neither has changed under the fleet lock. This blocks two candidates from winning the same comparison and rejects the ordinary epoch-only update. A lost acquisition reply supplies no handle. The new owner must install the complete pinned Deployment roster before reconciling. Requests already sent to a Deployment can still commit until that Deployment accepts the new owner.

Set `scalerElection` and `reserveWhileCold` to true in the fresh setup input. Supply `electionQuietMs` in each scaler configuration and use continuous mode. The value must exceed `intervalMs`. Choose it to cover healthy startup, all provider acknowledgments and a full round of turns. A waiting replica logs `standby` when it sees progress and waits from a fresh observation. A failed acquisition, incomplete takeover or disabled handle ends the process. A supervisor may restart the elected command with the same protected service, history pins and Deployment identities. Each restart waits again. An ordinary acquisition cannot take over this profile. `--once` rejects the election option and `--inspect` leaves the counters and labels alone.

Each claimant must complete a successful reconciliation in the current epoch before the counter advances again. Repeated success for one claimant, inspection and pressure sampling cannot substitute for another claimant’s turn. A lost progress reply disables that handle. Discard the old lanes, observe afresh and wait again before another attempt. The interval detects silence, which includes slow or failing workers. Eventual stable ownership needs a protected writer without rollback and a quiet interval longer than healthy installation and full roster progress. A completed round need not have launched work.

`ManagedWarmScalerTakeover.lean` and `ManagedWarmScalerTakeover.py` exercise the adapter with two independent processes, PostgreSQL and a simulated Kubernetes API. The waiting process must preserve the exact unlaunched grant and admitted actor when the active process dies. An empty replacement can wait in turn. The fixture uses the installed setup command on a separate single-worker fleet and runs the installed scaler against the two-worker fixture.

The optional `managedWarmScaler` release gives contenders the same immutable roster, protected PostgreSQL service and namespace authority on separate hosts. The elected phase of `kubernetes-managed-warm-scaler` provisions a second fleet. It deletes the active scaler Pod with its node cordoned and requires the original standby to advance both Deployment owners while retaining the worker Pod, gate version and unlaunched charge. When the node becomes available the waiting replacement must see progress without taking another epoch. The integrated K3s run remains pending. The phase leaves the database server and worker Pods running. It does not establish node loss recovery, writer promotion or completion of a build.
:::

:::definition "postgres-warm-supervisor" (parent := "warm-pool-implementation") (uses := "postgres-warm-managed-launch, managed-admission-rpc, managed-warm-detached-entry") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool, Hydra.Controller.WarmPool.Postgres.Managed.reopenScoped, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.admission, Hydra.Controller.WarmPool.Postgres.Managed.Supervisor, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.openWorker, Hydra.Agent.ExecutionAuthority.openManagedWorkerAt")
One opened PostgreSQL pool supplies the indexed admission port, managed worker and completion read. The worker and journal carry the wire history and recheck the native history through the same provider. Start calls the admission port with the supervisor's instance and exact occurrence. Reads can recover the original claim. Retirement and settlement use the original dispatch and protected closure evidence.

Keep one protected execution boundary per claimant and authenticate a distinct instance for each supervisor lifetime. A maintenance transaction locks the pool and then locks the matching admitted instance row. Gate change locks the pool before updating that row. Retirement, quiescence, resolution and release require the supervisor to be current. Historical reads remain available. A mixed-claimant page fails before retirement.

`WarmLedgerPostgres.lean` checks fresh Start and replay, completion readback, and release after the file-backed join. An obsolete supervisor can still read the receipt. The replacement settles the original joined claim. When gate change precedes retirement, the fresh dispatch stays unrecorded and charged. When retirement precedes gate change, the retired-unused receipt survives with its charge. Under `REPEATABLE READ`, locking the superseded instance row fails with a concurrent-update error and the dispatch stays unrecorded and charged. A mixed page leaves the foreign claim held. The fixture supplies the action. See the {bpref "managed-warm-worker-service"}[worker service] for the installed composition.
:::

:::theorem "managed-warm-input-staging" (parent := "warm-pool-implementation") (uses := "worker-prelaunch-check, named-staged-start, managed-warm-detached-entry") (lean := "Hydra.Protocol.NamedAuthority.managed_staged_start, Hydra.Protocol.NamedAuthority.staging_failed")
Suppose a worker with a managed journal and execution boundary installs the basic named launch check with `checkLaunches`. Its dispatch resolves to a provisioned profile using an advertised cache. A fresh Start requires an exact pending entry and a current dispatch. Between that observation and the locked recheck, the worker obtains a receipt for the selected derivation and verifies the local derivation, named output and supported system. Only then can it claim the occurrence and post the action. A failed transfer ends this Start before the claim.

The fixed local origin doubles as the execution store. The receiving observation covers the advertised closure under a coherent interpretation. Bind the configured cache and trusted keys to the publisher, maintain the same physical store and protect inputs through execution. Neither the receipt nor the hold prevents Nix garbage collection. An unsuccessful copy may leave paths behind.
:::

:::proof "managed-warm-input-staging"
Unpack the installed launch check. Apply the managed claim and handoff laws, then recover staging and local inspection from the check on that very dispatch. For a transfer error, follow the error through preparation to the pending Start.

In `DerivationReplica.lean`, a managed SQLite grant stays held and unclaimed when the root advertisement disappears despite valid local inputs. Restoring the advertisement allows one stock Nix build while the source archives remain offline. A duplicate Start returns the existing action even after the advertisement disappears again.

In `WorkerLocality.py`, the same transfer policy fetches all three signed archive bodies once on a cold receiver and none on a warm receiver. Each check uses a fresh Nix metadata cache. Missing advertisement and altered local contents both block preparation. The regular managed policy still checks the source archives on each run.
:::

:::theorem "managed-warm-input-retention" (parent := "warm-pool-implementation") (uses := "managed-warm-input-staging, retention-derivation-input") (lean := "Hydra.Agent.LaunchScope.Preparation.InputRetention.preflight, Hydra.Agent.LaunchScope.Preparation.InputRetention.managed, Hydra.Agent.LaunchScope.Preparation.InputRetention.quiesce, Hydra.Protocol.NamedAuthority.retained_start, Hydra.Protocol.NamedAuthority.retained_staging_failed, Hydra.Protocol.NamedAuthority.retained_quiet, Hydra.Protocol.NamedAuthority.cleanup_failed")
For an advertised local profile, the managed supervisor inserts a retention check between staging and launch preparation. A fresh Start has rooted the receiving receipt before it rechecks the dispatch and claims the same execution occurrence. The attachment names the authority history and scope, physical boundary, occurrence and full dispatch. Keep the registry, local store, execution directory and profile policy stable across supervisor replacement.

If staging fails after the supervisor probes the exact dispatch, Start returns that transfer error at its resulting state, before this call opens the input registry or attempts the claim. The resulting store can contain inputs copied before the error.

Automatic cleanup for that profile succeeds only after the underlying boundary attests quiescence of the original occurrence and the registry acknowledges the attached release. The boundary must establish permanent prevention or a whole-attempt join. A cleanup error preserves the quiescence evidence for capacity settlement. Cleanup tries the registry lock once. A busy lock, missing binding and mismatched attachment give distinct diagnostics. Diagnostic output is best effort. Filesystem or logging IO can still delay confirmation. Store survival between observations requires faithful Nix collection and protection against independent removal of the roots or their contents.
:::

:::proof "managed-warm-input-retention"
Unpack the installed check in the managed handoff. Follow the receiving receipt into the registry and the occurrence into the claim. A staging error short-circuits the retaining check and the guarded Start at the same failure. On quiescence, inspect the original boundary response, lock attempt, attachment check and cleanup status separately.

In `DerivationReplica.lean`, collection removes the unprotected copy. The worker keeps its own inputs through collection before the claim and runs the build once. A live admission cannot retire the root. After join, a crossed history and a missing binding both fail cleanup. The worker settles while a competing caller holds the registry lock and the root remains. Repeating cleanup after unlock retires the root and preserves the original evidence. A final collection removes the derivation.
:::

:::theorem "managed-warm-input-retry" (parent := "warm-pool-implementation") (uses := "managed-warm-input-retention, postgres-warm-supervisor") (lean := "Hydra.Store.Retention.Registry.tryReadSingleAttachment, Hydra.Agent.LaunchScope.Preparation.InputRetention.retry, Hydra.Agent.LaunchScope.Preparation.InputRetention.finished, Hydra.Protocol.NamedAuthority.InputClosed, Hydra.Protocol.NamedAuthority.input_finished, Hydra.Protocol.NamedAuthority.retry_closed")
A successful cleanup retry for one request, generation and assignment checks the native journal identity and uses the same encoded dispatch and occurrence at the registry read and release. The exact launch permission was permanently unused or retired after a claim. In the latter case the same occurrence already has recorded evidence of a whole-action join or permanent prevention.

The writer must preserve the original grants, exclude later claims after retirement and accept physical evidence only from the trusted execution boundary. The reads and release are separate. Their safety relies on these permanent dispositions and on never reassigning a protected registry key.
:::

:::proof "managed-warm-input-retry"
Follow the attachment read through dispatch reconstruction and comparison. Split on the journal answer. A retired claim additionally requires the managed read to match the execution identity and one of the boundary’s two evidence codes. The final release rechecks the attachment under the registry lock.

In `DerivationReplica.lean`, a retry between preparation and claim leaves the later Start possible. A live claim still blocks cleanup after retirement until the worker records quiescence. After settlement, the retry can retire a root left by contention. For a second, abandoned preparation, the existing unused tombstone permits cleanup, the late claim fails and the capacity hold remains.
:::

:::definition "managed-warm-worker-service" (parent := "warm-pool-implementation") (uses := "postgres-warm-supervisor, managed-warm-detached-entry, managed-warm-input-retry, named-native-evidenced-result, worker-terminal-readback-projection, worker-route-check") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.reopenScoped, Hydra.Agent.NixExecutionBoundary.Admitted.openExecution, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.openWorker, Hydra.Agent.ExecutionAuthority.Worker.withLaunchCheck, Hydra.Agent.Grpc.registerEvidenced, Hydra.Agent.Grpc.RouteCheck.register, Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc.register")
For the {bpref "managed-warm-local-build"}[scoped local build], use its separate Linux package. For systemd, run `nix run .#hydra-managed-warm-worker-postgres -- CONFIG` under a trusted supervisor that sets `HYDRA_WORKER_INSTANCE` once for the process. Configure the fixed libpq service in `postgres`, the native `history`, `wireHistory`, `scope`, `pool`, `resourceLimits`, `claimants` and this listener's `claimant`. Set a numeric `host` and `port`, the original execution `directory` initialized by `hydra-managed-warm-executor --init-managed-nix`, and `launchScopes` giving each local profile's `key` and supported `systems`. By default, stage derivations in that local store before submitting their dispatches.

To let a profile stage its own inputs, add a top-level field such as `"advertisedDerivationCaches": {"ci": "https://cache.example.org"}`. Each key must name a launch scope. The worker accepts HTTP, HTTPS or absolute file cache URLs without store options or fragments. Supervisors predating advertised caches reject this field. Upgrade every supervisor before relying on root retention, since the first version of advertised staging accepted this field without rooting inputs. Profiles omitted from the map still require local inputs. The worker uses {bpref "managed-warm-input-retention"}[advertised transfer and local retention] inside fresh Start with both store selectors fixed to `local` and the namespace fixed to `/nix/store`. The dispatch cannot choose a cache. An unavailable advertisement can block a fresh launch even on a warm host. A failed preparation leaves the scheduler responsible for the held grant. Container images with unsigned preloaded store paths fail closed by default under `require-sigs = true`; set `"importAdvertisedSignatures": true` alongside `advertisedDerivationCaches` to opt into `Hydra.Store.DerivationReplica.importPreloadedSignatures` before input preparation.

Protect the `inputs` registry under the execution directory. Keep the original wire history bound to its native writer. Reusing the wire identity on another writer can make an unrelated history appear authoritative. A failed cleanup or abandoned preparation may leave roots outside the supervisor’s unsettled inventory.

On that worker host, use `hydra-managed-warm-worker-postgres CONFIG --retry-inputs PROFILE REQUEST GENERATION ASSIGNMENT` for {bpref "managed-warm-input-retry"}[one exact retry]. Use the original advertised profile and decimal coordinates from the grant. This checks the existing ledger pin, attachment and selected derivation. It can run alongside the supervisor without claiming work, fencing a launch or settling capacity. Retry after contention or an uncertain response with the same arguments. Missing history, a live permission or unconfirmed physical work gives no authority to remove roots. Treat unresolved preparations as retained until the writer records a permanent disposition.

The service reopens the scoped PostgreSQL pool and attaches the execution directory to its route. It opens the worker for the supervised instance and installs the input check before fresh launch. The listener serves Control, RouteCheck and detached admission readback from that same route. RouteCheck confirms the route even before the gate admits this instance. Fresh Start consumes the instance-bound claim in-process. The cohosted admission method returns `refused` for Claim and delegates readback to the same provider. The separate `hydra-managed-admission-postgres` executable exposes both admission operations. The separately packaged `hydra-managed-warm-executor` enters the original local boundary and reads the same admission listener. The Control callback retains named completion evidence.

Keep the execution directory and its lock file in the original protected filesystem. The process holds the lock while serving and reconciling. Stop the old supervisor before admitting its replacement to preserve physical ownership of the execution boundary. The local lock excludes a second supervisor sharing its file. Writer promotion and migration of execution state to another host remain open.

At `ed4eb498`, the Linux package built and the `managed-warm-worker-service` check passed. The check runs `lean-tests/gateways/ManagedWarmWorkerService.lean` against the compiled worker and detached executable using native gRPC and PostgreSQL 17.12. The service manager and Nix provider are simulated. It checks stale Start and external Claim refusal, a second supervisor's lock refusal, one admitted build, the hold during execution, an evidenced completion and release after the exact join. After stopping the first process, it replaces the admitted instance and reads the original receipt without Bind or Start.

At `1265ae34`, `managed-warm-worker-stock` passed in one x86-64 NixOS guest with the packaged worker, systemd, stock Nix 2.35.6 and PostgreSQL 17.12. The sandboxed builder waited in the exact build cgroup while both transient units were active and PostgreSQL retained the original capacity charge. The test observed the local join before completion and checked the same join after release. It matched the retained receipt to stock Nix’s NAR metadata and checked the realized output bytes. After the first supervisor stopped and a new systemd instance was admitted on the same host, cold Complete returned `alreadyCommitted`. The ledger receipt bytes and the journals of both transient units were unchanged.
:::

:::definition "managed-warm-local-build" (parent := "warm-pool-implementation") (uses := "managed-warm-worker-service, managed-warm-named-executor") (lean := "Hydra.Agent.NixExecutionBoundary.ProcessManager, Hydra.Agent.NixExecutionBoundary.ExecutionConfig.joinBuild")
Run `nix run .#hydra-managed-warm-worker-postgres-local -- CONFIG` on Linux with the same configuration and protected PostgreSQL route as the default systemd package. Keep one trusted supervisor and one authoritative, private execution directory on persistent storage with stable locks and atomic hard links. Set a fresh `HYDRA_WORKER_INSTANCE` for each supervisor, including restarts within a Pod.

*Before admission.* Test a sandboxed realization in the deployment’s dedicated writable `/nix/store` with isolated `nixbld` users. Protect the executables and Nix configuration. The pinned build disables remote builders, substitution, plugins and hooks. Exclude all delegation outside the process tree, including daemon sockets and external services. The direct Helm worker uses the host daemon and cannot provide this join. The manager adds no network, mount or cgroup isolation.

Wait for RouteCheck before registration or opening the gate. Before serving, the worker probes Linux subreaping, no-new-privileges, anonymous report storage, descriptor closure, fork and wait. Failure or an incompatible manager reply blocks startup. This probe cannot verify isolation or exclude delegation.

*Execution.* The executor starts without inheriting the supervisor’s environment. The historical `systemdRun` field carries the local manager path. A distinct command makes older executors reject the handoff. The executor rechecks the original instance-bound grant, enters the filesystem gate once and retains the checked result. The manager releases the helper’s buffered report only after the helper succeeds and the subreaper has waited for all descendants. The report carries Nix’s separate exit status.

*Recovery.* Preserve the original boundary for reconciliation. Losing the manager or executor after admission can leave capacity charged indefinitely. Process exit, Pod deletion and an idle replacement cannot retire unjoined work. Only checked terminal records support replay. There is no durable reattachment, freezer, cgroup telemetry or guarantee that work survives supervisor replacement.

The native test covers a detached grandchild that closes both pipes, helper failure and manager loss. The PostgreSQL fixture simulates store commands. The systemd entry theorem does not establish scoped containment. The {ref "check-scoped-warm-executor"}[scoped worker guest] passed. A stock Nix build in a container remains pending.
:::

:::definition "managed-warm-pod-worker" (parent := "warm-pool-implementation") (uses := "managed-warm-local-build, postgres-warm-supervisor, managed-warm-directory-refresh, managed-warm-automatic-advertisement, kubernetes-activation-readiness, named-replacement-bind") (lean := "Hydra.Agent.WorkerInstance.parse, Hydra.Agent.ExecutionBoundary.Boundary.openNew, Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.openWorker, Hydra.Agent.NixExecutionBoundary.Admitted.openExecution, Hydra.Agent.NixExecutionBoundary.Admitted.execute")
The {ref "postgres-managed-pod-deployment"}[Pod launcher] takes the original protected worker configuration and its Pod identity from the deployment. The scaler reads the UID from the eligible Pod and admits that same instance for the claimant. A successful directory refresh records the admitted instance and fixed Service address. The worker registers the instance-aware RouteCheck handler. Operator refresh checks the pinned history, scope and claimant. Automatic advertisement also challenges the listener for the admitted UID. The PostgreSQL claim compares the instance again when consuming the held permission.

The launcher creates a fresh execution boundary in the Pod lifetime. A second supervisor using the same UID and configured parent cannot start, including after a partial initialization. A replacement supervisor needs a new Pod. The detached executor reads the original instance-bound claim before entering its local gate. Successful settlement requires durable evidence from the whole local execution. On abrupt loss, an outstanding claim may remain charged.

Use the existing {bpref "named-replacement-bind"}[role-local exchange] for fresh permission or replay under the replacement. A retained completion can be observed again without a fresh claim. Continued availability of the artifact follows from a separate {bpref "named-delivery-deployment-refinement"}[delivery contract].

At `5b06cbece`, `nix build -L .#hydraJobs.nixosTests.kubernetes-warm-postgres-execution.x86_64-linux` passed in a K3s guest against PostgreSQL 17.12. A protected fixture grant woke a Pod with a prepositioned derivation and a private store. The sandboxed stock Nix build held its charge until the scoped manager joined. The exact completion settled once and the Deployment returned to zero. The replacement rejected the old UID at the launch authority and replayed the same receipt with an empty output store. That run used guarded operator refresh, one writer and a privileged Pod in the guest.

The current execution fixture runs automatic advertisement twice per Pod. It requires one directory change followed by an unchanged revision. After replacement, the client must obtain confirmation for the new UID and none for the obsolete UID at the same endpoint. The ledger must refuse the obsolete UID’s claim explicitly. The earlier guest run leaves this stronger registration check open.
:::

:::definition "managed-warm-held-visitor" (parent := "warm-pool-implementation") (uses := "managed-warm-worker-service, postgres-held-page") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.admitted, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.validateInventoryBatch, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.runOnce")
To visit existing grants, run `hydra-scheduler-postgres visit-managed-warm CONFIG --once`. Supply the same PostgreSQL and fleet fields, a staged local `profile`, a `route` with `claimant`, IPv4 or DNS `host` and `port`, and `realizationBatch` from 1 to 1023 covering all held realizations. The visitor reads one extra row to detect overflow. The managed host and standalone visitor check this bound before contacting the supervisor or database. A {bpref "managed-warm-scheduler-command"}[cursor page] can use all 1024 rows. The visitor needs the existing PostgreSQL executor directory on that writer. Before each worker command it checks the active directory address and admitted instance, then the exact pending winner and charge. The worker decides Start and release. The counts cover only the observed holds. Counting a completion requires the exact named receipt. A later visit skips released rows even if a completion reply was lost. Admission and retirement of unused superseded grants remain separate.

Keep the configured host and port in the directory, including when a Service such as `hydra-worker-a` changes addresses. Each physical worker call resolves the configured host anew. A DNS answer establishes neither the admitted actor nor the grant. The existing history, route and dispatch checks still apply. `ManagedWarmRefresh.lean` checks Service name syntax behind a closed gate and exercises the actor checks on loopback.

At `7fc8ba08` on x86-64 Linux, `hydra-scheduler-unwrapped` built independently. The `managed-warm-worker-service` check ran the packaged PostgreSQL scheduler’s `visit-managed-warm` command on an existing grant with PostgreSQL 17.12 and simulated Nix and service manager commands. It observed one active build, its named evidence and release, then replayed the receipt after worker replacement.
:::

:::theorem "managed-warm-directory-refresh" (parent := "warm-pool-implementation") (uses := "operator-executor-registration, postgres-warm-supervisor") (lean := "Hydra.Controller.ExecutorDirectory.Postgres.refreshStatement, Hydra.Controller.ExecutorDirectory.Postgres.refresh, Hydra.Controller.ExecutorDirectory.Postgres.refreshed, Hydra.Controller.WarmPool.Postgres.Managed.registrationGuard, Hydra.Controller.WarmPool.Postgres.Managed.refresh, Hydra.Controller.WarmPool.Postgres.Managed.refreshed, Hydra.Controller.WarmPool.Postgres.Managed.plainGuard, Hydra.Controller.WarmPool.Postgres.Managed.refreshPlain, Hydra.Controller.WarmPool.Postgres.Managed.refreshedPlain")
A positive managed refresh obtains one affirmative PostgreSQL writer reply. The same transaction locks the named pool, checks the fleet and locks the admitted instance for the claimant before comparing its realization role. The directory comparison uses that claimant and instance, the fleet’s worker history and activation scope, the expected revision and the supplied Service address. Require faithful execution on one protected `READ COMMITTED` writer. Where an owner epoch is required, pass the current owner's `ordered` writer. A plain writer supplies no epoch check.

Revision zero may enroll a never-registered role. For an existing role the host and port must match, the worker must be present and the role must be active. A matching instance keeps its revision. A change of instance increments it. A stale revision, a changed endpoint, a drain or a withdrawal returns false. A failed fleet or actor guard raises an error. After an uncertain reply, reread the role and repeat the external checks before deciding whether to retry.

On a managed fleet provisioned without controlled intake, a trusted producer can run `hydra-scheduler-postgres refresh-managed-warm CONFIG REVISION INSTANCE`. Supply the scheduler’s fixed route and fleet pins, the observed directory revision in canonical decimal and the independently observed instance. The command checks admission and challenges the listener on the configured worker history, scope and claimant. It compares the supplied instance again under lock. The plain observer submits a check for absence of both intake and lease tables in that transaction. A controlled installation still refuses publication when the configuration omits its mode. Keep fixed-host activation and leased handoff with their owners.

`confirmed` covers one successful comparison including an exact retry. The trusted listener’s route response does not authenticate the supplied instance. The command neither discovers instances nor acquires a scaler epoch.

Authenticate the Service endpoint, Pod identity, Deployment ownership and serving worker independently when using Kubernetes. The database comparison cannot keep those observations current, authorize new intake or grant Start. The actor can change again after commit.

In `WarmLedgerPostgres.lean` a worker replacement holds the pool lock while a refresh for the previously observed instance waits. The epoch and directory revision are unchanged. The waiting comparison rejects the stale instance. The fixture also checks first enrollment, a superseded owner, a lost successful reply, exact retry and disabled roles.

`ManagedWarmRefresh.lean` runs the scheduler against PostgreSQL and a loopback worker route listener. Replacing the admitted instance inside a matching challenge prevents both first enrollment and a stale overwrite. A reply from the wrong scope cannot confirm the route. The pending reservation remains held and its launch unrecorded through enrollment, retry, replacement, drain and withdrawal. This exercises the command separately from the writer theorems.
:::

:::theorem "managed-warm-automatic-advertisement" (parent := "warm-pool-implementation") (uses := "managed-warm-directory-refresh, worker-instance-check-exchange") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.advertise, Hydra.Controller.WarmPool.Postgres.Managed.advertised")
For an independently supervised plain fleet, run `hydra-scheduler-postgres advertise-managed-warm CONFIG` with the same fixed route and fleet configuration as {bpref "managed-warm-directory-refresh"}[explicit refresh]. Each pass reads the directory and gate afresh. The observer considers first enrollment or a different admitted instance at the same active address. It skips closed gates, unchanged bindings, changed addresses, drains and withdrawals. With `--once`, `unchanged` indicates a skipped write and says nothing about readiness. Continuous observation waits `interval` milliseconds between passes (default 1000) and retries after failures.

An advertised instance came from the admission read, passed the check and reached a successful plain refresh at the sampled revision. The installed check requires the {bpref "worker-instance-check-exchange"}[instance-aware exchange]. Only after that call does the transaction lock and recheck the admission, mode and directory comparison. Trust the provider’s instance binding, listener and protected writer. A later replacement can invalidate this observation. Keep the launch guard and controlled intake owner in force.

`ManagedWarmRefresh.lean` leaves the previous listener answering ordinary checks with matching pins after replacement. Both that listener and a legacy listener fail automatic enrollment. A replacement during a successful probe fails the locked comparison. A continuous observer can update a retained address without spending the held reservation. The route-only Kubernetes promotion fixture now requires the same observer invocation to discover the replacement after the Service recovers.
:::

:::definition "managed-group-route-observers" (parent := "warm-pool-implementation") (uses := "managed-warm-automatic-advertisement, managed-group-admission")
Run `hydra-scheduler-postgres advertise-managed-warm-group CONFIG` in each coordinator with the same ordered configuration as {bpref "managed-group-admission"}[grouped admission]. Each pass checks the protected plain installation and transfer policy before applying {bpref "managed-warm-automatic-advertisement"}[the instance check and locked comparison] independently to each route. The operator or scaler still owns the gates. Keep group settings, worker identities and database histories available outside the coordinators.

With `--once`, each skipped or updated role reports its claimant. A failed role leaves earlier updates intact. The observer attempts the remaining routes and reports all failures before exiting unsuccessfully. Continuous observers retry from shared state after the configured interval. A skipped update supplies no evidence of readiness.

In the grouped `ManagedWarmRefresh.lean` fixture, reversed roles, a crossed scope, swapped listeners and a stale instance cannot publish their bindings. The healthy second role registers despite a failed first challenge. While one observer waits inside the replacement challenge, a second process registers that replacement. After both exit, a new observer finds the same two revisions. Registration and held cursors, proposal, grant and launch counts stay unchanged. This PostgreSQL fixture uses loopback listeners with supplied identities.
:::

:::theorem "managed-warm-command-route" (parent := "warm-pool-implementation") (uses := "postgres-named-grant-decision, operator-executor-registration") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.checked_winner, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.connect, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.connected, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_checked, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_refused")
The {bpref "managed-warm-held-visitor"}[held visitor] checks the dispatch and challenges the route once when opening its command client. Each command repeats the check. If route verification now fails on that dispatch, the client returns at the failed verification before reading the winner or calling the transport.

A returned worker reply identifies the challenged handle. For this command, verification succeeded and the next ledger read showed the pending winner, exact grant receipt, original named charges and live hold. The scoped transport returned that reply for the same command and handle. A transport failure can still hide a worker effect.

In `ManagedWarmAdmission.lean` a successful challenge changes only the admitted instance. The directory still advertises the previous instance and Bind never reaches the recording transport. Draining during Bind instead blocks Observe. Replacing both the gate and the registration at the same address during Bind allows Observe. Draining during its pending reply blocks Start. PostgreSQL retains both held rows throughout the checks.

The proof treats the route verifier as a callback. Pair the calls in order and authenticate the endpoint and histories. The installed verifier reads the gate and directory separately. Neither a successful challenge nor later agreement at the same address establishes one worker lifetime through use. The {bpref "remote-executor-correspondence"}[execution obligation] still requires arbitration at the worker and coverage of earlier work.
:::

:::theorem "managed-warm-rebind" (parent := "warm-pool-implementation") (uses := "managed-warm-command-route, worker-control-exchange, worker-cache-observation") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.start_refused, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.PendingExchange, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.pending_exchange_iff, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.pending_rebind")
Suppose the {bpref "managed-warm-command-route"}[checked client] receives a successful Bind and a pending Observe without a local reply. If route verification fails next, advancing the grant returns the Start failure at the verifier’s final state. The client sends no Start to the worker. This is the drain during Observe in `ManagedWarmAdmission.lean`.

Pair each transport call with its actual worker and ledger identity. Supply a prior pending observation on the binding worker and protect that phase through Bind. The two observations read pending cache entries for the same handle. Label each round with its own history and handle. One terminating {bpref "worker-control-exchange"}[exchange] from pending has exactly these labels if and only if the origins agree. Interpreting that exchange as one execution requires authenticating the intended history, excluding forks and preserving order and continuity between the calls.

`WorkerDispatch.lean` gives two loopback gRPC workers equal dispatches and activation tokens on independent SQLite histories. It compares the request and reply payloads for fresh binding, rebinding on the first worker and switching only Observe to the second worker. All three pairs match. A local test client refuses Start on both retries. Both caches remain pending and both charges remain held.
:::

:::theorem "managed-warm-registration-admission" (parent := "warm-pool-implementation") (uses := "postgres-registration-source-identity, postgres-registration-enrollment-recovery") (lean := "Hydra.Controller.DurableQueue.RegistrationAdmission.Port.grantedUsing, Hydra.Controller.DurableQueue.RegistrationAdmission.Port.grantedEligible, Hydra.Controller.DurableQueue.RealizationEligibility.Managed.granted, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Target.accepts, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Target.port, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Target.granted")
Whenever the managed port returns a grant comparison, the call passed the configured claimant and work policy. The port recovered the retained enrollment for that worker, rechecked the original registration and observed an available route for the call, in that order. With the managed eligibility adapter, the same proposal selected an exact launch scope and its resolver returned a checked derivation for a supported system after the route observation. The underlying store then returned the same result for the same key, operation and request. This includes a refusal. The route can change after observation.
:::

:::definition "managed-warm-registration-pass" (parent := "warm-pool-implementation") (uses := "managed-warm-registration-admission, postgres-held-round, managed-warm-held-visitor") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.Identity.retainUsing, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.runOnce, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.runPage")
The PostgreSQL adapter admits one class of selected local realizations. Pin the registration pair and native ledger, provision both cursors in managed warm mode and retain each expected placement before submission. Supply the evidenced store and capacity from the same managed pool on the guarded writer. Recover pending proposals independently of the fresh page. Keep the original source and writer histories protected through commit.

Run the {bpref "managed-warm-held-visitor"}[held visitor] to visit prior grants without making new ones. The worker still checks activation at Start.

`ManagedWarmAdmission.lean` changes the admitted instance after reserve. The proposal stays pending without a charge until a later pass recovers it. Two scheduler tasks then plan distinct requests for one remaining unit. The writer grants one and refuses capacity to the other without recording a losing receipt. The held cursor advances across failed route challenges, rejects a stale update and wraps while both charges remain. This test uses one database and no worker process.

The same `7fc8ba08` check ran the final-slot race and held cursor wrap through the Lean adapter in a separate database. That revision predates the admission command.
:::

:::definition "managed-warm-writer-handoff-check" (parent := "warm-pool-implementation") (uses := "managed-warm-worker-service, postgres-worker-launch-refinement")
The `managed-warm-worker-promotion` VM check keeps the worker and its protected execution directory on one host and runs the PostgreSQL writer and physical standby on two other hosts. The test client decodes and discards the first successful Start reply. The driver stops the old writer, and its SQL promotion guard must refuse while replay omits the consumed claim. It checks the exact named grant, held charge and occurrence after replay, then promotes the standby. The libpq service locates the resulting sole writer. The fixture supplies the shutdown and replay evidence.

The driver requires a repeated claim from the original actor to report that the occurrence was already claimed without adding unit activity. Admission of another actor waits for the original build to join. After the original supervisor stops, a new systemd instance must read the retained named receipt without starting the prior occurrence. This check concerns one controlled writer loss on a retained execution boundary.
:::

:::definition "managed-warm-scheduler-command" (parent := "warm-pool-implementation") (uses := "managed-warm-registration-pass") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.provisionManaged, Hydra.Controller.DurableQueue.RealizationEligibility.readManagedWarm, Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor.openSource, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.runOnce, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Target.port, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.runPage, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.connect, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.check")
Run `hydra-scheduler-postgres schedule-managed-warm CONFIG --once` after provisioning the two managed cursors, source and caller. Extend the {bpref "managed-warm-held-visitor"}[visitor configuration] with the registration service `registry`, original `evaluationOrigin` and `realizationOrigin`, registered `worker` and `admissionBatch` from 1 to 256. Here `realizationBatch` bounds one held page from 1 to 1024. By default the command requires an advertised, admitted worker to make new grants. A separate controller owns scaling.

For a fresh installation, supply `realizationEligibility` to `hydra-managed-warm-setup-postgres` with a nonempty `systems` array and a logical `metadataOrigin`. Setup derives the {bpref "postgres-registration-cursor"}[registration key] from that policy and the sole worker placement. Keep the resulting `destination.admissionPolicy` with the destination pins for the reconciler and readers. The complete caller journal name must fit 16,384 bytes. Setup can fail after earlier installation steps commit. Inspect all three databases before recovery.

Give the scheduler the same `realizationEligibility` plus a `metadataStore` it can reach. The address can change while serving the same authenticated origin. The scheduler derives the policy from its configured worker, claimant, profile, systems and origin. Omission, a changed policy and a legacy writer all fail the installed cursor comparison. The guarded writer compares the full scope. It trusts the scheduler to execute the check.

Existing unbound installations retain route-only admission by default. A scheduler with just `systems` and `metadataStore` checks eligibility locally on those installations. Older writers can still grant incompatible work there. Upgrade or fence every admission writer before relying on this local check. Installing the bound policy requires a fresh registration history or a separate migration.

For either check, the {bpref "named-realization-eligibility"}[eligibility adapter] uses local origin and target and `/nix/store`. It checks the selected output and required system before either planner sees fresh work. Both new and pending proposals require fresh authorization and another check after reserve. A cold offer needs no running worker for this check. At Start the worker checks the derivation at its own origin. The {bpref "named-realization-eligibility-correspondence"}[open obligation] includes authenticating the metadata replica and keeping actual capabilities aligned with the declared systems through grant and Start.

In `ManagedWarmAdmission.lean` a matching route with an unsupported system and a metadata outage after planning both leave work unreserved. An incompatible retry and a metadata outage after reserve leave the proposal pending without a charge. A compatible pass recovers it. On a bound installation, changed systems or origin leave the cursor and caller untouched. After a lost grant reply a new metadata address for the same origin permits receipt recovery without consulting that store. The fixture uses PostgreSQL and simulated Nix replies.

The scheduler opens the held cursor before admission. After admission returns, even with an error, it attempts one held page using the live target’s placement check. On an admission error the scheduler first rechecks the protected source binding and pool attachment, including any configured holder term. A failed recheck prevents dispatch. It challenges the worker route once when connecting for a visit. Before that challenge and again before each command, the scheduler compares the configured `worker` with the retained placement, rechecks the original registration and checks the current directory route and gate. The registered name can stay fixed across worker process changes. These reads are separate. The worker authority still decides Start. A locally recorded success needs no worker command. The separate `visit-managed-warm` command requires no registration service.

The default planner takes the first fitting offers. Set `remotePlanner` to an object with `host`, `port` and optional `timeoutMs`, `requestBytes` and `replyBytes` to use a native Plan service such as `hydra-scheduler-highs`. The adviser receives the whole offered snapshot for a nonempty batch. If the first planning call fails because the adviser is unavailable, the request is oversized or the reply is invalid, the registration page does not advance. The held visitor can still start or complete previously granted work. Earlier recovery effects can persist. Smaller batches can help when each individual request fits with the metadata.

The client checks the batch identifier and selections against current offers. Identifiers can repeat across passes, so compatible advice can be old. Both planners use the same live charges and route checks. The guarded writer decides capacity at grant time. The worker checks the derivation and system. A successful exit reports a pass, even when no grant or build finished. A failed visit can follow a committed grant and cursor updates. Repeat the command against the same histories to revisit held work.

The native branch of `ManagedWarmWorkerService.lean` starts with an enrolled request and no reservation. Swapping the registration origins leaves the proposals and both cursors untouched. A stale listener refuses Start after the exact grant. The next scheduler process visits that hold at the admitted worker. The fixture checks one launch, release after join and receipt replay using simulated manager and store commands.

The `highs` fixture repeats this case in another database. A closed endpoint, a crossed reply identifier and a request one byte over budget leave the fresh request unreserved with both cursors unchanged. At the exact byte limit, the packaged HiGHS adviser reports one selection. The same held assignment, completion and replay checks apply.

At `e3ca8d8c` on x86-64 Linux, the packaged PostgreSQL scheduler passed `managed-warm-worker-service` with PostgreSQL 17.12. The check exercised `schedule-managed-warm CONFIG --once` and the existing-grant visitor. It used simulated Nix and manager commands.

For a fresh fleet with an independent scaler, set `reserveWhileCold` to true in the `hydra-managed-warm-setup-postgres` input and omit `issue`. Setup returns that flag alongside the queue pins. Add `scalerElection` only for a fresh fleet of competing scalers. Setup returns this additional flag when enabled. It verifies an empty directory, a closed gate and no holds without acquiring a scaler epoch. The default setup installs suspended host intake and accepts an optional initial lease. Setup rejects a conflicting `controlledIntake`, an existing `controllerTerm` or a lease request for a cold fleet before creating histories. The Helm host example requires controlled intake and rejects elastic pins.

The `installation` case in `ManagedWarmWorkerService.lean` supplies a selected intent directly under the returned destination histories. It checks a grant with no launch before registration of a worker, refusal of a host controller without advancing the elastic epoch, and suspended intake on both default and leased installations. It does not exercise evaluation or scaling.

Set `reserveWhileCold` to true on the scheduler for an independently enrolled managed fleet when a reservation should wake an idle worker. Keep the original worker name, claimant, Service address, launch policy and pinned histories in the protected configuration. The scheduler still requires the held cursor, retained placement and original registration. The current controlled intake and issued holder adapters require an admitted worker for new grants. The scheduler rejects cold mode with `controlledIntake` enabled or a `controllerTerm` before either a single pass or polling.

With the gate closed, an active directory entry at the configured address can receive a reservation. Ordinary idle contraction retains that Service registration. A never-registered role at revision zero can also receive a reservation under the configured policy. Its address must be trusted independently. Revision zero cannot establish that a worker never ran. A drained entry, changed address or absent entry at a positive revision withholds the offer. The private `withdrawn_disabled` theorem in `HydraSchedulerPostgresMain.lean` checks the last case. With the gate open the advertised actor must match. The private `serving_iff` theorem characterizes the live precheck by the exact directory identity, role, undrained address and admitted actor.

These checks observe the gate and directory separately during planning and recheck eligibility before granting. They do not serialize a withdrawal with the grant transaction. Fence admission separately to exclude that race. While the live route is unconfirmed the cold pass leaves the held cursor alone. Only the live admission port checks dispatch, even for a hold obtained while cold.

The `cold` and `retained` cases run the scheduler over PostgreSQL with a managed worker and simulated manager and Nix commands. They test the initial reservation and reuse of an advertised address after idle closure. A missing or stale directory actor cannot spend the grant. Matching the admitted actor permits one execution, joined release and replay. The cases drive the gate and directory directly. They do not exercise replica provisioning or provider fencing.

An admission failure remains a command error even if the held visit succeeds. If both fail, the command labels both causes. The private `runBoth_admission_error` theorem checks the return of the original error when the visitor succeeds from the state left by failed admission. It does not guarantee a visit succeeds or that either operation returns.

The `retained` case adds a second enrolled request with spare capacity. A planner request over its byte limit leaves that request ungranted and the registration cursor unchanged. A crossed worker name also fails the held check. With the original name the first grant starts and settles despite the repeated planner failure. Each pass still reports the planner error.
:::

:::theorem "managed-warm-intake-projection" (parent := "warm-pool-implementation") (uses := "managed-warm-registration-pass") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Intake.attach, Hydra.Controller.WarmPool.Postgres.Managed.Intake.preserves")
A successful controlled admission attachment returns the original store with only the grant method replaced. The receipt reader, held inventory, settlement and capacity observation still come from the first opening. The second opening uses the same fleet configuration and claimant.
:::

:::proof "managed-warm-intake-projection"
Decompose the successful IO binds for the original opening, comparison capture and second opening. Reduce the returned record update. The proof identifies the selected operations. Transaction isolation and enforcement of the comparison by PostgreSQL remain adapter obligations.
:::

:::definition "managed-warm-intake" (parent := "warm-pool-implementation") (uses := "managed-warm-intake-projection, managed-warm-scheduler-command, postgres-warm-supervisor") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Intake.provision, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Policy, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Owner, Hydra.Controller.WarmPool.Postgres.Managed.Intake.acquire")
Provision a fresh managed history with `Managed.Intake.provision` and set `controlledIntake` to true in the registration scheduler. Existing histories retain the original mode. The controlled fleet starts suspended. The scaler acquires one epoch for launch gates and intake. After verifying the route and admitting the actor, publish that actor against the current intake revision. Publishing absence suspends new assignments. Each publication advances the revision. Changing the actor at the launch gate suspends intake and advances the revision as well. Acquiring a new epoch preserves the published policy and invalidates earlier comparisons.

The admission pass captures the native history, epoch, claimant, revision and actor before planning. A trigger checks the transaction-local comparison when a new winning grant would enter the ledger. An unstamped writer cannot create a winning assignment. The pool lock precedes the decision statement at `READ COMMITTED`. A committed grant can precede suspension even when its reply is lost. Exact retries recover existing receipts without inserting another grant. A later pass can reauthorize a still-pending proposal after intake resumes. Trust the schema owner, the transaction client and the original named enrollment checks. The comparison does not authenticate a SQL client.

Keep the original directory route and launch gate available and separately run `hydra-scheduler-postgres visit-managed-warm CONFIG --once` until existing holds settle. This independent visitor can make progress even when the combined command blocks on admission or loses access to its registration source. A previously granted assignment can still start. Before physical withdrawal, establish whole-attempt closure, settle each charge and check the guarded idle close. This interface neither stops a unit nor guarantees exclusive custody of the physical worker.

The `managed-intake` case in `WarmLedgerPostgres.lean` orders suspension and grant both ways, hides commit replies and challenges stale submissions after same-actor resumption and owner replacement. The controlled case in `ManagedWarmWorkerService.lean` suspends during an instrumented build, rejects a direct grant with spare capacity, visits the original claim and checks its receipt, exact local join and release before replacement. At `1e8aa68f8`, the packaged PostgreSQL scheduler built and `checks.x86_64-linux.managed-warm-worker-service` passed on PostgreSQL 17.12, including the controlled case. The controlled case uses native gRPC with simulated manager and Nix commands.
:::

:::definition "managed-warm-holder-transfer" (parent := "warm-pool-implementation") (uses := "managed-warm-intake") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Term, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.provision, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.transfer, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.confirmed, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.acquire, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.attach")
The optional PostgreSQL adapter assigns one fresh controlled fleet and claimant to one controller at a time. An independent issuer retains the installation identity and supplies the controller with its exact term. The controller may acquire several scaler epochs in a term. A holder change requires an explicit transfer even when reassigning the same candidate. A mounted name alone conveys no authority.

Under the same pool lock as grants, transfer compares the previous holder and term, suspends intake and advances the intake revision, scaler epoch and term. After a lost reply compare only the exact last handoff. An uncertain result requires independent inspection. Triggers require the current assignment for new winning grants and changes to the epoch, policy or launch gate. Even an unclaimed charge prevents changing the admitted worker. Preserve the serving route and use only the current owner’s ordered directory writer. Existing grants, launch recovery and exact settlement remain available to the original supervisor.

Trust the protected writer, schema, transaction client and authenticated delivery of assignments. Fence the previous controller and all external manager effects before transfer. A pending manager effect blocks that prerequisite. The adapter supplies no clock expiry, physical fencing, worker migration or controller election. The setup command enables this mode only with an explicit initial assignment.

In the native `managed-lease` case, `WarmLedgerPostgres.lean` orders grant and transfer both ways and loses a transfer reply. It tests an unclaimed grant, then a live local action on the same worker through a second handoff back to the original candidate. Stale, crossed and unstamped calls fail. The test checks original receipt replay, refusal of early release, the exact local join, one release and a fresh grant. Correspondence with all possible database interleavings remains open.
:::

:::theorem "managed-warm-holder-trace" (parent := "warm-pool-implementation") (uses := "managed-warm-holder-transfer") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Handoff, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.transferred, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.positive, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Authorized, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Enrollment, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.acquired, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Original, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Captured, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.attached")
A successful transfer is equivalent to validating the proposed handoff, binding the managed fleet, receiving the exact transaction reply and returning its successor with a strictly larger term number. Positive confirmation is equivalent to a successful guarded comparison for that predecessor and successor. Scaler acquisition and scheduler attachment both pass the originally authorized term to the next operation. Attachment preserves the original opening’s store and capacity except for the grant method. Its second opening sends the captured intake stamp through the writer carrying the original term.
:::

:::proof "managed-warm-holder-trace"
Decompose each successful Lean IO call at its intermediate states. For the reverse handoff implications, compose the checked calls with their exact transaction replies. Reduce the two openings and the grant replacement to recover the attachment. Enforcing the checks still requires the protected transaction provider and installed triggers. The native test transfers to the same holder after authorization and restores intake before capture. The stale term paired with the fresh intake stamp fails at grant time. The new term wins the same proposal.
:::

:::definition "managed-warm-scheduler-polling" (parent := "warm-pool-implementation") (uses := "managed-warm-scheduler-command")
Omit `--once` to repeat the entire pass. Set `interval` in the configuration to a positive 32-bit unsigned delay in milliseconds, default 1000. The scheduler loads that configuration once. Each pass reopens the pinned histories and checks the current directory and admission gate. The delay starts after the pass returns, including after a logged failure. SIGTERM and SIGINT interrupt the wait or request exit after the current pass. The supervisor owns restart and forced shutdown.

Use an independently supervised process per distinct ledger and registration pair. Polling can revisit an active worker after a deferred turn. A marker records consideration, so competing claimant-specific processes that share the same registration cursor can keep advancing past each other’s work. A blocked admission can delay the held visit indefinitely. A returned admission error still permits a guarded attempt. Progress requires finite pending inventories, returning effects, continued service and joint opportunities for capacity, authorization and execution. See {bpref "scheduler-progress"}[scheduler progress].

The `poll` fixture uses two databases with the same request number and claimant. One gate stays closed. After two registration turns the fixture blocks that database’s cursor and checks for one waiting reader. The other scheduler retries a refused Start and stops. With the admitted listener available, a replacement configured for a different registered worker advances the held cursor twice without launching or releasing the grant. Restoring the registered worker yields one launch and a named receipt for the original assignment. The closed history remains unreserved.
:::

:::theorem "managed-warm-historical-observation" (parent := "warm-pool-implementation") (uses := "postgres-managed-report-enrollment, postgres-named-grant-decision") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Reader, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.progress, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Confirmed, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.observed, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.winner, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.dispatch, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.readResult, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Recorded, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.recorded")
Supply the previously authenticated selection and comparison, the protected realization registry and its original managed ledger. Each progress read checks the retained enrollment, registration and charged placement before reading the decision. Successful completion requires that very comparison to have won assignment zero. Its charge describes the hold at the decision read.

On the same continuous history, a later read of the immutable success bytes must pass the supplied decoder for the full dispatch. The decoder owns that binding. The reader needs neither an evaluator connection nor a running worker. Losing the destination registry prevents confirmation. Receipt recovery alone establishes no current store availability, worker quiescence or publication.

The `poll` branch of `ManagedWarmWorkerService.lean` exercises {bpref "managed-warm-scheduler-polling"}[scheduler polling] with a read-only observer. Check the absence of a decision before scheduling and the pending charge after a refused visit. Stop both schedulers and the replacement worker after settlement. With no active dispatch or hold, recover the exact named receipt. Cross the registry or ledger with an independent history carrying identical work, change the ordinal or operation, and disconnect the registry. Each attempt must fail. A different assignment yields no result.
:::

:::definition "kubernetes-warm-worker-scaling" (parent := "warm-pool-implementation") (uses := "warm-worker-launch-gate, warm-pool-idle") (lean := "Hydra.Controller.WarmPool.Kubernetes.activationRevision, Hydra.Controller.WarmPool.Kubernetes.nextActivation, Hydra.Controller.WarmPool.Kubernetes.selectedPod, Hydra.Controller.WarmPool.Kubernetes.readyCondition, Hydra.Controller.WarmPool.Kubernetes.decode, Hydra.Controller.WarmPool.Kubernetes.provider, Hydra.Controller.WarmPool.Settings, Hydra.Controller.WarmPool.parseSettings, Hydra.Controller.WarmPool.Storage, Hydra.Controller.WarmPool.runPrepared")
The scheduler validates the roster and binds both storage operations to the same ordered claimants, ledger history and scope. Reconciliation opens a ledger and acquires a scaler epoch. Inspection reads a snapshot without acquiring that epoch and rejects a different claimant order before querying Kubernetes.

Pin Deployment UID, ledger history, worker scope and claimant. Every merge patch carries observed `resourceVersion` and UID. Growth from zero requires observed generation, zero counts (including omitted counts) and no Pods matching the Service selector. A terminating Pod can block activation even when counts omit it.

Growth sets `hydra.io/activation` on Deployment and template to `active-` plus the observed zero-state generation. Require a later generation in reply. Keep-one and contraction set nonce `hydra.io/scale-revision` without template changes. Keep-one must advance version to fence delayed contraction. Before reopening, reread matching revision and activation with one current, updated, ready and available replica.

Every readiness check, including enrollment and steady service, requires exactly one matching Pod in phase `Running` with one `Ready=True` condition and without a deletion timestamp. Check Pod → ReplicaSet → Deployment controlling ownership by name and UID. Check both children’s namespace, worker labels and activation if present. Older ReplicaSets may coexist. The Pod UID can change despite unchanged Deployment version and activation.
:::

:::theorem "kubernetes-activation-readiness" (parent := "warm-pool-implementation") (uses := "kubernetes-warm-worker-scaling, warm-pool-activation") (lean := "Hydra.Controller.WarmPool.Kubernetes.Eligible, Hydra.Controller.WarmPool.Kubernetes.decode_serving, Hydra.Controller.WarmPool.Kubernetes.Reads, Hydra.Controller.WarmPool.Kubernetes.observed, Hydra.Controller.WarmPool.Kubernetes.activated_pod")
An `activated` return with this provider gives a projected activation trace. After the acknowledged write, the provider reads the Deployment and then the Pod and ReplicaSet inventory. The UID used to reopen the gate belongs to the selected Pod reporting both `Running` and `Ready=True`. A terminal phase contradicts readiness even if the condition still says true.
:::

These reads can observe different instants. Availability through permission issue and use remains open.

:::theorem "activated-worker-claim" (parent := "warm-pool-implementation") (uses := "kubernetes-activation-readiness, named-authority-served-claim, named-instance-claim, warm-worker-launch-gate") (lean := "Hydra.Controller.WarmPool.Kubernetes.Enforces, Hydra.Controller.WarmPool.Kubernetes.activated_start")
Pair a fresh direct Start with its actual service exchange for the activated claimant. Activation reopens the gate for the selected running, ready Pod. If the journal still enforces that opening at the claim, Start used that Pod UID for the exact dispatch.

The caller must justify the ordering, reply attribution and retained gate. Readiness can lapse without revoking an earlier opening. Directory approval supplies no launch permission.
:::

In `WarmPool.lean`, deleting only the gate formerly allowed an ordinary claim. The named SQLite authority now requires both gate and scaler membership absent for ordinary claims. Bound claims require the matching gate and a valid scaler epoch. Opening an older ordinary queue with no gates initializes the missing scaler table. Upgrade all launch writers before relying on this check. Recover inconsistent enrollments offline. Losing both records can still look like an unenrolled worker.

## From a meter to a standby

:::theorem "systemd-baseline-export" (parent := "warm-pool-implementation") (uses := "linux-phase-meter, metered-recording-cut") (lean := "Hydra.Controller.Planning.SystemdBaseline.collect, Hydra.Controller.Planning.SystemdBaseline.accepts, Hydra.Controller.Planning.SystemdBaseline.accepts_iff, Hydra.Controller.Planning.SystemdBaseline.encode, Hydra.Controller.Planning.SystemdBaseline.endpointMs, Hydra.Controller.Planning.SystemdBaseline.endpointMs_iff, Hydra.Controller.Planning.SystemdBaseline.Pin, Hydra.Controller.Planning.SystemdBaseline.Pin.collect, Hydra.Controller.Planning.SystemdBaseline.Pin.collected")
Measure one unit’s cgroup including descendants. Check the invocation and cgroup around each reading and the boot ID across both. The interval requires the same incarnation and advancing elapsed time. Accept two nondecreasing CPU counters, including zero. If either counter is missing, only the one-shot collector with `--allow-memory-only` can accept a final charged-memory reading instead. A measured CPU decrease always fails. A reset followed by catch-up can escape detection.

In `lean-tests/compute/RealizationTelemetry.lean` a missing CPU counter leaves the forecast with just charged memory. An initial memory reading alone cannot supply the final gauge.

With an independent {ref "warm-pressure-deployment"}[meter pin], each successful collection opens an attachment with an observed epoch. Both endpoints come from that attachment across the supplied wait. Their invocation and the exported meter match the pin. At a fixed cgroup path, every attachment matching this scope has the same observed epoch. This relies on trustworthy manager, boot and file observations. Inode reuse, replacement and restoration between checks, or changes to the population within one cgroup can go undetected.

On Linux with a readable boot ID, the fixture replaces a directory under unchanged unit, path and invocation. The path-only collector projects CPU from counters of 70 and 165 μs belonging to different directories. The pinned collector refuses the interrupted pair and the next attempt with the old pin. A fresh pin admits measured zero in the new directory. The old forecast policy rejects both the fresh epoch and the path-only pair.

Read UTC then elapsed time. Subtract elapsed delay since the last meter sample and floor to Unix milliseconds. `endpointMs_iff` gives the exact calibration interval. With aligned clocks, 200 ms manager delay uses 200 ms of freshness. Account for synchronization, suspend, drift, sampling gaps and population continuity. Rates and concurrent charges establish neither job attribution nor full-interval charging.
:::

:::proof "systemd-baseline-export" (uses := "managed-evaluation-phase-replay")
Both endpoint reads use the attachment opened by the pinned collector. The exported scope matches the pin, so the attachment’s scope also matches it. At the same cgroup path the epoch comparison from {bpref "managed-evaluation-phase-replay"}[recording replay] then applies to any other attachment with that scope.
:::

:::definition "warm-pool-pressure" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, phase-measurement-source") (lean := "Hydra.Controller.WarmPool.Pressure.Rule, Hydra.Controller.WarmPool.Pressure.identified, Hydra.Controller.WarmPool.Pressure.rate, Hydra.Controller.WarmPool.Pressure.evaluate, Hydra.Controller.WarmPool.Pressure.effective")
Each rule can target one replica for a compatible standby this turn, bounded by roster size. Require a charge at query and independent CPU measurement of a dedicated population. Charges may postdate sampling. Other work may contribute. Choose relevant scopes including delegation. Job attribution remains unknown.
:::

:::theorem "warm-pool-lanes" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-pressure") (lean := "Hydra.Controller.WarmPool.Fleet.Descriptor, Hydra.Controller.WarmPool.Fleet.State, Hydra.Controller.WarmPool.Fleet.lanes, Hydra.Controller.WarmPool.Fleet.lanes_count, Hydra.Controller.WarmPool.Fleet.lanes_balanced, Hydra.Controller.WarmPool.Fleet.lanes_preserve, Hydra.Controller.WarmPool.Fleet.lanes_disjoint")
For positive limits the lane count is the minimum of limit and roster size. Nonempty lane sizes differ by at most one. Concatenation preserves workers, names, order, providers and rules. Histories start empty and watermarks zero. Distinct claimant IDs imply unique placement.

Two workers sharing a claimant at limit two would duplicate it across lanes. Configuration rejects this. Pressure may still reference another lane’s charge.
:::

:::theorem "warm-pool-pressure-evidence" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure, metered-recording-cut") (lean := "Hydra.Controller.WarmPool.Pressure.Accepted, Hydra.Controller.WarmPool.Pressure.accepted_iff, Hydra.Controller.WarmPool.Pressure.consumed, Hydra.Controller.WarmPool.Pressure.replay")
Given a pair and authoritative source observation, pressure applies iff the standby is configured and distinct, the source holds work and its identified meter supplies a valid interval meeting minimum duration and positive rounded-up rate threshold. The interval must end beyond the elapsed watermark and finish by the decision. Both sample ages must meet their inclusive limits. Overlap is allowed.

Retained end excludes replay. Forgetting it permits reuse at the same cut. Require end after startup, meter continuity and synchronized nondecreasing UTC across restarts. 799001 CPU microseconds in one second meet 800 milli-threads without establishing instantaneous or future saturation.
:::

:::theorem "warm-pool-pressure-grace" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure-evidence, warm-pool-idle") (lean := "Hydra.Controller.WarmPool.Pressure.warm, Hydra.Controller.WarmPool.Pressure.carries")
A successful extra-target turn returns running, warming or activated and resets idle history. Absent pressure preserves ordinary behavior. The idle invariant survives changing signals. Signal loss cannot revive old grace or remove charges. Contraction still needs authority close.
:::

:::definition "warm-pool-pressure-command" (parent := "warm-pool-implementation") (uses := "warm-pool-fleet-turn, warm-pool-pressure-evidence, warm-pool-pressure-grace, kubernetes-warm-worker-scaling") (lean := "Hydra.Controller.WarmPool.Pressure.FileRule, Hydra.Controller.WarmPool.Pressure.fileSources, Hydra.Controller.WarmPool.checkPressure, Hydra.Controller.WarmPool.runPrepared")
Enroll the full roster before polling. Supply shared ledger and startup time. Continuous lanes own consecutive groups and sleep independently. First lanes receive one extra worker each until balanced. Report reconciliation errors, reset only that worker’s idle evidence and continue. Serialize output through flush. Unexpected lane exit cancels and joins all tasks. Cancellation during sleep or between workers cannot bound outstanding calls.

Each standby has at most one source. The file command binds a reader by standby identity for continuous polling and inspection. Pressure accepts a reader returning an optional pair. It checks the sample against startup, observes source charges and then rereads UTC. Missing observations preserve demand and the elapsed watermark. Attribution and clock alignment remain external.
:::

## Sampling and forwarding the baseline

:::definition "baseline-sampling-task" (parent := "warm-pool-implementation") (uses := "systemd-baseline-export") (lean := "Hydra.Controller.Planning.Baseline.Producer.new, Hydra.Controller.Planning.Baseline.Producer.latest, Hydra.Controller.Planning.Baseline.Producer.refresh, Hydra.Controller.Planning.Baseline.Producer.pause, Hydra.Controller.Planning.Baseline.Producer.withLatest")
A dedicated Linux sampler collects outside the lock and publishes pairs together. The listener only reads. The protected cell starts empty, retains prior data during collection and clears on failure. Polling never refreshes timestamps. Manager stalls require independent relay and consumer age checks.

Each pair reattaches to the configured unit. Pin expected invocation at the consumer. Listener exit or exception cancels and joins the sampler before clearing. Interval cancellation cannot interrupt external commands. Supervision must bound reads and shutdown.
:::

:::theorem "baseline-rpc-body" (parent := "warm-pool-implementation") (uses := "metered-recording-cut") (lean := "Hydra.Controller.Planning.Baseline.Grpc.decodeRequest_exact, Hydra.Controller.Planning.Baseline.Grpc.decodeReply_exact")
Accepted bodies canonically encode the challenge and, on reply, the pair. Reads specify neither unit nor path. Clients request 32 random bytes. Replies carry at most 16 KiB protobuf. Missing CPU differs from decimal `0`.

Changed challenges reject old replies but can retrieve unchanged data and timestamps. {bpref "warm-pool-pressure-evidence"}[Pressure] requires an elapsed watermark. Trust route, meter identity and clock alignment separately.
:::

Canonically repeating a 32-byte challenge still decodes. Ensure freshness externally.

:::theorem "baseline-latest-exchange" (parent := "warm-pool-implementation") (uses := "authority-call-exchange, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Grpc.handle_ok, Hydra.Controller.Planning.Baseline.Grpc.network, Hydra.Controller.Planning.Baseline.Grpc.exchange_trace, Hydra.Controller.Planning.Baseline.Grpc.completed_trace")
Use successful gRPC handler returns as the service relation. Each admits termination from any initial service cell. Termination delivers the request and its correlated response. Decoding with that challenge recovers the pair read by the handler, including meter identity and timestamps.
:::

An empty cell or failed read excludes success. Projection requires the actual response. Anyone knowing the challenge can encode another pair. Protect the route and bind the producer to the intended population.

:::theorem "baseline-paired-poll" (parent := "warm-pool-implementation") (uses := "baseline-latest-exchange, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Grpc.fetch, Hydra.Controller.Planning.Baseline.Grpc.same_nonce, Hydra.Controller.Planning.Baseline.Grpc.read_ok, Hydra.Controller.Planning.Baseline.Grpc.Correlation, Hydra.Controller.Planning.Baseline.Grpc.Paired, Hydra.Controller.Planning.Baseline.Grpc.Delivered, Hydra.Controller.Planning.Baseline.Grpc.read_trace, Hydra.Controller.Planning.Baseline.Grpc.expired, Hydra.Controller.Planning.Baseline.Grpc.old_reply")
A successful poll draws a challenge, fetches a response to the encoded request and decodes the pair. Its final monotonic clock sample strictly precedes the deadline. Even a valid response at the deadline fails.

Pair each successful fetch with a successful configured handler invocation. Relate endpoint, deadline, both IO boundaries and identical request and response bodies. Then the handler decoded exactly the client’s 32 bytes and read the same pair. The projections admit termination with those bodies.
:::

Deployment must establish invocation pairing. Repeated challenges admit old responses even when the handler can no longer produce them. Randomness guarantees neither uniqueness nor sample freshness.

:::definition "baseline-file-relay" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure-command, baseline-sampling-task, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Pair.encode, Hydra.Controller.Planning.Baseline.Relay.compatible, Hydra.Controller.Planning.Baseline.Relay.consistentCpu, Hydra.Controller.Planning.Baseline.Relay.accepts, Hydra.Controller.Planning.Baseline.Relay.relayOnce, Hydra.Controller.Planning.Baseline.Relay.runFile")
Accept expected-meter intervals including zero. Check both ages and monotonic deadline at receipt and after staging. Even expired files constrain elapsed end to advance and UTC to stay nondecreasing. A later stamp alone could refresh stale data. Allow overlap. Require counter continuity, one trusted writer and atomic rename. Scheduling and rename can delay visibility. Recheck freshness and eligibility at use.
:::

:::theorem "baseline-relay-replay" (parent := "warm-pool-implementation") (uses := "baseline-file-relay, baseline-latest-exchange, warm-pool-pressure-evidence") (lean := "Hydra.Controller.Planning.Baseline.Grpc.advances, Hydra.Controller.Planning.Baseline.Relay.accepted_counters, Hydra.Controller.Planning.Baseline.Grpc.eligible, Hydra.Controller.Planning.Baseline.Grpc.repeated_read")
With a retained pair, acceptance requires the same meter, a strictly later elapsed end and a nondecreasing UTC end. Compare each new endpoint with both retained endpoints. Later elapsed times require at least as much reported cumulative CPU. Equal times require equal counts. The relay permits overlap and cannot compare against discarded history.

Without a retained pair, a positive pressure signal implies `Relay.accepts` under the same policy and cut.

A fresh challenge can still return the same pair.

* The retained file prevents reacceptance at any cut.
* The rule’s elapsed watermark independently prevents a second signal even with changed demand.
* Removing both permits replay at the original cut.
:::

Relay acceptance alone guarantees neither deadlines, file size compliance nor publication. Preserve the observation through {bpref "baseline-file-relay"}[file replacement]. It may expire before the {bpref "warm-pressure-activation"}[scheduler checks it].

:::theorem "baseline-publication-trace" (parent := "warm-pool-implementation") (uses := "baseline-file-relay, baseline-relay-replay, warm-pressure-activation") (lean := "Hydra.Controller.Planning.Baseline.Relay.Checked, Hydra.Controller.Planning.Baseline.Relay.Published, Hydra.Controller.Planning.Baseline.Relay.publication, Hydra.Controller.Planning.Baseline.Relay.Published.checks, Hydra.Controller.Planning.Baseline.Relay.Visible, Hydra.Controller.Planning.Baseline.Relay.published_pressure_iff, Hydra.Controller.Planning.Baseline.Relay.published_activation")
Successful `relayOnce` returns the polled pair after staging at most 65,536 encoded JSON bytes and renaming to destination. Both checks use the same optional prior observation and precede the common deadline. Rename and later observation can exceed it.

Suppose the rule reads that path and every successful decode gives that pair. A positive signal occurs exactly when the command reads it, validates end against startup, observes source and meets policy at its own cut. The elapsed end becomes the watermark. Activating an uncharged nonbaseline standby then requires this evidence.
:::

One writer can replace high usage with zero before reading without changing path or meter. Equal data can predate rename and imply no order. Read failure satisfies agreement vacuously without signaling. {bpref "baseline-published-poll"}[Poll attribution] concerns handler identity.

:::theorem "baseline-published-poll" (parent := "warm-pool-implementation") (uses := "baseline-paired-poll, baseline-publication-trace") (lean := "Hydra.Controller.Planning.Baseline.Grpc.published_trace")
Assume pairing at the relay’s configured host, port and timeout. In a published turn, poll and publication agree on the pair read by the handler and the exact IO boundaries of the poll. The relay staged the encoded pair before renaming the file.
:::

## When can a delayed contraction commit?

:::definition "warm-pool-history" (parent := "warm-pool-implementation") (uses := "warm-pool-idle, destination-publication-authority, worker-execution-authority") (lean := "Hydra.Controller.WarmPool.History.Gate, Hydra.Controller.WarmPool.History.NoABA, Hydra.Controller.WarmPool.History.Openings, Hydra.Controller.WarmPool.History.Step")
Order observations and commits per claimant. Project the gate to open or closed, forgetting instance. Versions can persist but never recur after change. Activation reads version, requests one replica then checks version change and readiness. Serialize gate effects within each enrollment epoch. Only its current writer can reopen. An earlier activation still pending at idle close must belong to a fenced epoch. Track every assignment, including unused permissions.
:::

:::theorem "warm-pool-commit-safety" (parent := "warm-pool-implementation") (uses := "warm-pool-history, warm-pool-turns, worker-settlement-quiescence") (lean := "Hydra.Controller.WarmPool.History.reopen_suffix, Hydra.Controller.WarmPool.History.rebind, Hydra.Controller.WarmPool.History.replaced, Hydra.Controller.WarmPool.History.closed_until, Hydra.Controller.WarmPool.History.closed_step, Hydra.Controller.WarmPool.History.safe")
If a conditional zero write matches the observed version immediately before commit, the gate stays closed from idle close through comparison despite delay or reply loss. Each gate-respecting assignment unheld at close remains free of live execution and unused permissions throughout. New grants may wait.

After activation write and read, attempt reopen only for one desired ready instance at a changed version. Propagate gate errors. A lost reply can hide commitment. Assume truthful close accounting and atomic gate checks at permission issue.

A baseline or charged worker serving B under gate A triggers activation despite both Boolean tests passing. A conflict propagates. Successful rebind uses the second observation even after another instance change. Old permissions can still issue until close or replacement commits.
:::

:::theorem "warm-pool-retirement-limits" (parent := "warm-pool-implementation") (uses := "warm-pool-commit-safety") (lean := "Hydra.Controller.WarmPool.History.missed_permission, Hydra.Controller.WarmPool.History.later_launch, Hydra.Controller.WarmPool.History.exampleGate, Hydra.Controller.WarmPool.History.orphan, Hydra.Controller.WarmPool.History.reused_version, Hydra.Controller.WarmPool.History.late_deletion")
Permission overlooked at close can start afterward. Unfenced reopening can enable launches while the old version matches. Version reuse can admit delayed contraction even after authorized reopening.

Zero commits at cut two, activation reopens at five and work runs at seven without version reuse. Delayed physical deletion can still threaten that worker despite commit safety.
:::

:::theorem "warm-pool-incarnation" (parent := "warm-pool-implementation") (uses := "warm-pool-commit-safety") (lean := "Hydra.Controller.WarmPool.Incarnation.Issue, Hydra.Controller.WarmPool.Incarnation.issue_of_outstanding, Hydra.Controller.WarmPool.Incarnation.Rotates, Hydra.Controller.WarmPool.Incarnation.fresh_after")
Per assignment, pending permission or execution after a quiet cut requires intervening issue through an open gate. Grants alone are insufficient. If each desired replica inherits the preceding desired marker or takes a globally fresh one, every desired template after zero differs from all pre-write templates.
:::

:::theorem "kubernetes-activation-marker" (parent := "warm-pool-implementation") (uses := "warm-pool-incarnation, kubernetes-warm-worker-scaling") (lean := "Hydra.Controller.WarmPool.Kubernetes.activation_injective, Hydra.Controller.WarmPool.Kubernetes.acknowledged_advance, Hydra.Controller.WarmPool.Kubernetes.activation_rotates")
Fix Deployment UID. Start unmarked or marked by an earlier generation. Assume generations never decrease and advance on every zero-to-one transition. Decimal encoding then distinguishes successive committed activations even with retries. Acknowledging the expected marker as earlier implies strict advance. Require the update rule at every commit including lost replies. JSON correspondence remains open.
:::

:::theorem "warm-pool-delayed-deletion" (parent := "warm-pool-implementation") (uses := "warm-pool-incarnation, kubernetes-activation-marker, warm-pool-retirement-limits") (lean := "Hydra.Controller.WarmPool.Incarnation.Instance, Hydra.Controller.WarmPool.Incarnation.separate, Hydra.Controller.WarmPool.Incarnation.distinct_name, Hydra.Controller.WarmPool.Incarnation.ambiguous_target")
Under commit and marker assumptions, an attempt still dependent on its instance at delayed deletion received permission after the zero write. If permission targeted the then-current desired rollout and deletion targets a pre-write rollout, their markers differ. Addresses also differ if each stays bound to one marker while deletion remains possible.

History alone permits permission on an old connection, inherited names or deletion targeting current workers. One rollout marker cannot distinguish replacements within it.
:::

:::definition "warm-pool-inspection" (parent := "warm-pool-implementation") (uses := "warm-worker-launch-gate, kubernetes-warm-worker-scaling, warm-pool-pressure-command") (lean := "Hydra.Controller.WarmPool.inspectPrepared, Hydra.Controller.WarmPool.SQLite.inspect, Hydra.Sql.readOnlySQLite, Hydra.Controller.WarmPool.Inspection.observe, Hydra.Controller.WarmPool.Inspection.matched, Hydra.Controller.WarmPool.Inspection.pressure")
The shared SQL adapter runs one read-only SQLite query. Warm pool inspection uses it to check history, scope, gate schema and enrollments. Assume retained history and assigned holds. Compare each row with a later provider read. Unavailability leaves the comparison unknown. Pressure preview uses observed charges and zero watermark. Live scaling may already have consumed the interval.
:::

:::theorem "warm-pool-gate-publications" (parent := "warm-pool-implementation") (uses := "warm-pool-commit-safety, warm-pool-activation, warm-worker-launch-gate") (lean := "Hydra.Controller.WarmPool.Contraction.request, Hydra.Controller.WarmPool.Contraction.activation, Hydra.Controller.WarmPool.Contraction.GateMove, Hydra.Controller.WarmPool.Contraction.openings, Hydra.Controller.WarmPool.Contraction.SlotMove, Hydra.Controller.WarmPool.Contraction.SlotMove.step, Hydra.Controller.WarmPool.Contraction.charges")
Order the gate commits for one claimant through the provider comparison, including effects with lost replies. Enrollment can advance the epoch while preserving the binding. A delayed reopening carries the original writer epoch and the executor selected by the second provider read. The current writer serializes its effects. In particular, none of its earlier activations can publish after its own idle close.

The resulting openings satisfy the {bpref "warm-pool-history"}[history condition]. For each assignment start with no charge or worker phase. Grant takes the slot. Only permission issue requires an open gate. Keep the charge across execution, completion and revocation until release from quiescence. At every cut the slot bit then agrees with the worker phase, including a pending start.
:::

:::theorem "warm-pool-zero-commit" (parent := "warm-pool-implementation") (uses := "warm-pool-gate-publications, warm-pool-contraction, warm-pool-fleet-turn") (lean := "Hydra.Controller.WarmPool.Contraction.before_ack, Hydra.Controller.WarmPool.Contraction.Closing, Hydra.Controller.WarmPool.Contraction.submitted, Hydra.Controller.WarmPool.Contraction.Closing.result, Hydra.Controller.WarmPool.Contraction.quiet, Hydra.Controller.WarmPool.Contraction.Closing.at_commit, Hydra.Controller.WarmPool.Contraction.unsynchronized")
A successful scale-down selects a guarded close and a conditional provider write. Given the same checks and successful close, the projected exchange can reach the zero request with only the acknowledgment left. The provider response can still be lost.

Pair that request with the actual comparison at commit. Require that the read version still matches without intervening reuse and the close found no charged assignments and closed the gate atomically. Under the {bpref "warm-pool-gate-publications"}[gate and slot histories], the gate stays closed and no assignment is pending, active or stopping from close through comparison. A fresh grant can still hold a slot. Physical deletion requires {bpref "warm-pool-delayed-deletion"}[separate evidence].
:::

:::proof "warm-pool-zero-commit"
Recover the reconciler’s branch and reduce it through the close. Project the request prefix and use the charge invariant at close. Monotone enrollment fences older issuers. A new authorized opening would require a version change. Without serialization, one writer can publish a delayed readiness result at the still-matching version and permit a start.

In `WarmPool.lean`, delay the zero request, grant new work and replace the scaler. With activation first, the stale zero fails. With zero first, the simulated provider accepts it and SQLite still reports the full charge, a closed gate and no permission. Bypassing activation and reopening directly under the current epoch admits the old executor’s serialized claim at desired zero. The fixture starts no worker process.
:::

:::theorem "warm-pool-actuator-version" (parent := "warm-pool-implementation") (uses := "warm-pool-history, warm-pool-delayed-deletion") (lean := "Hydra.Controller.WarmPool.Lifecycle.Version, Hydra.Controller.WarmPool.Lifecycle.Request, Hydra.Controller.WarmPool.Lifecycle.State, Hydra.Semantics.FencedCell.TwoPhaseCAS.accepted, Hydra.Semantics.FencedCell.TwoPhaseCAS.blocked, Hydra.Semantics.FencedCell.TwoPhaseCAS.handedOver, Hydra.Semantics.FencedCell.TwoPhaseCAS.consumed")
Reserving a provider effect requires a stable version that matches the installation, claimant, owner, revision and observed worker lifetime, including absence. Handoff rejects requests from every previous owner even if the worker is unchanged. A pending request blocks handoff, another reservation and receipt lookup. A successful acknowledgment consumes the version even when the desired state stays the same. The exact request can retrieve the resulting receipt.
:::

:::proof "warm-pool-actuator-version"
Split on the provider state and unfold each comparison. Handoff advances the owner and acknowledgment advances the revision. In either case equality with the earlier value would contradict strict increase. The acknowledgment lemma concerns the result of validating an observation. The actuator is responsible for associating it with the pending request.
:::

:::theorem "warm-pool-actuator-owner-history" (parent := "warm-pool-implementation") (uses := "warm-pool-actuator-version") (lean := "Hydra.Semantics.FencedCell.TwoPhaseCAS.Step, Hydra.Semantics.FencedCell.TwoPhaseCAS.stale_after_handoff, Hydra.Controller.WarmPool.Lifecycle.stale_after_successor_write")
After handoff, the actuator refuses to reserve a request bearing an earlier owner number through any finite sequence of successful reservations, acknowledgments or later handoffs. Immediately after a successor's acknowledgment, the successor can recover its exact receipt and the predecessor's write is still refused. The actuator must separately account for requests already submitted to the provider and keep receipts promised beyond that observation.
:::

:::proof "warm-pool-actuator-owner-history"
Project each stable and pending state to its owner epoch. Reservations and acknowledgments preserve it. A handoff installs the next epoch. Monotonicity of the resulting fencing history excludes the equality required by a new reservation under the old owner.
:::

:::definition "warm-pool-systemd-actuator" (parent := "warm-pool-implementation") (uses := "warm-pool-actuator-version, warm-pool-zero-commit") (lean := "Hydra.Controller.WarmPool.Systemd.Config, Hydra.Controller.WarmPool.Systemd.install, Hydra.Controller.WarmPool.Systemd.acquire, Hydra.Controller.WarmPool.Systemd.inspect, Hydra.Controller.WarmPool.Systemd.provider, Hydra.Controller.WarmPool.Systemd.acknowledged")
One host owns a fixed systemd unit, a fresh installation identity, a protected journal and a permanent lock file. Every actuator process holds that lock through comparison, authorization, recording the pending request, synchronous manager effects, checking the resulting occurrence and publishing the acknowledgment. The caller supplies readiness and authorization. Assume one manager, no outstanding jobs at installation, unique invocation identities, no automatic activation or restart and no independent writer. Process replacement preserves the files. Power loss, storage rollback and host replacement are outside this contract.

The one-guest `managed-warm-actuator` fixture passed at `6f9e0983d` in 100.86 seconds, with cleanup complete at 101.64 seconds. That run provisioned an idle worker with a closed PostgreSQL gate. The tested revision predates the host-turn and lease paths. It checks delayed commands, unchanged-state writes and lost acknowledgments across separate processes. It interrupts the actuator for a separate sentinel before submitting Start and the stock worker actuator after Stop completes. Either unresolved record must block further operations pending independent fencing and repair. An unexpected worker loss also blocks ordinary reconciliation. Neither supervisor exit nor a listening port proves that detached work has joined. This fixture exercises no charged execution, admission handoff or cluster failover.
:::

:::definition "managed-warm-host-turn" (parent := "warm-pool-implementation") (uses := "warm-pool-systemd-actuator, managed-warm-intake, managed-warm-held-visitor") (lean := "Hydra.Controller.WarmPool.Systemd.turn, Hydra.Controller.WarmPool.Systemd.serving")
Use a single protected host for one worker, one claimant and the entire controlled fleet. Give `hydra-scheduler-postgres` the managed visitor configuration plus `actuator` containing the installation nonce, claimant, systemd unit, journal and absolute `systemctl` path. Supply the absolute `ss` path at the top level. Protect the configuration and its directory against replacement. Reserve the permanent `.lock` file beside the journal and set the companion `.desired` file to `running` or `stopped`. Replace intent only with every controller stopped or fenced.

Provision the managed intake, directory and held cursor first. Run `install-managed-host CONFIG` once with an inactive unit and fresh installation. Pass the complete version from `inspect-managed-host CONFIG` as one argument to `reconcile-managed-host CONFIG VERSION --once`. Each finite turn consumes the comparison and acquires a fresh writer epoch even when the goal is unchanged. Reinspect before repeating a pending turn or recovering an uncertain database reply. Stop polling at a stable result. Repeated enrollment can invalidate an in-flight scheduler comparison and require another admission pass. A failed manager acknowledgment can leave an unresolved journal, in which case inspection and reconciliation stop before acquiring another writer epoch. Recovery requires independent fencing and repair.

The actuator holds its lock across owner replacement, intent observation, PostgreSQL enrollment and the entire decision through any synchronous manager effect. This adapter orders directory operations against enrollment on the same writer. Every edit compares the directory revision and checks the current epoch under the pool lock. A delayed withdrawal can therefore fail even when the successor kept the same route and revision. Other providers must establish current authority and the unchanged target at their own effect boundary.

Activation starts behind a closed gate. The next turn checks the exact invocation, main process, cgroup and sole IPv4 listener around local and configured route challenges. Assume exclusive endpoint custody and routing to that worker. Register the actor, open the launch gate and enable intake last. A stop request suspends intake before rereading demand. While charged, keep the same actor, gate and directory available to the existing-grant visitor. A later turn can close the settled gate, drain and withdraw the route and stop the original unit. The managed settlement trigger requires retirement of the exact unused assignment or quiet evidence for its claimed occurrence. An idle observation alone cannot justify physical removal.

The `managed-warm-lifecycle` guest fixture interrupts reconciliation after suspension while a stock Nix build waits. It checks the successor epoch, unchanged charged occurrence, exact join, withdrawal and receipt replay. A separate interrupted Stop challenges the journal guard before another PostgreSQL effect. The `managed-intake` PostgreSQL test delays a directory withdrawal inside an already submitted transaction across takeover. These checks cover operator intent on a fixed host. Automatic demand selection and coordination across hosts remain open.
:::

:::definition "managed-warm-host-transfer" (parent := "warm-pool-implementation") (uses := "managed-warm-host-turn, managed-warm-holder-trace") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Issue, Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease.Issue.valid, Hydra.Controller.WarmPool.Systemd.Comparison, Hydra.Controller.WarmPool.Systemd.Applied")
For a fresh single-claimant installation, supply `issue` to `hydra-managed-warm-setup-postgres`. Protect the issued `controllerTerm` and mount it only for the host controller and admission scheduler. Bind the history and claimant on both paths and the installation nonce on the host. Holder changes preserve the actuator identity. The holder term, local actuator version and PostgreSQL epoch advance independently. Even a refused turn can consume the inspected local version.

The operator independently fences the scheduler, host controller and outstanding manager actions. Keep the worker and original supervisor serving. Atomically replace the protected intent with the exact predecessor term and successor holder in `fromTerm` and `toHolder`. Host turns refuse reconciliation under either assignment. The admission scheduler cannot observe this local file and still needs its own fence. Use `transfer-managed-host CONFIG VERSION NEXT_HOLDER` or `confirm-managed-host` with the same predecessor configuration and a fresh inspection. Both commands check the stable journal and intent under the actuator lock before contacting the writer. Neither requests a manager effect.

The private `handoff_ok` theorem in `HydraSchedulerPostgresMain.lean` follows a successful command from the loaded configuration to the string returned for printing. Assume the configured claimant equality checked at load time. Under the lock, the actuator consumes the exact canonical version. The command reads the configured intent and checks its decoded predecessor against the mounted term and its successor holder against the argument. Transfer requires the {bpref "managed-warm-holder-trace"}[exact transaction reply] followed by a positive comparison. Confirmation proceeds directly to that same comparison. Both return the compact JSON of the exact successor with a strictly greater term number. The actuator’s `Applied` branch for `none` reconfirms the same worker observation before unlocking. It issues neither Start nor Stop.

The trace assumes a protected operator configuration, intent and lock. Database enforcement, physical fencing and delivery of stdout require independent evidence. Success requires a stable journal. An interrupted invocation may have changed the writer even if it returned no receipt.

Keep the intent and external fence until exact positive readback. An interrupted command can leave a database client able to commit. A negative comparison permits only retrying the same handoff while fenced. Mount the independently authenticated successor receipt, restore operator intent and resume only the new controller. A stale scheduler still needs its original term at the grant transaction.

The `leased-native` branch of `ManagedWarmWorkerService.lean` uses stand-ins for systemd and Nix. Its mock build waits for an explicit release through a bounded polling loop. The `managed-warm-lease` guest variant exercises real systemd, sandboxed Nix, artifact inspection and the interrupted Stop. Both interrupt an issuer waiting on a PostgreSQL lock during one charged build. Both check the retained intent, stale and missing assignments with fresh actuator observations, original execution and recovery by the successor. The guest’s second cut leaves an uncertain Stop and challenges both handoff commands. The fixture assumes operator custody of intent and clients. Automatic fencing and writer promotion require separate deployment evidence.

At `c9f42bda0`, the `leased-native` fixture passed on PostgreSQL 18.7. The interrupted issuer’s blocked transaction rolled back. An identical transfer retry confirmed the successor. The original occurrence settled after one mock build, and a replacement worker replayed its receipt.

At `c9f42bda0`, `hydraJobs.nixosTests.managed-warm-lease.x86_64-linux` passed with systemd and sandboxed Nix. The successor settled the original stock build, and a replacement worker replayed the receipt. A separate interrupted Stop left an unresolved journal. Both handoff commands then failed with the database comparison and manager effect list unchanged. The script took 37.06 seconds and cleanup finished at 37.35 seconds.
:::

:::theorem "managed-warm-host-stop" (parent := "warm-pool-implementation") (uses := "managed-warm-host-turn, warm-pool-actuator-version") (lean := "Hydra.Controller.WarmPool.Host.Decision, Hydra.Controller.WarmPool.Host.Owner, Hydra.Controller.WarmPool.Host.decide, Hydra.Controller.WarmPool.Host.Suspended, Hydra.Controller.WarmPool.Host.Withdrawal, Hydra.Controller.WarmPool.Host.Closed, Hydra.Controller.WarmPool.Host.Stopped, Hydra.Controller.WarmPool.Host.absent, Hydra.Controller.WarmPool.Host.stop, Hydra.Controller.WarmPool.Systemd.turn_ok, Hydra.Controller.WarmPool.Systemd.Comparison.version, Hydra.Controller.WarmPool.Systemd.Stopped, Hydra.Controller.WarmPool.Systemd.Applied.stopped")
The {bpref "managed-warm-host-turn"}[host decision] has five outcomes. Only the scheduler translates them into manager commands and CLI replies. Both waiting and requesting Start report `pending`. An available worker reports `running`. An already absent worker and an acknowledged Stop both report `stopped`.

A successful `stopped` reply requires stopped intent and confirmed suspended intake before observing uncharged demand. Suspension either holds already or compares the observed policy revision. With no live actor, the gate is closed and the route absent. The callback requests no manager action.

With a live actor, readiness succeeds before closing at the observed grant generation. Any entry matches that actor and address. An open gate requires that actor and an active entry. Withdraw an already draining entry at its revision, or drain an active entry and withdraw at the next revision. A worker that never registered needs no directory edit. The callback rereads uncharged demand with a closed gate at the same generation, absent intake and absent registration, then confirms readiness again before requesting Stop.

The actuator checks the exact installation, claimant and canonical version under the journal lock. The new owner retains the same revision and actor. For the live case, the actuator reconfirms that occurrence, saves the pending request, calls the synchronous manager with the configured unit, observes absence and saves the acknowledgment before unlocking.
:::

:::proof "managed-warm-host-stop"
Invert the successful IO calls in order. In `HydraSchedulerPostgresMain.lean`, the private `hostTurn_stopped` theorem composes the two results assuming the claimant equality checked on configuration load. It connects the actual intake acquisition to the directory opened on that owner's ordered writer. With an issued term it additionally requires the {bpref "managed-warm-holder-trace"}[authorization and enrollment] of that same term. A successful charged visit returns pending even if it settles the last charge. An interruption after Stop can leave only the pending request. The {bpref "warm-pool-actuator-version"}[pending state] blocks ordinary retry and does not identify which effect occurred.

These are checks at the observed calls. Exclusive manager and listener custody, the correspondence of the serialized database history and the retirement or whole-attempt quiet evidence behind each settlement remain independent obligations.
:::

:::theorem "warm-pool-charged-rebind" (parent := "warm-pool-implementation") (uses := "warm-pool-activation, kubernetes-activation-readiness") (lean := "Hydra.Controller.WarmPool.Contraction.charged_retry, Hydra.Controller.WarmPool.Kubernetes.HotCache, Hydra.Controller.WarmPool.Kubernetes.Refresh, Hydra.Controller.WarmPool.Kubernetes.Reissued, Hydra.Controller.WarmPool.Kubernetes.refresh, Hydra.Controller.WarmPool.Kubernetes.charged_rebind")
A charged observation followed by a serving Pod different from the admitted instance selects a versioned request for one replica, even with expired idle advice. The equation retains errors, including a lost write reply. Reopening requires a second observation.

Suppose the Kubernetes turn returns `activated`. Require that the consumed cache entry for the first version still records one desired replica. The actual merge patch names the pinned Deployment UID, first version, scale revision and one replica. It omits the template. The client checks the reply for a new version, one replica, unchanged activation marker and nondecreasing generation before saving the acknowledgment. Both observations include a Deployment read and a serving inventory. The gate call uses the second eligible Pod UID at a version different from the first.
:::

:::proof "warm-pool-charged-rebind"
Follow the charged branch through the client’s cache swap, random bytes, patch command and acknowledgment check. Recover each Pod from its own inventory. Serialize the provider’s cache across calls, including delivery of the saved revision to the next read. The theorem checks each read separately. Kubernetes must enforce the UID and version at commit. A scaler epoch fences gate updates separately.

In `WarmPool.py`, restart the installed scheduler with one optional worker and no pressure rule. With an existing claim, the simulated provider applies a patch but loses the reply. The original gate remains. A new scaler observes an interim Pod, repeats the conditional write without changing the template, then admits the replacement from the second read. Further restart reports `running`. The SQLite grant, CPU charge and launch claim remain. Without that worker’s charge, the same optional configuration reports `waiting` without a patch.
:::

:::theorem "warm-pool-zero-fence" (parent := "warm-pool-implementation") (uses := "warm-pool-zero-commit, warm-pool-charged-rebind, warm-pool-history") (lean := "Hydra.Controller.WarmPool.Contraction.Separated, Hydra.Controller.WarmPool.Contraction.separated_iff, Hydra.Controller.WarmPool.Contraction.Closing.fenced, Hydra.Controller.WarmPool.Kubernetes.ReissuedAt, Hydra.Controller.WarmPool.Kubernetes.ReissuedAt.separated, Hydra.Controller.WarmPool.Kubernetes.ZeroCache, Hydra.Controller.WarmPool.Kubernetes.ConfiguredClient, Hydra.Controller.WarmPool.Kubernetes.zeroReply, Hydra.Controller.WarmPool.Kubernetes.sendZero, Hydra.Controller.WarmPool.Kubernetes.closing_zero, Hydra.Controller.WarmPool.Kubernetes.fenced_zero")
In one provider object’s ordered history, versions never recur after a change iff every observed change separates all versions through the first observation from all versions from the second onward. An idle close sends zero with the version from its own read. If that read occurred no later than the first observation, the request’s precondition fails at every comparison from the second observation onward.

For the installed Kubernetes provider, match the configured claimant and follow the idle turn through its successful gate close. Assume the cache allocated for this provider returns the read version on consumption and nonce generation succeeds. The remaining computation runs the configured client with a merge patch for the pinned Deployment UID, that version, a scale revision and zero replicas. It leaves the template and activation label untouched. The equation includes command failures and the acknowledgment checks. It does not require a successful reply.

For a Kubernetes reissue requesting one replica, use the version consumed by the patch and the changed version in its checked acknowledgment. Pair them in order on the same cluster, namespace, name and Deployment UID. Under version non-reuse and comparison at commit, the earlier zero cannot take effect after that change, even across subsequent scaler replacements. This exclusion already holds before the readiness check that permits reopening.
:::

:::proof "warm-pool-zero-fence"
Reduce the provider call through cache consumption and nonce generation. A zero request never selects template rotation. The remaining process call includes the compact patch and JSON output flag. Delivery and the provider’s comparison at commit are separate premises.

An equal version at the two outer cuts forces equality throughout the interval. Conversely, a version that returns after a change contradicts separation across that change.

In `WarmPool.py`, snapshot the closed gate and simulated Deployment as the installed scheduler’s zero patch arrives. Give the worker a fresh grant. On a copy the captured patch still succeeds. In the delayed branch a successor writes one, loses the answer and leaves the gate closed. The fixture observes the version change directly in the provider and checks that it rejects the saved patch. Another successor writes one again, checks a new Pod under the same template and admits its UID. The old Pod’s delayed claim fails and the new Pod claims once. The same zero still fails and replay finds the charged winner and consumed permission.

On two isolated copies, change only the Deployment UID or advance the version through the successor’s write. The original request fails both comparisons. Replacing just the mismatched precondition with the current value lets the old intent contract the wrong object or undo the successor’s write.

The fixture supplies Pod turnover independently. Scaler replacement alone need not change the Pod UID. A lost response alone leaves the provider effect unknown. A zero already committed before the version change can still have delayed physical effects.
:::

:::theorem "warm-pool-deployment-takeover" (parent := "warm-pool-implementation") (uses := "warm-pool-history") (lean := "Hydra.Controller.WarmPool.Kubernetes.stale_after_takeover")
For one pinned Deployment, let ledger epochs increase or stay fixed and let a version persist only until the next change. A writer reads a version before checking its epoch. A successor changes the version after acquiring a higher epoch. At every subsequent commit comparison, either the old writer failed its epoch check or its read version differs from the current version. This also covers a delayed request to install ownership.
:::

:::proof "warm-pool-deployment-takeover"
A successful old epoch check must precede the successor’s change. Matching the earlier read version at commit would force that version to persist through the change. A writer reading after the change instead fails the ledger check.

Changing only the ledger epoch leaves the earlier version valid. A zero request sent before enrollment could then succeed afterward. Conversely, checking the ledger only before reading the Deployment would let a paused writer pick up the successor’s version.
:::

:::definition "warm-pool-deployment-install" (parent := "warm-pool-implementation") (lean := "Hydra.Controller.WarmPool.Kubernetes.takeover")
The opt-in constructor takes one enrollment’s epoch, ledger and complete validated roster. Stop all unfenced writers and their retry loops before switching. For each pinned UID, history and scope, read the Deployment, check the issuing ledger and conditionally patch only the owner label using that UID and version. Require a changed version, the requested epoch and unchanged specification. Writers check the label on reads and replies, and check the ledger again before submitting their cached version.

Release writers only after every target acknowledges and every claimant passes a final ledger check. On partial installation or lost acknowledgment, start a fresh enrollment without rolling back installed labels. An unfenced target can still accept the old request during the transition. These checks neither cancel earlier physical effects nor establish readiness.
:::

:::theorem "warm-pool-readmission" (parent := "warm-pool-implementation") (uses := "warm-pool-zero-fence, warm-pool-charged-rebind, warm-pool-gate-publications, warm-pool-projection") (lean := "Hydra.Controller.WarmPool.Kubernetes.GuardedReopen, Hydra.Controller.WarmPool.Kubernetes.guarded_reopen, Hydra.Controller.WarmPool.Kubernetes.Readmission, Hydra.Controller.WarmPool.Kubernetes.readmission, Hydra.Controller.WarmPool.Kubernetes.gates, Hydra.Controller.WarmPool.Kubernetes.guardedUpdate, Hydra.Controller.WarmPool.Kubernetes.Readmission.refines, Hydra.Controller.WarmPool.Kubernetes.grant_before_fence")
For a charged worker with a serving Pod outside its current admission, take a successful Kubernetes activation with the hot cache above and a ledger opened by the SQLite adapter. The projected activation reopens for the eligible Pod from the second observation. Both observations can identify the same Pod. The pinned SQLite commands enroll the roster at the sampled counter plus one and request that Pod UID under the same epoch for that claimant.

Pair both clients’ observations with one Deployment history, including the namespace and UID. The client wrappers may differ. Order the old read and idle close before replacement enrollment, then the new reads before the gate update. Assume no version reuse. In one valid active SQLite history, assume nondecreasing epochs, a sampled counter at least as large as the claimant epoch, atomic enrollment retaining the binding and an atomic guarded update returning the reported change count. The enrollment and successful reopening give two gate moves. The resulting row binds the UID from that observation at the successor epoch. From the second read onward the old zero request fails a version comparison at commit.
:::

:::proof "warm-pool-readmission" (uses := "warm-pool-retirement-limits")
Follow the SQLite adapter through the absolute database path, gate checks, epoch query, enrollment and guarded update. A stale owner would return zero changes even if the same Pod were already bound. The observed one change forces current ownership. Project the row to its open bit and use the second serving observation to identify the reopening. The changed version separates the earlier zero from later comparisons.

The {ref "warm-worker-checks"}[K3s directory test] delays the old client’s command. A fresh grant alone leaves its dry run valid. After readmission Kubernetes rejects the same patch while the build holds capacity. The counterexample permits a grant behind the closed gate while the earlier version still matches. This leaves the physical effects of {bpref "warm-pool-delayed-deletion"}[an already accepted deletion] open.
:::

:::theorem "warm-pool-correspondence" (parent := "warm-pool-implementation") (uses := "postgres-warm-pool-ledger, warm-pool-readmission, warm-pool-deployment-takeover, warm-pool-deployment-install, warm-pool-zero-fence, warm-pool-charged-rebind, warm-pool-zero-commit, warm-pool-inspection, warm-pool-inspection-match, warm-pool-fleet-turn, kubernetes-activation-readiness, activated-worker-claim, baseline-published-poll, warm-pool-delayed-deletion, named-replacement-bind, named-staged-start, worker-execution-refinement, managed-warm-pod-worker, managed-warm-host-stop, managed-warm-holder-trace, managed-warm-host-transfer, managed-warm-scheduler-polling, warm-pool-actuator-owner-history, superseded-host-capacity") (tags := "open-obligation")
*Open obligation.* Identify inspected histories and prove read-only observation. Derive ordered histories from {bpref "warm-pool-projection"}[projected turns], SQLite enrollments, claims and provider writes across uncertainty and restart. Charge all pending permissions and attempts. Justify version, readiness and template transitions. Restrict deletion to intended old instances. Bind permission issue through use to the current worker and SQL history. Establish the {bpref "activated-worker-claim"}[retained gate and matching claim] at handoff. Cover delayed calls reaching old listeners and competing claims between {bpref "named-replacement-bind"}[replacement] permission and dispatch reads. Attribute and preserve imported or reused inputs. Account for repeated staging by superseded Pods and daemon work surviving worker loss.

For Deployment takeover, match each ledger and epoch to the same complete roster. Establish that every writer follows this protocol, that neither history rolls back and that Kubernetes compares the pinned UID and version at commit. Show how each installation acknowledgment witnesses the change in the comparison theorem.

For the {bpref "managed-warm-pod-worker"}[scoped worker Pod], connect the trusted launch identity to the scaler’s admitted Pod and the directory’s serving endpoint. Exercise a stale process during the current Pod’s hold. Exclude delegated execution and reconcile loss before durable join separately from a normally completed occurrence.

For elastic host capacity, authenticate the caller, provider receipt and host incarnation. Recheck the retained intent when committing membership. Delay a previously submitted scaling call across takeover. Checking the owner before sending the call still permits late effects. Fence or reconcile outstanding provider writes before the successor can act.

The {bpref "warm-pool-charged-rebind"}[charged turn] covers a charge already observed. A new grant after an idle close can still precede a delayed zero write before the {bpref "warm-pool-zero-fence"}[version fence]. Excluding even a desired zero during that new hold requires ordering grants against provider commits or fencing the pending write. Another demand read alone leaves a gap.

For the {bpref "warm-pool-zero-commit"}[conditional zero], align the slot history with the actual SQLite transactions and serialize gate effects through reply loss. A Deployment read and a later Pod list can straddle another writer’s scale-down. Justify readiness at use and keep all provider writers within the protocol.

For the {bpref "managed-warm-host-stop"}[fixed-host stop], show that the observed actuator lifetime and acquired writer epoch continue to govern the actual unit and ledger through the manager effect. Show that suspending intake preserves service for existing grants and that withdrawal waits for whole-attempt quiescence. For {bpref "managed-warm-host-transfer"}[explicit holder handoff], connect the {bpref "managed-warm-holder-trace"}[term comparison] to the actual transaction and manager histories. Establish the external fence over the former host controller, admission scheduler and outstanding manager effects. Require positive readback after an uncertain transfer and preserve the confirmed successor through the next admission.

For each {bpref "managed-warm-scheduler-polling"}[managed scheduler pass], match the reopened registration and ledger histories to their persisted cursors across restart. Pair concurrent turns with requests and replies. Justify pressure population, clocks and restart continuity. Match network exchanges and file reads to writes across publication failure, stale reads and lost replay state. Prove service under explicit provider, routing, retry and settlement assumptions.
:::
