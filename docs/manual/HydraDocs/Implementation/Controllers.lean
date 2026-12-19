import HydraWorkerRpc.Grpc
import HydraNotificationsJsonLaws.Journal
import HydraWebGatewayLaws.Jobsets.NamedResult
import HydraWebGatewayLaws.Jobsets.NamedPublication
import HydraSystemLaws.Web.Jobsets.NamedPublication.History
import HydraSystemLaws.Web.Jobsets.NamedPublication.Enrollment
import HydraSystemLaws.Web.Jobsets.NamedPublication.Receiving
import HydraSystemLaws.Web.Jobsets.NamedPublication.Trigger
import HydraWebGatewayLaws.Jobsets.ShardAllocation
import HydraWebGatewayLaws.Jobsets.InvocationAllocation
import HydraWebGatewayLaws.Jobsets.ScopedRegistration
import HydraWebGatewayLaws.Jobsets.CatalogSql
import HydraWorkerRpcLaws.NamedObservation.Replay
import HydraWorkerRecoveryPostgres.Routing
import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorker.ReservationScope.Core
import HydraCompletionApi.Execution
import HydraCompletionApi.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.Evidence
import HydraDirect.Controller
import HydraDirectLaws.Controller
import HydraNixLaws.Realization
import HydraQueue.NamedEvaluationMaterialization.PlacementSet
import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Reconciliation
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm.Group
import HydraQueuePostgresLaws.Runtime.RegistrationAdmission.ManagedWarm.Dispatch
import HydraQueuePostgres.RegistrationAdmission.PlacementSet
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmission.EvaluationEnrollment
import HydraAdmission.EvaluationEnrollment.Selection
import HydraRegistry.EvaluationWork
import HydraRegistry.JobsetRunRegistry.Allocation
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import HydraRegistryRpcLaws.JobsetRunRegistry.Latest
import HydraRegistryRpcLaws.JobsetRunRegistry.History
import HydraRegistryRpcLaws.JobsetRunRegistry.Lookup
import HydraRegistryRpcLaws.JobsetRunRegistry.Page
import HydraSystemLaws.Delivery.NamedDelivery.Publication.Managed
import HydraDeliveryNix.NativePublication
import HydraDeliveryNixLaws.NativePublication
import HydraDeliveryNixLaws.NamedDelivery.Publication.Managed
import HydraDeliveryPostgres.NamedDelivery.Managed
import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryPostgres.NamedDelivery.Managed.GroupIssue
import HydraNixExecutionLaws.NixExecutionBoundary.Positive
import HydraDeliveryPostgres.NativePublication
import HydraDeliverySQLite.NativePublication
import HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import HydraNotificationsLaws.Notifications.BuildDecisions
import HydraNotificationsLaws.Notifications.Refinement
import HydraNotificationsPostgres.Postgres
import HydraNotificationsSQLite.SQLite
import HydraNotificationsSQLite.BuildDecisions
import HydraSystemLaws.Queue.BuildIngress.Acknowledgment
import HydraSystemLaws.Queue.BuildIngress.Binding
import HydraSystemLaws.Queue.BuildIngress.Correlation
import HydraQueueRpcLaws.BuildIngress.Default
import HydraSystemLaws.Queue.BuildIngress.Grant
import HydraQueueRpcLaws.BuildIngress.Grpc
import HydraSystemLaws.Queue.BuildIngress.Replay
import HydraSystemLaws.Queue.BuildIngress.SQLite
import HydraQueueRpcLaws.BuildIngress.Served
import HydraQueueRpcLaws.BuildIngress.Receive
import HydraQueueLaws.NamedEvaluationConsumer.Direct
import HydraWeb.Jobsets.Notifications
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistryStorageLaws.JobsetReplay
import HydraRegistryStorageLaws.JobsetTransfer
import HydraAdmission.PreparedGrant
import HydraDelivery.PublicationDispatch
import HydraRegistryLaws.Reconcile
import HydraAdmission.Recoverable
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraDelivery.RetainedPublication
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraAdmissionSQLite.SharedRealization
import HydraRegistryLaws.StandingEvaluation
import HydraJobsetApi.ActivityObservation
import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraJobsetApi.Service
import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import HydraQueueLaws.Registry.Protocol.JobsetRegistration.Realization
import HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import HydraDirect.Scheduler
import HydraDirectLaws.Scheduler
import HydraStore.Retention
import HydraStoreNixLaws.Retention
import HydraStore.VerifiedTransfer
import HydraStoreNixLaws.VerifiedTransfer
import HydraTransport.Grpc
import HydraTransport.Grpc.Replay
import HydraTransportLaws.Grpc.Replay
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.AttemptLogs
import HydraWebGatewayLaws.Http.Endpoint
import HydraWebGatewayLaws.Http.Historical
import HydraWebGatewayLaws.Http.Observation
import HydraWebGatewayLaws.Http.ReadRecovery
import HydraWebLocal.Jobsets
import HydraWebLocalLaws.Jobsets.DirectProfile
import HydraWebLocalLaws.Jobsets.OutputPath
import HydraWebLocalLaws.Jobsets.Inventory
import HydraWebLocalLaws.Jobsets.Timing
import HydraWebGatewayLaws.Jobsets.SelectedPublication
import HydraWebGatewayLaws.Jobsets.Publication
import HydraWebGatewayLaws.Jobsets.Scoped
import HydraWebGatewayLaws.Jobsets.NamedCatalog
import HydraWebGatewayLaws.Jobsets.Verdict
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.DurableEvaluator
import HydraWeb.Jobsets.Gateway
import HydraWebGatewayLaws.Jobsets.GatewayObservation
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWebLocalLaws.Jobsets.LocalObservation
import HydraWebGatewayLaws.Jobsets.NativeAttribution
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Display
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import HydraWebGatewayLaws.Jobsets.NativeAttribution.History
import HydraWebGatewayLaws.Jobsets.NativeAttribution.Inventory
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Family
import HydraRegistryStorageLaws.RealizationInventory
import HydraWebGatewayLaws.Jobsets.NativeAttribution.Open
import HydraWebGatewayLaws.Jobsets.NativeAttribution.Start
import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Retained
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Completion
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Caller
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Policy
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Recovery
import HydraWeb.Jobsets.NamedCatalog
import HydraWeb.Jobsets.NamedQueue
import HydraWeb.Jobsets.NamedResult
import HydraWeb.Jobsets.PostgresCatalog
import HydraWebLocal.Jobsets.Timing
import HydraWeb.Jobsets.NativeAdmission
import HydraWebGatewayLaws.Jobsets.NativeRegistration
import HydraWebGatewayLaws.Jobsets.NotificationBackend
import HydraWebGatewayLaws.Jobsets.NotificationSource
import HydraWebGatewayLaws.Jobsets.NotificationDelivery
import HydraWebGatewayLaws.Jobsets.NotificationService
import HydraWebGatewayLaws.Jobsets.NotificationWriter
import HydraWeb.Jobsets.NativeWorker
import HydraWeb.Jobsets.PostgresMode
import HydraWeb.Jobsets.Publication
import HydraWeb.Jobsets.ReadDetail
import HydraWebGatewayLaws.Jobsets.ReadObservation
import HydraWeb.Jobsets.Recovery
import HydraWeb.Jobsets.Remote
import HydraWeb.Jobsets.Scoped
import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraQueuePostgresLaws.Runtime.NamedEvaluationMaterialization.Group.Observation
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraQueuePostgresLaws.Runtime.NamedEvaluationMaterialization.Roster.Comparison
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupPoll
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import HydraWeb.Jobsets.SQLiteMode
import HydraWebGatewayLaws.Jobsets.ScheduledRead
import HydraWeb.Jobsets.SharedResult
import HydraWebGatewayLaws.Jobsets.SharedResult
import HydraSystemLaws.Web.Jobsets.SharedRefusal
import HydraSystemLaws.Web.Jobsets.ReservedPublication
import HydraWebGatewayLaws.Jobsets.UnreservedResolution
import HydraWebGatewayLaws.Jobsets.DecisionStatus
import HydraWebLocal.Jobsets.Inventory
import HydraWeb.Jobsets.Verdict
import HydraSystemLaws.Web.Jobsets.PublicationReads
import HydraSystemLaws.Web.Jobsets.PublicationReads.Capture
import HydraSystemLaws.Web.Jobsets.PublicationReads.Run
import HydraSystemLaws.Web.Jobsets.PublicationReads.Selected
import HydraSystemLaws.Web.Jobsets.PublicationReads.Http
import HydraSystemLaws.Web.Jobsets.PublicationReads.Trigger
import HydraSystemLaws.Web.Jobsets.PublicationReads.Substitution
import HydraWeb.Jobsets.SelectedPublication
import HydraWebLocalLaws.Jobsets.Refusal
import HydraWebLocal.Jobsets.OutputPath
import VersoBlueprint
import VersoManual
import HydraAdmissionLaws.PreparedGrant
import HydraDeliveryPostgresLaws.NamedDelivery.Journal
import HydraDeliveryPostgresLaws.NamedDelivery.Journal.Group
import HydraDeliveryPostgresLaws.NamedDelivery.Managed
import HydraDeliveryPostgresLaws.NamedDelivery.Managed.GroupIssue
import HydraDeliveryPostgresLaws.NamedDelivery.Managed.PlacementSet
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Group
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ScheduledObservation
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Discovery
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.GroupObservation
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Poll
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.ScheduledReserve
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Selection
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.Result
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission.PlacementSet
import HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import HydraWebGatewayLaws.Jobsets.IetsDurableEvaluator
import HydraWebGatewayLaws.Jobsets.NamedQueue
import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
import HydraWebGatewayLaws.Jobsets.NativeWorker
import HydraWebGatewayLaws.Jobsets.Notifications
import HydraWebGatewayLaws.Jobsets.Remote
import HydraNotificationsSQLiteLaws.BuildDecisions

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Controllers and jobsets" =>

Local acceptance starts or joins a run. A {bpref "typed-gateway-registration"}[durable receipt] confirms registration. Scheduling, execution and publication have separate observations. See {ref "scheduled-cross-host-checks"}[cross-host replay].

:::table +header
* * Operation
  * Implementation
  * Limit
* * Admit an output
  * {bpref "single-job-controller"}[One-shot controller]
  * Path may be unknown
* * Register a trigger
  * {bpref "typed-gateway-registration"}[Durable gateway]
  * Scoped token
* * Recover a run
  * {bpref "routed-trigger-registration"}[Registry client]
  * One logical history
* * Read scheduled work
  * {bpref "web-named-queue"}[Named queue]
  * Original grant
* * Confirm publication
  * {bpref "gateway-retained-publication"}[Gateway]
  * Current evidence
* * Retry dispatch
  * {bpref "bounded-dispatch-reconciliation"}[Reconciler]
  * Bounded pass
:::

# One-shot controller, scheduler, and agent
%%%
tag := "one-shot-controller"
%%%

:::group "one-shot-roles"
One-shot Lean roles
:::

The {ref "admission-interface"}[scheduler] checks one job and output.

:::theorem "selected-job-admission" (parent := "one-shot-roles") (uses := "discovery-observation, accepted-report-preservation, report-table-refinement") (lean := "Hydra.Scheduler.admit_iff, Hydra.Scheduler.admit_finish")
With matching source, admission holds exactly for a positive job declaring the selected output, even without a known path. Sealing and coverage certification preserve the result.
:::

:::definition "controller-with-evaluator" (parent := "one-shot-roles") (uses := "evaluator-report-interface, report-table-refinement") (lean := "Hydra.Controller.runWith, Hydra.Controller.BackendResult")
The evaluator must serialize callbacks and finish delivery before returning or raising an I/O error. Until a task is selected, each fresh binding exposes the table to admission under caller-supplied source attribution. At most one task starts, before observer notification. Equal duplicates change nothing. Conflicts preserve the binding and raise a consumer error. On either evaluator exit the controller seals without coverage, waits for admitted observers and joins the selected task. It returns the evaluation and work outcomes separately.
:::

:::theorem "controller-sealed-reports" (parent := "one-shot-roles") (uses := "controller-with-evaluator") (lean := "Hydra.Controller.sealed_reports")
Every offer to the sealed table returns the closed disposition. Any finite sequence of further offers leaves the table unchanged.
:::

The controller serializes admission and sealing for one invocation. Observers run outside the lock. The `ControllerLifecycle` fixture holds an observer across evaluator exit and checks that late delivery fails. Completion still depends on observers and workers returning.

:::definition "single-job-controller" (parent := "one-shot-roles") (uses := "controller-with-evaluator, selected-job-admission, iets-evaluation-backend") (lean := "Hydra.Controller.runOne, Hydra.Controller.RunResult")
For one job and output, the report callback can start a separate Lean task during one `iets` invocation. The caller provides source attribution.
:::

`hydra-run controller` can overlap the {bpref "nix-realization-agent"}[Nix task] with evaluation and waits for both. `schedule` and `agent` expose separate JSON operations. Realization takes one store selector, evaluation its own store arguments. The registration VM completes two sequential builds before sealing. Later usability requires destination evidence.

# Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

## What the gateway shows

In the {ref "local-hydra-deployment"}[local example], open *Projects*, then *local*, then *hello*. Choose *Evaluate jobset* and refresh. On the *Builds* tab, select `greeting` for job history or `out` for the build and its *Build steps* tab.

:::table +header
* * Task
  * Gateway evidence
  * Still missing in gateway mode
* * Find a project
  * Browse jobsets, latest evaluations and reported build counts. Search projects, jobsets and reported builds.
  * Projects without jobsets, project descriptions and creation
* * Configure a jobset
  * Read the source, enabled state and selected outputs.
  * Edit inputs, clone or delete
* * Inspect an evaluation
  * Open retained runs and compare selected outputs, statuses, source strings and derivation paths. Each run shows its own diagnostics and publication observations. Scheduled jobsets with restart support can accept a retained run as the parent of a new evaluation.
  * Full job and input changes, comparisons across jobsets
* * Follow a job
  * Currently selected outputs and {bpref "jobset-job-page-exchange"}[selections by run], with reported builds when available
  * All evaluated jobs, aggregate constituents and charts
* * Inspect build steps
  * Optional {bpref "jobset-local-progress"}[live local steps], numbered activity pages on linked builds, {bpref "jobset-log-exchange"}[local derivation logs], opt-in {bpref "jobset-attempt-discovery"}[direct attempt logs] and {bpref "jobset-attempt-result"}[archived command results on build steps, via API or CLI]
  * Live progress and attempt logs from remote workers, ordering and step comparisons across builds
* * Check status
  * Latest counts, {bpref "jobset-catalog-exchange"}[work across runs], configured executors, {bpref "scheduled-roster-projection"}[scheduler routes], {bpref "scheduled-route-observation"}[named worker replies], {bpref "scheduled-proposal-view"}[proposal order], {bpref "scheduled-route-holds"}[held grants per route], {bpref "scheduled-route-load"}[measured populations] and shared queue capacity
  * Global queue order, continuous worker liveness and actual machine load
* * Trace dependencies
  * Derivation and output paths and optional {bpref "jobset-declared-inputs"}[declared direct inputs] through the local API and build page
  * Transitive and dynamic build dependencies, runtime references and reverse links
* * Obtain a result
  * {bpref "gateway-retained-publication"}[Publication and retention] when checked
  * Product downloads, channels and cache access
:::

The local gateway reads structured diagnostics alongside the result of the selected Nix build. By default, once the client returns, the gateway reports build, substitution and copy starts in order. A failed dependency can close before the requested derivation starts. The step list omits raw log messages and store addresses.

A missing trace means the service supplied no step information. An empty trace records zero observed starts. Neither establishes a cache hit. Closing a step alone gives no verdict. The gateway also lacks reproduction instructions and controls to keep, cancel, restart or reprioritize builds. Account management and administration remain outside the local gateway.

## From a trigger to a durable run

:::definition "jobset-web-gateway" (parent := "jobset-web-implementation") (uses := "jobset-gateway-session, jobset-activity-attribution, controller-with-evaluator, selected-job-admission") (lean := "Hydra.Web.Jobsets.openWith, Hydra.Web.Jobsets.openService, Hydra.Web.Http.serve")
The local service lists jobsets, retains runs in memory and coalesces active triggers. Selected work can start on its report. Evaluation and build statuses remain separate. An inconclusive worker observation leaves the build `unconfirmed`. A {bpref "jobset-activity-attribution"}[step] belongs to one observed build in a run.

The IPv4 loopback gateway returns 409 for a disabled trigger. The {ref "lean-web-deployment"}[Perl site] checks loopback access and request origin. The deployment must restrict access to authorized callers.
:::

:::theorem "jobset-declared-inputs" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, jobset-history-http-body, nix-realization-agent") (lean := "Hydra.Store.Realization.observeBuild_declaration, Hydra.Store.Realization.Bundle.selectOutput_declaration, Hydra.Web.Jobsets.ObservedRealization.inputs_exact, Hydra.Jobset.RunDetail.inputs, Hydra.Web.Http.Historical.inputKey?, Hydra.Web.Http.Historical.inputs, Hydra.Web.Http.Observation.inputs_exact, Hydra.Web.Http.Observation.inputs_returned, Hydra.Web.Http.Observation.inputs_body")
The checked Nix report retains the entry for its derivation in the version 4 document. Selecting an output preserves that entry. When the local projection succeeds, it gives every declared source and direct input derivation with its required output names, keyed by the admitted invocation and selection.

A successful non-null input reply before serialization requires a parsed key and a checked run read. The run must contain exactly one matching configured selection and one matching build. Its retained citation must agree with the requested project, jobset, epoch, invocation, segmented job name and output, and with the successful build's derivation and result paths. Given this checked read and positive projection, the installed GET handler returns the corresponding JSON bytes.
:::

Set `localBuildInputs` to `true` to retain these declarations in the process-local service without a worker pool. Retention defaults to off and stays off with a pool. Restrict access to callers authorized to see input paths. Use `GET /api/v1/jobsets/{project}/{name}/inputs/{epoch}/{id}/{selection}` with a canonical decimal run ID and a percent-encoded selection JSON object such as `{"name":["a.b"],"output":"out"}`. Ordinary build JSON stays unchanged.

To share these paths with every web reader, set `HYDRA_JOBSET_BUILD_INPUTS=1` on the Perl web process. It defaults to off. Retaining the declaration on the private gateway alone leaves the browser route disabled. On a successful build with a result path, choose *Declared build inputs* to inspect source paths, direct derivations and required output names.

The web client reads the historical build again and checks the input reply against its full key, derivation and output path. These reads can occur at different times. The client rejects declarations over 1 MiB or more than 4096 source paths, derivations and output names combined. It never presents a partial list as complete.

Empty arrays report a known empty declaration. A retained build without usable evidence, including a nested dynamic requirement, returns `inputs` set to `null`. Missing runs and missing or ambiguous builds return distinct 404 codes. The caller relies on a faithful service history, a complete authenticated derivation document and delivery of the response. A provider that omits a source from an otherwise valid document can hide that edge. These declarations alone establish no realized store references.

:::theorem "direct-worker-refusal" (parent := "jobset-web-implementation") (uses := "direct-gateway-placement, jobset-web-gateway, request-resolution") (lean := "Hydra.Controller.JobsetDispatch.Pool.supports, Hydra.Controller.JobsetDispatch.Pool.dispatch_failed_iff, Hydra.Web.Jobsets.Runtime.observeBundleFrom_failed_iff, Hydra.Web.Jobsets.Config.runtime_failed_iff, Hydra.Web.Jobsets.Runtime.realize_forgets_failure")
For a gateway configured with a successfully opened {bpref "direct-gateway-placement"}[direct pool], `observeBundleFrom` returns `failed` exactly when the selected origin reports a required system for the admitted job and output that no configured worker supports. The origin can be the default store or an explicit one.

Two callbacks can return the same message with `failed` and `unconfirmed`. The throwing `realize` helper erases the distinction.
:::

:::theorem "direct-scalar-request-resolution" (parent := "jobset-web-implementation") (uses := "direct-worker-refusal, guarded-completion-preserves-decisions") (lean := "Hydra.Web.Jobsets.UnreservedResolution.no_assignment, Hydra.Web.Jobsets.UnreservedResolution.unconfirmed, Hydra.Web.Jobsets.UnreservedResolution.refused, Hydra.Web.Jobsets.UnreservedResolution.retained_first_assignment, Hydra.Web.Jobsets.UnreservedResolution.retry_acknowledged")
Follow the direct gateway without a publication adapter through reservation and first assignment. An unconfirmed observation updates the diagnostic and clears local activity without offering a terminal decision. An explicit refusal offers failure for the acquired key and assignment. The configured direct pool supplies that refusal only after reading a requirement its inventory cannot satisfy.

With a retained pending assignment, a faithful scalar authority rejects another first assignment. The replacement acknowledges the branch without dispatch or resolution. The assignment guard preserves pending status while the outcome is unknown. Recovering its outcome requires an observation of the original attempt under the accepted policy.
:::

:::theorem "shared-direct-refusal" (parent := "jobset-web-implementation") (uses := "direct-worker-refusal, request-evidence-guard, request-policy-substitution") (lean := "Hydra.Web.Jobsets.SharedRefusal.Demand, Hydra.Web.Jobsets.SharedRefusal.selection, Hydra.Web.Jobsets.SharedRefusal.selected, Hydra.Web.Jobsets.SharedRefusal.policy, Hydra.Web.Jobsets.SharedRefusal.citation, Hydra.Web.Jobsets.SharedRefusal.noted, Hydra.Web.Jobsets.SharedRefusal.Acknowledged, Hydra.Web.Jobsets.SharedRefusal.pending, Hydra.Web.Jobsets.SharedRefusal.classified, Hydra.Web.Jobsets.SharedRefusal.lost_support, Hydra.Web.Jobsets.SharedRefusal.noExtra_iff")
Follow `buildShared` through dispatch, decoding, selection, the cancellation check, acquisition of a fresh launch claim and the start of local activity. After an unconfirmed observation the remaining calls record the diagnostic and clear local activity. The caller returns false.

For a typed refusal by the configured pool, the origin read identifies the unsupported system. The caller returns true exactly when resolution reports a commit or replay for the lease, release of that assignment returns either Boolean and local bookkeeping finishes at the reported state. A missing reply can hide a commit. A release reply alone cannot establish physical quiescence.

Under the refusal policy, that same read warrants a failure proposal exactly when the generation and demand match, the intent names the parent attempt and the originally accepted inventory lacks support. For the same request and read, a replacement inventory permits no extra decisions under this refusal-only policy exactly when it preserves support for the returned requirement.

With one worker, changing its advertised system from x86-64 Linux to AArch64 Linux can turn the same x86-64 requirement into a refusal. Version 1 of the shared store binding omitted this inventory.
:::

:::theorem "shared-direct-policy" (parent := "jobset-web-implementation") (uses := "shared-direct-refusal, shared-gateway-completion-calls") (lean := "Hydra.Web.Jobsets.SharedResult.binding, Hydra.Web.Jobsets.SharedResult.same_support, Hydra.Web.Jobsets.selectedForShared, Hydra.Web.Jobsets.SharedRefusal.not_selected, Hydra.Web.Jobsets.Config.requirement_error, Hydra.Web.Jobsets.SharedRefusal.unavailable, Hydra.Web.Jobsets.SharedRefusal.noExtra, Hydra.Web.Jobsets.SharedRefusal.retained_refusal, Hydra.Web.Jobsets.SharedRefusal.succeeded")
Version 2 binds the default origin, store directory and sorted set of supported systems when a direct pool is configured. An absent pool has its own encoding. Two successful encodings with the same bytes give the same support answer for every system. A replacement may change worker names or capacity. For the same requirement read it admits no additional refusal.

A different parent attempt or missing selected output stops the caller before it can acquire or recover a grant. After fresh acquisition a failed requirement read makes the caller record the diagnostic and return false without calling resolution or release. A positive requirement read for an unsupported system justifies refusal under the original support policy exactly when the key and demand match. A successful build acknowledgement after an output observation requires the checked output path, worker attribution from the runtime, matching work descriptor and completion calls for this lease.
:::

The SQLite opener rejects version 1. Keep its historical receipts with their original registry. New decisions require separate provisioning or an audited migration establishing the accepted policy for outstanding work. The history fixture checks that a rejected upgrade preserves the original result and that a changed origin, derivation, ordinal or output keeps only the raw terminal status.

{bpref "request-policy-refinement"}[Deployment] must link the accepted generation to the parent, ordinal and report bytes, maintain the bound registry through use, and trust the store’s observations. A pending claim requires independent recovery evidence. Reopening it gives no permission to relaunch.

:::theorem "reserved-publication-policy" (parent := "jobset-web-implementation") (uses := "shared-direct-policy, reserved-selection-publication") (lean := "Hydra.Web.Jobsets.SharedResult.reservedBinding, Hydra.Web.Jobsets.ReservedPublicationRecovery.read_binding, Hydra.Web.Jobsets.ReservedPublicationRecovery.same_binding, Hydra.Web.Jobsets.ReservedPublicationRecovery.not_selected, Hydra.Web.Jobsets.ReservedPublicationRecovery.noExtra, Hydra.Web.Jobsets.ReservedPublicationRecovery.retained_refusal")
Before acquiring or recovering a grant, the direct reserved gateway checks the parent attempt, the full job name and the requested output against the retained selection. The output must also occur in the report.

Version 1 of the reserved publication binding pairs the exact destination bytes with the {bpref "shared-direct-policy"}[version 2 direct policy]. Each successful encoding decodes to both components. For a configured worker pool, reopening with the same bytes preserves the declared set of supported systems. Worker names, endpoints, order and capacity may change subject to the pool limits. The set describes the accepted capability policy independently of which machines are online.

After fresh acquisition, a refusal from the configured runtime identifies a successful requirement read at the selected origin and a system outside the original set. Under the refusal policy this evidence warrants failure exactly when the generation and demand match. A positive reply requires an acknowledged resolution and a release reply for that lease.

In `WebRetainedPublication.lean`, a replacement combines two workers into one with more slots and the same platforms. Removing support for the registered job’s platform prevents startup before any grant.
:::

The SQLite gateway rejects an older destination-only binding. Fence older writers and preserve the original registry, destination and store identities. The fixture uses the lower-level destination binding to recover an already issued claim with its exact retained preparation and read its historical receipt. This grants no permission for a new launch. New work requires a separately provisioned authority or an explicit audited migration establishing the accepted policy for outstanding requests.

:::theorem "reserved-publication-recovery-result" (parent := "jobset-web-implementation") (uses := "reserved-publication-policy, shared-direct-refusal, reserved-selection-publication, shared-gateway-completion-calls") (lean := "Hydra.Web.Jobsets.ReservedPublicationRecovery.forwards, Hydra.Web.Jobsets.ReservedPublicationRecovery.revisit, Hydra.Web.Jobsets.ReservedPublicationRecovery.pending, Hydra.Web.Jobsets.ReservedPublicationRecovery.refused, Hydra.Web.Jobsets.ReservedPublicationRecovery.prepared, Hydra.Web.Jobsets.ReservedPublicationRecovery.confirmed")
The direct gateway with reserved publication forwards the completion result to its recovery loop. After the {bpref "reserved-publication-policy"}[selection check], work already accounted for goes through recovery of the exact earlier claim. That branch returns the recovery result without another realization. An unconfirmed fresh observation records the diagnostic, clears local activity and returns false.

A refusal or a prepared decision yields confirmation only after the original lease acknowledges completion. A positive revisit requires the exact claim, a recovered proposal while pending or an existing noncancelled terminal decision, and a matching settlement reply. This leaves publication display subject to a fresh receiving-store observation.

In `WebRetainedPublication.lean`, a claimed attempt remains eligible for inspection while its preparation is missing. A reopened gateway confirms the exact preparation when it becomes available and acknowledges the same terminal afterward.
:::

:::theorem "realization-decision-status" (parent := "jobset-web-implementation") (uses := "direct-worker-refusal") (lean := "Hydra.Web.Jobsets.DecisionStatus.direct, Hydra.Web.Jobsets.DecisionStatus.ordinary, Hydra.Web.Jobsets.DecisionStatus.scheduled, Hydra.Web.Jobsets.DecisionStatus.scheduledPending, Hydra.Web.Jobsets.DecisionStatus.cancelled_iff")
A direct completion read reports failure exactly for a recorded failure, and cancellation exactly for a recorded cancellation. In ordinary mode a cached success supplies neither path nor worker without a successful decision. A scheduled failure or cancellation bypasses the result probe and publication read, preserving the selected job, output and derivation. A dispatch interrupted without a decision remains uncertain. It cannot supply either negative decision.

For a scheduled realization, a successful progress read can report no scheduler entry, a pending request without an assignment or a pending request with an assignment. All three keep the build pending and skip result and publication reads. The gateway preserves the provider’s diagnostic when supplied. Otherwise it describes the observed case. An assignment alone cannot establish whether execution has started or explain a delay. The PostgreSQL `managed-http` fixture in `NamedAdmission.lean` observes no scheduler entry before placement and a pending assignment after the worker enters execution.

The run comparison shows each build diagnostic beside its own status, matching the original segmented name and output separately on each side. A selected output without a reported build supplies no such diagnostic. The comparison JSON stays unchanged.

The durable run reports cancellation exactly when accounting is complete, evaluation succeeded, the builds match the selected names and outputs including multiplicity, at least one build was cancelled and every other build succeeded or was cancelled. A pending sibling keeps the run open. An independently failed sibling in a complete terminal inventory still defeats the run.

`JobsetGateway.lean` checks the JSON history response and a cached success against cancellation, failure and unknown history. The Perl client accepts `cancelled` in run and build records and rejects a path or publication on that build. Update clients that validate the status vocabulary before enabling a gateway that can return cancellations. The history reader assumes the registration still identifies the right request and its original decision policy.
:::

:::theorem "local-jobset-uncertainty" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway") (lean := "Hydra.Web.Jobsets.localBuild_unconfirmed_iff, Hydra.Web.Jobsets.localStatus_of_unconfirmed")
A local build is unconfirmed exactly when its dispatch observation is unconfirmed. If any build is unconfirmed, the aggregate reports failure when the discovery check or a build failed. Otherwise the aggregate is unconfirmed.
:::

:::theorem "local-running-history" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, local-jobset-uncertainty") (lean := "Hydra.Web.Jobsets.LocalHistory.Ordered, Hydra.Web.Jobsets.LocalHistory.initial, Hydra.Web.Jobsets.LocalHistory.Ordered.advance, Hydra.Web.Jobsets.LocalHistory.Ordered.update, Hydra.Web.Jobsets.LocalHistory.archive, Hydra.Web.Jobsets.LocalHistory.Ordered.start, Hydra.Web.Jobsets.LocalHistory.Ordered.visible, Hydra.Web.Jobsets.LocalHistory.Ordered.reuse, Hydra.Web.Jobsets.LocalHistory.Ordered.launch, Hydra.Web.Jobsets.LocalHistory.unchecked_start")
At one local jobset snapshot, the latest summary shows exactly the retained run whose aggregate is `running`, if any. An enabled or forced trigger reuses that run. Otherwise an allowed trigger starts a fresh invocation and preserves every earlier lookup.

The empty history satisfies the ordering invariant. Progress, completion and launches here or in other jobsets preserve it. Bypassing reuse could hide a running invocation even with increasing identifiers.
:::

This concerns the aggregate observation. A run can remain open while the service joins tasks after an evaluation failure. A worker can continue after an unconfirmed result. A durable registration alone gives no progress evidence for that run or earlier runs.

:::theorem "local-catalog-continuation" (parent := "jobset-web-implementation") (uses := "local-running-history, jobset-work-catalog") (lean := "Hydra.Web.Jobsets.catalogUpper, Hydra.Web.Jobsets.catalog_continue")
For a dense local index, a positive page width smaller than the remaining count leaves a strictly smaller, nonempty interval. Continuing below the last displayed number preserves that interval and every remaining number’s owner even if more entries have been appended.
:::

:::theorem "scheduled-catalog-assignment" (parent := "jobset-web-implementation") (uses := "jobset-work-catalog") (lean := "Hydra.Web.Jobsets.CatalogSql.work_assigned, Hydra.Web.Jobsets.NamedCatalog.correlated_terminal")
Both SQL adapters mark a pending request as assigned exactly when the authority records a current assignment for it. The named queue also checks the original evaluator offers. For a terminal evaluation the check accepts a particular offer exactly when its assignment matches the decision and every other offer was absent or refused. A replacement can decide the same request under a different assignment. In that case the gateway rejects the page.
:::

:::theorem "scheduled-proposal-index" (parent := "jobset-web-implementation") (uses := "validated-placement-candidates, scheduled-catalog-assignment") (lean := "Hydra.Controller.ProposalBatch.Batch.index?, Hydra.Controller.ProposalBatch.Batch.index_exact")
If the lookup returns an index, the recorded batch carries the supplied history, activation and pool. The row at that index matches the kind of work, request, generation, operation and claimant. An operation number alone can occur in many generations.
:::

:::definition "scheduled-proposal-view" (parent := "jobset-web-implementation") (uses := "scheduled-proposal-index, catalog-winning-grant") (lean := "Hydra.Controller.ProposalBatch.capture, Hydra.Controller.ProposalBatch.flush, Hydra.Controller.DurableQueue.ProposalFile.writer, Hydra.Controller.DurableQueue.ProposalFile.reader, Hydra.Jobset.ProposalObservation, Hydra.Web.Jobsets.NamedCatalog.visiblePositions")
The named scheduler can retain the last recorded nonempty batch from the checked planner callback. It writes after the sweep. A policy deferral can lead to another proposal in that sweep. An empty sweep leaves the observation in place and a failed publication can leave an earlier batch. A batch larger than 1,024 selections or 256 KiB clears the observation on successful publication.

The gateway intersects the batch with grants disclosed on the catalog page and checks the operation and claimant against the original enrollment. It counts only earlier matches when reporting each position. The web controller repeats this step after filtering. The page retains its registration order. A reference planner or HiGHS can propose a batch without establishing execution order or priority. A matching grant can come from a different reconciliation.

In `JobsetRecovery.lean` two evaluations appear in reverse registration order. Hiding one leaves the other at position one. Crossing any queue pin, role, generation, request, operation or claimant loses the match. Repeated keys invalidate the batch. Correspondence depends on a trusted private directory, one publisher and the original protected histories. The token identifies a batch without authenticating its writer.

The {ref "local-scheduled-checks"}[local scheduled VM] checked one visible proposal in JSON and HTML. Restart preserved both settled grants and cleared the proposal from the JSON view. This single position cannot establish relative order between two selections.
:::

:::definition "scheduled-pool-resources" (parent := "jobset-web-implementation") (uses := "jobset-service-interface") (lean := "Hydra.Jobset.PoolResource, Hydra.Jobset.PoolResource.accounted, Hydra.Web.Jobsets.NamedQueue.readResources, Hydra.Web.Jobsets.NamedQueue.readResources_disabled")
The named SQLite gateway can publish the units held against each shared limit. Operators enable this for the entire pool, including work outside the visible jobsets. Disabling publication returns no reading. A missing reading differs from an observed empty pool.

Each row divides capacity into charged and free units. A terminal decision can still hold a charge until release. A free unit does not identify an available worker. The jobset listing and the capacity reading may observe different moments.

The reader checks the ledger lineage, worker scope and pool together and matches the configured limits. Its correspondence with outstanding charges depends on the reservation writer, retained history and SQLite transaction semantics. Restoring matching identities on an independent copy still requires deployment fencing.
:::

The named SQLite gateway reads a page of configured invocations and their selected intents, then checks the bound ledger for those keys. A decision may arrive between the reads. Build rows require a citation of the original evaluation grant, report ordinal and selected output. The page width counts invocations. One invocation can have many builds. A terminal decision can still hold capacity.

The gateway relies on a single retained history for each identity. Copies of one history can diverge while retaining the same identity. An attached trigger registry needs its own batch reader and currently reports this operation as unsupported.

The ordinary SQLite gateway without a named queue reads registrations only. It can show a run and its attempt without reporting any build rows, request keys, assignments or statuses. A continuation stays with one gateway instance. After a restart or a change of replica, start again from the newest registrations.

:::definition "postgres-native-catalog" (parent := "jobset-web-implementation") (uses := "jobset-work-catalog") (lean := "Hydra.Web.Jobsets.PostgresCatalog.read, Hydra.Web.Jobsets.PostgresMode.bindingHex, Hydra.Web.Jobsets.CatalogSql.work")
The native PostgreSQL gateway reads the configured scopes and both available decision authorities in one statement through the same writer route. A page selects registrations by invocation number. The realization registry assigns requests at generation zero within the exact invocation and attempt. The optional evaluator pool uses the invocation and attempt as its own key. These authorities can use the same numbers independently.

A winning grant must match the retained work. A pending assignment and a charged slot answer different questions. For example, a cancelled realization can still hold its slot. Missing decisions stay unknown. No evaluator slot observation is inferred when evaluation admission is disabled.

This reading assumes the configured database retains one registration and completion history. Policy checks alone cannot detect a replacement database copied with the same settings. The page limit counts invocations, including all registered realizations for each. Separate pages need not share a database snapshot.
:::

:::theorem "catalog-winning-grant" (parent := "jobset-web-implementation") (uses := "scheduled-catalog-assignment, postgres-native-catalog") (lean := "Hydra.Jobset.GrantObservation, Hydra.Web.Jobsets.CatalogSql.matchesGrant_iff")
The assignment check accepts a grant exactly when a pending assignment or a terminal decision carries its assignment number. The database adapter must supply the winning operation and its reservation for the same role, request and generation in one ledger observation. This correspondence depends on the protected history and the SQL joins.

With `remote.readGrants` enabled, the named SQLite and native PostgreSQL catalogs can disclose that winner. Read the claimant ID within the operation’s role and authority. PostgreSQL uses claimant zero in both roles. No launch, physical host or worker availability follows. A pending grant may have released its reservation, a completed grant may still hold one and an earlier assignment may still contribute to the pool total.
:::

The direct service records the owning jobset index when it assigns a number. A reused trigger appends nothing. Each page reads that index and the jobset histories from one snapshot. The next page can observe changed statuses.

The gateway fails the run if a selection is missing, even when the evaluator finished successfully. It preserves the evaluator’s status.

The {bpref "scoped-jobset-registration"}[registry contract] supplies ordered pages for {bpref "jobset-recovery-no-skip"}[fixed-cut traversal]. Apply the {bpref "finite-report-sweep"}[ordered sweep] to unfinished reports. Compare the full grant tuple within the round’s request bound. A grant behind the cursor needs a fresh round that includes it. The bound counts successful advances. Workers can stall and competing cursor writes can lose.

:::theorem "typed-gateway-registration" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, scoped-jobset-registration") (lean := "Hydra.Web.Jobsets.DurableService.gateway, Hydra.Web.Jobsets.DurableService.check, Hydra.Web.Jobsets.DurableService.registered_iff, Hydra.Web.Jobsets.DurableService.opened, Hydra.Web.Jobsets.DurableService.Uses.withField, Hydra.Web.Jobsets.DurableService.Resolved, Hydra.Web.Jobsets.DurableService.Candidate.withField, Hydra.Web.Jobsets.DurableService.candidate, Hydra.Web.Jobsets.DurableService.Candidate, Hydra.Web.Jobsets.DurableService.Recorded, Hydra.Web.Jobsets.DurableService.register_recorded, Hydra.Web.Jobsets.DurableService.retained_of_lookup, Hydra.Web.Jobsets.DurableService.register_retained, Hydra.Web.Jobsets.DurableService.opened_resolved, Hydra.Web.Jobsets.DurableService.Resolved.withField, Hydra.Web.Jobsets.DurableService.invalid_operation")
For nonblank tokens the gateway returns a registration exactly when it accepts a receipt matching project, jobset, token and force and reconciles it. The reply reports invocation and replay even if reconciliation returns false.

Scoped lookup and Ensure check exact force bytes. A miss resolves the producer. Fresh acceptance binds source, arguments, selections and producer exactly. An extension adds one disjoint field under the same registry and validates the whole object before encoding. A racing replay may keep the original binding. Exact lookup replays after restart, removal or disablement.

On a miss for a nonblank trigger, a resolver offering a token of length other than 32 bytes yields an error at its output state unless disablement stops registration earlier. Even extensions check before submission. Registry preservation requires read-only lookup and resolution.

The gateway supplies scope and token to the decoder. A misrouted reply with matching force can pass. Attribution requires a faithful route and registry.
:::

:::theorem "direct-jobset-profile" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, direct-gateway-placement, typed-gateway-registration") (lean := "Hydra.Web.Jobsets.forgetTriggerId, Hydra.Web.Jobsets.openWith_forgets, Hydra.Web.Jobsets.openWith_operations, Hydra.Web.Jobsets.withLocalService, Hydra.Web.Jobsets.withLocalService_forgets, Hydra.Web.Jobsets.Config.runtime_direct, Hydra.Web.Jobsets.Config.runtime_roster, Hydra.Web.Jobsets.direct_eq, Hydra.Web.Jobsets.Config.runtime_injected, Hydra.Web.Jobsets.DurableService.omission_iff")
Fix the decoded configuration. If runtime setup succeeds without a supplied planner, there is no planner endpoint. The full gateway’s process-local branch then runs the same service program as the direct gateway for any client. Evaluation uses the configured tool. Direct store dispatch lists no machines. With a roster, the gateway uses the reference planner. Nix stores may be remote.

Injecting a planner without a roster fails. With a roster it preserves successful setup and evaluation but changes the reported placement to advisory, even if the callback implements the reference plan. Either way, the pool reports exactly the configured workers in order with their names, systems and slot counts.

A successful local Operations read returns the runtime’s declared execution paths, if supplied, and samples machines before listing jobsets. A custom runtime must describe its callbacks faithfully. Changing only the reported placement already distinguishes {bpref "jobset-status-replacement"}[successful Operations reads].

Dropping every trigger ID at the local service boundary preserves the whole client program. At the durable service, only a missing ID or one empty after ASCII trimming behaves like omission. This comparison fixes the initial IO state. It does not compare successive triggers or erase IDs from caller requests.
:::

In `lean-tests/gateways/JobsetPlacement.lean`, the finite planner selects the first eligible worker. An injected empty plan defers the same request without calling a worker.

:::theorem "http-gateway-dispatch" (parent := "jobset-web-implementation") (uses := "jobset-gateway-checked-reply, typed-gateway-registration") (lean := "Hydra.Web.Http.dispatch, Hydra.Web.Http.Observation.operation, Hydra.Web.Http.Observation.dispatch_outcome, Hydra.Web.Http.Observation.dispatch_exchange, Hydra.Web.Http.Observation.detail_iff, Hydra.Web.Http.Observation.restart_support_visible, Hydra.Web.Http.Observation.registration_iff, Hydra.Web.Http.Observation.replay_lookup, Hydra.Web.Http.Observation.retry_registration, Hydra.Web.Http.Observation.exception_or_cut")
The decoded handler calls the exact service command and checks its reply. Returned jobset details match both names and carry the service’s log and restart capabilities. Changing restart support changes the caller traces of a present jobset detail. An installed handler can still refuse a restart. Exceptions yield unavailability. Each result admits a complete projected exchange and caller trace. Loss cuts the caller session.

After a lost registration reply, retry the project, jobset, nonblank token and force in a new session. Looking up the same raw run replays its invocation and reconciles the identical receipt across independent services and IO states. Key preservation, authentication and wire delivery remain external.
:::

:::theorem "jobset-gateway-endpoint" (parent := "jobset-web-implementation") (uses := "jobset-gateway-exchange, http-gateway-dispatch") (lean := "Hydra.Web.Http.Observation.dispatched, Hydra.Web.Http.Observation.endpoint_iff")
Fix the decoded command, configured service and initial IO state. Constrain replies to the handler’s result. A synchronous request and reply are possible exactly when the caller sends that command and the gateway sends the checked service answer or, on exception, unavailability.
:::

:::theorem "jobset-status-replacement" (parent := "jobset-web-implementation") (uses := "jobset-gateway-endpoint, jobset-gateway-substitution") (lean := "Hydra.Web.Http.Observation.status_replacement_iff")
Fix one decoded Operations or Steps command and an initial state for each service. Every finite caller trace of the replacement is possible at the original exactly when the selected callbacks return equal data or both raise an error. This compares one invocation, including possible reply loss. A retry can observe changed state.
:::

A gateway that returns an empty steps list on failure introduces a successful observation where the original could report only unavailability.

:::theorem "scheduled-roster-projection" (parent := "jobset-web-implementation") (uses := "jobset-service-interface, jobset-status-replacement") (lean := "Hydra.Controller.NamedRealizationConsumer.Config.clients, Hydra.Controller.NamedRealizationConsumer.Config.client_keys, Hydra.Web.Jobsets.NamedQueue.Config.checkRoster, Hydra.Web.Jobsets.NamedQueue.Config.realizationRoutes, Hydra.Web.Jobsets.RemoteService.operations_queue, Hydra.Web.Jobsets.RemoteService.operations_roster")
A successful remote Operations read reports the configured scheduler roster when disclosed. For a realization consumer that constructs its client map from this same configuration, the reported claimant IDs occur once each, in route order, and are exactly the keys in the map. Without a disclosed roster the field carries no observation. The gateway lists jobsets before requesting the separate pool reading from the installed queue. Without a queue it returns no pool reading.

Reordering disclosed claimants distinguishes successful reads. Changing an endpoint while preserving the ordered IDs leaves this projection unchanged. Deployment must bind the gateway’s copy to the actual consumer configuration. The IDs alone establish neither placement nor worker availability.
:::

:::theorem "scheduled-route-holds" (parent := "jobset-web-implementation") (uses := "scheduled-roster-projection, scheduled-pool-resources") (lean := "Hydra.Jobset.RouteHold, Hydra.Completion.ResourceReservedSQLite.scopedHeldCounts, Hydra.Web.Jobsets.NamedQueue.checkedHolds, Hydra.Web.Jobsets.NamedQueue.checkedHolds_exact, Hydra.Web.Jobsets.NamedQueue.readRouteHolds, Hydra.Web.Jobsets.NamedQueue.readRouteHolds_disabled, Hydra.Web.Jobsets.NamedQueue.readRouteHolds_exact, Hydra.Web.Jobsets.NamedQueue.openSQLiteWithIdentity_holds, Hydra.Web.Jobsets.RemoteService.operations_routeHolds")
Assume the named SQLite queue opens successfully and the service installs that gateway with the same configuration. If Operations reports hold counts, the roster check passed and the reader was enabled. The reported claimant IDs match the disclosed roster in order. Every claimant and count, including each explicit zero, comes from the successful provider read with the original ledger lineage, worker scope, pool and realization request interval. Jobset listing, route checks, hold counts and capacity are separate reads that can observe different instants.

The count interpretation assumes faithful SQLite execution on the protected ledger and the queue’s request allocation convention. One transaction checks the pins and counts unreleased grants per claimant, including superseded and terminal assignments. The interval excludes evaluator grants even for the same claimant. One grant can charge several resource units. A hold alone does not establish launch or execution.

`NamedResources.lean` exercises both request boundaries, supersession, release and loss of the worker scope. In `NamedQueueGateway.py`, claimant `19` has one hold before worker dispatch and while the builder waits. Its count returns to zero after release while the evaluator still holds its grant.
:::

:::theorem "scheduled-route-load" (parent := "jobset-web-implementation") (uses := "scheduled-roster-projection, metered-window-policy") (lean := "Hydra.Jobset.RouteLoad, Hydra.Jobset.LoadSample, Hydra.Web.Jobsets.RouteLoad.Manifest.bound, Hydra.Web.Jobsets.RouteLoad.recent_iff, Hydra.Web.Jobsets.RouteLoad.stale_iff, Hydra.Web.Jobsets.RouteLoad.observe_exact, Hydra.Web.Jobsets.NamedQueue.readRouteLoads_disabled, Hydra.Web.Jobsets.NamedQueue.readRouteLoads_exact, Hydra.Web.Jobsets.NamedQueue.openSQLiteWithIdentity_observations, Hydra.Web.Jobsets.RemoteService.operations_routeLoads")
Install the opened SQLite gateway with its original configuration. Any reported population rows follow the disclosed scheduler roster in order. The protected manifest binds the ledger history, worker scope and ordered claimant, host and port triples. With no manifest, the callback reads no meters. The enabled reader samples each file independently, rechecks the history, worker activation and pool, then takes a UTC cut. Loss of this guard or clock withholds every measurement. The gateway observes holds and route replies separately.

A recent row requires the expected meter and clock, both matching incarnations, advancing elapsed time, ordered CPU counters, a defined milli-thread rate and a nonfuture end. Both age budgets include equality. An otherwise valid interval beyond either budget supplies only a stale endpoint. Missing or undecodable data is unavailable. A decoded mismatch or CPU reset is rejected. Memory requires a final reading and its basis. In `NamedResources.lean`, the first reading can expire while the final one still qualifies. A fresh pair can coexist with an unanswered check and zero grants.

The provider warrants the protected mapping, population coverage, counter continuity and UTC calibration. Replacing a meter and its policy together can change the measured population without changing a claimant ID. Shared populations can duplicate observations. These readings establish neither per-grant usage, whole-machine load, launch eligibility nor continuous worker availability.
:::

:::definition "scheduled-route-observation" (parent := "jobset-web-implementation") (uses := "scheduled-roster-projection, worker-route-check-exchange") (lean := "Hydra.Jobset.RouteObservation, Hydra.Jobset.RouteResponse, Hydra.Web.Jobsets.NamedQueue.checkRoute, Hydra.Web.Jobsets.NamedQueue.checkRoute_answered, Hydra.Web.Jobsets.NamedQueue.readRouteChecks, Hydra.Web.Jobsets.NamedQueue.readRouteChecks_disabled")
With checks disabled the named queue returns no observation without contacting workers. When enabled, the gateway uses the disclosed scheduler routes and the ledger history and scope pinned at startup. Each operations read rotates the first route and attempts at most sixteen checks with a shared one-second budget and a 500 ms limit per call. Results retain roster order. Historical result readers alone cannot supply a route.

On a trusted listener, *Answered* records a fresh reply to a challenge for that claimant, history and scope. A different claimant at the same endpoint can answer its own challenge while leaving this one *Unconfirmed*. An unsupported check or a timeout also leaves the route *Unconfirmed*. *Skipped* records a route outside this read's budget. A worker can stop before the display refreshes. No result establishes current availability, host load or queue order.
:::

:::definition "scoped-scheduled-jobsets" (parent := "jobset-web-implementation") (uses := "jobset-service-interface, scheduled-roster-projection") (lean := "Hydra.Web.Jobsets.Scoped.Lane, Hydra.Web.Jobsets.Scoped.resolve, Hydra.Web.Jobsets.Scoped.resolve_matches, Hydra.Web.Jobsets.Scoped.compose, Hydra.Web.Jobsets.Scoped.Portfolio.registration, Hydra.Web.Jobsets.Scoped.Portfolio.operations, Hydra.Web.Jobsets.Scoped.Portfolio.service, Hydra.Web.Jobsets.Scoped.Portfolio.members, Hydra.Web.Http.Routes.create, Hydra.Web.Jobsets.validateScheduledGateway")
The service library groups independently installed scheduled jobsets by exact project and jobset. A successful lookup selects a member with both names. Each scope has its own opener and lock. The first successful open is retained. A later request can retry a failed open. The router never retries a submitted trigger after an uncertain reply.

An unknown scope has no registration or Operations action. A failing action leaves that scope unavailable. A registration read establishes only that the jobset supplied its own summary. Scoped Operations keeps that jobset’s route checks, holds and resource units. The combined list, steps and Operations require one matching row from every service. The combined view provides no shared capacity, route counts, catalog, logs or restart capability.

`ScopedJobsetService.lean` blocks one opener while another returns its own registration. It also exercises equal trigger tokens, invocation numbers and claimant IDs across scopes, failure followed by recovery, and missing, repeated or crossed rows. The {ref "managed-jobset-portfolio"}[portfolio listener] selects log and restart capabilities from the exact service. The fixture checks both directions with one log reader and a separate restart provider.

In `ScopedManagedGateway.lean`, the gateway opens two separate PostgreSQL history pairs on demand. With the first registration table locked, a second readiness request shares the blocked probe. The other scope supplies a registration summary and replays its trigger while the lock remains held. When neither registry is reachable, the readiness probe fails. This exercises one local gateway and independent databases. Cross-zone failover and writer fencing remain open.
:::

:::theorem "selected-placement-set" (parent := "jobset-web-implementation") (uses := "named-realization-citation-check") (lean := "Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.validate, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.discover, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.covers, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.launch, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.inputs, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.enrolled, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.separate")
For one selected output, supply an independently reconstructed intent and its retained registration. The placement check requires equal intents including the evidence bytes. It compares every decoded alternative in preference order before filtering. Each launch agrees with the report citation, worker profile, stores and canonical resource demand.

A first-generation realization key yields one enrollment input per index. All inputs share that key and retain the original intent. Different indices have distinct placement identifiers, operations, worker names and claimants. This policy requires a nonempty roster.

The caller still authenticates the report and binds the allocated key to the intent. These checks establish neither capacity ownership nor atomic enrollment. The deployed managed transfer still accepts one placement.
:::

:::proof "selected-placement-set"
Use length equality to recover a rule index for every decoded offer. At that index, unpack the launch check and apply the {bpref "named-realization-citation-check"}[exact offer criterion] to the first proposal. Distinct indices select separate identities by the roster invariant. `PlacementSet.lean` exercises the existing renderer and enrollment decoder on one and two alternatives, including changed evidence, omitted or reordered offers and a changed charge.
:::

:::theorem "postgres-selected-placement-set" (parent := "jobset-web-implementation") (uses := "selected-placement-set, postgres-registration-enrollment-recovery, postgres-registration-source-identity") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.retainRegistered, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.RetainedGroup, Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment.retainedGroup")
Given an independently authenticated realization intent and rule, successful group enrollment requires an exact registration lookup by key, the complete checked placement set and a confirming reply to the guarded enrollment transaction.

The PostgreSQL adapter requires a dedicated managed destination with its registry and ledger in the same database. Its writer locks the caller scope, resource pool, allocator and selected binding. It compares the original parent, name, output, ordinal and evidence again. The child must be alone for that parent, and its claimants must cover the installed fleet. A fresh group requires no prior preparation or reservation for that key. An existing group must match every operation and its encoded expectation, with no additions. The transaction raises an error on any discrepancy before commit.

The guarantee depends on a protected read-committed writer, immutable installation and all writers respecting the registration, proposal and decision locks. The earlier registration and evaluator checkpoint are separate commits. Authorization of that registration, scheduling and worker activation remain outside this library check. The {bpref "managed-warm-group-transfer"}[grouped reconciler] checks the protected report before enrolling its alternatives.
:::

:::proof "postgres-selected-placement-set"
Decompose the successful lookup, substitute the exact saved intent and follow the {bpref "selected-placement-set"}[checked inputs] through SQL construction to the accepted reply. The proof treats the transaction as an interface. In `PlacementSetPostgres.lean`, two PostgreSQL clients race to enroll the same child. A trigger silently skips the second insert and the final comparison rolls back the first. Other cases cover a lost reply, replay after unused settlement, a changed binding and partial, crossed or excess enrollments.
:::

:::theorem "postgres-placement-set-observation" (parent := "jobset-web-implementation") (uses := "postgres-selected-placement-set, postgres-named-grant-decision") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.observe, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Observed, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Observation.unique, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.Observation.waiting")
The caller independently authenticates the full selected intent and supplies the destination pins and key. A successful read checks that registration and classifies one grouped response in rule order. A winner names exactly one enrolled operation at assignment zero and retains its charge status after release. Without a winner the request is unknown or pending without an assignment. An operation can already have a durable refusal in either case.
:::

:::proof "postgres-placement-set-observation"
Follow the lookup and discovery checks to the grouped read. Distinct operation identifiers give the unique index. When the assignment is absent, case analysis excludes terminal and assigned entries. This reasoning assumes a protected reader of the co-located histories. The final SELECT rechecks the registration, fleet and entire enrollment alongside every decision in one snapshot. SQL correspondence remains open.

`PlacementSetObservationPostgres.lean` uses a read-only role, races two alternatives, changes a decision between lookup and grouped read, and checks corrupt charges, extra operations and changed pins. A synthetic terminal reply tests retention across release. Observation alone authorizes no dispatch and verifies no realized output. The gateway defaults to one placement. The {bpref "managed-group-result-gateway"}[opt-in grouped reader] checks the winning receipt separately.
:::

:::theorem "postgres-placement-result" (parent := "jobset-web-implementation") (uses := "postgres-placement-set-observation, managed-warm-historical-observation") (lean := "Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.PlacementResult, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.resultReader, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.readPlacementResult, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation.placementResult_read")
Supply the independently authenticated intent and key, the original managed history and a decoder that checks the receipt against its dispatch. The reader preserves the {bpref "postgres-placement-set-observation"}[grouped comparison]. Only a successful initial assignment can return evidence. The dispatch uses the winning index even when an earlier alternative was refused. The grouped charge describes that observation and can already be released.
:::

:::proof "postgres-placement-result"
Follow the grouped read to the unique enrolled call. Without success the read ends there. Otherwise the same read-only port rechecks the winning decision, then reads the receipt and applies the dispatch decoder. A missing success or invalid receipt fails the read. These are separate observations. Historical attribution requires immutable terminal records on the protected history.

In `PlacementSetObservationPostgres.lean` the second alternative succeeds. The reader returns its synthetic evidence before and after release. The fixture crosses the dispatch, assignment and expected bytes and changes a terminal decision between reads. This adapter does not authenticate a producer, identify a running process or change the gateway configuration.
:::

:::theorem "managed-group-admission" (parent := "jobset-web-implementation") (uses := "managed-warm-group-transfer, postgres-placement-set-observation, managed-group-successor-observation") (lean := "Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.authenticateTransfer, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.eligible, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.eligible_cold, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.granted, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Group.visitPage")
Each grant through grouped admission requires the protected registration point check and a successful eligibility check for that call after reservation. The {bpref "managed-warm-group-transfer"}[original ordered group] remains enrolled even when only one route can serve.
:::

:::proof "managed-group-admission"
Factor the guarded grant into the two checks followed by the same store call. The installed scheduler recovers the original trigger by invocation and checks the evaluator checkpoint, child key and complete enrollment. A live alternative requires the admitted actor, matching non-draining directory address and an instance challenge. The scheduler assumes authenticated endpoints. These are separate observations. The worker still enforces activation and derivation compatibility at launch.

For a plain installation pass the grouped setup receipt with `routes` in original placement order, `admissionBatch` and `realizationBatch` to `schedule-managed-warm-group CONFIG [--once]`. Each route supplies `claimant`, `host` and `port`. Set `reserveWhileCold` to `true` (with optional `realizationResourceLimits`) to allow non-disabled dormant claimants to receive cold reservations while keeping the live actor verification and route challenge on every dispatched command. The bounded held pass runs even after advice fails. It rechecks the charged winner and, for an existing claim, the occurrence on the current actor before sending commands. It cannot transfer a claim to a replacement.

`ManagedWarmGroup.lean` changes the second actor after reservation, retries the same pending operation, loses its committed reply and recovers it while that actor is unavailable. It checks that one unreachable hold leaves the other observable. This PostgreSQL fixture substitutes the listener and evaluator callbacks.
:::

:::theorem "postgres-retired-placement" (parent := "jobset-web-implementation") (uses := "postgres-placement-result, managed-warm-assigned-issuer") (lean := "Hydra.Controller.NamedDelivery.Postgres.Managed.RetiredPlacement, Hydra.Controller.NamedDelivery.Postgres.Managed.originalFleet, Hydra.Controller.NamedDelivery.Postgres.Managed.readRetiredPlacement, Hydra.Controller.NamedDelivery.Postgres.Managed.retiredPlacement_read")
The issuer can associate a {bpref "postgres-placement-result"}[successful placement] with its original worker instance. Supply the authenticated intent, key and managed history. The named receipt and retired launch use the same dispatch at assignment zero. The journal records quiescence for the execution occurrence used to recover the worker instance, even after the gate admits a replacement.
:::

:::proof "postgres-retired-placement"
Decode the named receipt through the read-only result adapter. Reopen the complete enrolled fleet on the same writer for the winning claimant. This lookup takes locks. Follow the retired claim to its execution identity and require the worker instance recorded for that identity. The separate reads rely on immutable decisions and claims. The receipt alone identifies no execution occurrence.

`PlacementSetObservationPostgres.lean` uses a synthetic native receipt. It rejects an unretired claim, missing quiescence, malformed actor bytes and a receipt for another operation. It reads the original instance before release and after replacement. This evidence grants no authority to retain or publish an artifact. The gateway and receiver journal remain unchanged.
:::

:::definition "managed-warm-scheduled-gateway" (parent := "jobset-web-implementation") (uses := "postgres-scheduled-history-observation, managed-warm-historical-observation") (lean := "Hydra.Web.Jobsets.openScheduledGateway, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Reader.verifyPolicy, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.Reader.heldCounts")
Use `remote.managedWarmQueue` in `hydra-web-gateway` for a single configured jobset, profile, protected evaluator and selected output. The gateway requires a previously installed transfer. Before serving it checks the registered histories, native pool bindings and exact report policy, including the worker wire history and scope. A changed policy rejects startup. Preserve the same protected histories and immutable key assignments throughout service.

Give `remote.registry` the PostgreSQL backend, an absolute `executable` path to psql and a `postgres` service for trigger writes. In each of `managedWarmQueue.evaluator` and `managedWarmQueue.destination`, provide read-only `registry` and `ledger` services, `evaluationOrigin`, `realizationOrigin`, `ledgerHistory`, `pool` and `resourceLimits`. Each service uses `service` and an absolute `serviceFile`. The trigger writer and evaluator registration reader must reach the same authority. Set `wireHistory`, `scope`, `evaluationPlacement` and `rule` on the queue. Supply the evaluator endpoint, executable binding and profile through `remote.evaluator` and `remote.profiles`.

Set `remote.managedWarmQueue.readRouteHolds` to `true` only where readers may see all realization holds for the destination’s single claimant. Operations then discloses the route from the installed transfer policy. A single read-only destination statement checks the source-bound cursor, ledger identity, pool, worker history, scope and singleton fleet before reporting the {bpref "scheduled-route-holds"}[held grant count]. The count includes superseded and completed assignments still held. A failed read or changed fleet leaves the configured route visible with no count. A successful zero says nothing about worker availability or free capacity. The option defaults to off.

Only fresh registration uses the writer. External controllers admit the evaluator, deliver its report and schedule the managed realization. A historical GET checks the epoch, invocation, retained launch and grant, then recovers the named receipt by key and winning assignment. The path describes the observed result. It establishes neither current availability nor publication.

The `managed-http` branch of `NamedAdmission.lean` forces a jobset over HTTP. A separate scheduler and managed worker with fixture store and supervisor commands finish its child before the evaluator seals. Replace the gateway at the same address with the configured writer service absent. The original trigger replays and its historical URL still shows the result after settlement. A fresh trigger fails and leaves no registration. The first gateway observes zero holds, an unavailable count under a changed fleet scope, one hold while the worker waits and zero after release. The replacement omits the option and discloses neither route nor count. At `bc00645f4`, this case passed in the packaged `managed-warm-worker-service` check with the native gateway and PostgreSQL 17.12. The worker’s build and manager commands are simulated.
:::

:::theorem "managed-warm-group-transfer" (parent := "jobset-web-implementation") (uses := "managed-warm-selection-recovery, postgres-selected-placement-set, postgres-placement-set-observation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visitGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.recoverGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.RepairedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.repairedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspectGroup")
The grouped transfer pins both registration identities, the complete ordered rule, wire history and reservation scope under a separate report policy. The original single-worker encoding remains separate. For a scheduled evaluator at assignment zero, successful explicit repair requires the original grant, checkpoint restoration, a retained group for the registered child and a subsequent observation of all its alternatives. Repair has no evaluator endpoint and chooses no worker.
:::

:::proof "managed-warm-group-transfer"
Follow the successful installed-policy and trigger checks to the original grant. After restoration, apply the grouped enrollment and observation lemmas at the same key and intent. The destination writer serves both the registry and the queue. This argument assumes protected immutable histories across reads. Checkpoint acceptance, registration, checkpoint completion and enrollment commit separately.

The `managed-group` case in `NamedAdmission.lean` loses each of those four replies on PostgreSQL. It refuses to display an incompletely enrolled child, races two repairs and reads the same registration with two operations. A changed audience, reversed preferences or foreign trigger scope fails. The test evaluator uses a local SQLite journal. This exercise does not establish evaluator failover, worker execution or publication.
:::

:::theorem "managed-group-selection-read" (parent := "jobset-web-implementation") (uses := "managed-warm-group-transfer, postgres-placement-set-observation, postgres-named-grant-decision") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.GroupSelection, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.inspectedGroup")
When a grouped inspection returns a child, its origin and the charged evaluator descriptor identify the requested trigger's registered invocation and attempt number. The evaluator decision read confirms that the original assignment-zero proposal still wins. The named charge observation agrees with that winner whether held or released. The reader checks its enrollment, reconstructs the selected intent from a completed checkpoint, matches exactly one registered intent and key, and examines the ordered placements for that child.

These successive reads require authenticated, continuous histories and a faithful report renderer. The {bpref "managed-warm-group-transfer"}[repair] can use an old grant receipt. A superseded proposal cannot pass the inspection's current-winner check. Neither read establishes physical closure or current availability.
:::

:::proof "managed-group-selection-read"
Compare the trigger proposal with the retained enrollment. The decision's winning operation excludes the older-receipt case. Follow the descriptor through the last checkpoint row and the positive report selection to recover the cited attempt. Apply the grouped observation at that same intent and key.

In `ManagedGroupInstallation.lean`, the first poller stops after a cursor comparison. Kill the evaluator listener with one open report committed to a separate PostgreSQL journal. A new listener on another port and a new poller use fresh working directories with the same authority and epoch. They recover the original producer binding and report, transfer one child and preserve both offers with one producer launch. After both listeners stop, offline repair and inspection recover that child. Inspection rejects a foreign journal identity.

This process test shares the configured input, producer and test controls. The direct command's report remains unsealed and its hold stays charged. Recovery of that prefix gives no guarantee of eventual sealing, safe reexecution or survival of the database host.
:::

:::definition "managed-group-result-gateway" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, managed-warm-group-transfer, postgres-placement-result, managed-group-successor-observation") (lean := "Hydra.Web.Jobsets.openScheduledGatewayFor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup, Hydra.Web.Jobsets.NamedQueue.citedReport, Hydra.Web.Jobsets.NamedQueue.citedReportAt, Hydra.Web.Jobsets.NamedResult.recorded")
For an installed {bpref "managed-warm-group-transfer"}[placement group], set top-level `groupedManaged` to `true` in the gateway configuration. Put the full ordered rule under `remote.managedWarmQueue`. Use the same read-only service for both destination entries. The gateway verifies the group policy before serving. This mode supports one jobset without route holds. A {bpref "managed-group-publication-gateway"}[shared receiving observation] is optional.

To read a {bpref "managed-group-successor-observation"}[replacement at evaluator assignment one], copy the protected top-level `managedSuccessor` object or supply just its distinct `authority` field inside that object. The gateway uses only the authority. The current evaluator assignment selects one verifier. Assignment zero checks the original checkpoint. Assignment one requires the configured replacement and checks its transfer, ticket and delivery without contacting either evaluator. Missing ticket or delivery leaves the run pending without a child. A crossed authority or inconsistent history fails the read.

Each run read checks the original registration. A delivered child keeps that logical attempt while its report cites the actual producer. The gateway retains the complete registered intent and key through the {bpref "postgres-placement-result"}[placement and receipt checks]. Only the accounting view replaces the original evidence with the cited derivation and outputs. These ordered reads assume immutable registrations, protected decisions and faithful clients throughout.

A refused alternative can precede reservation. The build stays pending until a terminal decision. A successful result requires the original winning dispatch and matching native receipt, including after release or worker replacement. Inconsistent evidence fails the read. No current availability or receiver retention follows.

`ManagedGroupGateway.lean` uses PostgreSQL and the HTTP gateway with a read-only role. The fixture records a refusal, reserves the request and grants the second placement. A synthetic native receipt survives settlement and replacement. The fixture then injects a failed observation and substitutes a receipt from the refused dispatch to check both responses. In successor mode it reads the restarted capacity fixture with both evaluators offline and checks missing tickets, missing delivery, a hidden placement and a crossed authority.
:::

:::theorem "managed-group-publication-scope" (parent := "jobset-web-implementation") (uses := "managed-group-result-gateway, managed-group-assigned-issuer, managed-group-successor-observation, named-publication-postgres") (lean := "Hydra.Controller.NamedDelivery.Postgres.Journal.ofPlacement, Hydra.Controller.NamedDelivery.Postgres.Journal.ofPlacement_checked, Hydra.Controller.NamedDelivery.Postgres.Journal.scheduledGroup, Hydra.Controller.NamedDelivery.Postgres.Journal.scheduledGroup_read")
The grouped journal scope uses all offers in enrollment order, the winning dispatch at assignment zero, its terminal artifact and the configured receiving directory. Recovery reads the protected trigger, inspects the registered child and checks the placement result in order. These separate reads require a continuous protected history and faithful clients.
:::

:::proof "managed-group-publication-scope"
Follow the successful reads through the decoded registration and the child’s original intent and key. The placement query identifies the winning dispatch within the full vector. The scope pairs that query with the artifact from the same checked receipt. This establishes attribution only.
:::

:::definition "managed-group-publication-gateway" (parent := "jobset-web-implementation") (uses := "managed-group-publication-scope, managed-warm-scheduled-publication")
For `groupedManaged`, configure the {bpref "managed-warm-scheduled-publication"}[receiving endpoint] in `remote.namedPublication` with a `journal` containing its read-only `postgres` target, `identity` and original receiving `directory`. Grouped reads accept neither local acknowledgement files nor archives. Authenticate the receiver independently.

The grouped issuer supports evaluator assignment zero only. For assignment one the gateway leaves publication absent and skips the journal and receiver. For assignment zero each historical run GET derives the scope from its own checked result before looking up the first confirmation. The optional observation requires a fresh response for that reference and the same terminal artifact within the shared deadline. Missing confirmation, changed citation, unreachable receiver or late reply leaves the worker result intact without a publication claim.

The second mode of `ManagedGroupGateway.lean` runs after grouped issuance with the shared journal and a Nix receiving store. It hides the confirmation and changes the losing offer separately. Neither case should reach the receiver. It then checks the exact observation action and closes the listener before reading the same run again.
:::

:::definition "managed-warm-scheduled-evaluator" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.runOnce, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.deliverIfReady, Hydra.Controller.RemoteEvaluationWork.Seal.quiescent, Hydra.Transport.Grpc.validClientHost, Hydra.Evaluator.Grpc.Endpoint.withResponseBefore")
Run `hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID` once per visit to an existing trigger. Give the JSON file `project`, `jobset`, the protected evaluator’s IPv4 or DNS `host` and `port`, an optional positive `deadlineMs` (default 10000), and the gateway’s `managedWarmQueue` with controller credentials. Keep the evaluator registry read-only. Grant write access to its ledger and to both destination services. Provision the pair, report policy and held evaluator roster separately.

The setup command and scheduled gateway accept the configured evaluator name, for example `hydra-evaluator` or `hydra-evaluator.hydra.svc.cluster.local`. The reconciler resolves it for each physical call within the original deadline. The configured host remains the HTTP authority. Only a failed TCP connection permits another address during that call. Keep the original protected journal available across address changes and authenticate its peer independently. A listener still binds an explicit local address.

In `EvaluatorGrpcDeadline.lean`, a controlled resolver moves the same name between two loopback addresses. A qualified Start at a different journal fails even with a second reachable address. A failed connection before Start permits the next address. The empty roster cases in `ScheduledRoster.lean` check configuration without contacting a peer.

Both exact and roster visits accept a top-level `reportReconstructionBytes` for {bpref "grpc-evaluation-report-chunks"}[range reads] (default 16 MiB). This reader setting can change between visits. It leaves the producer’s admission policy, the ordinary page limit and the roster identity unchanged. One page read shares its deadline across fallback calls. A visit can perform several reads.

Before enrollment the command checks the installed transfer policy and compares the registered evaluation placement with the configured one. A live visit advances a bounded admission round and held-grant round across the dedicated evaluator roster. A {bpref "managed-warm-automatic-recovery"}[recovery visit] skips both rounds. Only the requested trigger supplies the report for transfer. A protected grant observation recovers attribution even after release. Starting work requires a current dispatch.

Repeat the command under external supervision, including after the evaluator finishes. A successful visit prints `pending` while awaiting a grant or selected report and `transferred` when the destination confirms the proposal. Either answer leaves physical release to the held-grant visit. Each visit polls at most one report. Repeat visits to reach a later selected name. A fresh transfer can use the first positive answer at that name while the producer is open or after successful completion. A visit that observes a failed finish refuses fresh transfer. A visit that read the report while open can still register it after a concurrent failure. Retry an uncertain response with the same token and histories. The supervisor can supply explicit tokens or repeat the {bpref "managed-warm-trigger-roster"}[registry scan].

Managed command success and failure require a join before release. By default a successful direct command remains charged. Set `trustDirectSuccess` to true only when success establishes quiescence for every direct producer on the dedicated roster, including other triggers visited in the same round. The `managed-http` fixture holds back the first report, checks the charge, then lets a fresh controller transfer it before seal. After seal it checks both direct policies and recovers the identical child proposal.
:::

:::theorem "managed-warm-selection-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-evaluator, postgres-first-report-admission, postgres-named-grant-decision") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.originalGrant, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.original_granted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.pendingSelection, Hydra.Controller.NamedEvaluationMaterialization.Postgres.checkPending, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.recoverSelection")
For a retained trigger, a successful original grant check reconstructs the exact scheduled proposal, checks its enrollment and finds an assignment-zero receipt. Either that call still wins or the winner has a different operation and a strictly higher assignment. The receipt grants no permission to launch the old producer.

Run `hydra-evaluation-reconciler-postgres --recover-selection CONFIG TRIGGER_ID` to finish an accepted selection without a running evaluator or its journal. Supply the same project, jobset and managed queue configuration as for an exact visit. The evaluator address can be omitted. Both pending and completed recovery require the upgraded checkpoint schema with the `pending` column. The command checks the installed policy and configured evaluation placement. It runs no admission or held rounds and prints `recovered` after confirming the child enrollment.

For a pending selection, reconstruct one report from the ticket and compare its canonical bytes, original marker, selected output, citation and charged offer. Check the predecessor and require an empty destination inventory or the sole matching child. Recheck the exact pending bytes on the writer before requesting registration. Consume that ticket only after confirming the key. If the checkpoint already advanced, require the selected last row and the sole matching registration. Only its enrollment can be restored. A competing recovery can finish first and invalidate an observation. Retry an uncertain or interrupted response with the same configuration and trigger.

In `NamedAdmission.lean` the `managed-recovery` fixture loses one acceptance reply and another child registration reply. A comparison at the named reservation authority replaces the first winner and leaves both assignments charged. After immediate PostgreSQL restart the command runs offline. A diagnostic alone, a different placement operation, a noncanonical ticket and a different canonical citation each fail. Interrupting enrollment after the append exercises recovery of a cleared ticket. Retry preserves the original citation, both child keys, evaluator decisions and charges. The destination grants no work.

The replacement is a reservation fixture. The dedicated evaluator retry command requires empty selections. Cross-attempt deduplication and recovery of reports outside the accepted selection remain open. Recovery assumes continuous protected histories, faithful SQL responses and the original rendering policy.
:::

:::theorem "managed-warm-automatic-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-selection-recovery, managed-warm-scheduled-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.selectionStatus, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.needsRecovery, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit_success, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit_interrupted")
Both the exact command and `--visit-roster` check for interrupted transfers before live admission. A successful visit either confirms recovery for the same trigger and returns `transferred`, or takes the ordinary live path. A failed check or repair stops that visit. The roster still attempts its cursor comparison after a failed visit.

A retained assignment-zero receipt that has lost to a later assignment permits only the original repair. Without a selected row or pending ticket that repair fails. For a current grant, read the pending flag and last row in one checkpoint snapshot. A pending ticket or an exact selected child missing its enrollment calls for repair. A cleared ticket with a missing or changed child registration fails. A current child with its original enrollment still takes the live path so that held rounds can settle the evaluator. A trigger awaiting admission and a current grant with only unrelated reports also take the live path.

Ordinary visits still require a valid endpoint configuration. The repair itself uses the protected registries and ledgers. In `NamedAdmission.lean` exact and roster commands recover interrupted transfers after PostgreSQL restart without connecting to a listening socket. A malformed citation blocks the exact visit. Interruption after the checkpoint permits enrollment repair, but hiding the confirmed registration prevents it. Evaluator charges and decisions stay unchanged. A roster of superseded triggers can repeatedly confirm the same selections without advancing held work.

The routing observation and live action are separate. A concurrent acceptance or replacement can require another visit. Fresh registration still requires {bpref "postgres-first-report-admission"}[protected acceptance]. The command neither issues a successor evaluation nor reconciles a successor’s outputs.
:::

:::theorem "managed-warm-successor-reservation" (parent := "jobset-web-implementation") (uses := "managed-warm-selection-recovery, evaluation-replacement-grant, evaluation-replacement-reports, postgres-first-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Intent, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.reserve, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Qualified, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.reserved, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.replacement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.retained")
The PostgreSQL library can reserve a successor for a scheduled trigger when the original journal is unavailable. A successful return checks the original enrollment, a saved transfer receipt and an assignment-one grant. The proposal preserves the request, generation, claimant, resource demand and profile binding. It changes the protected journal, raises the attempt number within the invocation and uses a distinct operation and producer token. The returned reports retain the original attempt, source and consecutive raw lines from ordinal zero. None names the selected child. A later assignment can already have superseded this grant.

Install the optional receipt table on the pinned ordinary evaluator ledger. The operator authorizes overlap and allocates fresh identities across all writers. This adapter accepts an open prefix of one through 256 reports so it can compare the entire range in one transaction. A selected row or pending ticket could already have registered a child. Use {bpref "managed-warm-selection-recovery"}[original recovery] for that case.

For a new grant, check both destination inventories and query the new journal for an unused attempt. Lock the pool, freeze the caller inventory, then lock the request and checkpoint. Recheck the old pending winner and charge, the inventory, exact reports, frontier and absence of a ticket or seal. Reserve spare capacity and insert the transfer receipt in the same transaction. Both charges remain held. Retry the same intent after an uncertain reply. Only the recorded transfer can recover the grant without contacting either journal.

Assume faithful read-committed transactions, durable protected histories, authenticated journals and exclusive allocation. Every registration writer must first accept the selection on this ledger. Exclude outstanding registrations from older writers before enabling replacement. The separate inventory reads cannot exclude such races. The transfer gives no evidence of physical quiescence.

In the `managed-recovery` fixture a committed diagnostic advances the prefix during replacement. The stale request fails. Other controls cover lost capacity, cancellation, a missing predecessor charge, a pending ticket and a failed receipt insert. Losing the successful reply preserves both holds. A stale predecessor cannot append a report or seal. After cancelling the successor and removing its journal, replay returns the original lines without restoring dispatch.

The ordinary held sweep and report checkpoint still require assignment zero. Only the explicit reservation command requests this change of authority. Use the {bpref "managed-warm-successor-visit"}[explicit successor visit] to start the replacement and compare the two prefixes.
:::

:::theorem "managed-warm-successor-visit" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-reservation, managed-start-recovery, replacement-report-prefix-comparison") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Row, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Comparison, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Visit, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.visit, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.expected, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.restricted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.dispatched, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.skipped_assignment, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Recovered, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.matched")
Supply one held row from the original roster, the retained replacement intent and the protected successor endpoint. The visitor skips assignments other than one before any I/O. It checks the full proposal, original enrollment, saved predecessor lines and exact transfer receipt without allocating work. The dispatch read inside {bpref "managed-start-recovery"}[Begin] can return only the pending, held successor on the pinned evaluator ledger. The dispatch can change between this observation and physical Start. An interrupted reply requires retry with the same attempt and token.

After a fresh or replayed admission, {bpref "replacement-report-prefix-comparison"}[compare the successor reports] from ordinal zero. Each report must reproduce the ordinal and complete raw line. A match retains the original page and the new page with their own attempts and sources. The visitor rechecks dispatch before returning a match. An empty open page defers to another visit. The result distinguishes a rejected observation from deferral. A matching prefix alone says nothing about successful completion or the right to register a later child.

The `managed-successor` fixture uses PostgreSQL and two protected evaluator processes with separate SQLite journals. It loses a fresh Start reply and observes an existing admission on replay. Both prior diagnostics match and both charges remain. Prefix comparison alone registers no child. A changed assignment, operation, descriptor, authority or missing transfer receipt cannot start a replacement. Cancellation during the replay withholds the match and prevents the next Start.

The scheduled sweep still needs to route these visits fairly. The selection library can accept the next report. Settling each producer requires independent quiescence evidence.
:::

:::theorem "managed-warm-successor-service" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-visit, managed-warm-successor-reservation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Request, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Request.intent, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Eligible, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Registered, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Registered.exact, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.visitScheduled, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.scheduled_matched")
Run `hydra-evaluation-reconciler-postgres --visit-managed-successors CONFIG REQUESTS` for an explicit list of reservations. A match requires the registered jobset and trigger token, the original operation and recorded assignment-zero grant, and a pending, charged assignment-one winner for this request, generation and replacement operation. The {bpref "managed-warm-successor-visit"}[visitor] checks the transfer and dispatch again. The command neither advances the ordinary cursors nor issues a reservation.

Use the scheduled configuration with a protected `managedSuccessor` object beside `managedWarmQueue`. Set the replacement journal’s `authority`, IPv4 or DNS `host`, `port` and `maxConcurrent` from 1 through 256. The optional `deadlineMs` and `reportReconstructionBytes` apply to this route. Authenticate the peer independently. Moving the address requires preserving the same protected journal.

Install and reserve through the {bpref "managed-warm-successor-provisioning"}[operator commands] first. Keep the issued identities and operator authorization across restarts. Set `action` to `visit-managed-successors` in REQUESTS. Pin `project`, `jobset`, `evaluatorHistory`, `destinationHistory`, `originalAuthority`, `successorAuthority`, `claimant` and the original `operation`. Give a nonempty `entries` array. Each entry contains the original `trigger`, `request`, `generation` zero, numeric `frontier` from 1 through 256, `nextAttempt`, `nextOperation` and `nextToken` as 32 byte values. Use Lean JSON decimal strings for all UInt64 fields. A malformed list, crossed configuration pin or repeated trigger, request or replacement token stops the command before any Start.

The command runs batches up to the per-process limit and prints one status per invocation in input order. Retry the same intent after `deferred` or an uncertain `unconfirmed` result. A `matched` prefix can precede failure. A `skipped`, `rejected` or `unconfirmed` visit makes the command fail after joining the batches. This assumes returning calls and writable output. Other processes have their own limits.

In `managed-successor-cli`, a hidden receipt prevents Start. A bad frontier leaves another entry runnable. One client loses the final dispatch reply while a second confirms the same prefix. PostgreSQL and evaluator restart preserve both replacement grants. The cancelled entry skips and its peer matches with the original evaluator offline. All five charges remain held, the cursors stay fixed and neither destination registry gains work.

The operator schedules repeated visits. Automatic discovery, fairness, child admission and release remain outside this command.
:::

:::theorem "managed-warm-successor-provisioning" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-reservation, managed-warm-successor-service") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.reserveScheduled, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.scheduled_reserved")
The installed PostgreSQL reconciler separates operator authorization from dispatch. Run `--install-managed-successors CONFIG` once after installing the transfer policy. It validates the replacement route and creates the immutable receipt table on the pinned evaluator ledger. A repeated migration fails. Inspect the committed schema after a lost installation reply.

Use the {bpref "managed-warm-successor-service"}[protected route and request list] with `action` set to `reserve-managed-successors`. Run `--reserve-managed-successors CONFIG REQUESTS` only after authorizing overlap and durably allocating the new identities. The command validates the static list before writing and processes entries in order. It rechecks the jobset, trigger, original key and operation before each {bpref "managed-warm-successor-reservation"}[reservation]. A returned receipt certifies the same original call and the requested replacement operation. The writer guards and durability assumptions of that reservation still apply.

Each entry prints `recorded` or `unconfirmed`. A failure leaves earlier commitments intact and the command exits nonzero after trying the remaining entries. Repeat the exact file. A fresh reservation must observe an unused attempt at the new journal. Recovery of a recorded transfer can use the retained page and grant histories without either journal. It still depends on the protected ledgers and the child inventory. Neither outcome certifies a live dispatch or physical quiescence.

The `managed-successor-cli` test refuses a crossed invocation and first use with an unavailable journal. It drops a successful grant reply, observes the next reservation and replays both offline before any Start. After cancellation and restart the historical reply remains recoverable. A changed token or operation fails and both producers remain charged for each replacement. Installation, authorization and visits do not provide replicated evaluator storage.
:::

:::proof "managed-warm-successor-provisioning"
Decompose the successful operation into the registered trigger read, proposal comparison and reservation. Substitute the original call equality. Apply the trigger, replacement and reservation theorems to those observations. The process and SQL checks remain integration evidence.
:::

:::theorem "managed-warm-successor-discovery" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-provisioning, managed-warm-trigger-roster, managed-warm-successor-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Discovery, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Discovery.request, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Discovery.active, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.discover, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Identified, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.identified, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.requested, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.active_winner")
A replacement coordinator can reconstruct a recorded reservation using the protected configuration and an original {bpref "managed-warm-trigger-roster"}[roster token]. The PostgreSQL reader needs neither an operator request file nor a live evaluator. The receipt transaction already records the parent key, predecessor and successor operations, descriptors and raw prefix. No second directory write is needed.

Read the transfer, predecessor frontier and assignment-one grant at the same parent. An ordinary row requires absence of both the transfer and the conditional grant, with no different winning operation. A partial or crossed record fails. Recompute the proposed successor for the configured journal, read the original open range again, compare the canonical evidence and check the recorded assignment-one comparison. The reconstructed request preserves the registered invocation, generation, token and producer. An active result observed that exact pending winner still charged. It cannot authorize a new reservation or certify quiescence.

Discovery retains historical identity after cancellation and after a child registration. That permits repair of a previously accepted selection. Reservations and visits still require the empty predecessor inventory. Concurrent dispatch still requires the protected Start operation to coalesce exact retries, a live dispatch check before Start and another check after comparison. Cancellation can occur between these observations.

In `ManagedSuccessorDiscovery.lean`, independent readers race on the same cancelled trigger after database restart. Only one advances the shared cursor. The next turns distinguish the ordinary grant and the pending replacement. Missing grant, checkpoint or transfer, malformed descriptor and crossed policy or authority fail. The `managed-successor` fixture rediscovers the cancelled intent between lost child registration, enrollment and delivery replies. Trust the durable histories, authenticated route, complete SQL reads and exclusive authorization of {bpref "managed-warm-successor-provisioning"}[replacement]. The library does not select a new authority when an evaluator is unavailable.
:::

:::proof "managed-warm-successor-discovery"
Decompose successful discovery into the original lookup, proposal, joined hint, frozen range, evidence comparison and decision read. Substitute the checked descriptor and original call. The trigger and proposal theorems recover the exact parent. Decision consistency rules out a later winner when the pending assignment equals one.
:::

:::theorem "managed-group-successor-prefix" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-discovery, managed-warm-group-transfer, managed-warm-successor-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.resumeGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.resumed_group")
A matched grouped resumption observed an active recorded transfer at the original trigger and then matched a fresh visit for its reconstructed request. The transfer evidence includes the installed policy with the complete ordered worker rule. Discovery checks the policy, both registrations and the fleet. The visit checks the empty predecessor child inventory through the managed destination writer and compares raw reports from ordinal zero on the replacement authority.

In `ManagedEvaluationCapacity.lean`, a one-unit pool refuses overlap. A larger pool retains both charges. For grouped work, the test advances the predecessor journal epoch, rejects a stale listener and refuses changed placement order, second operation, trigger and authority. A fresh coordinator without the request file confirms one replacement and no child. Trust the protected SQL histories, exclusive allocation and authenticated journal routes. No observation establishes that the predecessor process stopped. Ordinary grouped polling refuses assignment one. The {bpref "managed-group-successor-selection"}[grouped selection provider] handles the next report separately. Automatic failover and settlement remain open.
:::

:::proof "managed-group-successor-prefix"
Split discovery and the active guard. A missing or inactive transfer cannot yield a match. Apply the discovery theorem to the recorded transfer and retain the subsequent scheduled visit at its exact returned state.
:::

:::theorem "managed-warm-successor-selection" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-visit, evaluation-successor-selection, managed-warm-selection-recovery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.accept, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.Accepted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.accepted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.Decoded, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.bound, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.encode, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.decode, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.decoded, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.propose, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.repair, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.Repaired, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.repaired")
Install the selection and delivery tables on the evaluator ledger after the transfer table. The library polls one report immediately after the {bpref "managed-warm-successor-visit"}[matched prefix], carrying the successor’s marker. An open gap defers. A rejected prefix, failed seal or invalid selection prevents fresh acceptance. The {bpref "evaluation-successor-selection"}[checked proposal] keeps the successor’s report evidence under the original logical parent.

The writer locks the pool, request and predecessor cursor. A new ticket requires the same frozen rows and policy, exact transfer and assignment-one grant, pending winner and matching held charge. It records both prefixes, the continuation, producer descriptors and citation before registration. Only an identical ticket can replay at that request and generation. The original checkpoint stays at its frozen frontier.

Repair reconstructs the ticket without either evaluator. It verifies the original trigger and grant, regenerates the proposal and checks the canonical bytes against the retained transfer and checkpoint. Before a delivery receipt, it can retry the same registration and enrollment. Afterward it must recover the exact child key and retained enrollment. Missing evidence fails closed. The receipt establishes delivery of a selection. It grants no launch permission and establishes no producer success or quiescence.

Assume protected read-committed histories and exclusive ticket-based registration across both writers. The evaluator lock cannot exclude an independent destination writer. The {bpref "managed-warm-successor-service"}[visit command] stops at comparison. Automatic selection and repair, end-to-end successor publication and independent settlement still require integration.
:::

:::proof "managed-warm-successor-selection"
Follow the successful visit, continuation read, proposal and writer response. Reparse the stored lines and compare the complete encoding. Split recovery on the immutable delivery receipt. An existing key requires the same registration and enrollment. Otherwise the exact child must pass the enrollment check before its key can be recorded.
:::

In `NamedAdmission.lean` the `managed-successor` fixture loses the acceptance reply while the positive report is open. It cancels the assignment and observes evaluator exit 73. Repair loses replies after registration, enrollment and delivery. Replay finds one child under the original attempt and none under the successor. A changed trigger, operation, frontier or noncanonical ticket fails, as does hiding the delivered child or its enrollment. Repair leaves the cancelled assignment charged without dispatch.

:::theorem "managed-group-successor-selection" (parent := "jobset-web-implementation") (uses := "managed-group-successor-prefix, managed-warm-successor-selection, managed-warm-group-transfer, postgres-placement-set-observation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.acceptGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.AcceptedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.acceptedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.repairGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.RepairedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection.repairedGroup")
The grouped PostgreSQL provider extends the {bpref "managed-group-successor-prefix"}[matched replacement prefix] by one selected report. Acceptance uses the {bpref "managed-warm-successor-selection"}[assignment-one ticket] with the installed group policy. The logical registration belongs to the original attempt. Its evidence cites the actual successor, source and ordinal.

Repair verifies the installed policy, the original grant and the replacement ticket before checking the child inventory. A pending delivery confirms the original registration, retains every placement and observes the complete group before recording the key. An existing delivery requires that key and all alternatives to remain present. It does not repeat registration or enrollment. An evaluator enrollment check can still take a row lock.

Assume authenticated journal reads, protected PostgreSQL histories and exclusive ticket-based registration across both writers. This library operation returns a selected intent and a key. It grants no worker assignment. The {bpref "managed-group-successor-command"}[operator commands] use the same provider. Assignment-one gateway and issuer integration and settlement remain separate.
:::

:::proof "managed-group-successor-selection"
Apply the visit and suffix checks to the verified group. Reconstruct the exact ticket under the ordered rule. Split on the delivery read. For a pending delivery follow registration through its inventory readback and the grouped enrollment transaction. Both branches require the {bpref "postgres-placement-set-observation"}[complete observation] at the returned key.
:::

`ManagedEvaluationCapacity.lean` loses a replayed acceptance reply and interrupts repair between registration and enrollment. It rejects the old authority, an unrelated replacement and reordered placements. After restarting its isolated PostgreSQL cluster with both evaluator listeners offline, it checks that hiding a single alternative prevents replay. Once restored, the original key and ticket return with two evaluator grants, one child and no realization grant.

:::theorem "managed-group-successor-command" (parent := "jobset-web-implementation") (uses := "managed-group-successor-selection, managed-warm-successor-discovery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.ticket, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.selectGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.selectedGroup")
A positive grouped selection requires an active supplied discovery. It accepts the discovered call at assignment one through the {bpref "managed-group-successor-selection"}[grouped provider]. Attribution to the registered trigger requires the preceding {bpref "managed-warm-successor-discovery"}[discovery] read.

On the grouped operator configuration with a protected `managedSuccessor` route, install the transfer table first and then run `--install-managed-successor-selection CONFIG` once. Use `--select-grouped-successor CONFIG TRIGGER` on an existing reservation. This can contact the replacement evaluator again. An open short prefix or continuation returns `pending`. An inactive grant, skipped dispatch or rejected comparison fails. Only a confirmed ticket returns `accepted`.

Use `--repair-grouped-successor CONFIG TRIGGER` to finish delivery, including after a lost reply. An active transfer without a ticket returns `pending`. With a ticket the command rechecks the immutable evidence and returns `repaired` with the child request and generation. This requires neither evaluator listener nor a fresh dispatch. Both commands require the registered trigger and return `missing` if discovery finds no transfer. Neither command reserves a replacement, grants a worker or releases a hold.
:::

:::proof "managed-group-successor-command"
Split the active guard and apply grouped acceptance to the exact supplied successor call. This helper theorem leaves command parsing, discovery and SQL correspondence to the service and its deployment.

In `ManagedEvaluationCapacity.lean`, a gate withholds the continuation after a matched prefix. Both commands report `pending` and the ticket table stays empty. Opening the gate permits the first command to accept. The fixture drops the provider reply on replay, then runs selection again. It interrupts provider repair after registration and before enrollment. With both listeners offline, a fresh command completes delivery and another recovers the same key after PostgreSQL restarts.
:::

:::theorem "managed-group-successor-polling" (parent := "jobset-web-implementation") (uses := "managed-group-successor-command, managed-warm-trigger-roster") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.Actions, Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.run, Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.confirmed, Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.inactive, Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation.retained, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll.Config, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll.reopen, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.GroupPoll.runOnce")
A positive token visit either confirms ordinary delivery after discovering no transfer or repairs the same transfer it discovered. In the second case it found a ticket or first confirmed active acceptance. An inactive transfer without a ticket stays pending. A failed discovery cannot authorize ordinary work.

The opt-in grouped roster pins a distinct replacement authority and selection mode alongside the original scope, ordered policy, evaluation placement and success trust. It uses the {bpref "managed-group-successor-command"}[grouped operator provider] after explicit reservation. Its ordinary held scan skips assignment one and predecessors with retained transfer records. Other owners and visits already in flight may still act. Cursor progress alone does not confirm delivery. A bounded page may omit a new original and its report lookup can fail until a later visit starts it.
:::

:::proof "managed-group-successor-polling"
Invert the successful sequence of actions. Split discovery, then the ticket check. The fresh branch must pass both the active and acceptance checks before repair. The proof concerns one token and assumes faithful discovery, selection and repair callbacks. PostgreSQL correspondence requires protected histories with intact foreign keys, authenticated routes and a reservation writer using the configured replacement authority. The roster neither authorizes a replacement grant nor settles a transfer.

In `GroupedSuccessorPoll.lean`, mismatched policy and version fail even on an empty scan. Losing a listener leaves the original charge intact. After explicit reservation the fixture blocks registration, cancels the accepted grant and recovers the ticket with both listeners offline. A new original then delivers while both transferred charges remain held.
:::

:::theorem "managed-warm-successor-observation" (parent := "jobset-web-implementation") (uses := "managed-warm-successor-selection, postgres-scheduled-history-observation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.Producer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspect, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.Delivered, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.Associated, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspected, Hydra.Web.Jobsets.NamedQueue.citedReportAt")
The managed gateway and assigned issuer read the same protected schedule. Assignment zero uses the {bpref "postgres-scheduled-history-observation"}[original checkpoint]. For assignment one the reader requires the original grant and enrollment, the exact replacement comparison and a canonical {bpref "managed-warm-successor-selection"}[selection ticket]. A child also requires the matching delivery receipt, a unique registration under the original attempt, an empty inventory under the successor attempt and the exact managed enrollment. A third assignment fails the read.

The gateway checks the producer authority, operation, assignment, attempt and source against the physical report. The realization keeps the trigger’s invocation and logical attempt. The single configured evaluator cannot serve the distinct replacement authority, so the gateway can show the child while evaluation and report accounting remain pending. The ticket grants no permission to start, repair or release work. These separate reads rely on immutable associations, exclusive registration and continuous protected histories.
:::

:::proof "managed-warm-successor-observation"
Split on the comparison read for the registered proposal. For a replacement, follow the original enrollment read, ticket decoding and comparison with the observed winner. The delivery read checks the ticket bytes and frozen prefix again. Match its child key to the destination inventory and follow the checked offer into the progress read.
:::

In `managed-successor` an accepted row remains hidden through interruptions after registration and enrollment. After delivery the child survives loss of the reply and the original evaluator route cannot serve its journal. The fixture changes each producer field separately and hides the child or enrollment. It also supplies a separate release after the failed command exits and reads the child again without changing the predecessor hold.

:::theorem "managed-group-successor-observation" (parent := "jobset-web-implementation") (uses := "managed-group-successor-selection, managed-warm-successor-observation, postgres-placement-set-observation, managed-group-selection-read") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.GroupAssociated, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectedGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.AnyGroupAssociated, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectedAnyGroup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectedAnyGroup_observed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.HigherAssignment, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroup_rejects_higher_assignment")
The read-only PostgreSQL observer `inspectGroup` requires assignment one and a pinned replacement authority. It checks the original trigger, placement, grant and enrollment before reading the transfer and canonical ticket. A missing ticket gives no producer. An accepted ticket without delivery reveals the producer alone. A returned child requires the matching delivery receipt, original logical registration, empty successor inventory and a checked observation of every alternative in the installed order.

Grouped transfer authentication, cache recovery, replanning, grouped assigned issuance and publication journal recovery use `inspectAnyGroup`, which reads the current winning assignment without pinning a replacement authority in advance. Assignment zero delegates to the {bpref "managed-group-selection-read"}[original grouped checkpoint], assignment one parses the replacement authority from the winning grant descriptor and delegates to `inspectGroup`, and any higher assignment fails closed. Both branches establish the same destination placement observation over the installed order.

The association records the actual replacement authority, operation, attempt and source. The child keeps the original trigger attempt. Failure never selects a predecessor result. These successive reads rely on protected histories remaining continuous across calls. They establish neither a simultaneous snapshot nor permission to dispatch or settle work.
:::

:::proof "managed-group-successor-observation"
For `inspectGroup`, recover the unchanged rule and destination from group verification, follow the exact trigger lookup and grant decision through ticket reconstruction, substitute the delivery key from inventory and apply the complete placement observation theorem at that key. For `inspectAnyGroup`, split on the winning assignment: assignment zero reduces to `ScheduledObservation.inspectedGroup`, assignment one decodes the replacement work descriptor and authority and reduces to `inspectedGroup`, and any other assignment returns the unconfirmed-grant error immediately after the decision read.
:::

After restarting PostgreSQL without either evaluator, `ManagedEvaluationCapacity.lean` reads the delivered child under a role denied ledger updates. It rejects a changed authority, reordered or reduced policy, a hidden transfer, ticket, report row or second enrollment. Hiding only the delivery withholds the child.

:::theorem "managed-warm-successor-polling" (parent := "jobset-web-implementation") (uses := "managed-warm-trigger-roster, managed-warm-successor-discovery, managed-warm-successor-selection, managed-warm-successor-service") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Poll, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.poll, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Routed, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.routed")
Both `--visit-roster` and `--poll-roster` can use one shared trigger traversal to recover recorded replacements. Before installing the roster, add `managedSuccessorPolling` beside the protected `managedSuccessor` route. Set it to `visit` or `visit-and-repair`. Each turn visits one token. The per-process `maxConcurrent` setting applies only to explicit request lists. The installed cursor pins the replacement journal authority and repair permission. A reader with a different mode or authority cannot advance that cursor. The original configuration without this field preserves the original cursor encoding. No command upgrades a live cursor. Explicit trigger visits keep their existing behavior.

In either mode, install the {bpref "managed-warm-successor-provisioning"}[transfer table] first. For repair also run `--install-managed-successor-selection CONFIG` once on the same evaluator ledger before polling. Keep both evaluator routes and all registration and reservation histories pinned. Overlap authorization and allocation still belong to the operator.

For the selected trigger, {bpref "managed-warm-successor-discovery"}[read the recorded transfer]. Only an ordinary result permits the original visit. With repair enabled, an accepted ticket takes the {bpref "managed-warm-successor-selection"}[repair path] even after cancellation. Repair needs no live evaluator. A failed repair cannot fall through to Start. Without repair or an observed ticket, only an active replacement reaches the explicit visit. A matching prefix remains pending. An inactive assignment stays pending. A rejected comparison fails the turn. The roster can advance after a failed attempt.

Ticket inspection and Start are separate. A concurrent acceptance or cancellation may require another turn. Dispatch still relies on the protected evaluator to deduplicate repeated Start attempts and on the live checks around comparison. The poller neither authorizes new attempts nor accepts new successor selections or releases their charges.

The PostgreSQL fixtures start a fresh poller with only the protected configuration after removing the operator files. A mismatched mode or authority cannot move the cursor. The active producer matches after restart. In a second history a poller with offline evaluator routes loses the child registration reply after cancellation. Further interruptions after enrollment and delivery still leave one confirmed child on a later roster visit.
:::

:::proof "managed-warm-successor-polling"
Split on the configured authority and repair permission, then the discovery, ticket and active observations. Each successful branch identifies its exact calls. The command parser, cursor encoding and process behavior are separate integration checks.
:::

:::theorem "managed-warm-scheduled-publication" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, managed-warm-successor-observation, named-publication-read, named-publication-archive, named-publication-postgres") (lean := "Hydra.Controller.NamedDelivery.Publication.Managed.query, Hydra.Controller.NamedDelivery.Publication.Managed.permits, Hydra.Controller.NamedDelivery.Publication.Managed.permits_iff, Hydra.Controller.NamedDelivery.Publication.Managed.received")
Supply the authenticated trigger, enrolled selection and successful receipt for one managed output. Assume the reader finds the protected issuance, binds it to the order and uses the receiver opened for that order. If its observation returns the terminal artifact, the issuance preserves this invocation, selected output, full dispatch including assignment, launch JSON, ordinal and citation bytes. The receiving registry verifies the first confirmed reference and the whole closure table carried by the issued worker retention report. This covers one output at that observation.

For optional receiving observations, add `remote.namedPublication` beside `remote.managedWarmQueue`. Configure the authorized `receiver`, its `host` and `port`, a total `deadlineMs` and a receiver message limit `maxBytes`. Select exactly one source of confirmations. A gateway with local access uses an `acknowledgements` array. Each entry selects an absolute protected sender file in `path` by `project`, `jobset`, decimal string `invocation`, segmented `job` and `output`. The issuer and gateway use the same opaque registration identifier `/managed/<evaluation origin>` from the pinned evaluator authority. It supplies no filesystem location. The order uses the worker wire history and scope. Preserve the first issuance and confirmation under the sender lock and authenticate the peer independently.

Gateways on other hosts can use an `archive` object with `host`, `port` and `maxBytes`. On the sender host run `nix run .#hydra-publication-archive -- /absolute/archive.json`. Supply `receiver`, `port`, `maxBytes` and an `acknowledgements` array there. Each row binds an absolute `path` to the entire issued `selection`, including `registrations` and `trigger`. The {bpref "named-publication-archive"}[archive] listens on IPv4 loopback over h2c. Connect the gateways through a separately authenticated channel restricted to trusted readers of the original registration and worker evidence. Each lookup shares the deadline with a fresh receiver observation. There is no fallback between sources.

A managed route can instead use a `journal` object with `postgres` (a read-only libpq service target with `service` and absolute `serviceFile`), the provisioned `identity` of the {bpref "named-publication-postgres"}[shared journal] and the receiving registry’s `directory`. The directory is compared as part of the receiving identity. The gateway opens no receiving or sender files. It uses the PostgreSQL client from the route’s registry configuration. For a portfolio, configure this choice on each participating managed route. An ordinary `namedQueue` cannot select this source. A journal read requires the complete scheduled result and a matching first confirmation before the gateway can challenge that reference.

Only a historical run GET requests this observation. After collecting the worker result, the gateway rechecks attribution. It requires the worker receipt’s path, NAR hash and size on the bound order before contacting the receiver and checks the returned artifact again. A late reply, unavailable receiver, failed optional lookup or mismatched acknowledgement leaves the worker row unchanged. The deadline governs acceptance and the receiving call. The journal reader sets a statement timeout from the remaining budget. It waits for one direct psql client, including connection setup and standard input and output, under the same monotonic deadline. It requires a clean exit and complete reply before expiry, kills a stalled client and checks the remaining budget again before contacting the receiver. The issuer’s write and retry protocol is unchanged.

`PostgresReadDeadline.lean` exercises a blocked input pipe, output followed by a stalled client, large simultaneous transfers and a slow PostgreSQL statement. It checks that the timed-out client disappears and later reads and writes still work. This assumes the configured executable is the direct local client and closes its pipes on exit. Earlier registration and result reads, local process creation, runtime scheduling and decoding can still delay the HTTP response.

In `managed-http`, the separate issuer and sender run outside HTTP. After gateway replacement a fresh gRPC observation confirms the original receiving reference. Substituting another invocation with the same order or removing its acknowledgement prevents a call. Stopping the receiver removes publication while preserving the historical output.

Two further cold gateway processes use one archive with no sender paths in their configurations. Each confirms the original reference separately. Swapping the issuance blocks both observations before the receiver. Stopping the archive leaves both historical reads available without a retained publication. This loopback test keeps the sender’s protected storage intact. It leaves cross-host channel deployment and recovery of the archive itself open.

The same fixture deletes the order, sender configuration, worker configuration and ACK pair. A gateway using read-only journal credentials withholds publication while confirmation is pending. After a separate process confirms the installation, a run GET observes the first reference. A reader pinned to another history makes no receiving call. The original journal reader withholds publication again when the receiver stops, preserving the historical result.
:::

:::theorem "managed-warm-assigned-issuer" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-publication, managed-warm-successor-observation, nix-positive-taskless-recovery, named-original-handover") (lean := "Hydra.Controller.NamedDelivery.Postgres.Managed.original_read, Hydra.Controller.NamedDelivery.Postgres.Managed.retired_read, Hydra.Agent.NixExecutionBoundary.readProtected, Hydra.Agent.NixExecutionBoundary.success_of_readProtected, Hydra.Controller.NamedRetention.retainOriginal, Hydra.Controller.NamedDelivery.Postgres.Managed.issue")
For one scheduled child at worker assignment zero, including a child from a {bpref "managed-warm-successor-observation"}[delivered evaluator replacement], a successful original lookup supplies the protected trigger association, the recorded named result, a retired claim with quiescence evidence and the assigned worker instance. These are successive reads. The transcript reader checks the ledger and recovers the joined execution record without a launch action. A successful transcript read alone cannot establish the identity of the host.

Run `hydra-managed-warm-issuer-postgres POLICY TRIGGER_ID ORDER` on the assigned worker. Protect the policy, order directory, original execution directory, local store and retention registry against replacement or copying. Supply `project`, `jobset`, `managedWarmQueue`, the supervisor configuration path in `worker`, the independently provisioned `workerInstance`, the local retention directory in `registry` and the receiving `receiver` and `directory` in `destination`. The scheduled histories use read-only connections. Fleet locking uses the guarded worker writer. These authorities must remain continuous through handover.

The issuer checks the original root path, NAR hash and size against the captured source before releasing provisional protection. Replay requires the original winner, registration and retained source. In `managed-http`, an altered terminal NAR leaves the provisional root intact. An absent provisional root before first handover and an incomplete prior issuance both prevent export. After source garbage collection the ordinary sender copies the closure. The receiver retains it and loses its reply. After receiving garbage collection, retry recovers the same reference without a second copy. This exercises one real two-path closure with simulated build and supervisor commands. Deployment still has to bind the protected worker to its physical store and reach the authorized receiver.
:::

:::theorem "managed-group-assigned-issuer" (parent := "jobset-web-implementation") (uses := "postgres-retired-placement, managed-warm-assigned-issuer, managed-group-successor-observation, named-original-handover, named-delivery-issuance, named-publication-postgres") (lean := "Hydra.Controller.NamedDelivery.Postgres.Managed.placementQuery, Hydra.Controller.NamedDelivery.Postgres.Managed.placementQuery_checked, Hydra.Controller.NamedDelivery.Postgres.Managed.readGroup_checked, Hydra.Controller.NamedDelivery.Postgres.Managed.issueGroup, Hydra.Controller.NamedDelivery.Postgres.Managed.issueGroup_checked")
The grouped issuer reopens the protected trigger and uses the selected intent and child key returned by the grouped checkpoint reader. The {bpref "postgres-retired-placement"}[retired placement] supplies the named receipt, recorded worker instance and joined execution identity. The query preserves all original offers in order. The winning operation identifies one position. Its dispatch at assignment zero supplies the worker and descriptor for the successful receipt.

Successful issuance checks the ordered claimant roster and original worker instance. It resolves the launch under the profile at that position and calls the {bpref "named-original-handover"}[original handover] with the same proposal, quiescence record and terminal artifact. The separate reads require stable, authenticated histories and the original local store and execution boundary.
:::

Use the {bpref "managed-warm-assigned-issuer"}[assigned issuer command] with `groupedManaged` set to `true` in the protected policy. Use the grouped setup receipt with its single scheduled evaluator, multiple ordered workers and colocated realization registry and ledger. Supply the original supervisor configuration and instance even after a replacement joins. The configured destination pins the receiver and its registry directory in the order. Issuance establishes no receiving confirmation.

For the {bpref "named-publication-postgres"}[shared journal], provision a separate profile with `groupedManaged` set to `true`, the same `project`, `jobset` and `managedWarmQueue`, journal `postgres` and `identity`, and the original `receiver` and `directory`. Include `host`, `port`, `maxBytes` and `deadlineMs` for reservation, remote retry and observation. On the receiving host use only one of `cache` and `privateS3Cache` in place of those endpoint fields for cache recovery. Protect these profiles, preserve the original histories and authenticate the receiver independently.

Run `--reserve-publication PROFILE TRIGGER ORDER` while the issued pair is available. All grouped journal commands reconstruct the original registration, ordered offers, winning dispatch and terminal artifact through read-only queries. After reservation, `--resume-publication PROFILE TRIGGER` can confirm an installed receiver without the worker files. A saved confirmation skips delivery. Use `--observe-publication PROFILE TRIGGER` to challenge that exact receiving reference again.

In `ManagedWarmWorkerService.lean`, the first alternative is refused and the second succeeds through the worker RPC. The build and service manager are simulated. A real Nix store protects two paths. Pending, failed and crossed results, including a changed NAR hash, do not transfer provisional protection. After worker replacement and capacity release the original worker issues the order. Replay rejects another receiver or directory and preserves the original issuance after garbage collection. A changed registration fails reservation. With the order files offline, a missing upload and then a lost receiver reply leave the journal pending. A later probe confirms the installed receipt and a separate observation checks the same reference.

:::theorem "managed-warm-scheduled-visit" (parent := "jobset-web-implementation") (uses := "postgres-first-report-admission, managed-warm-scheduled-evaluator, selection-from-open-prefix, causal-admission-safety, scheduled-report-reader, iets-evaluation-journal, managed-warm-registration-pass") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.reconciled, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.same_call, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.Advanced, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.Visited, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.transfer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.SealedAdmission, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.sealed_admission, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.sealed_prior")
A successful live visit checks the policy, reads the requested scope and token, compares placement and enrolls that trigger before the admission and held rounds. Both rounds serve the roster. The following grant observation concerns the same trigger. Any observed grant is assignment zero on the original authority and has the exact enrolled call, including its operation, claimant and descriptor.

After a grant, the protected read starts at the checkpoint frontier or repeats its last selected ordinal. A pending answer follows a missing grant, an empty open page or an advance over an unrelated row. An unrelated advance requires a compatible answer at the current name, an empty destination read, an acknowledged append and a matching readback.

A transfer observes the protected selected row, classifies the selection and checks the offer. Before requesting the destination key for a new row it requires {bpref "postgres-first-report-admission"}[acceptance on the evaluator ledger]. It reads back the evaluator checkpoint after any required append and retains the child proposal on the managed ledger. An open read can race a later seal. The result establishes neither a child grant nor physical release.

For a sealed page the marker must agree with any retained marker and count strictly beyond the selected ordinal. At the frontier, check for an earlier answer at the configured name before reading the destination inventory. Ordinal zero has no earlier answer. If the gate retains the seal and finds no matching prior intent, the managed route requires an empty inventory and successful completion. After confirming the key, append from the observed predecessor, including any retained marker. A retry behind the frontier requires the original registration. Ordinary sealed delivery also needs that registration unless it is replaying an accepted open row. Both routes retry that row without adding a later seal. Direct delivery can retry a pending selection using the original grant after replacement. The scheduled live path requires the original winner. Interrupted selections can take the separate {bpref "managed-warm-automatic-recovery"}[repair path].

The report table through the selected row determines build eligibility. The producer may already have finished. A later conflict still prevents consistent materialization of the full history. The earlier citation alone establishes no final verdict or publication authority. Keeping the failed-finish restriction on fresh transfer is a choice of this adapter. A subsequent failure cannot erase an earlier registration.

These reads are separate transactions. Preserve the original histories, journal and selection policy and exclude competing registrations for other selections on this attempt. The inventory read cannot establish absence at the registration effect.
:::

:::theorem "managed-warm-trigger-roster" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-visit, postgres-registration-cursor") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.policyBytes, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Config, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.install, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.marker, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.verify, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.select, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.selected, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Turn, Hydra.Controller.PostgresJobsetRunRegistry.firstThroughUsing, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.cursor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.interval, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.next, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.next_selected, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Result, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.runOnce, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.attempted")
A returned comparison uses the interval recovered from the observed cursor. One PostgreSQL statement reads a candidate and separately computes the minimum eligible invocation for the same jobset and interval. It requires the cut and any nonzero lower key to exist in that scope. Lean checks that the selected row lies strictly after the lower key and at or below the cut, and that its invocation equals the reported minimum.

Omitting the first row from the candidate alone now fails. A shared predicate error or a forged matching minimum can still hide it. An empty registry at the initial high-water read yields no visit. Once the cut is nonzero, a missing witness fails the pass.

The visit on the selected token returned the reported result or error between two exact point checks. The comparison used the observed cursor and that invocation and cut. This assumes authentic, append-only authorities across calls. Repeated observations cannot rule out an intervening substitution.

After provisioning the transfer, run `hydra-evaluation-reconciler-postgres --install-roster CONFIG` once with installation authority. Supply `project`, `jobset`, `managedWarmQueue` and the same optional `trustDirectSuccess` setting used for visits. For {bpref "managed-warm-successor-polling"}[replacement polling] also supply the replacement mode and route. The installer checks the original histories and transfer policy without the original evaluator address or report renderer. It accepts the complete visit configuration too.

For live alternatives, run `hydra-managed-warm-setup-postgres` with installation authority on three fresh databases. Set `groupedManaged` to true and supply one protected evaluator and an ordered rule with distinct placement IDs, workers, claimants and operations. Keep the returned service references and pins protected. Both destination references must name the same managed database. Use that receipt as `CONFIG` for roster installation, then run `--poll-roster CONFIG` on each coordinator with reconciliation privileges. The single-placement format remains unchanged. Grouped setup excludes cold reservation, controlled intake, singleton admission policies and successor journal authorities. A listener can {bpref "managed-group-selection-read"}[reopen the original authority]. Scheduling needs a live admitted worker. `ManagedGroupInstallation.lean` restarts the poller between an open evaluation and transfer, checks both alternatives on one child, then uses `--recover-selection CONFIG TRIGGER_ID` with the evaluator offline. This native PostgreSQL check leaves host failover to deployment tests.

Repeat `--visit-roster CONFIG` on the same histories. Both discovery and exact visits require the evaluator’s IPv4 or DNS `host` and `port` and validate the optional `deadlineMs` before reading triggers, even for an empty roster. The separate evaluation ledger cursor pins the jobset, transfer policy, evaluator placement and direct trust setting. Each traversal fixes its highest invocation before reading the first page. New arrivals wait until the next traversal. A missing retained suffix or changed authority stops the pass.

Concurrent callers can attempt the same registration. A failed visit still reports failure after the comparison, so a winning comparison can let another trigger proceed. Retry uncertain outcomes by reading again. Fair visits require continued passes, eventual responses and a retained history. No cursor result establishes physical release, timely transfer or exactly one execution.

`ScheduledRoster.lean` uses invocation keys 7 and 42, with 8 assigned to another jobset. Returning only 42 from the beginning passes the point check but fails the minimum comparison before the callback. The fixture also checks a refused placement beside an independent pending evaluation, original grant replay, a late arrival, a competing caller and a stale comparison after the same marker recurs. The fixture pads one open report beyond the ordinary page limit. Both visit modes refuse a reconstruction budget one byte short without losing the grant or registering a child. At the exact budget fresh visits transfer the original selection and retain the same child key and evidence.
:::

:::proof "managed-warm-trigger-roster" (uses := "registration-attempt-rank")
Fix the retained prefix through the cut in strictly increasing invocation order, with later registrations appended. For an authentic candidate from that prefix, the interval checks place its key after the cursor and within the cut. If the reported minimum is faithful, equality with that minimum makes the key a lower bound for all remaining keys in the interval. This gives the exact width-one page required by the {bpref "registration-attempt-rank"}[rank argument].
:::

:::theorem "managed-warm-trigger-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-trigger-roster, registration-attempt-rank") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.interval_initial, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.interval_saved, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.Visited, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Roster.comparison")
A new roster starts at zero. A saved unfinished traversal keeps both decoded bounds without consulting the latest registration. A completed traversal starts again at zero with a cut at least as high as the previous one. These statements concern successful interval reads.

For a selected turn, require the first point check, the policy check after the callback and the second point check. The comparison uses the observed revision and marker and proposes the selected invocation with the same cut. The callback on the selected token can return or raise an error. An `advanced` reply produces a winning `runOnce` result with that outcome. An error from the comparison transaction propagates to the caller even when the database committed.

`ScheduledRoster.lean` gives the same error before sending the comparison and after hiding its successful reply. Both visits to invocation 7 fail. Only the committed comparison moves the cursor. A later registration leaves the recovered cut unchanged. Omitting invocation 42 from the middle of that traversal fails before the callback. The next passes visit 42 and the old final row before a new traversal includes the append.
:::

:::proof "managed-warm-trigger-recovery" (uses := "registration-attempt-rank")
Order the protected cursor's comparisons by effect, pairing each committed revision with its actual turn, request and transaction, including commits with lost replies. A caller error alone cannot supply this pairing. Require enough revisions, stable policy and histories, and faithful decoding of the saved position. Use the invocation as a natural number and the full token and registration as the row. For each winner, identify the observed interval with the current position and fixed cut. Require the returned row to belong to the authentic history and the reported minimum to bound every eligible retained invocation from below.

The comparison supplies the attempted visit, row membership in the reply, strict lower bound and inclusive upper bound. Apply the {bpref "registration-attempt-rank"}[rank result] with later appends above the cut. Keep the position unchanged on losses and idle slots. If each nonempty suffix eventually gets another winner, the winning attempts cover the initial suffix in order. Starting at zero covers all positive keys through the cut. Further visits may repeat work and no bound follows on time, transfer or release.
:::

:::theorem "managed-warm-direct-wait" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-evaluator") (lean := "Hydra.Controller.NamedEvaluationConsumer.direct_waits")
Suppose a held visit checks the descriptor, protected authority, claimant and original grant receipt, then observes a successful direct command. With direct trust and prelaunch disabled, the consumer returns at the state of that seal observation. This branch waits for quiescence without resolving or releasing the assignment. Other controllers can still act concurrently.
:::

:::theorem "jobset-gateway-read-failure" (parent := "jobset-web-implementation") (uses := "jobset-gateway-endpoint, jobset-gateway-checked-reply") (lean := "Hydra.Web.Http.Observation.failed_read_is_not_absence")
When a read raises an exception, checking the key alone would allow an absent jobset. The handler admits unavailability and excludes absence.
:::

:::theorem "jobset-gateway-run-lookup" (parent := "jobset-web-implementation") (uses := "jobset-gateway-endpoint, jobset-gateway-checked-reply") (lean := "Hydra.Web.Http.Observation.history_iff, Hydra.Web.Http.Observation.run_iff, Hydra.Web.Http.Observation.wrong_epoch")
At a decoded history or run command, dispatch returns a well-keyed answer exactly when the service returns those same data. A present run also carries the responding service’s log capability. This check leaves explicit absence unchanged. The history keeps the service’s order.

Suppose two epochs both contain run 7. If the service answers a request for the first epoch with the second epoch’s record, the projected roles can exchange unavailability. The caller cannot observe a run or even absence from that invocation.
:::

:::theorem "jobset-history-follow-up" (parent := "jobset-web-implementation") (uses := "jobset-gateway-run-lookup, jobset-gateway-exchange") (lean := "Hydra.Web.Http.Observation.followRun?, Hydra.Web.Http.Observation.history_run_iff")
The caller selects one entry from the history reply in its local cell. The two projected exchanges admit a given run observation exactly when the first service lists that nonblank epoch and run number together at the chosen position for this jobset, and the second service returns that observation at the selected key.

For example, a history containing only `(101, 7)` and `(102, 8)` cannot supply a link to `(101, 8)`. A missing epoch supplies no link. The services and their initial states can differ. Even a disclosed handle can yield explicit absence on the next call. Unavailability and a cut remain distinct.
:::

:::theorem "jobset-history-page" (parent := "jobset-web-implementation") (uses := "jobset-history-follow-up, jobset-gateway-endpoint") (lean := "Hydra.Jobset.HistoryPage.valid, Hydra.Protocol.JobsetGateway.pageMatches, Hydra.Web.Http.Observation.historyPage_iff, Hydra.Web.Http.Observation.page_run_iff")
At the requested jobset, cursor and width, a checked page result corresponds exactly to that service answer. Only a continuation can report expiration. For a given checked page, the two projected exchanges can deliver a run observation exactly when the first service returns that page, its chosen entry supplies the nonblank epoch and run number, and the second service returns that observation at the selected key. The second answer can still be absence.
:::

The check enforces increasing run numbers, the requested range and a full page before a continuation. It cannot prove completeness. After run 1 with an upper bound of run 3, a page containing only run 3 could omit run 2.

:::theorem "jobset-history-cut" (parent := "jobset-web-implementation") (uses := "jobset-history-page") (lean := "Hydra.Web.Jobsets.DurableService.resume_at_cut, Hydra.Web.Jobsets.DurableService.history_width, Hydra.Web.Jobsets.DurableService.history_page_rows")
The registry model returns the requested number of registrations after the cursor, or the entire suffix if shorter. Opening the gateway rejects a registry whose declared ceiling cannot serve the widest history request. Every accepted width is therefore preserved. The SQLite, PostgreSQL and native gRPC routes each allow 256 rows.

The first page fixes the latest registration as the upper bound. On continuation the durable adapter checks that handle separately, then drops rows newer than the bound from the data page. If the jobset history has only grown by appending registrations and the registry returns the exact requested rows, the page check receives precisely the handles it would have received at the original cut.
:::

Each page reads in increasing invocation order, starting after the previous page's last run. The HTTP adapter lets the caller choose 1 to 256 handles per page without limiting the total history. A missing or changed upper handle expires the continuation. An empty first page has no continuation. A legacy bound with no epoch cannot distinguish a replacement that reuses its number.

A cursor selects a range. It cannot establish what a caller has seen. An insertion behind the cursor can be missed, and deleting an intermediate registration can leave both the cursor and the upper handle unchanged. The provider must preserve the earlier scoped history.

:::theorem "jobset-catalog-exchange" (parent := "jobset-web-implementation") (uses := "jobset-work-catalog, jobset-gateway-endpoint") (lean := "Hydra.Jobset.CatalogResult.matchesQuery, Hydra.Jobset.CatalogResult.v1Scopes, Hydra.Protocol.JobsetGateway.catalogMatches, Hydra.Protocol.JobsetGateway.catalogMatches_iff, Hydra.Web.Http.Observation.catalog_exchange_iff")
The catalog comparison treats a lifetime as an opaque string. A page must match the requested scope on continuation, list positive invocation numbers in strictly decreasing order below the cursor, and respect the requested width and evidence checks. A next cursor must use the page’s scope and the last invocation number of a full page.

The v1 gateway also requires canonical positive decimal scopes of at most 40 digits. An empty first page under scope `east` can pass the comparison and still fail the v1 check. The projected endpoints can deliver a catalog result exactly when the reader returns that result for this query and both checks pass. Only a continuation can expire. An unsupported reader and a successful empty page give different replies.
:::

A continuation rejects a page whose scope differs from the cursor’s. The provider must keep that token tied to one registration namespace. Within one scope the reader can observe a decision between requests. The order follows invocation numbers and says nothing about completion times.

:::theorem "jobset-job-projection" (parent := "jobset-web-implementation") (uses := "jobset-service-interface, jobset-history-page") (lean := "Hydra.Jobset.outputsFor, Hydra.Jobset.Run.observeJob, Hydra.Jobset.JobPage.valid, Hydra.Jobset.outputsFor_mem_iff, Hydra.Jobset.Run.observeJob_mem_iff, Hydra.Jobset.JobPage.valid_row")
At an exact segmented name, the output list contains precisely the selected names. A projected build carries an output, status and optional timing together exactly when a build of that job has that combination. Selection alone supplies no build status, even `unconfirmed`.

For each row of a valid page, the handle matches the history at that position and every displayed build names an output selected in that row. The current configuration can differ.
:::

:::theorem "jobset-local-progress" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, jobset-list-projections") (lean := "Hydra.Store.Realization.Progress, Hydra.Web.Jobsets.Config.progressDispatch, Hydra.Web.Jobsets.stepSnapshot, Hydra.Web.Jobsets.stepSnapshot_at")
At each build position, a provisional update changes only the activity trace and only when the run number, selection and derivation match and both the run and build are running. Local registration admits each selection once per invocation. A new invocation may use the same derivation again.
:::

Set `localBuildProgress` to `true` for a local gateway without a worker pool. Refresh the run or latest steps to see build, substitution and copy starts and matching stops. Reads can skip intermediate states. A malformed suffix can withdraw a trace. Only the final observer supplies retained steps, and a running build’s provisional steps cannot select dependency logs.

The local Nix adapter publishes changes synchronously while draining diagnostics. This can delay later receipt times. In `lean-tests/gateways/JobsetGateway.lean`, a gated pipe keeps the client running across both reads. The next invocation repeats an activity ID within its own stream and withdraws its trace. A lost dispatch reply still leaves the result unconfirmed.

:::theorem "jobset-local-timing" (parent := "jobset-web-implementation") (uses := "local-running-history, jobset-job-projection") (lean := "Hydra.Jobset.Timing, Hydra.Web.Jobsets.Stamp.now, Hydra.Web.Jobsets.Stamp.start, Hydra.Web.Jobsets.Stamp.finish, Hydra.Web.Jobsets.Stamp.elapsed_iff")
At each boundary the local service reads the wall clock and then a monotonic clock. With both wall readings, elapsed milliseconds are available exactly when the monotonic reading has not decreased. Equal readings give zero. Even if the wall clock moves backwards, the elapsed value is the difference of the monotonic readings.

A missing start leaves timing absent. A missing finish leaves only the start, even if a verdict is available.
:::

Run timing begins at fresh admission and ends when the evaluation workflow returns, normally after joining builds. Evaluation timing ends before that join. Build timing spans the gateway’s dispatch observation. These intervals can include waiting and overlap. Adding them does not measure CPU use. A reused trigger keeps the original start. History uses invocation numbers for order, so it requires no clock agreement across services.

Two runs can select the same output. Swapping their build statuses can preserve these checks. The provider must associate each observation with its own run.

:::theorem "jobset-job-history" (parent := "jobset-web-implementation") (uses := "jobset-job-projection, jobset-history-page") (lean := "Hydra.Web.Jobsets.DurableService.jobPage, Hydra.Web.Jobsets.DurableService.job_history")
Whenever the durable job read returns a page, the ordinary history read from the same initial state returns its history and reaches the same final state. Every row leaves progress unobserved. The gateway uses the registrations already read for paging. It need not contact a worker for each run.
:::

The local adapter can also show progress from one snapshot of its retained runs. A run can select a job before any build for it appears. Even a successful run status alone cannot identify the outcome of a particular output. A run link with an epoch allows a separate observation, which can see later progress.

:::theorem "jobset-job-page-exchange" (parent := "jobset-web-implementation") (uses := "jobset-history-page, jobset-job-projection") (lean := "Hydra.Protocol.JobsetGateway.jobPageMatches, Hydra.Web.Http.Observation.job_page_iff")
The projected endpoints can deliver a job page exactly when the requested service call returns it, its project, jobset and ordered job segments match, and the page passes the checks for this cursor and width. The service must still justify the attribution of each row to its registration.
:::

The names `["a.b"]` and `["a","b"]` would both print as `a.b` if joined with dots. A page for either name fails the other request. A cursor bounds the run numbers, so the caller repeats the job name on every page.

:::theorem "jobset-log-selection" (parent := "jobset-web-implementation") (uses := "jobset-service-interface") (lean := "Hydra.Jobset.LogStep, Hydra.Jobset.LogKey, Hydra.Jobset.LogKey.resolve, Hydra.Jobset.LogKey.resolve_build_iff, Hydra.Jobset.LogKey.resolve_step_iff")
Fix a retained run. Resolution requires the requested project, jobset, nonblank epoch and run number. The segmented job name and output must occur exactly once among its selections and identify exactly one build. A build request then resolves exactly its nonempty derivation path. A step request instead requires a build activity at the zero-based position in that build’s trace. Its recorded subject must be nonempty and equal the expected subject. The recorded value supplies the path.
:::

A position can refer to another derivation after the trace changes. Checking the subject rejects that link. Repeating the same derivation can still produce a different log.

:::theorem "jobset-log-scope" (parent := "jobset-web-implementation") (uses := "jobset-log-selection") (lean := "Hydra.Jobset.LogAttempt, Hydra.Jobset.LogBinding, Hydra.Jobset.LogRequest, Hydra.Jobset.LogScope, Hydra.Jobset.LogObservation, Hydra.Protocol.JobsetGateway.scopedLogMatches, Hydra.Protocol.JobsetGateway.scopedLogMatches_attempt, Hydra.Protocol.JobsetGateway.logMatches_derivation")
A checked attempt log requires a separately retained binding for the full lookup key, derivation path, provider authority, physical attempt and stream. Without that binding the check accepts neither an attempt claim nor a derivation log. Two steps can resolve to the same path. Changing the step ordinal, epoch or stream breaks the binding.

The installed v1 route requests only the derivation scope. It returns `logScope` alongside the unchanged `log` object. The Perl reader treats an older response without that field as derivation scope and refuses other scopes. Attempt-specific access still requires a provider that retains and authenticates the binding and its log bytes.
:::

:::theorem "direct-attempt-logs" (parent := "jobset-web-implementation") (uses := "jobset-log-scope, nix-build-transcript") (lean := "Hydra.Jobset.AttemptLogs.checked_exact, Hydra.Jobset.AttemptLogs.Reader.readAttemptLog, Hydra.Web.Jobsets.withAttemptLogs, Hydra.Jobset.SQLite.AttemptLogs.provision, Hydra.Jobset.SQLite.AttemptLogs.sink, Hydra.Jobset.SQLite.AttemptLogs.reader")
An accepted lookup has the requested binding, scope, key and derivation. This check assumes the reader recovered independent evidence. The direct gateway assigns a fresh attempt to one physical Nix client invocation. The stream is its decimal build activity ID. Nix can share the underlying builder work. Only the selected derivation’s closed build step qualifies. The archive keeps normalized lines, command exit and observed outcome separately. Missing logs and archive failures leave the outcome unchanged.

For a direct local or daemon store without a worker pool, use `hydra-direct-gateway --init-attempt-logs SQLITE DATABASE > ARCHIVE.json` once with absolute paths in a private deployment. Protect the binary, configuration and database directory. Builder output may contain secrets. Start `hydra-direct-gateway --record-attempt-logs ARCHIVE.json CONFIG`. Save the project, jobset name, epoch, numeric run ID, segmented selection and step (zero-based ordinal and exact derivation subject) as the fields `project`, `name`, `epoch`, `id`, `selection` and `step` of `STEP.json`. Run `hydra-direct-gateway --attempt-bindings ARCHIVE.json STEP.json` and save one returned object as `BINDING.json`. Then `hydra-direct-gateway --read-attempt-log ARCHIVE.json BINDING.json` returns that observation or `null` for a miss.

SQLite commits the binding and bytes together under the configured history. Discovery and lookup check that history in the same snapshot as their results. An empty list or a missing stream is a valid answer only from the configured history. If its identity is missing or changed, both reads fail and the enabled v2 operation returns HTTP 500. Reads still work after the process-local run history disappears. Retention requires the original protected database. A copy inherits its identity. `--record-attempt-logs` records without mounting the HTTP reader. Use `--serve-attempt-logs ARCHIVE.json CONFIG` to mount it explicitly on the loopback listener.
:::

:::theorem "jobset-attempt-result" (parent := "jobset-web-implementation") (uses := "direct-attempt-logs") (lean := "Hydra.Jobset.AttemptLogs.CommandResult, Hydra.Jobset.AttemptLogs.CommandResult.matches_iff, Hydra.Jobset.AttemptLogs.readResult, Hydra.Web.Http.Attempt.result_exact")
A successful result read preserves the provider’s command exit code and realization assessment for exactly the requested binding. The recorded assessment can be `unconfirmed` even when the command has exited. A pending or running assessment fails the check. The reader assumes the provider retained these observations faithfully.
:::

Use `hydra-direct-gateway --attempt-result ARCHIVE.json BINDING.json` with a binding from {bpref "direct-attempt-logs"}[attempt discovery]. The JSON reply contains `binding`, `exitCode` and `status`, or `null` for a miss. The exit code belongs to the Nix client command. The status records how its caller assessed realization at archival time. Neither supplies a current build verdict.

With `--serve-attempt-logs`, POST the same binding as JSON to `/api/v2/jobsets/attempt-result` on loopback. A missing binding returns 404, an unsupported reader returns 501 and a failed or inconsistent observation returns 500. The SQLite reader checks the history and binding together without fetching stream bytes. The result can remain available after stream pruning. `JobsetGateway.lean` tests two attempts at the same step, pruned bytes, changed history and crossed replies.

:::theorem "jobset-attempt-discovery" (parent := "jobset-web-implementation") (uses := "jobset-log-scope, direct-attempt-logs, jobset-gateway-endpoint, authority-call-exchange, authority-call-retry") (lean := "Hydra.Jobset.AttemptLogs.Discovery.StepKey, Hydra.Jobset.AttemptLogs.Discovery.Result, Hydra.Jobset.AttemptLogs.Discovery.exactKey, Hydra.Web.Http.Attempt.Bindings.routed, Hydra.Web.Http.Attempt.Bindings.found, Hydra.Web.Http.Attempt.Bindings.exchange")
The installed opt-in reader accepts `GET /api/v2/jobsets/{project}/{name}/attempt-logs/{epoch}/{id}/{selection}/{step}`. The last two segments are percent-encoded JSON. Supply the retained epoch and canonical decimal run number, the segmented build selection and a step with its original zero-based ordinal and nonblank subject.

The reply carries the exact key and an ordered list of stream bindings in `attemptBindings`. Each binding belongs to that step and agrees with its subject. It identifies one authority, attempt and stream. The projected caller consumes one reply at the original typed key. An empty list means the reader supplied no bindings. An unmounted reader returns 501. An invalid key returns 400. A failing reader, duplicate stream or reply for another step returns 500. Discovery returns metadata only. Use an explicit binding with `POST /api/v2/jobsets/attempt-logs` to observe its bytes.

The Perl gateway client checks both the reply key and each binding before exposing the list. The HTML build-step page lists the authority, attempt and stream in reply order for the exact selection, ordinal and subject. An empty list or disabled reader adds nothing. A failed or mismatched reply leaves the step visible with an availability notice. The step page fetches no log bytes. Its separate derivation log can belong to another attempt.

To publish archived bytes and command results, mount the {bpref "direct-attempt-logs"}[direct reader] and set `HYDRA_JOBSET_ATTEMPT_LOGS=1` on the Perl web process. This setting defaults to off and is independent of `localBuildLogs`. Enable it only when every web reader is trusted with builder output. Choose *View attempt log* or *View command result* beside a stream. Bindings larger than the 4096-byte request limit have no link.

The command result page rediscovers the visible step’s exact binding and checks the archived reply against it. The page reads no stream bytes. A missing result returns 404, a reader without result support returns 501 and a failed or inconsistent reply returns 502. The managed worker’s execution identity and native result alone supply neither an archived stream nor an archived command result.

The log link selects a SHA-256 digest of the complete binding encoded as canonical JSON. It grants no access by itself. On each GET the web client reads the visible build step and repeats discovery. It submits the single matching binding to the v2 reader and checks the reply’s key, derivation path and attempt identity before showing up to 64 KiB of UTF-8 text. A pruned stream returns 404. An empty log is a successful read. Neither a missing stream nor a failed read falls back to the derivation log. The web link requires the original run and step to remain readable even if the archive survives longer.

The archive can retain a binding after the stream is pruned. Neither discovery nor its correlated session establishes freshness, completeness or that the bytes remain available. A native fixture checks the exact URL and reply against two same-step attempts, a large run ID and crossed keys. The SQLite fixture checks pinned archive lookup separately.
:::

:::theorem "jobset-log-exchange" (parent := "jobset-web-implementation") (uses := "jobset-gateway-endpoint, jobset-gateway-substitution, jobset-log-scope") (lean := "Hydra.Jobset.BuildLog, Hydra.Jobset.Service.logsEnabled, Hydra.Jobset.Service.log, Hydra.Protocol.JobsetGateway.logMatches, Hydra.Web.Http.Observation.log_exchange_iff, Hydra.Web.Http.Observation.log_support_visible")
The projected endpoints can return a present log exactly when the configured reader returns it on this key and the reply passes the checks. It must echo the full key, give a nonblank source and nonempty derivation path, match the subject for a step and contain at most 64 KiB of UTF-8 text. Empty text is a present observation. Only a disabled reader or an explicit miss permits an absence reply.

Disabling a reader that always misses preserves those misses. It changes the caller trace for a present jobset detail because that reply advertises log support.
:::

The local adapter resolves the path from retained evidence. The protocol alone cannot establish that a reader used this resolver. The store’s current log may belong to another attempt and gives no build verdict. Enable logs only for readers trusted with builder output.

:::theorem "jobset-history-lookup" (parent := "jobset-web-implementation") (uses := "jobset-service-interface, typed-gateway-registration") (lean := "Hydra.Web.Jobsets.DurableService.history_iff")
For a configured jobset and positive `UInt64` run number, request one registration after the preceding number. A read returns a run exactly when the first receipt matches the number and epoch and the reader successfully observes that receipt. The reply carries its original selections, run number and source.
:::

For example, if runs 2 and 4 are present, a seek for 3 can return row 4. Even the epoch for 4 cannot make that row answer a request for 3.

The local service draws a fresh random epoch on startup. The durable gateway saves a public epoch with each new registration. It sorts the jobset’s full inventory by run number and lists older rows without epochs as unlinked numbers. An exact read can show new progress or lose a gateway-local result. Historical success alone establishes no current retention.

Recovering a link across replicas requires fresh random identifiers, faithful decoding, correctly scoped registry pages and preserved registration and work histories.

:::theorem "jobset-gateway-reuse-replay" (parent := "jobset-web-implementation") (uses := "jobset-gateway-substitution, jobset-gateway-endpoint") (lean := "Hydra.Web.Http.Observation.callerTraces_eq, Hydra.Web.Http.Observation.reuse_is_not_replay")
For the same service, initial IO state and loss model, the HTTP dispatcher and the shared handler with any error reporter allow the same one-call traces. Later IO effects, termination and delivery remain separate obligations.

If dispatch returned durable replay, local reuse with the same run number and Boolean passes the command checks. The caller may observe replay or a cut. Reporting reuse would change the trace.
:::

`GET /api/v1/operations` returns `operations` for Machine Status and Queue Runner Status. Separate evaluation and realization roles can share a name. Configuration alone cannot establish liveness. `GET /api/v1/steps` returns `steps` for Latest Steps in a separate call. Both routes reject other methods with 405 and return 500 on service exceptions.

`GET /api/v1/jobsets` lists summaries. `GET /api/v1/jobsets/{project}/{name}` returns the current settings and latest run, if any. Append `/runs` to list handles for that jobset, then `/{epoch}/{id}` to inspect one run and its original selections. The gateway requires a nonblank epoch and a canonical unsigned decimal run number. It returns 500 for a service failure or mismatched reply.

`GET /api/v1/catalog/page/{limit}/first` lists visible invocations across jobsets in decreasing order. Use 1 to 256 or `default` for 256. To continue below the last number, replace `first` with `{id}/{scope}` from `next`. Use positive decimal numbers without leading zeros. The scope has at most 40 digits. Invalid values give 400 with `invalid_catalog`. An expired cursor gives 404 with `expired_catalog`. A service without this capability gives 501 with `unsupported_catalog`. A failed read or invalid reply gives 500.

For bounded traversal, append `/runs/page/{limit}/first` to the jobset URL. Use a canonical positive decimal limit up to 256 or `default` for the gateway maximum of 256. When `next` is present, request `/runs/page/{limit}/{after}/{throughID}/{throughEpoch}` using `next.after` and both fields of `next.through`. The run numbers must satisfy `0 < after < throughID`. Omit the last segment for a legacy upper bound with a null epoch. On these routes invalid field values return 400 with `invalid_page`. An expired continuation returns 404 with `expired_history`.

For one job, append `/jobs/{job}/page/{limit}/first` to the jobset URL. Encode `{job}` as a UTF-8 JSON array of nonempty strings, percent-encoded as one path segment. After path decoding and page validation, an empty array or malformed job name gives 400 with `invalid_job`. The reply contains `job`, current outputs in `configured`, the run page in `history` and one entry in `rows` per run. Use `history.next` to replace `first` with the same continuation fields as above. Each row gives the handle, selected outputs and an optional observation. Empty outputs on this page cannot establish that the job never existed.

For jobset history the {ref "check-browser-replay"}[Perl client] expects strictly increasing run numbers and, when present, a positive decimal epoch of up to 40 digits without leading zeros. The client accepts a 404 as absence only with `unknown_jobset` for detail or history and `unknown_run` for an exact lookup. Route errors, partial replies and service failures leave the observation unavailable.

A successful `POST /api/v1/jobsets/{project}/{name}/trigger` returns 202 and `runId`. Local `reused: true` means this trigger joined an active run. With `durable: true`, `replayed: true` means the service previously registered this submission.

`POST /api/v1/jobsets/{project}/{name}/restart` takes a `triggerId`, `force`, parent `epoch` and parent `runId`. Its durable 202 reply includes the child `runId` and `epoch`. `restartEnabled` on the jobset detail advertises command support. The gateway checks the parent, matching inputs and alternate placement when it registers the child. Exact child detail includes `parent` with the stored `epoch` and `id`.

To restart an earlier evaluation, open *Evaluation history*, select the run and choose *Request restart as a new run*. The HTML page checks the current jobset separately. It hides the form if that read fails, the jobset or restart is disabled, or the source string or ordered selections differ. The form pins the displayed epoch and run number even if a newer run exists. The service rechecks the parent and placement on submission. The original run stays unchanged. Content at the same source path can change.

:::theorem "gateway-protected-trigger" (parent := "jobset-web-implementation") (uses := "http-gateway-dispatch, invoked-registration-history") (lean := "Hydra.Web.Jobsets.DurableService.conflict_of_lookup, Hydra.Web.Http.ReadRecovery.Serves, Hydra.Web.Http.ReadRecovery.protected_trigger")
A registry can commit before its response is lost. Unavailability alone leaves commitment unknown.

Fix a protected row for the project, jobset and nonblank trigger token. Suppose the replacement gateway reads that row from a snapshot that preserves the protected history. Different force bytes yield a conflict before the gateway decodes the binding. With equal bytes and a matching decoded receipt, dispatch passes that receipt to the wake callback and replays the original invocation even if the jobset has since been removed.
:::

A stored JSON Boolean with extra whitespace can decode to the requested flag yet conflict with the gateway’s compact encoding. The current gateway writes the compact form.

In `lean-tests/gateways/JobsetGateway.lean`, the registry saves run 8 and throws. The first response is unavailable. With the row retained, a gateway without the jobset replays run 8. An injected error reporter that clears the in-memory row leaves the first response unchanged and the retry reports an unknown jobset.

:::theorem "gateway-read-after-retry" (parent := "jobset-web-implementation") (uses := "gateway-protected-trigger, invoked-registration-history") (lean := "Hydra.Web.Jobsets.DurableService.Displayed, Hydra.Web.Jobsets.DurableService.readDetail, Hydra.Web.Jobsets.DurableService.absent, Hydra.Web.Jobsets.DurableService.detail_origin, Hydra.Web.Http.ReadRecovery.Protects, Hydra.Web.Http.ReadRecovery.latest, Hydra.Web.Http.ReadRecovery.retry_and_detail, Hydra.Web.Http.ReadRecovery.unprotected")
Protect the scoped token, submission, attempt and binding behind a registration reply. An exact retry at another frontend with a covered lookup recovers the same invocation and reconciliation receipt.

At an independently covered latest read of a configured jobset, successful detail shows that invocation and registered source or a larger invocation with an issued command in scope. Settings may change. One promotion can erase all unprotected history.

Providers must justify issued commands, common history, applied prefix and writer fencing. Healthy routing alone gives no such guarantees. Availability, delivery and execution progress remain open.
:::

:::theorem "gateway-protected-history" (parent := "jobset-web-implementation") (uses := "gateway-read-after-retry, jobset-history-lookup, jobset-gateway-run-lookup, jobset-history-http-ingress") (lean := "Hydra.Web.Jobsets.NativeAttribution.protected_page, Hydra.Web.Jobsets.NativeAttribution.trigger_history, Hydra.Web.Jobsets.NativeAttribution.protected_history_body")
A checked trigger returns an invocation number and a replay flag. Protect the registration behind that reply. Suppose the replacement gateway’s registry page reflects a serving snapshot of that history in the same encoded scope. Asking for one row after the invocation number minus one finds the protected row even across gaps. A present historical answer for that invocation passes the same registration receipt used for reconciliation to the run reader and checks the requested epoch against its binding.

For a durable POST with a decoded token and a matching {bpref "jobset-history-http-ingress"}[replayed GET head], a prepared 200 body includes the original selection array and restart parent from that registration, even on a replay. The serving gateway supplies the current run observation and log capability. This conclusion requires protection and the serving page above. Checking the handle alone permits a different selection array.

A faulty page can change only the source and still pass the handle checks, even when a trigger retry recovers the original source. The handler proof leaves delivery, inventory coverage, worker receipts and destination retention open.
:::

:::definition "remote-jobset-registration-recovery" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, jobset-recovery-no-skip, durable-jobset-evaluator-adapter, grpc-evaluation-start") (lean := "Hydra.Web.Jobsets.withRemoteService, Hydra.Web.Jobsets.Recovery.withPolling, Hydra.Web.Jobsets.Recovery.schedule, Hydra.Web.Jobsets.DurableService.inventoryPage, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open")
Local coordinators scan bounded pages at startup and periodically, rotating scopes and retaining the latest decoded receipt as the end of each scan. Acceptance, known submission or an unserviceable binding advances the cursor. Concurrency limits reserve recovery capacity. Replacement rebuilds cached reconciliation identities from registration and report histories.

Before submitting from a page, the sweep checks increasing invocations above the cursor up to the retained receipt. A short page can end earlier. An empty page, a jump past the receipt or a different receipt at that invocation leaves the window intact for retry, as does a failed page read. A page containing the receipt can include newer rows. Those rows wait for a later scan.

`JobsetRecovery.lean` exercises these cases with scoped SQLite rows. Comparing the decoded receipt cannot detect changed opaque fields, a different earlier row with the same final receipt or a rollback before the scan began.

At capacity the sweep retries the exact deferred receipt before rotating. Acceptance advances the cursor. Priority is process-local and requires tasks to leave.

Unbound attempts use retained authority, profile and token. Transient failures permit rescan. Open bindings resume reads. Sealed bindings reconstruct realization registrations. Atomic evaluator binding and assignment guards govern launch. An accounted prefix may still have pending builds.

No-skip assumes exact pages and eventual submission. Concurrent database correspondence, durable indexing of outstanding work, producer loss after begin and authority replacement remain open. Scans revisit history.
:::

:::theorem "headless-jobset-reconciliation" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, remote-jobset-registration-recovery") (lean := "Hydra.Web.Jobsets.RemoteConfig.checkHeadless, Hydra.Web.Jobsets.RemoteConfig.withGateway, Hydra.Web.Jobsets.RemoteConfig.headless_gateway, Hydra.Web.Jobsets.withReconciliation")
With `remote.headlessReconciliation` enabled, the gateway keeps registration and both reads. Its startup bypasses the supplied poller and its trigger callback returns false without scheduling work. A registration can therefore succeed while every controller is offline.
:::

:::theorem "detached-worker-observation" (parent := "jobset-web-implementation") (uses := "headless-jobset-reconciliation") (lean := "Hydra.Web.Jobsets.RemoteConfig.headless_driver, Hydra.Web.Jobsets.RemoteService.detached_build")
After successful initialization, a headless listener receives a native worker observation callback. Its worker driver constructor returns `none`, and dispatch with that observer and no driver returns the controller-required error. Registry initialization still checks and records the configured policy.
:::

Separate controllers scan the same protected registry history. Each owns its cursor and running tasks. They can recover the registered evaluation operation and the original realization grant. Authority checks govern launch and settlement. Neither registration nor a scan elects a leader.

For {ref "headless-reconciliation"}[separate reconciliation], configure a fresh scope with SQLite or PostgreSQL, evaluation admission and one reserved native worker. The stored policy binding rejects switching modes afterward. Controllers must cover the registered jobsets. Every role must resolve a retained evaluator authority to the same persistent journal.

:::theorem "headless-external-route" (parent := "jobset-web-implementation") (uses := "headless-jobset-reconciliation, postgres-routed-launch-authority") (lean := "Hydra.Web.Jobsets.NativeWorker.Policy.postgresBinding, Hydra.Web.Jobsets.NativeWorker.Policy.headless_postgres_binding")
For the same fixed worker profiles and policy, external route database identity, data cluster identifier and scope, changing the local service reference or writer roster preserves the headless worker binding.
:::

Routed controllers require direct admission. The gateway mode also binds the scope and evaluation policy. The {bpref "web-routed-postgres-evidence"}[managed worker] option requires a retained destination and binds it with the worker and ledger at activation. The local `routed-publication` fixture starts a controller on an empty authority. After it exits, listeners register a trigger and replay it across a data writer restart. They observe the original receipt and receiver policy with no evaluation or realization grants. This check stops before any build or transfer.

For fixed profiles, the binding above applies to status-only completion. A service can point at an independent copy with matching identifiers. The deployment must fence the former writer and preserve a single history. The fixed-profile routed headless NixOS fixture passed at `79aa72c4`. It lost the separate controller host with a charged build, verified protected writer promotion, recovered the original receipt and registered a fresh run at the same address. The original build produced its output while the decision remained pending and charged. The orchestrated replacement controller settled the original and admitted the fresh work.

:::theorem "native-planned-grant-recovery" (parent := "jobset-web-implementation") (uses := "headless-jobset-reconciliation") (lean := "Hydra.Web.Jobsets.NativeWorker.Pool.offer, Hydra.Web.Jobsets.NativeWorker.Pool.advanceGranted, Hydra.Web.Jobsets.NativeWorker.Pool.advanceGranted_receipt, Hydra.Web.Jobsets.NativeWorker.Pool.advanceGranted_missing")
If the receipt lookup for the exact first call returns `none`, `advanceGranted` returns false in the state left by the lookup. A true return requires a recorded grant for the offer’s first call in this pool.
:::

The worker consumer leaves grants to admission. Even if one planner omits the realization, a second controller can grant it. The call carries the claimant and descriptor but omits the worker name and endpoint. Bind them to this authority throughout recovery. A receipt can outlive dispatch or lose to a successor. Use `observe` to identify a winning result.

The SQLite fixture in `NativeWorkerAuthority.lean` sees no reservation or worker command on a missing receipt, grants the offered call and retires its superseded hold after reopening. Conflicting declarations of the selected output block both placement and path recovery.

:::theorem "native-realization-admission" (parent := "jobset-web-implementation") (uses := "headless-jobset-reconciliation, grant-proposal-journal-interface, sqlite-grant-proposal-journal, postgres-grant-proposal-journal") (lean := "Hydra.Web.Jobsets.NativeAdmission.openWith, Hydra.Web.Jobsets.NativeAdmission.Controller.run, Hydra.Web.Jobsets.NativeAdmission.authorize, Hydra.Web.Jobsets.NativeAdmission.authorize_some_iff")
For the captured work, authorization returns a submission result exactly when a realization offers that full first-grant call and the submission produces that result and final state.
:::

A controller matches registered intents to retained selections by invocation, attempt number, segmented job name and output in its configured jobsets. It offers at most one launch descriptor per matching realization. The gateway supplies the same proposal journal interface over SQLite or PostgreSQL. The materializer must bind each report to the right attempt. The worker route and selection must remain valid through grant. When a dynamic dispatch lacks a recorded grant, the controller prepares the selected input before submission. An exact receipt permits recovery after source loss. A failed plan selects no fresh work. Previously prepared calls can still recover or retry.

In the paired controller fixture, two controllers on each backend select different requests for the last slot. One holds it. The other proposal stays pending until the first unused dispatch retires and releases capacity.

:::theorem "planned-realization-step" (parent := "jobset-web-implementation") (uses := "native-realization-admission, native-planned-grant-recovery") (lean := "Hydra.Web.Jobsets.RemoteConfig.advanceWorker, Hydra.Web.Jobsets.RemoteConfig.planned_step")
In planned mode the native worker step completes exactly when `advanceGranted` returns true with the same final I/O state.
:::

A true return requires a terminal decision and no remaining hold for the recovered grant. The decision can be a failure. For evidenced success with a publication destination, the controller verifies the committed result and can publish it while retirement is pending.

The controller runs admission separately from recovery. A missing grant or outstanding hold leaves work for another pass, even after report accounting. Repeated scans require retained histories and responsive authorities. A planner that always selects nothing can leave fresh requests waiting indefinitely.

## Remote registration and listener replacement

See {ref "native-unary-transport"}[unary dispatch and routing] for the shared client and listener behavior.

:::definition "native-trigger-registry" (parent := "jobset-web-implementation") (uses := "scoped-jobset-registration, journal-invocation-namespace, native-grpc-endpoints") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.register, Hydra.Controller.JobsetRunRegistry.Grpc.client, Hydra.Controller.JobsetRunRegistry.Grpc.serveH2c")
Native gRPC supports registration, point and latest reads, pages and single-snapshot inventory. The wire adapter takes a registry interface. Protobuf preserves opaque scope, trigger, submission and binding bytes. Clients check registry, scope, receipt identity, fresh candidate, exclusive cursor and count. Replay must recover the original binding even when a retry proposes another.

The standalone service defaults to a SQLite database. A named libpq service supplies the optional PostgreSQL backend. The default, SQLite and PostgreSQL wrappers share one executable. The two backend wrappers each supply their own default database client. The accepted binding is the command receipt for an evaluation trigger.

Backend I/O failure leaves the call unconfirmed. Oversized replies fail whole. Per-call listener changes require the same writer or protected successor. The backend controls atomicity, recovery and allocation.
:::

:::theorem "native-registry-distinct" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, jobset-registry-read-agreement") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.distinct, Hydra.Controller.JobsetRunRegistry.Grpc.distinct_iff, Hydra.Controller.JobsetRunRegistry.Grpc.client_distinct, Hydra.Controller.JobsetRunRegistry.GrpcObservation.snapshot_distinct")
Each page or inventory returned by the client has distinct triggers and distinct invocation IDs. Every scoped snapshot passes this check, even when the inventory is reordered.

Increasing invocation IDs alone allow two entries for one trigger. Uniqueness still permits skipped rows. The provider must justify completeness and the association with the requested scope and cursor.
:::

:::theorem "native-registry-page" (parent := "jobset-web-implementation") (uses := "registry-query-key, native-registry-distinct") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.maxPageSize, Hydra.Controller.JobsetRunRegistry.GrpcObservation.AcceptsNative, Hydra.Controller.JobsetRunRegistry.GrpcObservation.page_fits, Hydra.Controller.JobsetRunRegistry.GrpcObservation.projected_page, Hydra.Controller.JobsetRunRegistry.Grpc.PageBody, Hydra.Controller.JobsetRunRegistry.Grpc.ObservedRows, Hydra.Controller.JobsetRunRegistry.Grpc.pageBody_cap, Hydra.Controller.JobsetRunRegistry.Grpc.client_page, Hydra.Controller.JobsetRunRegistry.GrpcObservation.page_projection")
The v1 client and listener cap Page at 256 rows. If the attached registry declares a lower ceiling than the effective request, the listener fails the read before calling that provider. At or below this width the caller uses the exact generic observation. A successful native page read returns the rows decoded from the body consumed by that call, with distinct triggers and invocations and within the capped limit. For any proposed snapshot, the submitted query and attributed reply form a projected exchange exactly when that body decodes to the snapshot’s page at the effective width.

The caller retains the original limit. Replacing it by the capped limit leaves the body observation unchanged at the same initial IO state. Two different cursors can also return identical empty pages.
:::

:::theorem "native-registry-page-invocation" (parent := "jobset-web-implementation") (uses := "native-registry-page, grpc-method-lookup, invoked-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.callback_ok_iff, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange.provider, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange.projected, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange.at_cut, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange.retained, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.changed_prefix")
For an admitted Page request, the installed callback returns a successful body exactly when the capped width fits the provider’s ceiling, the provider answers that scope and cursor at this width, and the entire reply encodes successfully. An unavailable provider or a failed encoding cannot supply a successful empty page.

Pair a successful Page call with its admitted listener invocation and assume faithful decoding of the reply. The caller gets exactly the rows the provider returned for this scope, exclusive cursor and capped limit. The exchange projects to a proposed snapshot exactly when those rows form its page at the capped width. The original query identifies the exchange.

Suppose the provider serves the exact page of an applied cut in the scoped registration history. Every returned row then has a matching Register invocation. The page is empty exactly when the caller requested zero rows or every invocation in that cut is at or below the cursor. A later cut can contain new registrations.

Protect the prefix through the next registration. If the provider answers from the applied serving cut after the modeled history steps, a successful one-row continuation from the old cursor returns that registration. The scoped history supplies a matching Register invocation, even if its reply was lost.

Two snapshots can agree on a nonempty continuation and the latest run while binding the trigger at the cursor to different inputs at the same attempt. A lookup distinguishes them. Establish prefix retention independently. An empty page alone cannot establish absence of a trigger.
:::

:::theorem "native-registry-page-refusal" (parent := "jobset-web-implementation") (uses := "native-registry-page-invocation") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Refusal, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Refusal.sent, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Delivered, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.rejected, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.client_error, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Refusal.failed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.empty_of_body, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.crossed_empty")
For an admitted Page, the installed handler returns Unavailable when the capped width exceeds the provider ceiling or the provider read fails. If the provider answers but the full reply exceeds the encoder budget, the handler returns ResourceExhausted. Each refusal carries empty data.

Pair this invocation with the bounded Page request on the selected connection. Supply the response of that asynchronous request, preservation of the status code and forwarding of the unary decoder’s outcome through the deadline and cleanup. The client reports the exact error with the received message, even if the data would otherwise decode as a valid empty page. Any independent receive error also reaches the caller unchanged. That error alone cannot establish which handler ran.

The native loopback fixture supplies 256 pre-existing provider rows with 70 KiB bindings, beyond the Register request limit. The page exceeds the 17 MiB reply budget. A two-row retry succeeds, a query past the last row returns empty and a provider outage produces its own refusal.

An empty Page reply identifies the authority and scope but omits the cursor. The fixture deliberately feeds the handler a tail cursor while answering a request for the first row on the original stream. The client accepts the empty result in the same scope and rejects it across scopes. This changes the application dispatch inside the listener and requires no mix-up between transport streams. When the requested provider read is nonempty, the substituted result rules out a faithful exchange. Physical pairing and the applied history remain separate obligations.
:::

:::theorem "native-registry-protected-transfer" (parent := "jobset-web-implementation") (uses := "native-registration-handler, native-registration-transfer, native-registry-page-invocation, invoked-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.commit_of_accepted, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.Exchange.protected_retry")
Take an admitted Register invocation whose registry port returned a fresh acceptance. Assume the port agrees with a writer representing the current prefix, the epoch matches and the invocation is positive and above all previous rows. This justifies a model append with the submitted request and candidate. The installed callback on that single frame produces the corresponding response, possibly a size refusal. The caller need never receive it.

Protect that append and advance to a serving cut. Pair a successful one-row Page after the old cursor with its provider on the served prefix. Pair a retry of the original submission with a successful Register response from a provider representing the active writer at that cut. Given faithful decoding of the transferred bodies, the page returns that trigger and run and the retry replays the same run, even with a different candidate.

The listeners can differ. Two independent SQLite histories under one authority can match the old cursor, the allocated attempt and even a later Latest while retaining different bindings at the intervening trigger. The native fixture checks Page and retry against both histories.
:::

:::theorem "native-registry-lookup-invocation" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, grpc-method-lookup, invoked-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.Exchange, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.Exchange.client, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.AtCut, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.Exchange.observation, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.Exchange.retained, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup.miss_omits_trigger")
Pair the admitted Lookup invocation with the client receive and assume its successful reply decodes faithfully. The client returns the exact result of the provider lookup. If that lookup agrees with one applied serving cut, a miss means the trigger is absent there. A hit recovers the run from an issued registration, even if its caller never received a reply. A row protected before the modeled history steps remains visible at the later serving cut.

Every miss for the same authority and scope encodes the same successful reply, regardless of trigger. A miss from before registration can therefore match a different trigger’s miss after registration. Establish peer authentication, request and reply pairing, the order of the serving cut and the physical history independently.
:::

:::theorem "native-registry-inventory-invocation" (parent := "jobset-web-implementation") (uses := "native-registry-distinct, grpc-method-lookup, jobset-registry-read-agreement") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.Exchange.client, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.Exchange.projected, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.latest_same_body, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Inventory.latest_omits_earlier")
Pair the consumed reply with the installed Inventory handler, supply a faithful codec, and assume the provider returns a permutation of one retained snapshot for the scope. The client returns that presentation, and its projected exchange accounts for every binding at that cut. Latest and Inventory can use identical request bytes. A latest-only answer can pass distinctness while omitting earlier rows. Method attribution and completeness of the provider’s observation supply separate evidence.
:::

:::theorem "native-registration-handler" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, invoked-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.Admitted, Hydra.Controller.JobsetRunRegistry.Grpc.registerHandler_eq, Hydra.Controller.JobsetRunRegistry.Grpc.registrationResponse, Hydra.Controller.JobsetRunRegistry.GrpcObservation.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.unavailable, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Issued, Hydra.Controller.JobsetRunRegistry.GrpcObservation.incompatible, Hydra.Controller.JobsetRunRegistry.GrpcObservation.origin, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Corresponds, Hydra.Controller.JobsetRunRegistry.GrpcObservation.replayed")
For admitted Register requests, the handler’s reply follows from the registry call on decoded scope, trigger, submission and candidate over identical IO boundaries. Unavailability requires registry IO failure.

If promotion appends cite supplied invocations, every served binding traces to an admitted call accepting that run or raising an IO error. Exhaustion, conflict, replay or a different acceptance alone cannot explain it.

After protection, a model-consistent replacement writer must replay the original run on confirmed retry of the submission, even with a changed candidate. Encoding may exceed the reply limit.
:::

:::theorem "native-registration-client" (parent := "jobset-web-implementation") (uses := "native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.DecodedReplay, Hydra.Controller.JobsetRunRegistry.Grpc.client_replay, Hydra.Controller.JobsetRunRegistry.Grpc.Unanswered, Hydra.Controller.JobsetRunRegistry.Grpc.client_uncertain")
The client preserves a decoded replay matching trigger and submission. IO failure propagates without a receipt.
:::

:::theorem "native-registry-owner-traversal" (parent := "jobset-web-implementation") (uses := "native-registration-transfer, independent-registration-retry, reserved-registration-history, invoked-registration-history, registration-order-fork") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.rows, Hydra.Protocol.JobsetRegistration.AllocationHistory.rows_append, Hydra.Protocol.JobsetRegistration.AllocationHistory.rows_prefix, Hydra.Protocol.JobsetRegistration.AllocationHistory.mem_rows, Hydra.Protocol.JobsetRegistration.AllocationHistory.snapshot, Hydra.Protocol.JobsetRegistration.AllocationHistory.point, Hydra.Protocol.JobsetRegistration.AllocationHistory.accepting_occurrence, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Site, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.explains, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.policy, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.delivered, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Origin, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.origin, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.returned")
Fix one checked allocation, an authority and an order of Register occurrences across scopes. The order respects observed precedence and includes every answered call and the selected unanswered calls. The supplied handler inputs decode to those commands. Each successful backend comparison agrees with the state immediately before its occurrence. Each delivered receipt has a paired handler and client exchange.

Under these hypotheses every delivered answer agrees with the backend at that occurrence and the common order. Admission of the same command bytes under two qualified bindings for this allocation forces equal policy bytes even without a reply. Only fresh acceptance adds a row. Filtering by scope gives increasing invocations with exactly the recovered bindings. Each row identifies an accepting occurrence with the original submission and winning candidate, including when a competing candidate receives a replay. Its backend attempt either returned that acceptance or reported an IO error. The selected commit order supplies the effect in the error case.
:::

:::theorem "native-registry-owner-reads" (parent := "jobset-web-implementation") (uses := "native-registry-owner-traversal, native-registry-protected-transfer, native-registry-page-invocation, native-registry-inventory-invocation, native-registry-lookup-invocation, jobset-recovery-no-skip") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest.Exchange, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Latest.Exchange.client, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.view, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.lookup, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.latest, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.inventory, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.page, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.retained")
Give each paired read its applied prefix of the same owner order. Assume the provider reads at that prefix and the exchange meets its codec conditions. Lookup resolves the recovered trigger. Latest selects the last scoped row. Inventory contains exactly those scoped rows up to permutation. A successful Page has exactly the capped exclusive slice. An empty page requires zero width or no later row in that scope. Every returned row has an accepting occurrence in the applied prefix.

Concurrent reads may use different cuts. Register precedence alone does not order reads. If the earlier Latest cut is protected, restricting a later authoritative page to that high cursor recovers the earlier page through modeled promotion.
:::

:::theorem "native-registry-interruption" (parent := "jobset-web-implementation") (uses := "native-registry-owner-traversal, native-registry-owner-reads, reserved-registration-history, independent-registry-policy") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.AtReply, Hydra.Protocol.JobsetRegistration.AllocationHistory.after_register, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.transfer, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.write, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.read, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.Fields, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.initial, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.Decision, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.Point, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.compared, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.applied, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.interrupted")
Protect an owner order through a selected Register occurrence, including one whose reply was lost. A paired Lookup of that scoped trigger at a serving extension after promotion exposes the effect of this occurrence. Acceptance retains the candidate. Replay retains the original binding. Conflict leaves a row with a different submission. Exhaustion leaves the trigger absent because this assignment remains full. Each positive lookup identifies an accepting occurrence. The installed handler returns the backend result or a failure, and every observed registration receipt agrees with this position.

For the assigned PostgreSQL listener, supply the actual transaction positions, the SQL result tags and the decoded invocation, submission and binding fields from the corresponding rows. The registration function checks the assignment, and the point read checks it in the read transaction. The installed actions give the required port comparisons. Attempt zero follows from the accepting occurrence. A failed read propagates its error.

In `PostgresInvocationRanges.lean`, the Register callback returns unavailable after a committed acceptance. After restart, the Lookup callback exposes the original row. The fixture compares reply bodies and subsequent lookups for all four decisions on PostgreSQL and SQLite separately. It also checks a rejected authority and an interrupted read. The SQL proof covers assigned PostgreSQL. The operator must establish actual commits, protection and pairing of each network exchange. A failed operation alone cannot justify selecting a commit.
:::

:::theorem "assigned-postgres-page" (parent := "jobset-web-implementation") (uses := "native-registry-owner-reads, native-registry-interruption, native-registry-page-refusal") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.signed_ceiling, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.pageQuery, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.EntryFields, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.PageFields, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.page_action, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.page_applied, Hydra.Controller.PostgresJobsetRunRegistry.Transfer.page_interrupted")
For a PostgreSQL listener reopened with its original assignment, Page reads strictly after the cursor in invocation order, up to 256 rows. The read transaction checks the assignment, including any policy. A failed transaction propagates its error. A zero limit or a cursor at or above the largest signed 64-bit invocation returns an empty page without consulting storage. Every invocation in a checked allocation fits that bound.

Supply the applied owner prefix for the read. Assume the transaction returns exactly one line per row of its scoped slice in order, with faithful trigger, invocation, submission and binding fields. The decoder then recovers that slice. The accepting occurrence supplies the initial attempt number omitted by SQL. This argument assumes the database and transaction adapter meet the field contract.

`PostgresInvocationRanges.lean` composes this result with the scope guard and a paired Page exchange. Each returned row has an accepting occurrence in the applied prefix. The fixture calls the handler before and after restart with a width of 900, checks the capped query and compares the entire response across a gap occupied by another scope. A foreign scope and an aborted read both return unavailable. The fixture does not establish network pairing or the serving position of a replica.
:::

:::theorem "native-trigger-registry-refinement" (parent := "jobset-web-implementation") (uses := "native-registry-owner-traversal, native-registry-owner-reads, native-registry-page-refusal, attached-registry-page, native-registry-interruption, assigned-postgres-page, registration-order-fork") (tags := "open-obligation")
*Open obligation.* Supply the actual {bpref "native-registry-owner-traversal"}[owner order] and {bpref "native-registry-owner-reads"}[read cuts] for each deployment. Establish common assignment, scope routing, serialization, fencing, protection before launch or exposure, and the applied prefix at each serving replica. Justify backend comparisons and commit selection across failures. An IO error alone leaves commitment uncertain. Match each consumed response to the actual invocation, listener and authority, including retries and delayed replies. Equal bytes can arise from different replay candidates or empty reads at different cursors. Show that outages and oversized responses cannot yield conflicting observations or false empty pages.
:::

:::definition "web-native-trigger-registration" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, remote-jobset-registration-recovery") (lean := "Hydra.Controller.SQLiteJobsetRunRegistry.openAttachedRegistry, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.open, Hydra.Web.Jobsets.withRemoteService")
Native gateway listeners register, read latest and page the SQLite database shared with completion and admission. Authority and correlation identity qualify the canonical path. Each attached transaction checks identity. Startup checks completion and evaluator policies.

Retry may switch IPv4 loopback listeners on the same history. There is no direct fallback. Protect the path and one writable copy. Invocation allocation stays local to the database.
:::

:::theorem "routed-trigger-registration" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, native-registration-client, web-native-trigger-registration") (lean := "Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Attempts.deterministic, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Routed, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.opened, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.gateway_registration")
Startup requires a successful lookup. Lookup and Ensure cycle from the preferred slot on IO errors, returning the last error on exhaustion. Any definitive reply, including conflict, sets preference and stops. Addresses may repeat. For fixed inputs and initial IO state the same attempt sequence has one result.

With a nonblank token, registration requires a routed hit or a miss, producer resolution and routed Ensure. Ensure may start elsewhere but retries one candidate. IO errors can hide commits. Attribution still requires faithful registry and transport.
:::

`TriggerRegistryGateway.py` drops the native Ensure acceptance for a committed SQLite row before the gateway receives it. After both processes restart, retry returns the same invocation as a replay. A database copy with the same registration and attachment identity at a different path fails the gateway’s startup check.

The fixture rotates the current evaluator before bringing either evaluator online. The original run uses its stored authority, profile, operation and source in the admission grant and evaluator journal. The next fresh invocation launches the new provider. These observations rely on one protected database path. They cannot distinguish two writable copies served under the same path in different filesystem namespaces.

:::theorem "attached-registry-page" (parent := "jobset-web-implementation") (uses := "routed-trigger-registration, native-registry-page-refusal") (lean := "Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Attached.page, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Attempts.selected, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Attached.selected_page, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.mismatched, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Page.replacement")
Every successful Page through an opened colocated SQLite route, including an empty result, comes from a configured slot. The native client at that slot used the original attachment’s authority bytes and the requested scope, cursor and width. Its rows pass through unchanged and the route records the answering slot. The startup probe can have used another listener.

For an admitted request, the installed Page handler with different authority bytes returns FailedPrecondition before invoking storage. Under the {bpref "native-registry-page-refusal"}[delivery assumptions], that native client call fails. Other slots may still answer or fail with another error.

In the SQLite exercise in `JobsetRegistryGrpc.lean`, one opened route follows a single listener across restarts at the same address. A fresh database at the same canonical path with the same logical name gets different authority bytes. Its own client sees empty and the original client gets the refusal. An older copy of the database at that path retains the same attachment and the first registration. The original client accepts an empty continuation there and sees the second registration again when the current database returns.

The proof requires distinct wire names to reject a replacement. The retained identity provides correlation. Authenticating the listener and protecting a single continuous history against copies and rollback remain deployment obligations.
:::

:::definition "independent-registry-policy" (parent := "jobset-web-implementation") (uses := "registry-invocation-ranges, shared-gateway-evaluation") (lean := "Hydra.Controller.JobsetRunRegistry.ScopeOwners.check, Hydra.Controller.JobsetRunRegistry.ScopeOwners.bind, Hydra.Controller.JobsetRunRegistry.ScopeOwners.allows, Hydra.Controller.JobsetRunRegistry.Grpc.restrictScopes, Hydra.Controller.JobsetRunRegistry.AdmissionPolicy.encode, Hydra.Controller.JobsetRunRegistry.Assignment.qualified, Hydra.Controller.JobsetRunRegistry.Assignment.binding, Hydra.Controller.SQLiteJobsetRunRegistry.openAssigned, Hydra.Controller.SQLiteJobsetRunRegistry.recoverAssigned, Hydra.Controller.PostgresJobsetRunRegistry.openAssigned, Hydra.Controller.PostgresJobsetRunRegistry.recoverAssigned, Hydra.Web.Jobsets.EvaluationAdmission.openIndependent, Hydra.Web.Jobsets.EvaluationAdmission.RegistryRoute.open")
For pooled direct evaluation, the gateway binds its SQLite quota and range plan and reads the actual ledger identity. The operator initializes each empty registry with this policy and its checked allocation. A serving listener only reopens that assignment. The gateway probes the listener before accepting work. Every registration names the allocation and policy on the wire and checks them again in the registration transaction.

The gateway validates the quota. With `scopeOwners`, it checks every configured jobset against its selected owner before pinning the complete sorted map in the quota. The listener derives its allowed scopes from the same map and checks the exact encoded project and jobset pair before Register, Lookup, Latest, Inventory and Page. The startup probe uses an owned scope. The assignment carries a distinct tag so a listener treating the whole quota as opaque cannot serve this policy. Without the map the old encoding remains unchanged. The dispatch check and charge belong to the pool.

`InvocationRanges.lean` provisions two SQLite listeners and calls the second with its own matching authority. All five operations refuse the first owner’s scope, an unlisted pair, empty bytes and a noncanonical encoding. Both owners still receive their first invocation for a local trigger. This exercises the listening service. Direct database readers remain outside this check.
:::

:::theorem "independent-registry-scope" (parent := "jobset-web-implementation") (uses := "independent-registry-policy, native-registration-handler, native-registry-owner-reads") (lean := "Hydra.Controller.JobsetRunRegistry.ScopeOwners.bound, Hydra.Controller.JobsetRunRegistry.ScopeOwners.selected, Hydra.Controller.JobsetRunRegistry.ScopeOwners.unique, Hydra.Controller.JobsetRunRegistry.ScopeOwners.exclusive, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.delegated, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.refused, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.register_refused, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.register, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.lookup, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.latest, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.inventory, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.page")
Assume one protected typed scope map and faithful routing to the configured listeners. Every allowed key encodes a listed project and jobset for the selected registry. Two different registry names cannot both admit the same pair. This comparison uses the common map. The listeners have different wire authorities.

For each of the five operations, the guard preserves the backend action on an owned scope and rejects a foreign one with the incoming IO state. For an admitted request, a successful callback witnesses ownership and the exact backend call, including the capped Page width. A foreign Register receives an unavailable response. The same response can follow a backend error, so an unanswered call alone gives no evidence of delegation or commitment.

`JobsetRegistryGrpc.lean` uses two service databases in one PostgreSQL cluster. After immediate restart, changing only the peer’s scope fails the assignment check. Replacement listeners reopen both histories without initialization, read their retained receipts before retry, refuse crossed Lookup and Register calls and allocate their second invocations to fresh local work.
:::

:::theorem "independent-registration-retry" (parent := "jobset-web-implementation") (uses := "independent-registry-policy, reserved-registration-history, native-registration-handler") (lean := "Hydra.Controller.JobsetRunRegistry.Assignment.policy_eq, Hydra.Controller.JobsetRunRegistry.GrpcObservation.admitted_policy, Hydra.Protocol.JobsetRegistration.AllocationHistory.Provision, Hydra.Protocol.JobsetRegistration.AllocationHistory.Authorized, Hydra.Protocol.JobsetRegistration.AllocationHistory.authorized_retry")
Fix one owner and assignment. If a Register body is admissible for both the caller’s policy and the listener’s policy, their bytes agree even if the reply is lost. Provision once. Protect the registration before exposure. After any sequence of writer changes preserving that prefix, every serving view retains the run. If the listener matches both the caller and the writer’s pin, both policies equal the original and the writer replays the scoped submission despite a changed candidate.

`PostgresInvocationRanges.lean` checks policy changes and omission on occupied histories through SQLite reopen and PostgreSQL restart.
:::

:::theorem "independent-trigger-grant-replay" (parent := "jobset-web-implementation") (uses := "independent-registration-retry, direct-evaluation-grant-recovery, read-only-grant-receipt") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.journal_grant, Hydra.Web.Jobsets.EvaluationAdmission.independent_reopen")
Keep two histories. For the registration owner, protect the accepted scoped trigger and require an authorized replacement serving that prefix. A faithful lookup gives the same decoded receipt on retry. The caller and listener agree on the original policy bytes. Preparing that receipt through either pool selects the same evaluator authority and grant request.

For admission, a returned direct producer call passes through reservation and a recorded grant, even for a typed Start error or an observed terminal. Require the actual grant to be represented in the pool ledger and the replacement lookup to read a later state in that history. The replacement’s `checkOpen` then succeeds with the original assignment in its receipt lookup. Policy equality alone cannot place those two observations in one history. This read recovers a historical receipt even after release. Current capacity and physical execution require separate observations.

In `TriggerRegistryGateway.py` the first gateway and listener restart with the evaluator offline. Both histories refuse a missing map or a change to another owner’s scope. The same POST replays invocation 51. Start the evaluator and pause its producer. While the one slot is charged, a different quota fails the admission check. A fresh ledger fails the authority check. Pointing the original route at the other provisioned listener also fails that check. Selecting the other owner explicitly rejects the configured jobset before probing. Check the original owner binding, scoped row, pool lineage, grant descriptor, held assignment and open journal after each refusal.

Replace the gateway and move the registration listener to another port with the original history. The same POST again returns 51. The gateway reports the journal open and the original assignment remains charged. Resume the producer. Its journal completes, the same grant settles and the launch log contains one entry. The fixture uses separate SQLite files. The two histories need no shared transaction.
:::

:::theorem "scoped-registry-startup" (parent := "jobset-web-implementation") (uses := "independent-registry-policy") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.Scoped.poolBinding, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.PoolTrace, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.pool_trace, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.startup")
A successful gateway startup with a scope map reserves the configured range, checks the map for that owner and admits every configured jobset. The quota includes the map. SQLite compares the quota and sorted range manifest at the resolved database path, then opens the reservation store at that path with that exact binding, the validated slot count and the `evaluation` reservation scope. The store supplies the ledger identity.

The returned client uses the checked allocation and the exact admission bytes encoded from this identity and quota. Its startup lookup succeeded with the first scope in the owner's probe list and an empty trigger. This follows the calls in order without inferring equality of inputs from JSON bytes. Keeping the same physical ledger at the resolved path and pairing the probe with the intended listener remain deployment requirements.
:::

:::theorem "scoped-charged-replay" (parent := "jobset-web-implementation") (uses := "scoped-registry-startup, independent-registry-scope, independent-trigger-grant-replay, native-registry-interruption, execution-settlement-history, registration-order-fork") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.Scoped.Site, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.Site.Write.accepted, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.Site.Read.applied, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.Site.Origin.stored, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.RegistrationHistory, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.ChargeHistory, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.ChargeHistory.continuous, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.Site.Pinned, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.replay")
Fix one checked allocation and scope map. Pair the first gateway’s Ensure after a miss and the replacement’s Lookup with their scoped gRPC callbacks. Require faithful PostgreSQL transaction fields at the accepted position and at a serving prefix of the same protected registry history. Both guards select the same owner. The replacement returns the original receipt as a replay. Each producer’s actual ledger identity and its site’s checked quota reconstruct the original assignment. Matching that quota to the physical pool remains an adapter premise.

Independently, require the pool’s first grant and later receipt, current dispatch and held rows to represent one legal admission and execution history. The same operation must still be current at the later cut. The recovered dispatch then carries the original claimant, descriptor and assignment. That assignment remains charged at every intervening execution cut. The proof needs faithful projections and physical pairing of the calls. It does not establish physical continuity from equal identities.

The five-guest scoped registry check at `c7cad537` moves the listener and promotes the registry standby under controlled exclusion. The SQLite pool stays live. SQL samples show the same held grant across retry of invocation 51. These samples test the endpoints of the interval, without tracing each pool callback. To see why chronology matters, copy an empty provisioned registration database before accepting work. Each copy can accept the same scoped trigger at 51 with a different binding and replay its own answer under identical policy bytes.
:::

:::theorem "separate-trigger-registry-authority" (parent := "jobset-web-implementation") (uses := "scoped-charged-replay, independent-registration-retry, web-native-trigger-registration, durable-journal-invocation-allocation, scoped-jobset-registration") (tags := "open-obligation")
*Open obligation.* Establish faithful policy comparisons and protected writer continuity in each deployment. Preserve the original owner on retry and retain both the registration history and the charged ledger across interruptions. Two writable copies can present identical pins. Without a common enforced map, a different owner can accept the same scoped token as new work. The direct route fixes policy at provisioning. Changing policy with active triggers would require a separate migration protocol.
:::

## Protected replay through PostgreSQL

:::theorem "postgres-protected-registration-retry" (parent := "jobset-web-implementation") (uses := "invoked-registration-history") (lean := "Hydra.Controller.PostgresJobsetRunRegistry.registrationQuery, Hydra.Controller.PostgresJobsetRunRegistry.ensure_returned_iff, Hydra.Controller.PostgresJobsetRunRegistry.ReplayFields, Hydra.Controller.PostgresJobsetRunRegistry.parse_replay_iff, Hydra.Controller.PostgresJobsetRunRegistry.protected_ensure, Hydra.Controller.PostgresJobsetRunRegistry.later_attempt_omitted")
Protect an issued registration at attempt zero. Follow one scope’s history through any permitted changes of writer to a served prefix. Retry the same trigger and submission through the dedicated PostgreSQL registry opened by `openWith`. The installed `ensure` sends the current candidate in a read-write transaction. Assume the transaction succeeds and its replay tag, invocation, submission and binding decode from a row for that trigger in this prefix. Trigger uniqueness identifies the row. The caller recovers the original run even when the candidate changed.

The shared SQL decoder reconstructs attempt zero. Attempt one of the same invocation has identical transmitted fields and cannot be recovered as attempt one. The provider must place the transaction at this cut within the call, bind the answer to its scope and trigger and establish writer fencing, applied history and durable protection. The result does not cover the range allocator.
:::

The proof supplies one provider’s replay case for the {bpref "native-trigger-registry-refinement"}[transport correspondence obligation].

## Identifying a run across independent registries

:::definition "registry-invocation-ranges" (parent := "jobset-web-implementation") (uses := "disjoint-invocation-allocation, native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.Allocation.reserve, Hydra.Controller.SQLiteJobsetRunRegistry.openWithRange, Hydra.Controller.PostgresJobsetRunRegistry.openWithRange")
Standalone registries sharing one evaluator can use a common {bpref "disjoint-invocation-allocation"}[disjoint interval assignment]. Each persists owner and canonical assignment before issuing positive signed 64-bit keys in its inclusive range. Exhaustion permits replay only.

Both adapters reject changed allocations and retrofitting used registries. Fresh databases with the same owner duplicate the first key. Preserve one writable history per owner and retire incompatible clients. Attached gateways use their database allocator.
:::

:::theorem "reserved-registration-history" (parent := "jobset-web-implementation") (uses := "registry-invocation-ranges, jobset-registration-service, invocation-history, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.register, Hydra.Protocol.JobsetRegistration.AllocationHistory.recover, Hydra.Protocol.JobsetRegistration.AllocationHistory.next_number, Hydra.Protocol.JobsetRegistration.AllocationHistory.exhausted_iff, Hydra.Protocol.JobsetRegistration.AllocationHistory.in_assignment, Hydra.Protocol.JobsetRegistration.AllocationHistory.originating_call, Hydra.Protocol.JobsetRegistration.AllocationHistory.returned_run, Hydra.Protocol.JobsetRegistration.AllocationHistory.same_invocation, Hydra.Protocol.JobsetRegistration.AllocationHistory.protected_retry")
The reserved model starts at the owner’s lower bound, then increments the largest retained invocation across scopes. Every key stays in range. Exhaustion blocks fresh triggers only.

In a serial explanation every binding has a submitted candidate despite reply loss. Acceptance and replay identify a retained scoped trigger and submission. With one checked assignment and comparable prefixes per owner, equal invocations identify the same owner, scoped trigger and run.

Under unchanged allocation all serving views after protection retain the run. The active writer replays an exact submission despite candidate changes.
:::

`PostgresInvocationRanges.lean` runs one reserved history in isolated SQLite and PostgreSQL databases. It drops the first acceptance at the registry interface and interleaves a second scope using the same trigger. After PostgreSQL restart and SQLite reopen, each adapter resumes from the other’s first page cursor. The fixture checks retained lookups before retry, compares replay, conflict, acceptance and exhaustion with the serial model, and checks the latest run, inventory and extended page. This comparison assumes independent test histories with equal inputs. Live transfer still requires a protected prefix and a single writer.

:::theorem "native-registration-transfer" (parent := "jobset-web-implementation") (uses := "native-registration-handler, native-registration-client, reserved-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.RegisterBody, Hydra.Controller.JobsetRunRegistry.Grpc.DecodesRegistration, Hydra.Controller.JobsetRunRegistry.Grpc.client_registration, Hydra.Controller.JobsetRunRegistry.Grpc.registration_of_client, Hydra.Controller.JobsetRunRegistry.Grpc.refusal_omits_trigger, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.client, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.provider, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.replay_not_issued, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.accepted, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.protected_retry")
Suppose the listener admits this command, the client receives that handler’s successful body and decoding preserves this receipt. Every successful client result then equals the registry port’s answer for that invocation. This needs no serial history. A replay alone cannot justify any append, even when the retry offers the original candidate.

If the registry call agrees with the chosen serial cut, the client returns the model’s acceptance, replay, conflict or exhaustion. Refusal bodies omit the trigger, so matching authority and scope alone cannot establish this correspondence.

With one reserved allocation, a fresh acceptance identifies the run stored after that command, including its submission and first binding. Protect that owner’s prefix across scopes. After promotion every serving view retains the run. Under the same exchange assumptions, retrying the same scoped trigger and submission against the active writer replays the original binding and in-range invocation even if the candidate changed.
:::

On SQLite and PostgreSQL, `lean-tests/control/JobsetRegistryGrpc.lean` captures the installed Register callback’s successful body before delivery. A second listener reads the run from the shared database. The captured body must encode fresh acceptance and differ from a replay of that run. Killing the first listener leaves the caller without a receipt. After another registration, retry through the survivor recovers the run by replay. This exercises a shared database without a change of writer epoch.

:::theorem "reserved-registration-reconstruction" (parent := "jobset-web-implementation") (uses := "reserved-registration-history") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.recover_iff, Hydra.Protocol.JobsetRegistration.AllocationHistory.scoped_view_reuses_invocation")
Under the same range assignment, a replacement recovers the exact allocator state from the owner’s complete table at the cut. Use the lower bound for an empty table and one past the maximum otherwise. Replays and refusals need no separate log for these decisions.

With one key, scope A can look empty before and after losing scope B’s registration. Rebuilding from A alone then issues B’s key to A despite exhaustion.
:::

:::theorem "registration-order-fork" (parent := "jobset-web-implementation") (uses := "reserved-registration-history") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.incompatible_orders")
One owner has one key. Two unanswered calls in different scopes can each win in different serial orders. Independent explanations per cut can disagree on ownership.
:::

:::theorem "registration-selection-recovery" (parent := "jobset-web-implementation") (uses := "reserved-registration-history, ordered-runtime-hidden-receipt, realization-registration-replay") (lean := "Hydra.Protocol.JobsetRegistration.Realization.Receipt, Hydra.Protocol.JobsetRegistration.Realization.recover_selection, Hydra.Protocol.JobsetRegistration.Realization.Receipt.same_key")
After promotion a protected scoped run survives. Same-submission retry replays despite candidate changes. Changed submission conflicts. Given a recorded intent under that parent attempt, exact origin, ordinal and evidence recover the completion key despite reply loss, intervening registrations and exhaustion.

Within one valid realization registry, request and generation determine owner, scoped trigger, run, segmented job, output, ordinal and evidence. Owners share a checked range assignment and one history each.

Separate realization registries can issue key `(0,0)` to different scopes with identical token and output. Forks can reuse a parent invocation. Applications must justify parent, report and evidence. Replacement attempts may differ. Execution and publication require further observations.
:::

:::theorem "web-shard-allocation-recovery" (parent := "jobset-web-implementation") (uses := "journal-invocation-namespace, reserved-registration-history, native-registration-transfer") (lean := "Hydra.Web.Jobsets.Sharded.initial_slot, Hydra.Web.Jobsets.Sharded.same_child, Hydra.Web.Jobsets.Sharded.recover_registration")
The checked chunk number fits the journal key and preserves the existing epoch-zero numbering. Child numbers start at one and retain the full parent invocation. Under one checked range assignment and comparable histories per owner, equal allocated child keys identify the owner, encoded scope, trigger token, original run and chunk index.

With the original registration protected and the promoted lookup faithful to its serving view, a retry recovers the original receipt. Two writable copies of one registry can still issue the same next key to different scopes. Exclusive allocator history and launch correspondence require separate evidence.
:::

:::theorem "direct-evaluation-grant-recovery" (parent := "jobset-web-implementation") (uses := "reserved-registration-history, web-shard-allocation-recovery, shared-gateway-evaluation") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.Pool.forRun, Hydra.Web.Jobsets.EvaluationAdmission.Producer.grant, Hydra.Web.Jobsets.EvaluationAdmission.forRun_exact, Hydra.Web.Jobsets.EvaluationAdmission.same_grant, Hydra.Web.Jobsets.EvaluationAdmission.recover_request")
Successful preparation of a direct evaluator grant uses the registered attempt, authority, profile, binding and operation. Under a common range assignment and comparable histories per owner, equal grant keys identify the owner, encoded scope, trigger, stored run and full grant request.

Protect the registration and read it faithfully after promotion. Retrying the same scoped submission returns the original receipt. Successful preparation from that receipt reproduces the same request even if the pool handle or endpoint changes. Grant issuance, worker launch and continuity of the admission ledger and evaluator journal need separate evidence.
:::

:::theorem "protected-evaluator-start" (parent := "jobset-web-implementation") (uses := "direct-evaluation-grant-recovery, durable-evaluation-operation-attribution") (lean := "Hydra.Controller.RemoteEvaluationWork.Sent, Hydra.Controller.RemoteEvaluationWork.begin_sent, Hydra.Web.Jobsets.EvaluationAdmission.protected_start")
Prepare a pooled direct producer for a provisioned journal. Assume its descriptor decodes faithfully. If `openJournal` returns an admission or a Start error, the pool looked up the exact grant and then observed a matching dispatch. The Start client was called with the stored journal authority, attempt, profile, source bytes and operation. The grant key carries that same attempt.

Terminal replay can return `.observed` without Start. The two reads need no common snapshot. A client call alone cannot establish delivery or physical execution.
:::

:::theorem "protected-invocation-allocation" (parent := "jobset-web-implementation") (uses := "journal-invocation-namespace, remote-jobset-registration-recovery, reserved-registration-reconstruction, registration-order-fork, native-registration-transfer, web-shard-allocation-recovery, numbered-iets-attempt-injectivity, protected-evaluator-start") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.protected_origin, Hydra.Protocol.JobsetRegistration.AllocationHistory.unprotected_promotion, Hydra.Protocol.JobsetRegistration.AllocationHistory.protected_retry")
For one journal, serialize all scopes at one owner or give independent owners disjoint ranges under one checked assignment. Protect each registration before exposing its key. Cuts for the same owner must follow one promotion history. Every route must retain the registered invocation.

Under these conditions equal invocations identify the owner, allocation, encoded scope, trigger and entire run, even across different attempt numbers. A serial explanation at the first cut identifies an originating call even when its reply was lost. Retry the exact submission at that owner after promotion to recover the original run despite candidate changes or exhaustion. Independent ranges imply no global commit order.

The {bpref "protected-evaluator-start"}[pooled direct call] uses the recovered grant request. Shard attempts preserve the invocation and require a fixed partition to distinguish chunk and epoch.
:::

A higher epoch alone permits promotion from an empty protected prefix. The replacement can then assign another scope the key already exposed by the old writer. In `InvocationRanges.lean`, two SQLite owners sharing one protected evaluator recover their own terminals after restart. A writable copy made before the first registration aliases that terminal for a third scope with identical producer inputs.

:::theorem "scheduled-registered-start" (parent := "jobset-web-implementation") (uses := "scheduled-publication-enrollment, held-evaluation-start, scheduled-journal-observation, durable-evaluation-operation-attribution") (lean := "Hydra.Web.Jobsets.ScheduledRead.protected_sealed, Hydra.Web.Jobsets.NamedPublication.sealed_assignment, Hydra.Web.Jobsets.NamedPublication.Assigned.issued")
Take a protected registration and its decoded receipt. A sealed inspection with an open roster or a provisioned fixed journal, reading that exact registration at entry, identifies the selected assignment and the reader of the original attempt and source.

Match a held row to the assignment by attempt key and numeric grant operation. Require a compatible enrollment for the registered producer token and faithful grant records extending to a common cut. Given a separate queue opportunity with open settlement, current dispatch and a typed Start response, the held task uses the winning assignment and journal. It calls Start with the registered attempt, profile, source bytes and producer token, including on replay or typed failure.

The two observations have independent IO states. The protected Start result covers the typed responses of the qualified route. Deployment still requires writer exclusivity, journal and transport continuity, and evidence of physical execution.
:::

:::theorem "scheduled-allocation-retry" (parent := "jobset-web-implementation") (uses := "protected-invocation-allocation, scheduled-registered-start") (lean := "Hydra.Web.Jobsets.NamedPublication.protected_first, Hydra.Web.Jobsets.NamedPublication.protected_unanswered, Hydra.Web.Jobsets.NamedPublication.registered_enrollment, Hydra.Web.Jobsets.NamedPublication.sealed_starts")
After an empty lookup, compare the gateway’s successful Ensure with a matching call and reply in the owner’s allocation history. The registration can be fresh or a replay from a race. Its scoped trigger identifies a retained row and a matching originating command. Protect the order before promotion and serve that prefix or an extension under the same allocation. A replacement looking up this trigger returns the entire decoded receipt without resolving a new producer.

The original caller need not have received a reply. Supply the accepted command’s position in the protected history, a valid decoding and a faithful lookup after promotion. Retry recovers that attempt even when a newer registration has exhausted the range. Every other address in the serving view has a distinct invocation. Enrollment rejects a reader that substitutes such a row, even with identical submission and binding bytes. An IO error alone cannot establish acceptance.

Inspect that registration through a compatible enrollment and a protected journal. A sealed inspection fixes one request and journal for every protected Begin returning a typed Start result at the same attempt key and grant operation, provided the positive ledger reads extend to a common cut. Each Start client receives the original attempt, profile, binding and producer operation. This comparison allows different routes and replies. It does not infer delivery from a client call or an unused journal from an error.

In `InvocationRanges.lean`, two gateways miss the same trigger and offer different operations for the last available invocation. Both recover the winner’s receipt. The second placement wins the grant. Its stale address reaches the first evaluator, which refuses Start. Separate reads find the attempt unknown at both journals. The selected evaluator then runs the attempt, and replay after a placement change recovers the original seal.

A second SQLite case discards the reply after committing invocation 321, then allocates 322 in the same scope. A separate history registers the same triggers in reverse order. Its row for the original trigger matches the request and binding bytes but fails the enrollment check. Reopening the original history recovers 321. The fixture reconstructs the grant call from the retained offers and observes an existing Start. The successor has no confirmed grant and its journal attempt remains unknown.
:::

:::theorem "durable-journal-invocation-allocation" (parent := "jobset-web-implementation") (uses := "protected-invocation-allocation, scheduled-allocation-retry, scheduled-registered-start, scheduled-publication-enrollment, journal-invocation-namespace, remote-jobset-registration-recovery, durable-evaluation-operation-attribution, reserved-registration-reconstruction, registration-order-fork, native-registration-transfer, web-shard-allocation-recovery, direct-evaluation-grant-recovery") (tags := "open-obligation")
*Open obligation.* Establish that every deployed route preserves the original allocator, invocation and authority through admission, launch and retry. Pair the scheduled calls and observations with their physical registration, grant, Start and read occurrences, including across competing writers. Require exclusive writer history, faithful routing and decoding, and a protected registration prefix after promotion. Distinguish a recovered invocation from a new allocation when replies are lost.
:::

## Reading a scheduled evaluation and its builds

:::definition "web-named-queue" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, durable-jobset-evaluator-adapter, headless-named-capacity-admission, named-report-checkpoint, headless-named-realization-consumer") (lean := "Hydra.Web.Jobsets.DurableService.withField, Hydra.Web.Jobsets.NamedQueue.enroll, Hydra.Web.Jobsets.NamedQueue.openSQLite, Hydra.Controller.DurableQueue.SQLiteIdentity.pin, Hydra.Controller.DurableQueue.SQLiteIdentity.checkLedger, Hydra.Controller.DurableQueue.Capacity.Mode.descriptor, Hydra.Controller.DurableQueue.run, Hydra.Controller.EvaluationEnrollment.expand, Hydra.Controller.SQLiteRealizationRegistration.byAttempt, Hydra.Web.Jobsets.openRemoteService, Hydra.Web.Jobsets.withRemoteService, Hydra.Controller.EvaluationEnrollment.Schedule, Hydra.Controller.EvaluationEnrollment.Schedule.decode, Hydra.Controller.EvaluationEnrollment.Schedule.validate, Hydra.Web.Jobsets.NamedQueue.winner")
With `remote.namedQueue` the gateway registers and observes. Scheduler consumers start evaluation, register selections and drive workers.

Fresh bindings add one field. `evaluationPlacement` fixes producer authority. `evaluationPlacements` leaves it unset and supplies an ordered nonempty roster of distinct provisioned journals, worker names and operations. Each offer carries claimant and named demand. Profile, source binding, operation token and selections are common. Shards and branch inventory are excluded.

The gateway rejects unknown placement fields and producer overrides. Startup compares route profile bindings. Registration prechecks every offer at maximum invocation. Expansion uses the allocated attempt. Equal profiles cannot ensure equal inputs or exclusive journal ownership.

Before enrollment the gateway binds SQLite pool and limits and pins reservation identity with both registration tables empty. Reopening accepts the original binding but rejects a fresh ledger at the same path.

Named admission rechecks the startup pin after matching enrollment and before every proposal, including retries. This catches pins installed after opening an empty source. Unit queues reject named demands. Protect one writable history per identity.

Reads match the exact request, attempt and binding by scoped trigger and reconstruct historical grants including claimant and demand. Absent or refused receipts leave the run pending. One unambiguous grant determines journal, citations and accounting even after settlement. Reconfiguration preserves the original journal identity.

Each intent must match the trigger and citation on evaluator grant, assignment, producer binding, ordinal, segmented name and output. Launch stays pending until terminal `Authorized.Entry` pairs assignment with outcome. Success identifies the winner. Only `outputPath` needs a separate {bpref "scheduled-result-reader"}[worker observation]. Preserve the evaluator journal. Publication and {bpref "web-jobset-publication"}[workflow correspondence] remain open.
:::

:::definition "scheduled-report-reader" (parent := "jobset-web-implementation") (uses := "web-named-queue, sql-realization-registry") (lean := "Hydra.Web.Jobsets.NamedQueue.ReportReader, Hydra.Web.Jobsets.NamedQueue.selected, Hydra.Controller.PostgresRealizationRegistration.byAttemptUsing")
After recovering a unique original grant, the gateway reads the registered reports for that invocation and attempt in registration order. It checks every citation before forwarding the array. A failed read or one incompatible row fails the observation. Even an empty successful read describes only the prefix registered so far.

`lean-tests/gateways/NamedReports.lean` exercises SQLite and a fixed PostgreSQL writer across a database restart. It interleaves other invocations and retries and rejects a crossed grant or ordinal after a valid first row. The provider must return each intent with its original key. Citations cannot detect a reader swapping two keys. The fixture controls the trigger, report and reservation histories. Matching numeric keys and citations alone cannot establish that those histories belong together.

The SQLite browser queue and the {ref "postgres-ordinary-admission-deployment"}[ordinary PostgreSQL issuer] have separate installation paths. A PostgreSQL browser queue must bind the registry mode and disjoint request intervals to the same pool and reservation lineage, recheck enrollment before proposals, preserve report checkpoints and supply ordered decision and held grant reads. The launch journal must share the named ledger’s origin. Direct headless reconciliation and the replicated executor directory do not supply these guarantees.
:::

:::definition "scheduled-linked-restart" (parent := "jobset-web-implementation") (uses := "web-named-queue, typed-gateway-registration, scheduled-evaluator-selection") (lean := "Hydra.Web.Jobsets.DurableService.restart, Hydra.Web.Jobsets.LaunchBinding.canRestart, Hydra.Web.Jobsets.NamedQueue.restartSchedule_single, Hydra.Web.Jobsets.NamedQueue.restartSchedule_alternatives, Hydra.Protocol.JobsetGateway.checkedRestart")
A scheduled restart names a retained parent run by scope, invocation and epoch. A fresh request matches source, arguments, selection and profile binding and verifies the parent’s grant from the ledger. Enrollment excludes the parent’s journal from the configured alternatives. The command acknowledges a distinct invocation and epoch.

Retrying the same token and parent recovers the committed child even after the current policy changes. Different requests at the same token conflict. The child uses its own grant and reports. The parent’s citations and charges stay in their original history. Matching source descriptors alone cannot establish content equality for mutable inputs.
:::

:::theorem "scheduled-evaluator-selection" (parent := "jobset-web-implementation") (uses := "web-named-queue, named-capacity-evaluator-dispatch, read-only-grant-receipt") (lean := "Hydra.Controller.EvaluationEnrollment.GrantRead, Hydra.Controller.EvaluationEnrollment.SelectedGrant, Hydra.Controller.EvaluationEnrollment.selectGrant, Hydra.Controller.EvaluationEnrollment.Unassigned, Hydra.Controller.EvaluationEnrollment.selectGrant_none, Hydra.Controller.EvaluationEnrollment.selectGrant_some, Hydra.Controller.EvaluationEnrollment.created, Hydra.Controller.EvaluationEnrollment.roster_created, Hydra.Controller.EvaluationEnrollment.GrantOffer, Hydra.Controller.EvaluationEnrollment.grantOffer, Hydra.Controller.EvaluationEnrollment.Compatible, Hydra.Controller.EvaluationEnrollment.compatible_offer, Hydra.Controller.EvaluationEnrollment.readAt, Hydra.Controller.EvaluationEnrollment.selected_work, Hydra.Controller.EvaluationEnrollment.relabelled")
The selector returns no assignment iff every lookup is absent or refused. It selects a journal, operation and assignment iff one grant names them and every other lookup is absent or refused. Conflict, claimant mismatch or two grants, even identical, fail.

Roster construction requires provisioned authority and yields the single-journal descriptor for identical inputs. Derive labels from charged descriptors to prevent redirection. Assume distinct operations, no expected predecessors, decoding to each protected journal’s work and common registration, and corresponding ledger observations. Selection binds that exact request and assignment, preserving journal, invocation, attempt, profile name and bytes, token and attributed source.

Establish roster completeness, codec fidelity and lookup correspondence separately. Scans imply neither a common snapshot nor current permission or evaluator agreement. Grant replacement is separate.
:::

:::theorem "scheduled-journal-route" (parent := "jobset-web-implementation") (uses := "scheduled-evaluator-selection, durable-jobset-evaluator-adapter") (lean := "Hydra.Web.Jobsets.IetsDurableEvaluator.no_default, Hydra.Web.Jobsets.IetsDurableEvaluator.observer_available")
Without fixed journal authority, direct Iets routing fails. A route is eligible exactly when the run has a token and no shards, the route names the winner and either the retained authority matches or authority is open and the journal identity passes validation.

The caller supplies the true grant. Endpoint identity, availability, journal contents and ledger correspondence to submissions remain external.
:::

:::theorem "scheduled-journal-observation" (parent := "jobset-web-implementation") (uses := "scheduled-journal-route, runtime-page-delivery, remote-evaluation-page-exchange") (lean := "Hydra.Web.Jobsets.RemoteEvaluator.inspect, Hydra.Web.Jobsets.NamedQueue.registeredOffers, Hydra.Web.Jobsets.NamedQueue.readAssignment, Hydra.Web.Jobsets.ScheduledRead.winner_iff, Hydra.Web.Jobsets.ScheduledRead.waiting_iff, Hydra.Web.Jobsets.ScheduledRead.sealed, Hydra.Web.Jobsets.ScheduledRead.attributed")
After reading registered offers, no assignment means exactly a complete ordered scan of absent or rejected comparisons. This branch returns before callbacks and journal reads. An unseen grant may already exist.

With open roster authority, a seal implies one positive scan entry, successful callback for that grant and connection to the sole matching route. The protected reader accepts ordinal zero at limit one for the registered attempt and source. The session preserves receipt and source. Reply and projection preserve page and marker. A two-report seal can accompany just the first report.

Given compatible profile, binding and token and authentic positive lookups, the winning charge names the observed journal, attempt, token and source at its ledger observation. No simultaneous snapshot or continuing rights follow. Registry, ledger, callback and reader histories, delivery and complete accounting require independent evidence.
:::

:::theorem "scheduled-assignment-composition" (parent := "jobset-web-implementation") (uses := "scheduled-journal-observation, postgres-scheduled-history-observation, realization-registration-replay") (lean := "Hydra.Web.Jobsets.ScheduledRead.inspect_substitution, Hydra.Web.Jobsets.ScheduledRead.assigned, Hydra.Web.Jobsets.ScheduledRead.assigned_seal, Hydra.Web.Jobsets.ScheduledRead.firstAssignment, Hydra.Web.Jobsets.ScheduledRead.first_child, Hydra.Web.Jobsets.ScheduledRead.crossed_citation")
Fix the receipt, routes and reconstruction bound. Two assignment readers that return the same result and I/O state on this call give the same inspection. Whenever inspection returns a grant and selected rows, the reader returned exactly that grant and those rows in order, even if the journal is open or its pull failed. For an open roster or valid granted journal identity, a seal also identifies the sole matching route. Its connection starts where the assignment read ended.

The SQLite queue uses the ordered receipt scan. For a single managed child, require the installed callback to implement `firstAssignment` with the original trigger lookup, `Scheduled.Trigger.mk` and `ScheduledObservation.inspect`. A returned row then requires the scope and token lookup, checks on attempt, request, launch binding and history epoch presence, and a successful citation check. The inspection receives the full registration. Its child key accompanies the displayed derivation and outputs.

Fix the child call, derivation and outputs. Replacing the citation bytes leaves that display projection unchanged. Registration replays the original key and rejects the changed citation at the same origin and ordinal.
:::

:::proof "scheduled-assignment-composition"
Apply the {bpref "postgres-scheduled-history-observation"}[managed inspection] to the exact registration between lookup and callback return. This recovers the full intent before projection. When the evaluator seals, the callback return also fixes the start of the journal connection. The `NamedAdmission.lean` transfer fixture changes the evaluator registration origin while preserving the raw report and child call. The two intents differ and the destination refuses the crossed replay.

The lookup and later reads by key must retain the original registration and ledger authorities. Matching display data cannot establish that premise or current output availability.
:::

### Which output path can the gateway display?

:::theorem "scheduled-report-path" (parent := "jobset-web-implementation") (uses := "web-named-queue") (lean := "Hydra.Jobset.Build.scheduled, Hydra.Jobset.Build.scheduled_path")
`reportedPath` preserves the evaluator’s literal exactly when the decision succeeds and the sole matching output entry gives a string beginning with `/`. This lexical test uses no host path conventions, normalization or store lookup. A floating entry stays unresolved here after a build. The report leaves `outputPath` and `publication` empty.

Callers must correlate decision and entries to invocation and selection. Paths alone establish neither bytes, presence nor destination.
:::

:::definition "scheduled-result-reader" (parent := "jobset-web-implementation") (uses := "web-named-queue, native-grpc-endpoints") (lean := "Hydra.Completion.ResourceReservedSQLite.successfulDispatch, Hydra.Web.Jobsets.NamedResult.Query, Hydra.Web.Jobsets.NamedResult.Reader")
The gateway uses `resultWorkers` to select allowed claimants. It checks the winning dispatch against the SQLite lineage, active worker scope and successful generation, even after release. It matches the assignment to the decision before reading optional worker evidence. Missing evidence preserves the report and status.
:::

:::theorem "scheduled-worker-result" (parent := "jobset-web-implementation") (uses := "scheduled-result-reader, scheduled-report-path, worker-result-origin, worker-advance-observation") (lean := "Hydra.Web.Jobsets.NamedResult.agrees, Hydra.Web.Jobsets.NamedResult.Result, Hydra.Web.Jobsets.NamedResult.Query.build, Hydra.Web.Jobsets.NamedResult.Query.displayed, Hydra.Web.Jobsets.NamedResult.Result.supported, Hydra.Web.Jobsets.NamedResult.probe, Hydra.Web.Jobsets.NamedResult.probe_observed, Hydra.Web.Jobsets.NamedResult.observed, Hydra.Web.Jobsets.NamedResult.interpreted")
On success `outputPath` comes exactly from the worker. Status and `reportedPath` persist, publication stays empty. Generation, assignment, derivation and output must agree. The descriptor matches the unique report entry. A known path must equal the worker path. Floating entries can gain paths.

A positive probe requires the exact dispatch and a phase past held and pending. The native gRPC route also requires unary success under the supplied scope. If the corresponding interpreter served it, the observed bundle includes that exact named output and path. Assume correct registry attribution of segmented name, report and request to run, authentic winner and protected worker routing. Delivery, restart recovery and continued presence remain external.
:::

:::theorem "named-observation-replay" (parent := "jobset-web-implementation") (uses := "successful-dispatch-history, scheduled-worker-result") (lean := "Hydra.Agent.NamedObservation.encode, Hydra.Agent.NamedObservation.decode, Hydra.Agent.NamedObservation.replay, Hydra.Agent.NamedObservation.read_after")
Given the original encoded bytes, a read for the winning dispatch recovers the selected output evidence exactly when scope and full dispatch match. A retained trace preserves order, repetitions and observed emptiness. An oversized or unrepresentable trace can be omitted while retaining the result.
:::

A different valid trace for the same dispatch and evidence can also pass the decoder. Recovery therefore relies on the original worker observation, immutable storage and a continuous grant history. The deployment must establish that the ledger returns the winning dispatch in that history. These checks give no current store or retention guarantee.

:::theorem "scheduled-retained-observation" (parent := "jobset-web-implementation") (uses := "scheduled-worker-result, named-observation-replay") (lean := "Hydra.Web.Jobsets.NamedResult.recorded, Hydra.Web.Jobsets.NamedResult.recorded_display, Hydra.Web.Jobsets.NamedResult.recorded_output_iff, Hydra.Web.Jobsets.NamedPublication.result_source_iff")
With retained observations enabled, the reader returned by `NamedQueue.openResults` checks the successful dispatch and assignment. A positive answer requires a configured route for that claimant and both admission checks within the page budget. A retained observation supplies the answer without contacting the worker. Only a clean miss permits a live probe. A lookup error or a mismatched recorded result cannot trigger that fallback.

A recorded result supplies its path exactly when the report and grant checks agree. The build displays the original claimant and disclosed activity trace. A later worker cannot fill an absent trace or replace an empty one. Two runs can produce the same output path but report different steps.
:::

:::theorem "scheduled-publication-observation" (parent := "jobset-web-implementation") (uses := "scheduled-retained-observation, scheduled-report-path") (lean := "Hydra.Web.Jobsets.NamedPublication.Capability, Hydra.Web.Jobsets.NamedPublication.bind, Hydra.Web.Jobsets.NamedPublication.read_confirmed, Hydra.Web.Jobsets.NamedPublication.display, Hydra.Web.Jobsets.NamedPublication.enrich, Hydra.Web.Jobsets.openScheduledServiceWithPublication")
A configured scheduled gateway may ask a receiving reader about one historical worker result. A positive return from the bound observer requires a successful launch lookup and checkpoint read with matching registration JSON. The checkpoint passes the evaluator grant and report checks for this derivation and output inventory. With positive time remaining, the reader receives this trigger, invocation, segmented job, output, winning dispatch and worker path. The returned root matches that path.

The historical GET collects worker rows and activities before trying these observations. It drops late answers and preserves the original worker row on absence or failure. The page budget limits admission and acceptance. A stalled file read or an uncooperative callback can still delay completion. Latest detail uses the ordinary worker view.

Protect the registration history, epoch, ledger lineage, launch scope and issuance records. The deployment must authenticate the receiver and interpret its answer against the saved order and first reference. Separate outputs can be observed at different times. No joint capture or future availability follows.

The named queue gateway fixture exercises a historical HTTP read with a real registered selection and a gRPC peer supplying synthetic retention evidence. Changing the recorded epoch, placement, assignment, trigger or ordinal prevents the receiving call. Losing the peer leaves the worker result visible.
:::

:::theorem "scheduled-publication-rows" (parent := "jobset-web-implementation") (uses := "scheduled-publication-observation") (lean := "Hydra.Web.Jobsets.NamedPublication.enrich_rows")
Enrichment preserves the number and order of builds. Each row either stays unchanged or takes the publication returned by its own callback and clears its message. The gateway checks the clock before and after that callback. Both readings must precede the same page deadline. The selection, status, worker, paths, timing and activities stay unchanged in either case.

With direct reserved publication disabled, the scheduled historical GET starts with worker rows that have no publication. This premise matters. Passing a previously enriched row back to the same function can preserve its earlier flag even if the receiver refuses a new observation.
:::

:::proof "scheduled-publication-rows"
Follow the indexed array traversal. Every iteration appends one build. Recover the input at each output index and inspect the optional callback and the deadline checks. Only a timely positive answer changes the row.

In `NamedDeliveryGrpc.lean`, the gateway reads two indexed acknowledgments for one job and invocation. A synthetic receiver holds only one of the two roots at a time and releases each before replying. Both rows show retention even though neither root remains at return. A fresh page after refusal preserves the original worker rows. An expired page skips the receiver.
:::

:::theorem "scheduled-publication-history" (parent := "jobset-web-implementation") (uses := "scheduled-publication-rows, jobset-history-http-body") (lean := "Hydra.Web.Jobsets.NamedPublication.Witness, Hydra.Web.Jobsets.NamedPublication.published_get, Hydra.Web.Jobsets.NamedPublication.Witness.confirmed")
Pair the installed historical GET callback with its scheduled gateway and receiving observer, with direct reserved publication disabled. A 200 response identifies the encoded detail, the first receipt on the requested page, the matching invocation and epoch, and one input state for the scheduler lookup. Each published build comes from the same index in the jobs returned with that evaluator grant. This index need not equal the evaluator report ordinal.

The gateway observes terminal success, decodes that intent and reads the winning worker result in sequence. The optional observer uses the same receipt, grant, intent, worker query and result. Its response passes the page deadline check. With the bound observer, the selected registration key, cited report, assignment, displayed job, derivation and worker path agree with the request to the receiving reader and its returned root.

No evaluator seal is required. Even a failed journal probe can leave the assigned jobs available. To identify a prior protected Start or replay, establish continuity of the complete registration JSON including scheduler enrollment, the charged grant and dispatch history, and the authority that served that attempt and source. Two registrations can have the same epoch, trigger, typed launch and producer operation but different grant operations. Separately establish the authentic worker observation, first delivery reference, receiving interpretation and physical delivery. The HTTP body alone cannot establish these facts.
:::

:::theorem "scheduled-publication-indexed" (parent := "jobset-web-implementation") (uses := "scheduled-publication-history, named-publication-index-read, named-publication-read") (lean := "Hydra.Web.Jobsets.NamedPublication.SelectionKey, Hydra.Web.Jobsets.NamedPublication.AckPaths, Hydra.Web.Jobsets.NamedPublication.indexedCall, Hydra.Web.Jobsets.NamedPublication.indexedReader, Hydra.Web.Jobsets.NamedPublication.Witness.indexed, Hydra.Web.Jobsets.NamedPublication.no_crossed_publication")
Use the {bpref "scheduled-publication-history"}[historical GET] with the bound observer. The gateway supplies its configured path map, deadline and gRPC client to the indexed reader. Require the observer to use that reader. The map selects a path by project, jobset, invocation, segmented job and output. It omits the trigger and registration database.

A published row requires a {bpref "named-publication-index-read"}[locked read] at that path. The protected event matches the full selection including the trigger and database. Its winning dispatch matches the worker result. The {bpref "named-publication-read"}[reader] checks the citation, evidence and registration, then observes the first confirmed reference. The API row reports retention at the configured receiver and the worker’s output path.

Two invocations can share a store path and even the same delivery order. If every successful load at the selected path supplies another occurrence’s event, this reader cannot justify a publication on the row. Preserve the event alongside the acknowledgement. An acknowledgement alone cannot distinguish identical orders. File authenticity, peer identity and the truth of the observation still require separate evidence.
:::

:::theorem "scheduled-publication-capture" (parent := "jobset-web-implementation") (uses := "scheduled-publication-indexed, named-publication-at-capture, named-delivery-unary-observation, nix-store-replay, artifact-publication") (lean := "Hydra.Controller.NamedDelivery.Publication.Subscriber.DispatchRead, Hydra.Controller.NamedDelivery.Publication.Subscriber.Issued.dispatch, Hydra.Web.Jobsets.NamedPublication.Route, Hydra.Web.Jobsets.NamedPublication.Route.call, Hydra.Web.Jobsets.NamedPublication.Route.Paired, Hydra.Web.Jobsets.NamedPublication.Capture, Hydra.Web.Jobsets.NamedPublication.Route.Paired.observed, Hydra.Web.Jobsets.NamedPublication.Witness.at_capture, Hydra.Web.Jobsets.NamedPublication.Capture.issued, Hydra.Web.Jobsets.NamedPublication.Capture.restart, Hydra.Web.Jobsets.NamedPublication.Capture.direct_singleton_iff")
Fix the {bpref "scheduled-publication-indexed"}[indexed path] and protect the exact issue event and first confirmation read together there. The displayed row identifies the selection, registration read and winning key. Supply the original worker read for that event to recover the successful dispatch and selected result at its assignment. This step requires no subscriber payment.

Pair the timed unary request and its response bytes with the provisioned receiver’s handler at the same payload limit. The client check identifies the decoded Observe action, reference and challenge even when the worker receipt’s JSON tree changes shape. The receiver verified the displayed artifact and every entry in the issued worker table at the first reference. For a successful observation-only sender restart at that path, require the same protected first confirmation and pair its call separately. Both checks recover the same retention handle. Under the {bpref "nix-store-replay"}[store interpretation] their recursive closures agree. Removing any member of that closure from the accepted receiving view breaks usability.

For one indexed output, the winning dispatch, worker path and receiving root refer to the selected name and cited derivation. The order names the configured receiver. Its issued directory and the checked claim’s destination identify the receiving registry under the pairing assumption. Interpret the final recursive query faithfully and require the verified objects to remain accepted at that query. At this observation the displayed artifact is a one-time publication exactly when an allowed realization supplies it for that derivation and output. The caller supplies the admissibility policy independently.

In `NamedDeliveryGrpc.lean`, the sender restart succeeds. Swapping the issue event beside identical confirmation bytes blocks the indexed read before it calls the receiver. Restoring the event permits the indexed read. A later refusal blocks both without erasing historical payment. An echo can repeat an old report with a new challenge. `Route.Paired` requires a matching handler execution for the local exchange. Matching bytes alone cannot establish freshness. The deployment must authenticate the peer, establish which execution produced each reply and when, and prevent file replacement and rollback.
:::

:::theorem "scheduled-shared-publication" (parent := "jobset-web-implementation") (uses := "scheduled-publication-capture, protected-publication-family, named-publication-read, nix-store-protection") (lean := "Hydra.Web.Jobsets.NamedPublication.Capture.shared_cut_iff")
Fix one registered invocation, segmented job, derivation, reservation history, launch scope and logical receiver. Supply the complete output selection and one authentic registration document. For each name, use the {bpref "scheduled-publication-capture"}[indexed observation], its protected issue event and original worker read. The winning dispatch and first confirmation belong to that row. Each registry has the issued directory and its own destination label formed from `received:` and the source reference.

Independently locate every verified query in the history of one physical receiving store. Interpret verification and the final recursive read together there. Include every transition from each query to the common observation. The active roots must cover each selected root from its query onward and preserve the protected registrations and direct references at every step. Equal labels, replayed bytes or matching endpoint views cannot establish this history.

At the common observation all selected outputs form a {bpref "protected-publication-family"}[one-time publication] exactly when one allowed realization supplies them together and the receiver accepts the union of their recorded closures. This leaves acceptance at intervening times and later use open.

In `NamedDeliveryGrpc.lean`, two outputs share a logical receiver and directory but have different destination labels. The synthetic peer first retires each hold before replying and never holds both at once. Repeating the reads with both holds live produces byte-identical JSON for the enriched rows.
:::

:::theorem "scheduled-publication-enrollment" (parent := "jobset-web-implementation") (uses := "scheduled-publication-history, remote-jobset-registration-recovery, scheduled-evaluator-selection") (lean := "Hydra.Web.Jobsets.NamedPublication.Assigned, Hydra.Web.Jobsets.NamedPublication.protected_assignment, Hydra.Web.Jobsets.NamedPublication.Assigned.begin")
Pair an accepted durable trigger with the historical page and evaluator assignment recovered by {bpref "scheduled-publication-history"}[the GET]. The page and the scheduler lookup must each reflect a serving view extending protection of that trigger. Use their respective IO states and the installed `readAssignment` callback. The views can differ and either can include newer invocations. Both operations identify the same original registration, including the enrollment bytes. The gateway scans the decoded offers in order and requests reports for the selected authority, grant operation and assignment.

Separately observe a protected `begin` on that attempt key and grant operation which reaches admission, replay or a Start error. Require faithful positive grant lookups at states that can extend to one common grant ledger state. The charged request belongs to the original roster and the dispatch checked before Start carries the assignment recovered by the GET. The selected authority equals the protected endpoint identity.

To identify the evaluator inputs, check the proposal against the descriptor constructed from the original attempt, authority, profile, profile binding and producer operation. Under this compatibility condition Start uses those inputs and the work has the registered report source. The numeric grant operation and producer operation serve different roles. The association does not establish the chronology of separate calls, wire delivery, a new launch or which replay produced a report.
:::

:::theorem "scheduled-trigger-publication" (parent := "jobset-web-implementation") (uses := "native-browser-start, scheduled-publication-enrollment") (lean := "Hydra.Web.Jobsets.NamedPublication.trigger_publication")
Pair the ordinary {bpref "native-browser-start"}[POST continuation] with the historical GET for the invocation it returned. Supply the submitted bytes, explicit token, durable trigger handler, protection point and a page served from that history. The gateways can differ. The successful GET encodes the exact run detail, including the original selections and the epoch checked by the reader, even if no build reports a publication.

Each published row identifies a worker result and receiving observation at its index. If the scheduler lookup at the recovered input state also reflects a serving view of that history, the grant scan uses the original registration bytes. Apply {bpref "scheduled-publication-enrollment"}[the Start comparison] to that grant only with an independently observed dispatch and faithful grant history.

The SQLite observer performs a third registry read immediately before the checkpoint read. The receiving request carries the JSON parsed from that lookup. To identify it with the original enrollment, establish continuity for this read too. Changing just the grant operation from 17 to 18 preserves the decoded launch but changes the roster returned for the same receipt. Request pairing, chronological order and physical retention remain separate obligations.
:::

:::definition "named-sqlite-observation" (parent := "jobset-web-implementation") (uses := "scheduled-result-reader, scheduled-retained-observation") (lean := "Hydra.Agent.Recovery.DirectObservation.write, Hydra.Agent.Recovery.DirectObservation.read, Hydra.Agent.NamedObservation.readUsing")
A direct worker with `retainObservations` can record a result in the named SQLite ledger. The first write requires a pending grant, a held slot and a direct claim. A retry must match the stored bytes.

With `remote.namedQueue.readRetainedObservations`, the gateway looks up the successful dispatch for a configured claimant. The direct claim can already be retired. The gateway checks the same grant and report as for a live result. `readActivities` controls trace disclosure.

With retained reads enabled, the gateway may probe a live worker only if the table is readable and has no record for that dispatch. A missing table, failed read or inconsistent record leaves the optional result unavailable.
:::

The claimant identifies a logical role. Neither a retained path nor a closed step establishes current availability, physical worker identity or quiescence.

:::theorem "durable-run-verdict" (parent := "jobset-web-implementation") (uses := "gateway-read-after-retry, scheduled-worker-result") (lean := "Hydra.Web.Jobsets.exactSelections, Hydra.Web.Jobsets.exactSelections_iff, Hydra.Web.Jobsets.verdict, Hydra.Web.Jobsets.displayRun, Hydra.Web.Jobsets.displayRun_succeeded_iff, Hydra.Web.Jobsets.ScheduledRead.repeated_selection")
The durable display reports success exactly when report accounting is complete, evaluation and every build succeeded, and the builds match the registered selections up to order. The comparison preserves name segments, outputs and multiplicity.

For a successful scheduled decision without a positive worker observation, one requested output can succeed without a realized path or publication observation. If two distinct outputs were requested, repeating that row leaves the verdict pending.
:::

This checks the displayed inventory. The registry and worker still have to justify each row’s attribution. Even separate positive retention checks need a common view to establish {bpref "joint-capture-transfer"}[joint availability].

For nonsharded runs, the gateway caches the highest invocation seen by accounting and up to two older attempts per jobset. Reuse checks the receipt, any evaluator grant, source, seal and ordered registrations. A third older attempt waits when both historical checks are running.

:::theorem "retained-output-path" (parent := "jobset-web-implementation") (uses := "gateway-retained-publication") (lean := "Hydra.Web.Jobsets.OutputPath.agrees, Hydra.Web.Jobsets.OutputPath.agrees_iff, Hydra.Web.Jobsets.OutputPath.checkRetained, Hydra.Web.Jobsets.OutputPath.checkRetained_spec, Hydra.Web.Jobsets.OutputPath.checkRetained_other")
The display keeps a retained path exactly when the current observation confirms it, the registered report declares the output once, and any literal and surviving local realization agree with the path. Adding a different output has no effect. On disagreement the display withholds the path and marks retention unconfirmed.
:::

:::theorem "floating-retained-path" (parent := "jobset-web-implementation") (uses := "retained-output-path") (lean := "Hydra.Web.Jobsets.OutputPath.floating_path")
A local result can rule out a conflicting path for a floating output. Without that result, either currently confirmed path can agree with the declaration. The registration and retention authorities must preserve the exact binding across restart.
:::

:::theorem "direct-output-observation" (parent := "jobset-web-implementation") (uses := "retained-output-path") (lean := "Hydra.Web.Jobsets.Runtime.observeBundleFrom_sound, Hydra.Web.Jobsets.ObservedRealization.reported, Hydra.Web.Jobsets.Realized.confirm, Hydra.Web.Jobsets.Realized.confirm_iff, Hydra.Web.Jobsets.DirectResult, Hydra.Web.Jobsets.directBuild, Hydra.Web.Jobsets.directBuild_result_iff")
A successful direct observation traces to the dispatcher called with that admission and any specified origin. Its bundle supplies the selected path under the admitted derivation. The evaluator must declare this output exactly once. Any literal path must agree. A floating declaration can leave the path to the worker. A missing or repeated declaration leaves a returned bundle unconfirmed.

For an ordinary direct read, the local result supplies the path and optional worker label. Shared history uses only the result read for the winning assignment. Even a matching local result cannot fill a missing receipt. Both modes require a successful decision and a matching declaration. Without a path both hide the worker label.
:::

A missing result leaves the decision intact. The {bpref "shared-gateway-historical-realizations"}[shared reader] checks the receipt against the winning dispatch. The worker’s historical label and account of the store do not establish current availability or artifact identity.

:::theorem "displayed-bundle-check" (parent := "jobset-web-implementation") (uses := "durable-run-verdict, retained-output-path") (lean := "Hydra.Web.Jobsets.PublicationReads.request, Hydra.Web.Jobsets.PublicationReads.matchesBundle, Hydra.Web.Jobsets.PublicationReads.matchesBundle_iff")
For one segmented job name, take the direct outputs in the original registration. A separate comparison checks each displayed row against the cited derivation and one terminal bundle. Each output must occur once in the job report. Its realized path must match the bundle and any known literal.
:::

:::theorem "displayed-publication-reads" (parent := "jobset-web-implementation") (uses := "displayed-bundle-check, durable-run-verdict, published-output-reads, nix-cited-publication-bridge, joint-capture-transfer") (lean := "Hydra.Web.Jobsets.PublicationReads.displayed_reads")
Suppose the durable display succeeds and passes that comparison. Require a positive lookup at the registered attempt with its original source and arguments, an admitted exact Nix interpretation, and a joint receipt checked at one coherent receiving observation.

The job’s displayed names and paths, in order, then admit attributed reads. The reads cover precisely the selected name and artifact pairs. Their set of artifacts equals the receipt’s roots.
:::

:::theorem "captured-display-reads" (parent := "jobset-web-implementation") (uses := "displayed-publication-reads, published-output-reads, joint-capture-transfer") (lean := "Hydra.Web.Jobsets.PublicationReads.capture_reads_iff")
Fix a positive report for the registered attempt and input. Require a successful display whose rows for this job match one terminal bundle. In the same store namespace, use the requested destination selector to capture exactly the selected roots and check the result against the origin’s entire closure table. The receiving table must describe one coherent observation.

This fixes a nonempty list of candidate replies in display order. They cover every selected name, even when two names share a path. The caller may read these replies exactly when it cites the original input and one admitted realization supplies each displayed path’s exact identity at this observation. The policy can leave unrelated outputs unspecified.
:::

:::theorem "displayed-release-eligibility" (parent := "jobset-web-implementation") (uses := "displayed-publication-reads, captured-display-reads, aggregate-judgments") (lean := "Hydra.Web.Jobsets.PublicationReads.run_eligible_iff")
Take a successful display with a positive citation, a bundle match and a checked delivery for each registered job. Require all deliveries to describe one receiving observation. Each displayed derivation and path identifies the corresponding artifact there. The union of the selected artifacts is usable together.

That answer satisfies a release policy exactly when its job inventory is complete, no recorded diagnostic is fatal under the policy, and one admitted interpretation per job supplies every displayed output. Registration fixes the selected output names.
:::

:::theorem "changed-publication-dependency" (parent := "jobset-web-implementation") (uses := "captured-display-reads") (lean := "Hydra.Web.Jobsets.PublicationReads.changed_dependency")
Two closed tables can agree on the exact root and record different NAR hashes for the same dependency. Comparing receiving rows with the origin rejects that change.
:::

:::theorem "destination-substitution" (parent := "jobset-web-implementation") (uses := "publication-read-substitution, durable-run-verdict, published-output-reads") (lean := "Hydra.Web.Jobsets.PublicationReads.display_order, Hydra.Web.Jobsets.PublicationReads.destination_substitution_iff")
A successful display lists every selected output for each registered job. Fix one job’s positive citation, facts and realization policy. Even after further membership records, the replacement adds no possible artifact replies exactly when every admissible answer usable at a replacement cut is usable at a single original cut. The original cut may vary by answer but must cover all its selected outputs.

This compares only the selected artifact identities. The deployment must justify the candidate cuts and their relation to the realization. Identical replies cannot establish {bpref "changed-publication-dependency"}[unchanged dependencies] or continued access.
:::

The gateway must still obtain and authenticate the report, bundle and captures. Repeated matching metadata reads alone cannot establish an atomic observation or later availability.

:::definition "reserved-selection-publication" (parent := "jobset-web-implementation") (uses := "displayed-bundle-check, durable-run-verdict, gateway-retained-publication") (lean := "Hydra.Web.Jobsets.Publication.Destination.readSelected, Hydra.Web.Jobsets.Publication.display_supported")
The reserved SQLite gateway reads the original selection and its request keys from protected history. For each key it checks the winning dispatch and its retention reference. The receiving registry compares the retained closures in one joint capture. The display preserves the order and historical status of every row. It exposes current paths only when the entire selection passes.

The check relies on immutable attempt-to-request bindings and coherent Nix observations while the roots remain protected. The {bpref "joint-capture-projections"}[projection theorem] supplies per-job certificates from a common capture under explicit origin and coverage premises.
:::

:::theorem "reserved-display-capture" (parent := "jobset-web-implementation") (uses := "reserved-selection-publication, retained-selection-transfer, artifact-publication") (lean := "Hydra.Web.Jobsets.Publication.Destination.selected_capture, Hydra.Web.Jobsets.Publication.Destination.selected_direct")
Suppose the configured reserved destination opened successfully and its selected read returned even one output path. The displayed selections are a permutation of the supplied inventory. One receiving capture at the configured store supplies the path and retained publication at every position, including distinct rows with the same path. The proof recovers the registry call, verification input and final recursive query.

If that query gives the registrations and direct references at one receiving observation and its policy accepts the verified paths, every displayed root resolves to its exact artifact and all are usable together. A separately checked joint delivery of this same receipt from a coherent origin then gives transfer of those roots. The caller still has to authenticate the inventory, winning grants and their bindings, relate the read to the HTTP reply and justify continuing protection after the lock is released.

Suppose the selected output names of one admitted job index these rows bijectively, with the same job name and derivation at each position. Under the receiving premises above, the resolved paths give a direct publication at this capture if and only if one allowed interpretation assigns all those outputs their displayed artifacts. This establishes availability at the read, without dating it to the earlier completion commands.

The reserved HTTP fixture retires one of two grants for the same artifact. It registers a late indirect root for the retired grant and confirms that Nix lists both links. Both historical successes remain visible, but the release marker still prevents disclosure of either output path.

In another case two synthetic worker reports agree on all paths. A singleton read confirms retention of `out` before its release. Only then does the fixture acquire the grant for `dev`. After reopening, a singleton read confirms `dev` while `out` has only its historical success. The latest jobset HTTP response shows both successes and neither path. The control with overlapping retention and the same reports shows both paths. These grants have disjoint retention periods in the first case even though both artifacts can remain in the store.
:::

:::theorem "reserved-history-requests" (parent := "jobset-web-implementation") (uses := "reserved-selection-publication") (lean := "Hydra.Web.Jobsets.Publication.FromIntent, Hydra.Web.Jobsets.Publication.requestFor, Hydra.Web.Jobsets.Publication.selected_history")
Take a successful historical read on a direct gateway with reserved publication installed and scheduling disabled. The first row of its requested page carries that invocation and epoch. Filtering the observed registrations by attempt supplies the ordered requests of the selected receiving read. Each preserves its key, report ordinal, segmented name, output and decoded evidence, with the dispatcher’s store as fallback origin. The builds from that read are exactly the historical builds.

The deployment must justify the configuration and the original registrations. A matching attempt can occur in a different registry.
:::

:::theorem "reserved-history-http" (parent := "jobset-web-implementation") (uses := "reserved-history-requests, reserved-display-capture, jobset-history-http-body, scheduled-worker-result") (lean := "Hydra.Web.Jobsets.Publication.reserved_get")
Pair the installed historical GET callback with that direct reader and the destination opened for its reserved pool. A 200 at the parsed route identifies the checked answer that produced the UTF-8 body. If any build in that answer exposes a path, one joint capture at the opened destination supplies every path in order. Every row carries a positive publication observation. A {bpref "scheduled-worker-result"}[named worker result] has no publication field set, even for the same path, so it cannot be one of those rows.

The page, intent inventory and receiving read are separate observations. Pair the page with the protected trigger history and establish the winning grants, receiver interpretation and delivery separately. Response bytes alone cannot identify an invocation history.
:::

:::theorem "reserved-controller-coordinate" (parent := "jobset-web-implementation") (uses := "native-registered-start") (lean := "Hydra.Web.Jobsets.Publication.sessionStart, Hydra.Web.Jobsets.Publication.coordinated")
A direct controller call to `coordinateSingle` returns successfully. It opened its evaluator and coordinated the session with the installed intent registry, even if it returned false because work remained unsettled. The session reached a terminal marker. Its initial state follows allocation of the task list, the confirmed registrations and the consumption flag. A terminal marker can report evaluator failure.
:::

:::theorem "reserved-trigger-capture" (parent := "jobset-web-implementation") (uses := "native-browser-start, reserved-controller-coordinate, reserved-history-http") (lean := "Hydra.Web.Jobsets.Publication.directRoutes, Hydra.Web.Jobsets.Publication.trigger_capture")
Use one direct gateway with a single unreserved evaluator and reserved realization. Pair the ordinary POST submission with its durable reply, the successful controller call for the registered receipt and the historical GET for that invocation. The GET serves a descendant of the registration’s protection point. The direct session observes an unbound journal at the exact state where coordination begins.

The submission and the singleton GET page identify the same receipt. The evaluator endpoint accepted Start for its attempt, profile, journal source and operation. The GET uses that receipt’s epoch and selections, with requests in the order of the filtered registration inventory. A visible output path then requires one joint receiving capture for the entire display.

An already bound evaluator can finish without Start. The deployment must justify the installed callbacks and routes, scheduling and ordering across these observations, and the registration and completion histories. Fresh launch, physical delivery and continued protection require separate evidence.
:::

:::definition "reserved-publication-origin" (parent := "jobset-web-implementation") (uses := "reserved-selection-publication, publication-grant-attribution, compatible-output-observations") (lean := "Hydra.Web.Jobsets.Publication.Origin.supports, Hydra.Web.Jobsets.Publication.compatiblePaths, Hydra.Store.Realization.Bundle.selectOutput_report, Hydra.Web.Jobsets.Publication.Origin.supports_unique, Hydra.Web.Jobsets.Publication.compatiblePaths_agree")
A new reserved preparation retains the worker’s original reported paths and verified artifact identity for the selected output, bound to the winning grant. A later read checks this binding against the current receiving capture. For one segmented job it requires agreement on every overlapping reported name, including unselected outputs. A conflict leaves the historical decisions visible and withholds current paths. Legacy receipts continue to supply destination evidence. Agreement among reports leaves the existence of one admitted origin interpretation open.
:::

:::theorem "displayed-path-swap" (parent := "jobset-web-implementation") (uses := "displayed-bundle-check") (lean := "Hydra.Web.Jobsets.PublicationReads.swapped_paths")
Swapping the paths of two outputs preserves the path multiset and permits a successful historical verdict. The bundle comparison rejects the swap.
:::

## Realization and publication through the gateway

The {ref "named-queue-deployment"}[scheduled queue] uses a different completion policy. The {ref "managed-publication-checks"}[replacement test] exercises dynamic SQLite {bpref "native-retained-publication"}[retention].

:::definition "shared-gateway-realization" (parent := "jobset-web-implementation") (uses := "shared-evidenced-realization-lease, durable-worker-launch-permission, remote-jobset-registration-recovery") (lean := "Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.acquire, Hydra.Controller.SharedRealization.Lease.complete")
Shared SQLite gateways charge one slot for a registered generation and exact synchronous dispatch. Only a fresh durable claim permits launch. The coordinator retries capacity refusals in periodic reconciliation. Checked return or proven pre-dispatch rejection releases the slot.

An unavailable reply keeps the charge through replacement. Independent daemon work and pool continuity through promotion need separate guarantees. Process tests cover last-slot contention, replay, conflicting proposals and restart after uncertainty.
:::

:::definition "shared-gateway-historical-realizations" (parent := "jobset-web-implementation") (uses := "shared-gateway-realization, nix-realization-observations, realization-dispatch-binding, direct-output-observation") (lean := "Hydra.Web.Jobsets.SharedResult.complete, Hydra.Web.Jobsets.SharedResult.observe, Hydra.Web.Jobsets.SharedResult.recover, Hydra.Controller.SharedRealization.Pool.terminalDispatch")
Guarded success commits worker scope, historical name when known and checked path. The dispatcher associates name with observed store selector. For success, recovery checks the receipt’s grant binding against the generation and winning dispatch before release. It relies on the recorded worker identity. Missing terminal evidence leaves the hold unchanged. A mismatched success receipt supplies no result or release.

After the {bpref "direct-output-observation"}[direct history check], HTTP projects the historical path and any worker name with empty publication. Current availability needs fresh evidence. Version checks refuse older status-only registries without migration. A foreign generation supplies neither result nor release. Ordinary and mixed shard tests recover the left result on replacement while the right evaluator waits.
:::

:::theorem "shared-gateway-completion-calls" (parent := "jobset-web-implementation") (uses := "shared-gateway-historical-realizations") (lean := "Hydra.Web.Jobsets.SharedResult.CompletionCalls, Hydra.Web.Jobsets.SharedResult.complete_iff, Hydra.Web.Jobsets.SharedResult.CompletionCallError, Hydra.Web.Jobsets.SharedResult.complete_error_iff, Hydra.Web.Jobsets.SharedResult.complete_mismatch")
Fix a shared lease and a checked result. Completion returns true exactly when the encoded work description matches the lease and two calls succeed in order. The gateway asks the authority to resolve the lease’s key, claimant and assignment with a receipt binding the dispatch to the observed store, output path and optional worker name. The authority reports a commit or replay. Release of that same key and assignment then returns a Boolean.

A descriptor mismatch raises an error at the guard with the input IO state. With a match, an IO error comes from resolution or from release after an accepted resolution. The gateway preserves the error and final IO state.

Release can return false on replay. A provider that always returns false without writing would also allow a positive reply while leaving the slot charged. Durable accounting and evidence that the physical call ended remain separate obligations.
:::

:::theorem "shared-gateway-recovery" (parent := "jobset-web-implementation") (uses := "shared-gateway-completion-calls") (lean := "Hydra.Web.Jobsets.SharedResult.Matches, Hydra.Web.Jobsets.SharedResult.Winning, Hydra.Web.Jobsets.SharedResult.Claimed, Hydra.Web.Jobsets.SharedResult.Replayable, Hydra.Web.Jobsets.SharedResult.Settled, Hydra.Web.Jobsets.SharedResult.observe_iff, Hydra.Web.Jobsets.SharedResult.recover_iff")
When can a replacement gateway display a path or finish recovery?

* Display requires a successful terminal read, a matching winning assignment and an exact receipt for the generation, operation, claimant, assignment and descriptor. These fields do not authenticate the ledger. Only an independent authority check identifies the ledger.
* Recovery requires the original grant and a recorded claim, including a retired claim. It checks the terminal assignment again and reads a bound success or failure. Resolution must commit or confirm the decision, then the exact release must return. An already clear charge permits replay. The gateway does not report whether release changed a row.

The terminal checks compare assignments. Agreement on outcomes across reads requires one faithful history. The `SharedRealization.lean` fixture swaps in an independent database with the same pool name, key and grant. The original handle cannot release the replacement’s slot. Replaying a copied receipt through the replacement’s own low-level decision port still produces the same historical display. The stored worker selector does not authenticate the ledger.

The pool shares capacity across gateways. It records no authenticated demand from a second subscriber. Withdrawing demand, observing physical quiescence and ending a result consumer’s use require separate evidence.
:::

:::theorem "shared-gateway-lease-withdrawals" (parent := "jobset-web-implementation") (uses := "shared-gateway-realization, shared-withdrawal-replay") (lean := "Hydra.Controller.SharedRealization.Lease.binding_iff, Hydra.Controller.SharedRealization.Lease.withdrawals")
An acquired lease matches the closed group’s execution key and dispatch exactly when the group prepared this key, operation zero, claimant zero, no prior assignment and this descriptor, and the pool returned assignment zero. A matching tuple does not establish the issuing authority or the existence of a subscriber group.

Supply one protected authority at the interruption effect. Bind the described work to the execution and fix the authenticated requests, complete sharing relation, service windows, receipts and physical phase there. Require each registered owner and key to agree with the original request and match every live subscriber occurrence in both directions. After any finite replay of withdrawals, the surviving reasons still agree. The matching lease gives the same phase as request reconciliation under a separate permission to interrupt. A tuple mismatch leaves the phase alone. Both cases preserve the logical charge.

In `SharedRealization.lean`, two supplied rosters share a SQLite lease and an occurrence token across two generations. Withdrawing the earlier generation twice and acknowledging its occurrence leaves the later generation live. Changing only the later owner changes whether the next withdrawal can interrupt. Permitted revocation disables a pending start or moves active work to stopping. Neither case releases the slot. Without a terminal decision the gateway still refuses recovery and the exact assignment stays charged.

These are model checks against a real lease. The gateway has no deployed subscriber ledger or interruption command. It still needs evidence of physical quiescence before releasing capacity.
:::

:::definition "web-native-worker-realization" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, controller-worker-dispatch, exact-worker-launch-descriptor, sql-unit-reserved-grants, postgres-managed-worker-launches") (lean := "Hydra.Web.Jobsets.withRemoteService, Hydra.Web.Jobsets.NativeWorker.Config.binding, Hydra.Web.Jobsets.NativeWorker.openWith, Hydra.Web.Jobsets.NativeWorker.openSQLite, Hydra.Web.Jobsets.NativeWorker.openPostgres, Hydra.Web.Jobsets.PostgresMode.bind, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observe")
The fixed route maps derivation and output to a profile and path. SQLite or fixed-writer PostgreSQL binds versioned route and effective source before admission, excluding ordinary, direct shared or conflicting modes. The gateway reserves the exact descriptor for native consumption. Each command shares one deadline across dial, HTTP/2 handshake and reply.

During single-evaluator consumption the gateway retries failed commands, including uncertain completion or retirement, after two seconds on the same intent and key. A claimed result may arrive before seal. Periodic recovery takes over afterwards. The hold remains until the worker establishes quiescence.

The gateway rechecks exact held dispatch before worker advancement and result proposal for the selection. Worker guards cover later changes. Recovery matches grant to terminal assignment for the path and reconciles lost replies or uncertain retirement. Fixed PostgreSQL shares one libpq service across registration, mode checks and launch authority. {bpref "web-routed-worker-realization"}[Routed PostgreSQL] supports cooperative handoff.

The fixed-profile mode commits status. {bpref "web-dynamic-worker-realization"}[Dynamic SQLite] and {bpref "web-fixed-postgres-evidence"}[dynamic fixed PostgreSQL] recover artifact receipts for new derivations, with separate destination {bpref "native-retained-publication"}[retention]. Dynamic placement and {bpref "controller-worker-trace-refinement"}[deployment correspondence] remain open.
:::

:::definition "web-dynamic-worker-realization" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, fresh-scoped-worker-start, native-evidenced-result, sql-unit-reserved-grants") (lean := "Hydra.Web.Jobsets.NativeWorker.Config.evidenceBinding, Hydra.Web.Jobsets.SQLiteMode.bindEvidencedWorker, Hydra.Web.Jobsets.NativeWorker.openSQLite, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observe")
For one provisioned origin, target and supported systems, gateway and worker check the selected graph before grant and claim respectively. Grants retain derivation, output, route and any reported path. Shared evidenced SQLite identity guards every native call against coincident grants elsewhere.

Worker artifact and success commit together. After reply loss a replacement matches assignment and original grant to retrieve the receipt even after collection or worker outage. Availability and physical release require separate evidence. The registry fixes endpoint and scope. Migration and fleet placement remain separate obligations.
:::

:::definition "native-retained-publication" (parent := "jobset-web-implementation") (uses := "web-dynamic-worker-realization, worker-ledger-continuity, nix-artifact-copy-trace, nix-retention-registry") (lean := "Hydra.Controller.NativePublication.openDestination, Hydra.Controller.NativePublication.readCompleted, Hydra.Controller.NativePublication.Journal.read, Hydra.Controller.NativePublication.publish, Hydra.Store.Retention.Registry.matchesReferenceWithClosure, Hydra.Controller.NativePublication.observe, Hydra.Controller.NativePublication.Current.exactRoot, Hydra.Controller.NativePublication.Current.closure_digest, Hydra.Controller.NativePublication.SQLite.openJournal, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observePublication")
The configured native gateway opens the destination for publication and observation. The opener discards the registry release authority.

Publication of a historical native success requires the pinned completion ledger. The dynamic gateway supports SQLite and both fixed and routed PostgreSQL. Each journal read and commit checks terminal success, winning assignment, operation, claimant, descriptor and receipt. Only matching success without a reference counts as unpublished.

Recovery resumes prepared roots. Replay after commit reply loss checks durable reference, destination policy and artifact without source contact or root repair. Current checks require canonical reference, registered retention and agreement with worker path, NAR hash and size. Missing indirect roots hide the published path despite remaining bytes. Success persists. Settlement remains separate.

Version 1 receipts replay byte for byte and identify only the root by path, NAR hash and size. A different NAR at a referenced path can leave that root unchanged. Version 2 also checks the worker’s {bpref "nix-artifact-copy-trace"}[closure digest] before copying, before resuming a prepared binding, on historical acknowledgment and on live reads. Both versions verify the source closure and check the receiver against it on fresh transfer. Use distinct authority namespaces per root directory and bind destination policy before dispatch. Preserve dependencies since realization, selector meanings and protected roots. A point check cannot guarantee future retention.
:::

:::theorem "native-registered-start" (parent := "jobset-web-implementation") (uses := "jobset-trigger-http-session, gateway-protected-history, durable-jobset-evaluator-adapter") (lean := "Hydra.Web.Jobsets.NativeAttribution.registered_start")
A decoded trigger with an explicit token returns a durable 202. Protect its registration and serve the singleton page for the returned invocation in the same project and jobset. A replacement may serve that page. Pick a receipt from it and open the combined direct evaluator resolver without a reservation pool. The coordinator’s first journal read, taken from its initial IO state, reports an unbound attempt. Suppose coordination returns a terminal marker.

The receipt is the one supplied to the trigger’s wake callback, with the original token and force flag. Exactly one route names its authority. The reconstructed profile recovers the source, argument list and journal binding. The cancellation check allowed Start, and the selected endpoint returned `admitted` or `existing` for that attempt, profile and operation. This reply alone cannot establish physical launch.

An open or sealed journal can support recovery without Start. A 202 alone does not show that a coordinator ran. Pair the actual replay with the receipt and justify the protected page, endpoint identity and transport separately. Reserved and sharded producers use different admission paths.
:::

:::theorem "native-browser-start" (parent := "jobset-web-implementation") (uses := "jobset-command-http-body, native-registered-start") (lean := "Hydra.Web.Http.Observation.browser_start")
The parsed POST targets the ordinary trigger route for a project and jobset with JSON content type. The installed handler reads the stream, submits its bytes to that jobset and renders the result under the gateway’s error handler. Pair the body with the actual invocation of this asynchronous submission. Assume the decoded command from the ordinary form carries an explicit trigger token and sets `force` to false.

With durable trigger wiring, a 202 from that invocation determines the registered run number and replay flag. Under the {bpref "native-registered-start"}[protected page and direct coordination conditions] for this number and flag, the selected endpoint’s Start call succeeded for the recorded attempt, profile, journal source and operation. Equal replies from separate registries cannot identify that history. Authorization, form translation, parsing the request, delivery of the read bytes to the continuation and network delivery of the response remain separate obligations.
:::

:::theorem "open-run-selection-attribution" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, scheduled-evaluator-selection, ordered-runtime-page, protected-native-result-attribution") (lean := "Hydra.Web.Jobsets.NativeAttribution.checked_grant, Hydra.Web.Jobsets.NativeAttribution.Applied.positive, Hydra.Web.Jobsets.NativeAttribution.Applied.operation, Hydra.Web.Jobsets.NativeAttribution.Seen.from_open")
For one reserved evaluator, recover the exact grant and assignment for the decoded run. Given a reader at the anchored cursor and faithful grant and registration observations, an accepted open-journal page links its positive row to the original operation token, job name and ordinal. When a retained native success has a key among the page’s registrations, the typed selection supplies one exact output, its intent and evidence, and the corresponding registration and returning callback. The accepted table retains membership under the checkpoint’s original input even when the same page also closes the evaluation.

A faulty registry can return the same key for two selected outputs even when each visited row has the expected source. The proof uses a valid registry and reflected operations. Identifying the physical reader, comparing the worker derivation and path, and checking retention require further observations.
:::

:::theorem "protected-native-result-attribution" (parent := "jobset-web-implementation") (uses := "native-retained-publication, invoked-registration-history, successful-dispatch-history") (lean := "Hydra.Agent.Grpc.Completion.read_unique, Hydra.Agent.Grpc.Completion.result_is_not_a_receipt, Hydra.Web.Jobsets.NativeAttribution.Seen.output, Hydra.Web.Jobsets.NativeAttribution.Seen.retained, Hydra.Web.Jobsets.NativeAttribution.recovered, Hydra.Web.Jobsets.NativeAttribution.identifies, Hydra.Web.Jobsets.NativeAttribution.fork_reuses_key")
Fix the evaluator’s first operation and use compatible protected extensions for the registry, evaluator grants, realization grants and result history. Start with a realization registry whose allocated requests lie below its cursor and whose keys each identify one origin. Given the checked local observations, the same scope, trigger, segmented name and output identify the original run, both grant requests and assignments, selected report ordinal and evidence, full worker dispatch and encoded terminal reference. Conversely, one exact encoded reference identifies the run and dispatch within that shared history. Equal results can occur under distinct references.

The observations persist under the stated history extensions. Unrelated histories may reuse the same numeric key. The adapter must still connect reports to the originating evaluation, justify both physical launches and establish current receiving retention.
:::

:::theorem "native-advertised-artifact" (parent := "jobset-web-implementation") (uses := "native-retained-publication, protected-native-result-attribution") (lean := "Hydra.Controller.NativePublication.readCompleted_exact, Hydra.Web.Jobsets.NativeAttribution.published, Hydra.Web.Jobsets.NativeAttribution.Seen.matches_read")
When the dynamic native branch of `readUnreserved` returns publication details and a path, the gateway decoded the supplied intent, read terminal bytes and recovered the same assignment from the original grant. The receiving observation has one root, the receipt’s artifact at the displayed path. If the encoded launch descriptor decodes to its expected value, the receipt agrees with the derivation, output name and any reported path.

A terminal read reflected in the attributed history identifies the same dispatch and artifact. The reader takes an intent and key. Changing only the segmented name can leave the path unchanged. The caller must establish the inventory association and connect the decoded evidence to the original report. Physical launch, rendering and retention after this observation remain separate obligations.
:::

:::theorem "native-job-at-destination" (parent := "jobset-web-implementation") (uses := "open-run-selection-attribution, native-advertised-artifact, nix-store-replay") (lean := "Hydra.Web.Jobsets.NativeAttribution.OrdinaryCodec, Hydra.Web.Jobsets.NativeAttribution.Receiving, Hydra.Web.Jobsets.NativeAttribution.receiving, Hydra.Web.Jobsets.NativeAttribution.Receiving.reject_stale, Hydra.Web.Jobsets.NativeAttribution.AtDestination, Hydra.Web.Jobsets.NativeAttribution.Seen.at_destination")
Fix a decoded run and its reserved evaluator. Anchor the checkpoint’s input to that run’s invocation, source and arguments. Require a valid registration history reflecting the grant lookup and selected registration. Read the same intent and key on the dynamic native route, and reflect the terminal read following that work decode and assignment lookup in the winning worker history. Require the ordinary work and launch descriptor codecs to round trip on those values.

When the gateway advertises a path with publication details, the accepted membership identifies the original segmented name, ordinal, positive job and declared output. The display and worker receipt agree on the derivation, output and any known path. The reflected terminal read identifies the full worker dispatch. At the configured destination one retained read ties the handle to this result and checks the exact root’s path, NAR hash and size. Under the {bpref "nix-store-replay"}[joint interpretation] of verification and final recursive query, the receiver resolves that path to the same artifact and accepts its complete reachable set. The set agrees with the retained metadata.

In `NativeAdmission.lean` two registrations of identical work keep separate keys. Crossed producer operations and attempts fail before registration. In `NativePublication.lean` changing the saved NAR size of either the root or its dependency at the original path prevents a positive observation. Restoring the original binding permits a fresh read.
:::

This covers one selected output from the ordinary producer. {bpref "job-output-to-store"}[End-to-end availability] still requires authentic histories, physical execution and store fidelity. Separate reads of several outputs do not establish a joint observation.

:::theorem "native-receiving-display" (parent := "jobset-web-implementation") (uses := "native-retained-publication, native-advertised-artifact") (lean := "Hydra.Controller.NativePublication.read_observe_lineage, Hydra.Controller.NativePublication.changed_identity, Hydra.Web.Jobsets.NativeAttribution.observer_independent_of_client, Hydra.Web.Jobsets.NativeAttribution.receiving_display, Hydra.Web.Jobsets.NativeAttribution.changed_identity_hides_path")
On the direct route with publication configured, changing the worker client preserves the historical observer when the opened stores, publication journal and destination, worker configuration and tools stay fixed. After decoding the selected work and recovering its terminal receipt, the gateway keeps the successful status and worker name for every outcome of the receiving check.

* A live capture supplies the receipt’s path to the individual result. Its sole root is the committed artifact. Multiple selected outputs of one job also require the {bpref "native-joint-history"}[family check] before display.
* An absent observation hides the path and reports unconfirmed retention. An error hides the path and reports verification failure. A local cache cannot restore the path.

*Changed identity.* Keep the exact terminal receipt. Replace the journal with one naming another ledger in the same domain. Even an ordinary absence requires the ledger names to agree, so this check fails and the gateway hides the path. Matching ledger names alone cannot establish a shared history. This display requires a successful terminal store read. Showing the path also requires the journal and receiver checks to succeed.
:::

:::theorem "native-publication-acknowledgment" (parent := "jobset-web-implementation") (uses := "native-retained-publication, named-receipt-active-retry, publication-capture-calls, native-advertised-artifact") (lean := "Hydra.Controller.NativePublication.Destination.targets, Hydra.Controller.NativePublication.Journal.accepted, Hydra.Controller.NativePublication.Journal.names, Hydra.Controller.NativePublication.publish_exact, Hydra.Controller.NativePublication.read_publish_lineage")
A successful native publish either reads a recorded reference and checks its binding, or captures the root in the configured receiving registry and submits that same reference to the publication journal. When publish immediately follows the successful terminal read, the journal’s domain and identity match the pinned lineage of the completion store.

The recorded-reference path checks the historical binding. The capture path witnesses retention at its receiving observation. A release can succeed between the capture and journal commit. The deployment must establish physical identity across recovery and retention for any promised later use.
:::

:::theorem "native-publication-recheck" (parent := "jobset-web-implementation") (uses := "native-publication-acknowledgment, native-job-at-destination, nix-store-replay") (lean := "Hydra.Web.Jobsets.NativeAttribution.AcceptedCapture, Hydra.Web.Jobsets.NativeAttribution.publish_at_capture, Hydra.Web.Jobsets.NativeAttribution.AcceptedCapture.recheck")
For one completed result and configured destination, a successful publish either matches the historical reference and selected root or obtains a verified receiving capture and journal acceptance of its exact reference. On the capture path, interpret the verification and final recursive query together at the receiving store. The selected artifact resolves there with a usable closure at that observation.

Suppose a fresh observation succeeds for the same result and destination, and its journal returns the accepted link. The two reads recover the same decoded handle and configured store selector. Interpret each read at its own observation. If the registry preserves the bound metadata, the two reachable sets agree. With references fixed at the second view, removing accepted objects preserves usability exactly when none belongs to the first closure.

*Historical replay.* The SQLite and local Nix test in `NativePublication.lean` reopens a second ledger with the same root and a different dependency hash in the worker’s closure commitment. Both initial transfer and prepared recovery reject the disagreement. Changing only a dependency’s NAR size in the original saved manifest also prevents version 2 acknowledgment and live confirmation. Restoring the manifest recovered the original handle and closure. The experiment changes the saved evidence, leaving the store objects intact.
:::

:::theorem "native-history-inventory" (parent := "jobset-web-implementation") (uses := "jobset-history-lookup, protected-native-result-attribution") (lean := "Hydra.Web.Jobsets.NativeAttribution.history, Hydra.Web.Jobsets.NativeAttribution.Seen.read_item")
With a native worker configured and scheduling and separate reserved publication disabled, the historical reader filters the observed inventory by invocation and attempt number. Each remaining row supplies its intent and key to the native observer at the corresponding build position. Projecting the individual response gives exactly the result of `readUnreserved` at the same states. The family check can withhold a path while preserving the selection and worker outcome. Both traversals preserve order and duplicates, even while accounting is pending.

A faulty inventory can pair a same-attempt row with another run’s key and display that run’s path. Require each observed row’s ordinal, evidence and key to match the protected registry binding for its attempt, segmented job name and output. A matching build then uses the original intent and key, even when different jobs have identical evidence. The caller must still establish inventory completeness and show that the registry page reflects the protected trigger history.
:::

:::theorem "native-joint-history" (parent := "jobset-web-implementation") (uses := "native-history-inventory, native-receiving-display, observed-job-family, nix-store-replay") (lean := "Hydra.Web.Jobsets.NativeAttribution.family_read, Hydra.Web.Jobsets.NativeAttribution.inspected, Hydra.Web.Jobsets.NativeAttribution.inspected_member, Hydra.Web.Jobsets.NativeFamily.displayed, Hydra.Web.Jobsets.NativeFamily.observe_exact, Hydra.Web.Jobsets.NativeFamily.missing_member, Hydra.Web.Jobsets.NativeFamily.member_read, Hydra.Controller.NativePublication.Destination.family_read, Hydra.Web.Jobsets.NativeFamily.family_at_destination")
Consider a direct native run with retained publication, no named schedule and no separate reserved publication. Fix the original protected request and faithful registration history. A visible retained path for a segmented job with several requested outputs requires one successful family observation. The selections may arrive in any order. Each row keeps its own dispatch key, output name, result and journal handle. The reader checks identical registered work evidence and ordinal, then pairs the handles with exact artifacts in inventory order.

The retaining registry holds its lock through the binding checks and the recursive queries surrounding verification. Interpret the last query and the verified paths together at one physical receiver under the configured trust policy. The receiver can use the union of the closures of the selected artifacts. More precisely, if reference declarations and address resolutions agree with the receipt on reachable objects, usability holds exactly when the receiver accepts this union. Shared dependencies count once.

*Missing sibling.* The {ref "native-joint-history-check"}[packaged check] at `682e5c068` observed `dev` and `out` of one job together at one receiver. Losing a dependency or an indirect root, crossing the dispatch evidence, or failing only the joint query withholds both paths. Worker successes remain visible. Restoring the dependency and the dispatch evidence allows a fresh positive observation.

The caller still has to authenticate the report and the assignment history. Independent worker calls do not establish one authorized realization of the whole family. Physical store continuity during verification, protection after the read, and equivalent checks for named or managed delivery remain separate obligations.
:::

:::theorem "sql-realization-inventory-reflection" (parent := "jobset-web-implementation") (uses := "native-history-inventory") (lean := "Hydra.Controller.RealizationInventory.postgres_read, Hydra.Controller.RealizationInventory.sqlite_read, Hydra.Controller.RealizationInventory.Registered.retained, Hydra.Controller.RealizationInventory.reflected, Hydra.Controller.RealizationInventory.Reflects.later")
The SQLite observer reads the file resolved when the registry opens. The PostgreSQL observer submits the inventory query in read-only mode to its transaction port. Relate each emitted line to faithful field encodings of a committed registration in one protected history. Every decoded row then agrees with the binding retained for its attempt, segmented job name and output, including after conflicting retries. A commit can supply the binding even when its receipt was lost.

A database opened from a pre-registration copy can allocate the same key for the same origin with different evidence and ordinal. The provider must establish which protected history supplied the rows. The result covers rows actually returned, including an empty inventory or repeated rows. Missing rows leave coverage open.
:::

:::theorem "native-trigger-retained-read" (parent := "jobset-web-implementation") (uses := "gateway-protected-history, native-history-inventory, sql-realization-inventory-reflection, native-advertised-artifact, named-receipt-active-retry, publication-capture-calls") (lean := "Hydra.Controller.NativePublication.Current.captured, Hydra.Controller.NativePublication.observe_exact, Hydra.Web.Jobsets.NativeAttribution.trigger_retained")
Take a checked trigger and a historical answer for its invocation on the direct dynamic worker route with scheduling and separate reserved publication disabled. Protect the registration and serve the page from a covered history in the same scope. At any build position showing publication details and a path, the gateway uses the original receipt and the same position in the inventory after filtering by attempt. It reads the terminal bytes, recovers the winning grant and checks the journal reference against that dispatch. The receiving capture checks the exact singleton root from the decoded worker receipt against its retained evidence.

If the observed inventory reflects the same history as a committed registration for that attempt, segmented name and output, the position has the original ordinal, evidence and key. A substituted inventory key can instead lead to another valid publication. A reference for a different operation key fails the dispatch check even with identical output bytes. Agreement with the selected derivation and output requires the launch descriptor round trip. The proof leaves physical launch, response delivery, rendering and subsequent retention open.
:::

:::theorem "native-worker-advertised-commit" (parent := "jobset-web-implementation") (uses := "worker-native-completion, evidenced-worker-session, worker-completion-history, native-advertised-artifact, named-receipt-active-retry") (lean := "Hydra.Web.Jobsets.NativeAttribution.WriterProjection, Hydra.Web.Jobsets.NativeAttribution.GatewayProjection, Hydra.Web.Jobsets.NativeAttribution.advertised_commit")
Fix a point in one decision history. On the worker side, trace an interpreted completion returning `committed` from the exact pending dispatch through the guard to that point. On the gateway side, place the terminal read for the same key at that point or later. If the worker’s encoded receipt decodes to the original receipt under its handle, a dynamic native read advertising a publication and path recovers the identical dispatch, encoded receipt and result. The receiving capture checks its artifact, and the path agrees with the submitted output evidence.

A different descriptor can have the same claimant and assignment. A successful resolution and a decodable receipt alone cannot identify the winning dispatch. The result requires both projections. It establishes neither physical launch nor continued retention.
:::

:::theorem "native-http-fixed-history" (parent := "jobset-web-implementation") (uses := "jobset-trigger-http-session, gateway-protected-history, native-history-inventory, grant-receipt-replay") (lean := "Hydra.Web.Jobsets.NativeAttribution.fixed_path, Hydra.Web.Jobsets.NativeAttribution.historical_fixed")
A fixed worker profile can supply a historical path while the file is absent. Match the durable trigger handler’s 202 to the historical GET handler’s 200 in the same project and jobset. Require the registry page to reflect the protected trigger history. The original receipt supplies the invocation, epoch and selections. To identify an indexed build with a committed intent, also require inventory reflection and matching attempt, segmented name and output.

On the direct status-only worker route with separate reserved publication disabled, every build lacks a publication observation. An unsuccessful or unfinished build has neither output path nor worker label. Any displayed path agrees with a matching configured profile and the selected output declaration. The reader observed terminal success and queried the grant for that key, operation zero, claimant zero, no predecessor and the encoded profile descriptor. The returned assignment matched the winner.

A store that ignores the descriptor could answer a different comparison with the same assignment. If both reads reflect one grant history at the same point, that dispatch is no longer pending and the exact grant replays unchanged across every extension. Current availability requires a separate observation such as the {bpref "native-http-historical-publication"}[receiving check] on the dynamic route.
:::

:::theorem "native-http-historical-publication" (parent := "jobset-web-implementation") (uses := "jobset-trigger-http-session, gateway-protected-history, native-history-inventory, native-trigger-retained-read, publication-capture-calls, retained-selection-transfer") (lean := "Hydra.Web.Http.Historical.read, Hydra.Web.Http.Observation.historical_ok_iff, Hydra.Web.Jobsets.NativeAttribution.historical_publication")
Suppose the trigger handler produces a durable 202 for a request with an explicit token. The response may go unread. A retry can supply the 202 after an uncertain first call. Match the historical GET to the same project, jobset and invocation. The 202 omits the epoch. The historical handler requires a canonical decimal ID and a nonblank epoch.

On the direct dynamic worker route with separate reserved publication disabled, assume the protected trigger page serves the same scope. A 200 payload encodes the checked detail and log capability. The original receipt supplies the epoch and selections even when the build array is empty. Filtering one observed realization inventory by the original attempt gives exactly the displayed length and positions. Identifying an entry with a committed intent still requires inventory reflection.

Each position showing both publication information and an output path traces to its terminal decision, grant receipt, decoded result and receiving observation of that result’s single artifact root. If the dispatch decodes to the exact descriptor used to encode it, the receipt also names the displayed derivation and output, and the path agrees with the selected output evidence.

The receiver verifies the captured addresses and then queries that root recursively. Suppose the final query describes the identities and direct references in one receiving view and that view accepts the artifacts at the verified addresses. Every reference reachable from the receipt’s artifact then resolves to an accepted artifact there. The deployment must bind the selector to that receiver and justify acceptance across the two commands. A matching root path alone can hide a missing dependency.

These observations can occur at different times. The proof constructs the Lean JSON value before encoding it as response bytes. Delivery, browser rendering, continued retention and a common capture across builds remain separate obligations.
:::

`JobsetGateway.lean` checks the historical route over loopback after an uncertain trigger and retry. The fixture supplies a retained build, a pending run without builds, a cancelled build and an unconfirmed build without an output path. Each returns 200 with its own JSON. A missing run returns 404. A service error or a mismatched jobset, epoch or run ID returns 500. The fixture also checks that identical trigger responses in different projects cannot justify serving one project’s record in the other.

:::theorem "native-opened-publication" (parent := "jobset-web-implementation") (uses := "jobset-trigger-http-session, jobset-history-http-body, jobset-gateway-endpoint, native-trigger-retained-read") (lean := "Hydra.Web.Jobsets.NativeAttribution.opened_routes, Hydra.Web.Jobsets.NativeAttribution.opened_publication")
Open one gateway with `openRemoteService`. Its trigger and historical reader use the same durable service, including when a separate controller handles reconciliation. Start the trigger handler in the state returned by opening. Suppose it produces a durable 202 for a decoded token. Run any successful intervening IO action and pass its final state to the historical GET callback. Match the decoded route to the project, jobset and returned invocation. A 200 response then carries the UTF-8 JSON bytes of a checked answer to that exact gateway command. The command and answer form a complete session exchange.

For a build advertising publication and a path, require the direct dynamic worker route, no separate reserved publication and a page serving the protected registration in the same scope. The original receipt supplies the requested epoch and selections. The receiving capture checks the root from the result at that build’s position in the attempt-filtered inventory. Identifying the key with a prior registration still requires inventory reflection and the same attempt, segmented name and output.

Another gateway can display the same run number and build rows under a different epoch. Those rows cannot answer the original request. Applying this result to the polling server requires matching its opening and callbacks to this sequence. Network delivery, browser rendering and retention after the check remain open.
:::

:::theorem "native-historical-reuse-policy" (parent := "jobset-web-implementation") (uses := "native-http-historical-publication, native-advertised-artifact, request-evidence-guard") (lean := "Hydra.Web.Jobsets.NativeAttribution.Reuse.policy, Hydra.Web.Jobsets.NativeAttribution.Reuse.necessary, Hydra.Web.Jobsets.NativeAttribution.Reuse.historical_proposal")
Take a historical build position with both publication information and an advertised output. Require the observed inventory to reflect a registration for the original attempt, job name and output. Assume the dynamic route’s encoded launch descriptors decode to the same offers.

For this receiving observation, a policy permitting reuse proposes success exactly for the registered request key, generation, selected intent and terminal receipt bytes, with neither freshness bound. The receipt identifies the worker grant. The receiving observation checks one artifact root with its path, NAR hash and size. Identical output bytes do not permit changing the reference. No choice of input observation time supplies a missing execution start.

This interpretation of a positive read leaves {bpref "request-policy-refinement"}[policy enforcement at commit] open. It supplies no owner authorization, failure classification, execution time or future retention guarantee. The {ref "check-native-publication-providers"}[paired browser check] exercises rejection at the historical read.
:::

:::theorem "native-browser-commit" (parent := "jobset-web-implementation") (uses := "native-browser-start, jobset-history-http-body, gateway-protected-history, native-history-inventory, native-worker-advertised-commit") (lean := "Hydra.Web.Jobsets.NativeAttribution.browser_commit")
Assume the ordinary POST continuation returns the durable registration reply for an explicit token and `force = false`. After a successful intervening action, the historical GET for the returned invocation may use a replacement gateway. If its registry page serves the protected registration, the HTTP 200 body encodes the original selections and the run checked against that registration’s epoch.

For each row with publication information and a path on the direct dynamic route, match its position in the attempt’s inventory. Supply a registration for that origin, a faithful inventory, the committed worker call, its receipt round trip and both projections of one completion history. The displayed path agrees with the worker’s answer. The receiving capture for that dispatch has the committed artifact as its sole root. A coherent receiver observation gives usability of its closure then.

The common completion history orders the decision and the terminal read. It does not place the worker call inside the intervening action. A successful build can lose its path when retention is unconfirmed. Neither delivery to the browser nor continued retention follows from the handler response.
:::

:::theorem "native-caller-commit" (parent := "jobset-web-implementation") (uses := "jobset-gateway-endpoint, jobset-gateway-reuse-replay, native-trigger-retained-read, native-worker-advertised-commit") (lean := "Hydra.Web.Jobsets.NativeAttribution.caller_commit")
On a direct dynamic gateway, assume the registry serves the protected history for the trigger’s exact scope. A registered trigger and a historical reply for its invocation then identify the original run receipt. At a build position advertising a publication and path, the reader uses the corresponding attempt-filtered inventory row. If that inventory reflects a registration history containing the same attempt, segmented name and output, the row carries the registered intent and key.

For a committed worker call on that key, the two completion projections and receipt round trip tie the gateway’s grant lookup, successful bytes and receiving capture to the worker’s exact dispatch. The artifact and path agree even when another job produces identical bytes. Request order, configured selection coverage and physical launch require separate correspondence.
:::

:::theorem "native-caller-replay" (parent := "jobset-web-implementation") (uses := "native-caller-commit, recovered-evidenced-session, worker-native-completion") (lean := "Hydra.Web.Jobsets.NativeAttribution.RetryProjection, Hydra.Web.Jobsets.NativeAttribution.recovered_completion, Hydra.Web.Jobsets.NativeAttribution.ReplayDisplay, Hydra.Web.Jobsets.NativeAttribution.advertised_replay, Hydra.Web.Jobsets.NativeAttribution.caller_replay, Hydra.Web.Jobsets.NativeAttribution.stale_replay")
Keep the registration and indexed build conditions of {bpref "native-caller-commit"}[the caller’s historical read]. Fix a protected completed session for the exact dispatch. Place the retry’s initial read and the gateway’s terminal read at or after that decision. Neither read has to precede the other.

A positive retry then returns `alreadyCommitted` using the stored receipt alone. The handler checks its encoding and the echoed evidence. The gateway’s advertised path, successful bytes, original grant lookup and captured root agree with that receipt. The argument requires no live worker observation or new launch. A retry that read pending before a concurrent commit falls outside this case.

*Counterexample.* If the decision authority accepts arbitrary bytes, a successor assignment can commit the previous assignment’s receipt. The original handle still gets `alreadyCommitted` from the terminal reader even though its guard would return `stale`. This example does not establish gateway publication. The winning assignment changed.
:::

:::definition "postgres-native-publication" (parent := "jobset-web-implementation") (uses := "native-retained-publication, postgres-routed-launch-authority") (lean := "Hydra.Completion.Postgres.Evidence.openPool, Hydra.Completion.Postgres.Evidence.PublicationAuthority, Hydra.Completion.Postgres.Evidence.PublicationAuthority.openPublication, Hydra.Completion.Postgres.Evidence.PublicationAuthority.readPublication, Hydra.Completion.Postgres.Evidence.PublicationAuthority.commitPublication, Hydra.Completion.Postgres.Evidence.Pool.store, Hydra.Controller.NativePublication.Postgres.openJournal")
The PostgreSQL adapter reserves a separate pool for decisions carrying exact success receipts and splits off a separate opaque `PublicationAuthority` capability at open time. Each operation checks the ledger identity and authority binding in the transaction. Routed calls also check the writer epoch. A fixed endpoint requires exclusive writable history. The publication journal consumes that `PublicationAuthority`, binds one destination policy and links a retained reference only to the exact successful grant.

Holders of only `Pool` or `ManagedPool` cannot obtain `PublicationAuthority` or bind, read or commit publications. The capability owns the SQL and rechecks the destination and original success with each read or commit. If either publication table is absent and the completion pool is intact, completion reads still work and opening the publication journal fails. Fresh pools provision those tables before accepting work. An older pool with both tables absent needs an explicit migration to publish.

This adapter requires a trusted claimant and checked receipt. A completion stored through the status-only mode carries no result receipt for publication.
:::

:::definition "postgres-evidenced-launch-authority" (parent := "jobset-web-implementation") (uses := "postgres-native-publication, postgres-managed-worker-launches") (lean := "Hydra.Completion.Postgres.Evidence.openManagedPool, Hydra.Completion.Postgres.Evidence.ManagedPool.pool, Hydra.Completion.Postgres.Evidence.ManagedPool.journal, Hydra.Completion.Postgres.Evidence.ManagedPool.readLaunchable")
Opening a managed pool supplies the launch journal and completion history alongside its separate publication authority. Claim checks use the current assignment in that history. Settlement requires an unused permission closed against later claims or a matching retained quiescence attestation. PostgreSQL checks the attestation's identity. The worker supplies evidence of actual termination.

Provision a fresh managed history. Reopening checks its mode, pool and quota and requires its launch and release guards. The {bpref "postgres-evidenced-detached-read"}[detached reader] verifies current eligibility against the original history.
:::

:::definition "web-fixed-postgres-evidence" (parent := "jobset-web-implementation") (uses := "postgres-evidenced-launch-authority, postgres-evidenced-detached-read, native-retained-publication") (lean := "Hydra.Web.Jobsets.NativeWorker.openEvidencePostgres, Hydra.Completion.Postgres.Evidence.ManagedPool.readActivation, Hydra.Web.Jobsets.PostgresCatalog.read")
The gateway binds one fixed worker route, evaluator policy, ledger identity and optional receiving destination. Activation and those bindings commit together. The worker can listen for health before activation. Its control requests require the retained scope and claimant zero. Catalog reads compare the original assignment and descriptor. Publication uses the exact stored success receipt and checks current retention independently.

Use one writable PostgreSQL history and preserve the worker's protected execution directory. Reopening rejects missing or changed policy. Keep live provider tables under the adapter's control.
:::

:::definition "web-routed-postgres-evidence" (parent := "jobset-web-implementation") (uses := "web-fixed-postgres-evidence, postgres-routed-launch-authority, postgres-native-publication") (lean := "Hydra.Web.Jobsets.NativeWorker.prepareEvidencePostgres, Hydra.Web.Jobsets.PostgresMode.Evidence.transaction, Hydra.Agent.RecoveryPostgres.Routing.observeEvidenceLaunch")
The gateway pins managed mode, lineage, capacity and route authority in the same transactions that use the selected writer. Promotion carries the existing activation and publication bindings. The detached executor distinguishes a pending route from a failed observation and checks current launch eligibility on the original history. The local admission record still governs entry and retirement.
:::

### Replacing a worker or moving its endpoint

:::theorem "native-web-retirement-authority" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, stale-attempt-after-replacement, guarded-completion-preserves-decisions") (lean := "Hydra.Web.Jobsets.NativeWorker.permitsRetirement, Hydra.Web.Jobsets.NativeWorker.retirement_has_no_later_first_commit")
Terminal state or a strictly later assignment permits requesting retirement of the recovered hold. In every finite extension of that authority the older assignment cannot commit a first decision. A successor can stay charged during the original quiescence check. Physical settlement still needs evidence.
:::

:::definition "movable-native-worker-endpoint" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, exact-worker-launch-descriptor") (lean := "Hydra.Web.Jobsets.NativeWorker.Config.movableBinding, Hydra.Web.Jobsets.SQLiteMode.bindMovableWorker, Hydra.Agent.ReservationScope.observeSQLite, Hydra.Agent.Grpc.RouteAuthority, Hydra.Agent.ReservationScope.permits_scoped_iff")
Movable SQLite routes bind logical worker, profiles, origin, store directory, pool, quota and claimant. Address selects only the next command route. Activation persists reservation scope. Legacy upgrades atomically compare prior policy including address and preserve grant and launch identities and bytes.

Workers require ledger scope and retained claimant before checking exact descriptor and dispatch. Clients check scope and command echoes. Lean proves scoped equality. Different ledgers with coincident grants may leave work pending. Transport authentication and fencing independently writable copies remain external.
:::

:::definition "web-routed-worker-realization" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, postgres-routed-launch-authority") (lean := "Hydra.Web.Jobsets.openRemoteService, Hydra.Web.Jobsets.NativeWorker.openWith, Hydra.Web.Jobsets.PostgresMode.bind, Hydra.Agent.RecoveryPostgres.Routing.openPool")
The PostgreSQL route covers triggers, realization registration, scoped completion and launch authority. Persisted mode binds scope and worker configuration. Gateway, supervisor and detached executor share route authority. The {ref "routed-realization-deployment"}[handoff fixture] promotes once with a live managed worker. Execution stays on that worker. {bpref "database-failover-refinement"}[History] and {bpref "postgres-worker-launch-refinement"}[launch and settlement refinement] remain open.
:::

:::theorem "realization-dispatch-binding" (parent := "jobset-web-implementation") (uses := "realization-registration-replay") (lean := "Hydra.Controller.PublicationDispatch.Description.encode_eq_retainedFormat, Hydra.Controller.PublicationDispatch.Description.matches_unique")
The original dispatch encoding uniquely determines derivation, evaluator store, report ordinal, segmented name, selected output and expected path.
:::

### Attributing a published result

:::theorem "publication-grant-attribution" (parent := "jobset-web-implementation") (uses := "realization-dispatch-binding, shared-evidenced-realization-lease, retained-publication-runner") (lean := "Hydra.Controller.PublicationDispatch.propose_refuses_mismatch")
Reserved publication refuses mismatched descriptions before transfer or preparation recovery. Fresh generation and dispatch come from one lease. Recovery reads the original grant receipt.
:::

:::definition "gateway-retained-publication" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, nix-retained-publication-composition, nix-verified-output-transfer, publication-grant-attribution") (lean := "Hydra.Web.Jobsets.ObservedRealization, Hydra.Web.Jobsets.Runtime.observeBundle, Hydra.Completion.SQLiteEvidence.openFresh, Hydra.Store.VerifiedTransfer.copyObserved, Hydra.Web.Jobsets.SQLiteMode.bind, Hydra.Web.Jobsets.Publication.openDestination, Hydra.Web.Jobsets.Publication.openGateway, Hydra.Web.Jobsets.Publication.Gateway.complete, Hydra.Web.Jobsets.Publication.Gateway.resume, Hydra.Web.Jobsets.Publication.Destination.propose, Hydra.Web.Jobsets.Publication.Destination.recover, Hydra.Web.Jobsets.Publication.Destination.read")
An unused SQLite registry can bind completion policy and colocated Nix destination. The first grant selects one derivation and output. The ordinary and shared SQLite publication gateways use operation zero for the initial grant. Before observing the root, both check the reference against the configured authority, completion key and operation. Before guarded success the gateway matches the accepted report, verifies identical worker and destination closures and registers retention.

Retry resumes existing preparation. Lost replies without preparation leave work pending. Restart shows the destination path only on fresh retained verification. Historical success persists. {ref "remote-evaluator-deployment"}[Deployment] must ensure coherent store observations, producing-attempt attribution and protected roots. The gateway discards the release authority when it opens the destination. Its publication operations never release roots.

Shared mode combines slot, single-use launch and evidenced decision under one authority. Durable preparation attests a returned call and permits resumption before success. Exact settlement requires completion evidence. Without preparation or terminal receipt recovery preserves the hold. External physical effects need separate evidence.
:::

# Recoverable dispatch runner

:::group "recoverable-dispatch-implementation"
Recoverable dispatch runner
:::

:::definition "prepared-reserved-grant" (parent := "recoverable-dispatch-implementation") (uses := "grant-proposal-journal-interface, reserved-grant-runtime-trace, read-only-grant-receipt") (lean := "Hydra.Controller.PreparedGrant.run, Hydra.Controller.PreparedGrant.Result, Hydra.Controller.PreparedGrant.recoverReceipt")
Prepare the exact call before submission. A settled preparation returns its receipt. Otherwise submit to the original authority and settle only returned comparisons. Preparation, submission and settlement expose separate uncertainties. Replacement reuses stored arguments.

Pending can mean never submitted. Keep permission valid through comparison or recheck at commit. Scheduling chooses each proposal and retry.

Read-only recovery checks the preparation and settles any exact receipt found at the original authority without new submission. Absence describes one snapshot. An outstanding call may still commit.
:::

:::definition "completion-execution-view" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-completion-store, unit-reserved-completion-store") (lean := "Hydra.Completion.RecoverableStore.execution, Hydra.Completion.ReservedStore.execution")
Both stores expose `Execution` for lookup and guarded resolution. Reserved lookup requires a current held pending assignment. Grant acquisition and settlement remain separate.
:::

:::definition "recoverable-generation-runner" (parent := "recoverable-dispatch-implementation") (uses := "completion-execution-view, current-dispatch-recovery") (lean := "Hydra.Controller.Recoverable.runClassified, Hydra.Controller.Recoverable.ClassifiedResult, Hydra.Controller.Recoverable.runWith, Hydra.Controller.Recoverable.runOne, Hydra.Controller.Recoverable.Result")
For one known generation the generic runner supplies the recorded claimant’s action with dispatch descriptor and assignment. `runClassified` lets policy propose an outcome or abstain. Missing evidence, abstention and work or policy I/O errors skip resolution.
Resolution checks original claimant and assignment. Even stale replies and uncertain I/O errors return the proposed outcome locally. Process loss requires durable command evidence. `runWith` uses Boolean success and returns the original stage result. `runOne` uses ordinary execution.
Policy establishes only checked conditions. Retries and concurrency can repeat effects. Capacity settlement and mutable destination fencing remain separate. Publication recovery needs persistent evidenced completion.
:::

:::definition "retained-publication-runner" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, completion-without-publication") (lean := "Hydra.Controller.RetainedPublication.Retention, Hydra.Controller.RetainedPublication.run, Hydra.Controller.RetainedPublication.read")
The runner prepares durable retention for the exact dispatch before proposing success. A persisted reference recovers the binding after reply loss. The {bpref "gateway-retained-publication"}[SQLite gateway] separates historical success from present retention. Reclamation requires policy covering completion authority and consumer holds.
:::

## Recovering notification acknowledgements

Use {bpref "notification-subscriber-recovery"}[one key per subscriber and event], complete inventory and independent receiver history.

:::definition "notification-reconciliation-runner" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract") (lean := "Hydra.Controller.Notifications.reconcile")
Hints order the authoritative inventory. The runner journals acknowledgements and exposes uncertainty for reconciliation. The {bpref "notification-backend-refinement"}[adapter proof] assumes protected journal histories and cooperative writers.

The legacy Perl notifier reads its PostgreSQL build and retry records. Ordinary gateways can project build decisions from SQLite or a fixed PostgreSQL registry to the separate inboxes below.

For build decisions, both journal adapters use the same version 1 JSON encoding for occurrence keys and receipts. The shared codec also defines the build decision scopes and ordered roster. The database adapters own transaction and journal identity checks. The compatibility fixture checks exact retained bytes, including labels outside the gateway’s emitted vocabulary.
:::

:::theorem "notification-lookup-codec" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract") (lean := "Hydra.Controller.Notifications.JournalJson.encode, Hydra.Controller.Notifications.JournalJson.decode, Hydra.Controller.Notifications.JournalJson.lookup, Hydra.Controller.Notifications.JournalJson.lookup_result")
Fix the destination, payload and receipt codecs. Suppose the SQLite and PostgreSQL lookup commands return the same raw answer. The shared parser returns the same typed observation or raises each adapter’s designated error. In either case it leaves the IO state after the command unchanged.

The parser distinguishes an absent key, a pending binding and a binding with a receipt. It checks any supplied receipt before the destination and payload. Each field must reproduce its original lowercase hexadecimal spelling when encoded again. The caller still checks that a receipt belongs to the occurrence. Database agreement, durable history and subsequent consumer effects require separate evidence.
:::

:::theorem "notification-journal-decoding" (parent := "recoverable-dispatch-implementation") (uses := "notification-lookup-codec") (lean := "Hydra.Controller.Notifications.JournalJson.Canonical, Hydra.Controller.Notifications.JournalJson.Canonical.injective, Hydra.Controller.Notifications.JournalJson.encodeScope_injective, Hydra.Controller.Notifications.JournalJson.Represents, Hydra.Controller.Notifications.JournalJson.Represents.unique, Hydra.Controller.Notifications.JournalJson.Represents.record, Hydra.Controller.Notifications.JournalJson.Represents.acknowledge, Hydra.Controller.Notifications.JournalJson.Represents.lookup, Hydra.Controller.Notifications.JournalJson.scopedEntries_scan, Hydra.Controller.Notifications.JournalJson.selected_inventory, Hydra.Controller.Notifications.JournalJson.PendingAnswer.of_table, Hydra.Controller.Notifications.JournalJson.Represents.pending_ordered, Hydra.Controller.Notifications.JournalJson.Represents.pending")
Assume each journal field round trips through its JSON codec and the encoded table represents the typed entries. Then the table determines a unique typed state. Comparing encoded bindings and receipts gives the same write decisions and preserves that representation.

Start with one table scan covering exactly the stored rows with unique scope and key pairs. Select the requested scope and filter for missing receipts. With faithful count and line framing, decoding preserves scan order and returns every pending occurrence once. A lookup distinguishes absence, a pending binding and a binding with its first receipt.
:::

:::definition "sqlite-notification-journal" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract, notification-reconciliation-runner, notification-lookup-codec") (lean := "Hydra.Controller.Notifications.SQLite.provision, Hydra.Controller.Notifications.SQLite.resume, Hydra.Controller.Notifications.SQLite.History.store, Hydra.Controller.Notifications.SQLite.History.publisher")
The SQLite adapter scopes an immutable binding and the first acknowledgement to a retained history. Provision the journal and its identity together and keep the identity for replacement. A complete pending read uses one transaction. Missing history causes refusal. Callers preserve codecs, routes and identities and exclude diverging copies or rollback.

The inbox fixture verifies separate subscriber receipts after interrupted writes and replacement. An exact receipt establishes inbox admission. A recipient's subsequent effect and retry progress require separate evidence.
:::

:::theorem "notification-sqlite-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-journal-decoding, sqlite-notification-journal") (lean := "Hydra.Controller.Notifications.SQLite.resume_pinned, Hydra.Controller.Notifications.SQLite.commit_scope, Hydra.Controller.Notifications.SQLite.effect_record, Hydra.Controller.Notifications.SQLite.effect_acknowledge, Hydra.Controller.Notifications.SQLite.Lookup.result, Hydra.Controller.Notifications.SQLite.Pending.inventory, Hydra.Controller.Notifications.SQLite.Record.result, Hydra.Controller.Notifications.SQLite.Record.effect, Hydra.Controller.Notifications.SQLite.Record.committed, Hydra.Controller.Notifications.SQLite.Acknowledge.result, Hydra.Controller.Notifications.SQLite.Acknowledge.effect, Hydra.Controller.Notifications.SQLite.Acknowledge.committed, Hydra.Controller.Notifications.SQLite.LostRecord.result, Hydra.Controller.Notifications.SQLite.LostRecord.effect, Hydra.Controller.Notifications.SQLite.LostRecord.committed, Hydra.Controller.Notifications.SQLite.LostAcknowledge.result, Hydra.Controller.Notifications.SQLite.LostAcknowledge.effect, Hydra.Controller.Notifications.SQLite.LostAcknowledge.committed")
SQLite rechecks the pinned lineage on each command. Supply one read transaction for the count and rows, the actual command responses and the committed table for each write. Under SQLite’s immediate write transaction, the affected row count and the subsequent read distinguish recording, replay, conflict and a missing key. The change stays in the requested scope. A commit can preserve the binding or receipt even when the client reports an error.
:::

:::definition "postgres-notification-journal" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract, notification-reconciliation-runner, notification-lookup-codec") (lean := "Hydra.Controller.Notifications.Postgres.provision, Hydra.Controller.Notifications.Postgres.resume, Hydra.Controller.Notifications.Postgres.History.store, Hydra.Controller.Notifications.Postgres.History.publisher")
The PostgreSQL adapter keeps an immutable binding and first acknowledgement for each occurrence. It checks an externally provisioned journal identity at each transaction. The scope and occurrence identifier must fit the PostgreSQL index entry. Protect the history and fence stale copies independently of the identity check. The {ref "check-notification-providers"}[paired journal fixture] exchanges sender and inbox adapters and recovers both histories after PostgreSQL restarts.
:::

:::theorem "notification-postgres-transactions" (parent := "recoverable-dispatch-implementation") (uses := "notification-journal-decoding, postgres-notification-journal") (lean := "Hydra.Controller.Notifications.Postgres.resume_pinned, Hydra.Controller.Notifications.Postgres.Locked.stable, Hydra.Controller.Notifications.Postgres.Mutation.refines, Hydra.Controller.Notifications.Postgres.Committed.effect, Hydra.Controller.Notifications.Postgres.Committed.scoped, Hydra.Controller.Notifications.Postgres.Lookup.result, Hydra.Controller.Notifications.Postgres.Pending.inventory, Hydra.Controller.Notifications.Postgres.Record.result, Hydra.Controller.Notifications.Postgres.Record.effect, Hydra.Controller.Notifications.Postgres.Record.committed, Hydra.Controller.Notifications.Postgres.Acknowledge.result, Hydra.Controller.Notifications.Postgres.Acknowledge.effect, Hydra.Controller.Notifications.Postgres.Acknowledge.committed, Hydra.Controller.Notifications.Postgres.LostRecord.result, Hydra.Controller.Notifications.Postgres.LostRecord.effect, Hydra.Controller.Notifications.Postgres.LostRecord.committed, Hydra.Controller.Notifications.Postgres.LostAcknowledge.result, Hydra.Controller.Notifications.Postgres.LostAcknowledge.effect, Hydra.Controller.Notifications.Postgres.LostAcknowledge.committed, Hydra.Controller.Notifications.Postgres.LostAcknowledge.retry, Hydra.Controller.Notifications.Postgres.record_aborted, Hydra.Controller.Notifications.Postgres.acknowledge_aborted, Hydra.Controller.Notifications.Postgres.stale_snapshot")
PostgreSQL checks the pinned writer in each transaction. Supply the single inventory statement’s snapshot and the actual command responses. For writes, cooperating peers take the same transaction lock for a key. A fresh statement snapshot after locking makes the returned row or fallback read agree with the scoped change at commit. Other keys can change concurrently. A pre-lock snapshot can miss the winner of a conflicting insert and yield `unknown` where retry should report `replayed`.

An aborted write and a committed write with a lost reply can both raise an error. The commit determines which state survives.
:::

:::definition "build-decision-notification-projection" (parent := "recoverable-dispatch-implementation") (uses := "sqlite-notification-journal, postgres-notification-journal, notification-subscriber-recovery, notification-projection-cut, registration-wake-bound") (lean := "Hydra.Controller.Notifications.BuildDecisions.receiver, Hydra.Controller.Notifications.SQLite.BuildDecisions.bindSource, Hydra.Controller.Notifications.SQLite.BuildDecisions.Route.opened, Hydra.Web.Jobsets.BuildNotifications.Source.project, Hydra.Web.Jobsets.BuildNotifications.decodeRegistration, Hydra.Web.Jobsets.BuildNotifications.Decision.toV1, Hydra.Web.Jobsets.BuildNotifications.Config.wakeOnChange, Hydra.Web.Jobsets.BuildNotifications.withPolling, Hydra.Web.Jobsets.BuildNotifications.Config.withPolling")
The gateway projects terminal assigned build decisions from retained registrations. Each scan takes an upper request bound, then visits indexed pages from the beginning. An earlier pending request can finish after a later request and appear on the next pass.

The scan takes the selected intent and request key together from one page in the pinned publisher history. Only a terminal observation triggers a lookup of the original invocation. The gateway decodes the jobset scope first. For a configured scope it then decodes the retained launch and checks the attempt and the selected job and output together. The projection keeps the completion outcome typed until publication. The gateway emits `build-decision` events with `success`, `failure` or `cancelled` payload labels.

Opening the SQLite receiver resumes the pinned inbox and binds the supplied publisher history to the configured subscriber name and generation. The receiver checks publisher history and subscriber identity on delivery and verification. The source registry pins the ordered roster, journal providers and identities. The sender and inboxes use typed journal operations after reopening their pinned histories. Replaying admission leaves the original receipt unchanged. Preserve the registry and journals, and fence copies and rollback.

Each SQLite projection read checks publisher history in the same database transaction as its query. `BuildNotifications.py` substitutes a different history for one completion query and verifies that neither inbox accepts the foreign decision. Returning to the original source recovers the legitimate decision. These separate reads require immutable registrations and terminal decisions. Copies that retain the publisher identity require deployment fencing.

The fixture switches from periodic polling to file hints on the same sender. After inbox admission the sender write fails. A replacement encounters the unavailable inbox and retries when the file returns, without a new decision. The exact sender receipt survives subsequent restarts in both modes. The subscriber admits the decision once.

The fixture also interrupts one subscriber’s sender insert. The other subscriber finishes, leaving an empty pending inventory. After replacement a new projection pass recovers the missing subscriber from the retained decision. Each inbox admits the decision once.
:::

:::theorem "build-decision-handoff" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-notification-projection, authority-handoff-history, guarded-completion-preserves-decisions") (lean := "Hydra.Web.Jobsets.BuildNotifications.Source.project_after_handoff, Hydra.Web.Jobsets.BuildNotifications.Decision.toV1_eq, Hydra.Web.Jobsets.BuildNotifications.Source.copied_assignment")
Fix the publisher identity, selected intent, request key and scope filter. Suppose the first projection returns a typed decision. Both invocation lookups must return the same retained registration view, including the scope, attempt and delayed selection result. Interpret the completion reads at authorized snapshots in one handoff history, protecting the earlier read. Each entry through the later snapshot must project to zero or more guarded completion steps. Then the second projection returns the same decision. Its version 1 event and payload agree in every field.

Copies of one pending assignment can commit opposite decisions and authorize their own reads at the same epoch. No single handoff history connects those protected observations. Establishing the adapter premises requires identifying that history, the selected page entry and the original registration. Progress depends on future scans and delivery opportunities.
:::

The `BuildNotificationJournals` fixture independently projects the two terminal outcomes through in-memory sources with the same publisher identity and registration. It observes the same event with failure and success payloads. The same-epoch authority steps belong to the model above. The fixture also checks that unfinished requests skip the registration lookup and that an invalid launch fails only after its scope passes the filter.

:::definition "postgres-build-decision-source" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-notification-projection") (lean := "Hydra.Controller.Notifications.Postgres.Publisher.provision, Hydra.Controller.Notifications.Postgres.Publisher.resume, Hydra.Web.Jobsets.RemoteConfig.provisionNotificationSource, Hydra.Web.Jobsets.BuildNotifications.Config.postgres, Hydra.Web.Jobsets.BuildNotifications.postgresSource, Hydra.Web.Jobsets.BuildNotifications.PostgresAccess.withPolling")
A fixed PostgreSQL registry binds one publisher identity to the ordered journal roster. The configured gateway locks and checks that row in each source transaction, starting before registry bootstrap. This covers trigger and intent registration, assignment and completion writes. Checking only the projection would let a redirected writer resolve a matching assignment in another history.

Projection also checks the ordinary completion and evaluator policies. It follows the selected intent to its original invocation and reads the exact request generation. Separate reads depend on immutable registrations and terminal decisions in a protected history.

In `BuildNotificationSource.lean`, two publishers have the same first request and assignment. A redirected write fails with both still pending. After an immediate PostgreSQL restart, substituting the other publisher only for a completion read fails too. The second page supplies a cancellation despite a newer trigger. The original pending request later supplies a failure and both decisions reach the inbox. The {bpref "notification-backend-refinement"}[adapter proof] depends on preserving the actual commit history across restart.
:::

:::theorem "build-decision-acknowledgement" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-notification-projection, notification-inbox-replay, notification-sweep-runtime") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.opened, Hydra.Controller.Notifications.BuildDecisions.acknowledgement_iff, Hydra.Controller.Notifications.BuildDecisions.acknowledged")
Opening the receiver resumes the configured inbox by its pinned identity. The receiver uses the supplied publisher history, subscriber name and generation, and the `build-decisions-v1` inbox scope.

For any hints, a returned sweep’s `acknowledgement` result identifies an inventoried occurrence with matching publisher, subscriber and destination. The sender saw its exact binding pending. The inbox recorded or replayed the occurrence and then confirmed its binding by lookup. Only then did the sender receive that occurrence as a proposed receipt. The sender can still refuse it. A separate `alreadyAcknowledged` result can come from the sender’s lookup alone.

`NotificationInbox.lean` deliberately removes an admission before the confirming read. The sender stays pending and a replacement recovers the decision. Preserving both histories, justifying each database operation and establishing effects after admission remain adapter obligations.
:::

:::theorem "build-decision-replacement" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-acknowledgement, notification-replacement-sweep, notification-replay-remaining") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.sweep, Hydra.Web.Jobsets.BuildNotifications.Subscription.Pass, Hydra.Web.Jobsets.BuildNotifications.Subscription.sweep_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.Pass.after_acknowledgement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Pass.attempted, Hydra.Web.Jobsets.BuildNotifications.Subscription.Pass.retry_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.Pass.after_cut")
A returned gateway pass reopens the pinned sender and inbox, selects the subscriber’s outbox and reconciles without hints. Individual results may be errors. A recorded or replayed sender acknowledgement identifies the exact occurrence submitted after admission and verification. Assume the write agrees with the sender model and a replacement reads a complete inventory with unique keys from a continuation of that history. The receipt survives, an exact submission would replay, and the next pass skips that key.

If only submissions of exact sender receipts change the first inventory’s state, the replacement attempts each originally pending occurrence exactly when it was absent from those commits. Both passes need complete inventories with unique keys. They may use different clients. A changed lookup can stop an attempt before recipient contact.

The {ref "check-notification-providers"}[journal fixture] produces the same error before one sender write and after another commits. Reopening the journals distinguishes the two. A separate effect that runs on both admission and replay repeats, even though the inbox retains a single binding.
:::

:::theorem "build-decision-sweep-boundary" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-replacement, notification-sweep-runtime") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.sweep_error_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.sweep_empty_iff")
A gateway sweep returns an empty list exactly when it reopens the sender and the subscriber’s inbox with their respective pins, then reads an empty inventory in the outbox scope for this publisher history and subscriber generation. Even with an empty outbox, an unavailable inbox can prevent the sweep. An empty sweep needs no lookup of inbox contents and supplies no {bpref "build-decision-retention"}[retention evidence].

An IO error for the whole sweep comes from one of those two opens or the inventory read. The opens propagate the original error. The inventory branch converts it to a user error containing its text. Either open can report the same error, so the diagnostic alone cannot identify the failed journal. Once inventory succeeds, an error on an individual row stays paired with that row’s key in the returned list.
:::

:::theorem "build-decision-service" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-replacement") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.returned, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.Verified, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.Contact, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.Responsive, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.Corresponds, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.Settled, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.answered, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.progress, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.recurring, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.joint, Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.alternating")
Fix one pending build decision addressed to its subscriber. Count returned gateway sweeps with complete sender inventories and unique keys. Sender clients may change. Each inventory must continue the same protected history. Every receipt stored there for this binding must equal the occurrence, including receipts supplied by competing writers. A returned acknowledgement must agree with a sender update between successive inventories.

A joint opportunity requires both conditions in one sweep. For every attempt with a matching returned result, the sender recheck finds the pending row, the inbox admits or replays it, and the confirming read finds its binding. At every IO state reached by such verification the sender answers the acknowledgement. These conditions quantify over all matching calls. While the row is pending, the inventory supplies an actual attempt. The sender records the receipt or replays a concurrent write. The next sweep retains the receipt and skips the key.

If joint opportunities recur, every pending cut eventually reaches permanent settlement. An earlier write with a lost reply can also settle the row. Once settled, the key needs no further contact. The proof assumes no hints. It leaves scheduling, journal continuity and downstream effects to separate obligations.

One checked example records the receipt and reopens to an empty sweep. Another reopens both journals forever. When the inbox verifies a replay, the sender write fails. When the sender would record the receipt, the inbox call fails first. Both opportunities recur separately and every sweep leaves the same row pending.

The {ref "check-notification-providers"}[journal fixture] checks a finite alternation and an interleaved replacement with all four SQLite and PostgreSQL sender and inbox pairings. A competing exact write yields a replay. A competing first receipt for a different occurrence yields a conflict and still removes the key from pending work. An empty sweep alone cannot establish settlement.
:::

:::theorem "build-decision-sender-continuity" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-service") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.recorded_settles")
Once a gateway sweep reports a newly recorded sender acknowledgement, a later sweep must skip that key and retain the exact receipt if the reported write belongs to the sender history leading to the later inventory. Both visits require complete inventories with unique keys. This conclusion needs no further opportunity to contact the inbox.

The {ref "check-notification-providers"}[journal fixture] deliberately violates this assumption. Copy a closed SQLite sender file while a build decision is pending. The registry rejects a fresh sender identity but accepts both copies under the original identity at different paths. Each copy reports a new sender acknowledgement. The shared inbox reports one admission and one replay and keeps its separate processing receipt. Both sender files end with the same receipt and empty pending inventories.

The second write rules out a single continuing sender history. Deployment must exclude stale copies even when identity checks pass. The inbox observation establishes no count of consumer effects.
:::

:::theorem "build-decision-writers" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-service, build-decision-acknowledgement, build-decision-retention") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.exact_receipt, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.sweep, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.Step, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.Canonical, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.empty, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.preserved, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.recurring, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.wrong_first, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.replacement")
A scan can record a binding. Delivery through the gateway can acknowledge it after the guarded receiver verifies the receipt. Every positive verification requires the entire occurrence, including the destination and payload. Forcing each sender acknowledgement to use that occurrence as its receipt leaves the gateway sweep unchanged as an IO action, including error results. An error alone does not tell us whether the sender committed.

Consider a history of publications and submissions with a successful verification witness. These steps describe possible sender changes. They do not reconstruct a callback trace. For a fixed occurrence, start with an empty sender or one where any stored receipt for its binding already matches it. Every finite interleaving preserves that property.

Starting at a pending observation suffices for the {bpref "build-decision-service"}[service law]. Require successive inventories to follow such steps within one protected history. The receipt condition follows for this occurrence even if other keys have bad receipts. We still require complete inventories, agreement between sender replies and writes, and recurring opportunities. Deployment must preserve the history across replacement and restrict all writers to those operations.

A replacement sweep can distinguish two outcomes even after a lost sender reply. Start with a pending occurrence and follow any finite sequence of these writer steps to a complete inventory with unique keys. If the key appears in the results, the sweep attempted the occurrence. A {bpref "build-decision-retention"}[retention check] whose sender lookup agrees at that key with the inventory returns false. The attempt itself can change the sender, so a check after the sweep can already return true.

If the sweep skips the key, the sender holds the exact receipt and submitting it again at that cut would replay. The retention check returns true when the destination matches the subscriber and the two reads follow their respective histories. The sender lookup may observe any continuation of that inventory. The inbox lookup must observe a continuation of a matching admission. This conclusion requires no consumer processing receipt.

The generic journal accepts caller-supplied evidence. If another writer stores a different receipt first, all subsequent journal updates retain it. Exact retries conflict and the occurrence remains absent from pending work. The {ref "check-notification-providers"}[journal fixture] exercises this excluded writer with both providers.
:::

:::theorem "build-decision-admission-retry" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-replacement, notification-inbox-replay, build-decision-acknowledgement") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.crossed, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.interrupted, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.replay_admission")
A destination that disagrees with the subscriber key declines delivery before any inbox write. For the first row of a gateway sweep, require a matching route and a sender lookup that still reports the binding pending. If the inbox submission fails, the sweep reports that error for the row. The error alone leaves the admission uncertain.

Suppose the recipient retained the admission and its own processing receipt. On a later pass with the same row first and still pending, require the inbox write and confirming read to follow that history through intervening journal updates. The write replays and the read returns the original processing receipt. If the sender answers the submission of the occurrence itself, the sweep reports that answer, including any refusal.

The {ref "check-notification-providers"}[journal fixture] cuts one reply after admission and another before the write. After restart, all four SQLite and PostgreSQL sender and inbox combinations replay the first admission, record the second and preserve a previously settled occurrence. The recipient's processing receipt differs from the sender's evidence. No part of this check guarantees exactly-once consumer effects.
:::

:::theorem "build-decision-inbox-conflict" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-admission-retry, build-decision-handoff") (lean := "Hydra.Controller.Notifications.Inbox.no_receipt_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.conflicting_admission")
An inbox can keep answering and still block a delivery. Suppose the sender lookup finds the exact pending row and the inbox answers the deposit according to the journal model. With the inbox receiver, the attempt returns `noReceipt` exactly when that key already holds a different binding. The attempt ends at the deposit, before verification or sender acknowledgement. A route rejection can give the same answer without reaching the inbox.

For the first pending row of a returned gateway sweep, require the matching publisher, subscriber and destination. If a different binding already occupies that inbox slot, every retry meeting these premises in the same inbox history gets a conflict. Even processing the old admission cannot free the slot. Another writer can still change the sender.

The {ref "check-notification-providers"}[journal fixture] gives one event a failure in the inbox and a success in the sender, violating the common source history premise. The conflict persists after replacement even with the desired row stored as downstream evidence. A later row in the same sweep loses its admission reply and recovers by replay. Another subscriber generation admits the same event independently. All four SQLite and PostgreSQL pairings preserve the original bindings.
:::

:::theorem "build-decision-retention" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-acknowledgement") (lean := "Hydra.Controller.Notifications.BuildDecisions.retained, Hydra.Controller.Notifications.BuildDecisions.retained_iff")
After a decision leaves the pending inventory, a caller can still check one occurrence. With the guarded receiver, the check returns true exactly when the sender reports the matching binding with that occurrence as its receipt, the publisher, subscriber and destination match the route, and the subsequent inbox lookup reports the matching binding. The recipient may have its own processing receipt. These two reads establish neither an atomic snapshot nor continuity between replacements.

The {ref "check-notification-inbox"}[SQLite fixture] deliberately restores an older inbox snapshot with the same identity after acknowledgement. With absent or repeated hints, the sender keeps its receipt and each sweep returns no attempts. The check succeeds before rollback, fails on the older snapshot and succeeds again after restoration. Deployment must still exclude rollback.
:::

:::theorem "build-decision-recheck" (parent := "recoverable-dispatch-implementation") (uses := "build-decision-service, build-decision-retention") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Visit.recorded_receipt, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.recheck, Hydra.Web.Jobsets.BuildNotifications.Subscription.Writer.settled_before_lookup")
Two workers can inventory the same pending occurrence. Suppose one reports a new sender acknowledgement. At any position in the other's inventory, take the actual attempts through the preceding rows. If the next sender lookup observes a continuation of the reported write in the same history, it finds the exact receipt. The sweep preserves the earlier results, returns `alreadyAcknowledged` for this occurrence and starts the remaining attempts in the IO state returned by the lookup. The worker needs no new inbox contact or sender submission for this row.

The early answer requires only a matching binding with some receipt. In the {ref "check-notification-providers"}[journal fixture], the test runs a competing sweep inside the sender lookup before reading that row. A different row has a genuine admission but the sender stores the winner's receipt for it. Both early answers agree. Only the winner passes the retention check. In all four SQLite and PostgreSQL pairings an earlier lookup error remains visible and the worker contacts the inbox and submits a receipt only for the last row. A race after verification can instead return a replay.
:::

:::theorem "notification-retry-observations" (parent := "recoverable-dispatch-implementation") (uses := "notification-inventory-reconciliation, notification-inbox-replay") (lean := "Hydra.Controller.Notifications.replay_tests_iff, Hydra.Controller.Notifications.same_journal_different_retry")
For a fixed occurrence identity, two model states have the same entry exactly when they agree on two families of yes-or-no questions. Would recording this destination and payload replay? Would acknowledging that binding with this receipt replay? Quantify over every binding and receipt, starting each proposal independently from the compared state. No lookup or resulting state is part of the test.

Equal occurrence and acknowledgement sets can hide different first receipts. The {ref "check-notification-inbox"}[SQLite fixture] loses the admission reply, then compares two inboxes through the generic receiver interface. Both have empty pending inventories at the consumer and confirm the same admission to the publisher. Retrying the consumer’s first receipt replays in the original and conflicts in the substitute, with either absent or repeated hints. The fixture explicitly selects a different history. Resuming the original pinned identity would reject that substitution.
:::

:::theorem "notification-hint-journal-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-reconciliation-runner, independent-notification-orders") (lean := "Hydra.Controller.Notifications.verified_batch_eq_iff, Hydra.Controller.Notifications.verified_batch_perm, Hydra.Controller.Notifications.hint_order_preserves_journal, Hydra.Controller.Notifications.conflicting_receipts_are_order_sensitive")
Compare two batches starting from the same state. Each fixes its own optional receipt for every occurrence. The final entries agree exactly when each initially pending occurrence gets the same offer in both batches. Omitting that occurrence counts as offering no receipt. Even with repeated keys, only the matching binding can acquire a receipt.

This criterion compares final entries. Repeating a successful acknowledgement can change the reply from `recorded` to `replayed`. The inventory contract still requires one row per pending key. With unique keys and fixed evidence, missing, duplicate or stale hints preserve the final entries.

Three orders with two supplied receipts and one missing receipt agree. A receiver generating receipts by global contact order breaks the premise and changes the journal. Backend effects and failures need separate correspondence.
:::

:::theorem "notification-replay-remaining" (parent := "recoverable-dispatch-implementation") (uses := "notification-hint-journal-refinement, delivery-record-refinement") (lean := "Hydra.Controller.Notifications.pending_after_receipts, Hydra.Controller.Notifications.replay_remaining")
Fix one verified receipt per occurrence. Start with the complete pending inventory, with each key listed once. An interruption may leave any subset of these receipts committed at the sender. Count each commit once, including commits whose replies were lost. Assume no other sender writes.

A fresh inventory now contains exactly the remaining occurrences. Apply their receipts once each in any hint order. The sender has no pending occurrences and retains exactly the bindings and receipts of the uninterrupted batch. The model requires the actual committed subset. Per-occurrence error reports alone cannot identify it, as the {ref "check-notification-inbox"}[SQLite fixture] illustrates.
:::

:::theorem "notification-backend-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-replacement-sweep, notification-inbox-replay, notification-subscriber-recovery, notification-projection-cut, build-decision-handoff, build-decision-acknowledgement, build-decision-retention, build-decision-inbox-conflict, notification-retry-observations, notification-publisher-identity, notification-hint-journal-refinement, notification-sweep-observation, notification-replay-remaining, notification-sqlite-refinement, notification-postgres-transactions, build-decision-sweep-boundary, replay-unacknowledged-delivery") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Format, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Configured, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Resumed, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.reopened, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Tables, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Models, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Incoming, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Commit, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.project, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Snapshot, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Round, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.configured, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Round.visit, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.retry, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Lost, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.lost, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Opportunity, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.available, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.recurring")
For a configured build-decision subscription, choose SQLite or PostgreSQL independently for the sender and inbox. Each returned gateway sweep reopens both pinned handles. Its scoped SQL inventory determines the pending attempts. Failure to reopen either journal or to read the inventory fails the sweep. A successful empty inventory returns no results. An attempt error appears under its occurrence key.

Order the actual committed writes in both protected histories, including commits with lost replies. Each sender submission must follow verification against the continuing inbox. A finite sequence of these writes preserves a pending binding or leaves its first exact acknowledgement and a matching admission. A replacement attempts the pending row and skips the acknowledged one. Retrying a committed fresh inbox deposit replays even after downstream processing. Suppose the sender reply is lost after a fresh deposit, verification and committed acknowledgement with no intervening writes. The sweep reports a row error and every subsequent complete sweep skips that row.

For a correctly routed row that stays pending, require recurring eligible visits where the journals respond together at the row’s actual position. A peer receipt at recheck suffices. Otherwise the inbox must accept or replay the deposit and allow verification, and the sender must answer the submission. Eventually the receipt and admission persist and the row disappears from all further results.

The deployment must supply the SQL semantics and framing above, canonical codecs, durable commit order and authorized writers. A copied journal can pass the pin check after diverging. Fencing, continued service during an outage and deduplication of external processing remain separate concerns.
:::

## Approved build registration over gRPC
%%%
tag := "build-ingress-implementation"
%%%

:::group "build-ingress-adapter"
Native build ingress
:::

The SQLite service checks the protected queue scope and approval list. It implements the {ref "build-ingress-protocol"}[Submit and Observe protocol] behind a gRPC listener. Placement, admission, execution and publication each require their own authority.

:::theorem "build-ingress-native-invocation" (parent := "build-ingress-adapter") (uses := "build-ingress-invocation") (lean := "Hydra.Controller.BuildIngress.Session.observe_answered, Hydra.Controller.BuildIngress.Native.submit_received")
A successful Observe invocation on the configured SQLite service gives a projected answer. Its registered reply agrees with any expected key. Absence and key mismatch remain distinct.

The native Submit checker validates the entire echoed request and all four result alternatives, including the two-part registration key. With successful unary status and the response paired to the exact Submit invocation, the checker returns that invocation’s result.
:::

:::theorem "build-ingress-local-representation" (parent := "build-ingress-adapter") (uses := "build-ingress-invocation, local-build-ingress-replay") (lean := "Hydra.Controller.BuildIngress.Session.LocalBuild, Hydra.Controller.BuildIngress.Session.registered_local, Hydra.Controller.BuildIngress.Native.Observe.roundtrip, Hydra.Controller.BuildIngress.Native.Observe.received, Hydra.Controller.BuildIngress.Native.Observe.destination_erased, Hydra.Controller.BuildIngress.Native.Observe.expectationQuery, Hydra.Controller.BuildIngress.Native.Observe.CheckedExpectation, Hydra.Controller.BuildIngress.Native.Observe.acceptExpectation, Hydra.Controller.BuildIngress.Native.Observe.acceptExpectation_iff")
A registered observation from the SQLite ingress returns a build without a destination and with a canonical hex encoding of a 32-byte manifest digest. These are the representation premises of the native Observe decoder. The served handler and checker agree on registered, absent and key-mismatch answers for a paired successful unary reply within a bound below 2⁶⁴ bytes. A destination alone can distinguish two builds with the same encoded reply.

For a saved local build with an expected path, the native reader checks OK status and decodes the bounded reply for the exact scoped query. It returns the saved expected path with the observed grant when the returned build and registration key agree and the decision reports success. Either grant charge state is possible. The reply establishes neither the worker’s realized path nor current availability at the receiving store.
:::

:::theorem "build-ingress-served" (parent := "build-ingress-adapter") (uses := "build-ingress-invocation, build-ingress-local-representation") (lean := "Hydra.Controller.BuildIngress.Native.streamHandler, Hydra.Controller.BuildIngress.Native.requestHeaders, Hydra.Controller.BuildIngress.Native.Framed, Hydra.Controller.BuildIngress.Native.successResponse, Hydra.Controller.BuildIngress.Native.submit_served, Hydra.Controller.BuildIngress.Native.observe_served, Hydra.Controller.BuildIngress.Native.submit_served_iff, Hydra.Controller.BuildIngress.Native.observe_served_iff")
What does the listener return for a particular service call? Take a completed request with the six loopback POST headers in `requestHeaders`, no response compression offer and no response headers sent yet. Assume one uncompressed frame with a matching length, a payload of at most 64 KiB, successful deframing and a parsed request. Given the scoped service invocation, the actual stream callback returns HTTP 200, the identity-framed Submit receipt or encoded Observe result, and OK trailers. Observe requires the local representation above.

Conversely, assume the same headers and frame, including the deframer’s exact singleton result. For either method, the complete successful callback result holds iff the installed handler returns that payload and OK status on the decoded input, from the dispatch state to the callback’s final state. This direction recovers the handler invocation without assuming the request parsed. A Submit refusal can have OK status. Recovering a typed Observe answer still needs the representation conditions.

A byte-identical query can return absence before registration and a pending build afterwards. Both replies echo the query. The callback result fixes what the server returned for one invocation. It cannot tell the caller which attempt supplied a received reply.
:::

:::theorem "build-ingress-default-gzip" (parent := "build-ingress-adapter") (uses := "build-ingress-served, build-ingress-local-representation, build-ingress-native-invocation") (lean := "Hydra.Controller.BuildIngress.Native.default_start, Hydra.Controller.BuildIngress.Native.submit_default, Hydra.Controller.BuildIngress.Native.observe_default, Hydra.Transport.Grpc.Gzip.encoded, Hydra.Transport.Grpc.Gzip.decoded, Hydra.Transport.Grpc.Gzip.received")
Hydra’s `startUnary` sends an uncompressed h2c request and advertises identity and gzip. The pinned listener chooses gzip. A peer may send an uncompressed reply with no encoding header. Hydra rejects an explicit deflate or Snappy header even on an uncompressed frame. Keep the same framing, parsing and scoped invocation assumptions. Suppose the compressor produces fewer than 2³² bytes and the caller’s bounded decompressor restores the original payload.

For the listener’s exact headers, body and trailers delivered without a reset, Hydra’s `unaryResult` reads one message with OK status. The Submit checker recovers the invoked result. The Observe checker recovers the encoded local observation when its payload fits the caller’s limit below 2⁶⁴ bytes. The server and caller have separate IO states. These steps assume the codec round trip and response pairing. They establish neither delivery nor durable registration.
:::

:::theorem "build-ingress-binding" (parent := "build-ingress-adapter") (uses := "build-ingress-native-invocation, build-ingress-local-representation") (lean := "Hydra.Controller.BuildIngress.Session.SubmittedBy, Hydra.Controller.BuildIngress.Session.ObservedBy, Hydra.Controller.BuildIngress.Session.submit_origin, Hydra.Controller.BuildIngress.Session.observe_origin, Hydra.Controller.BuildIngress.Native.submit_binding, Hydra.Controller.BuildIngress.Native.observe_binding")
Pair an accepted registration reply with its invocation on the configured SQLite service. Which build and placement evidence explains it?

* An initial lookup can replay an exact build. Its saved target need no longer appear in the current approval list.
* After a miss, the requested build must match a configured target. A successful `ensure` may allocate a key or return a prior registration.
* After a conflict, only a second lookup of the same build can return a registered receipt. The winning placement evidence can differ from the attempted evidence.
* A registered Observe starts with the checked lookup and agrees with any expected key. The decision and grant come from a later read.

The evidence bytes are witnesses from these operations. The receipt alone does not supply the saved placements.
:::

:::theorem "build-ingress-refusals" (parent := "build-ingress-adapter") (uses := "build-ingress-native-invocation, build-ingress-binding, unary-reply-session") (lean := "Hydra.Controller.BuildIngress.Session.RefusedBy, Hydra.Controller.BuildIngress.Session.refusal_iff, Hydra.Controller.BuildIngress.Native.submit_refusal")
Pair a decoded unary response with the exact Submit invocation on the configured SQLite service. If the receipt checker accepts a refusal, the payload echoes the input and the handler took one of three paths. At the service boundary these paths also suffice for the corresponding answer.

* `rejected` means the first lookup missed and no approved target matched the build.
* `exhausted` means the first lookup missed, a target matched and the allocator returned exhaustion for its evidence.
* `conflict` requires a different saved build. The first lookup found it, or a miss led to an approved allocation attempt that conflicted and a second lookup found it.

The loopback test repeats two rejected requests after another build binds their token. With approvals removed both now conflict. A fresh token is rejected, remains absent and later registers when approval returns. The test compares the allocator and every registration row across refusals. A rejection describes that invocation only. Neither the echo nor these separate reads establish continuous custody of the history.
:::

:::theorem "build-ingress-confirmation" (parent := "build-ingress-adapter") (uses := "build-ingress-binding, ordered-runtime-inventory") (lean := "Hydra.Controller.BuildIngress.Session.directIntent, Hydra.Controller.BuildIngress.Session.direct_origin, Hydra.Controller.BuildIngress.Session.Confirmation, Hydra.Controller.BuildIngress.Session.confirmation, Hydra.Controller.BuildIngress.Session.same_binding")
The direct origin includes authority, history, worker scope and caller token. A separate `Inventory.confirm` can check this origin, the exact evidence and the full key against an ordered inventory. If it succeeds, both inventories reconstruct under the realization range, the earlier rows remain a prefix and a reference history can end in an exact replay. In one protected history the identity fixes the evidence and key.

This diagnostic is conditional. A copy of the registry can confirm the same row. Neither the physical writer nor continuity across a replacement follows from the check.
:::

:::theorem "build-ingress-observe-after-submit" (parent := "build-ingress-adapter") (uses := "build-ingress-binding, build-ingress-receipt-recovery, build-ingress-confirmation") (lean := "Hydra.Controller.BuildIngress.Native.observe_after_submit, Hydra.Controller.BuildIngress.Native.split_registration")
Suppose the Submit handler returned a registration for the saved request, but the caller might have missed its reply. A later Observe response passes the bounded unary decoder and reports a registration. Pair it with the Observe handler for the same scoped token. The SQLite service and its configuration may have changed. Assume the winning Submit evidence belongs to the earlier registry state and the indexed Observe evidence belongs to a continuation of that state.

The two operations then agree on the exact evidence and the full key. The received Observe has a projected application exchange. It recovers the original receipt exactly when its build equals the saved build, even if the query omitted the key. This argument requires a successful first handler result. An unavailable status after a possible commit leaves that result unknown.

Two independent empty registries can allocate the same first realization key to the same scoped token with different evidence. No single registration history contains both rows.
:::

:::theorem "build-ingress-observed-grant" (parent := "build-ingress-adapter") (uses := "build-ingress-observe-after-submit") (lean := "Hydra.Controller.BuildIngress.Session.Compared, Hydra.Controller.BuildIngress.Session.grant_read, Hydra.Controller.BuildIngress.Session.WinnerRead, Hydra.Controller.BuildIngress.Session.Compared.claimant, Hydra.Controller.BuildIngress.Native.observe_grant")
Which placement explains a grant in a paired Observe reply? Suppose the earlier registry contains the scoped token, frozen evidence and full key. Place the indexed lookup in a continuation of that registry. For a bounded reply accepted from the configured SQLite service, the decision page uses the saved target’s named offers. The offer at the matching receipt’s position supplies the operation, claimant and descriptor for the query. The receipt records a grant for the reported assignment. The same page entry reports that assignment and the pending or terminal decision.

The reply decoder alone accepts a syntactically valid unknown decision with a grant. A paired successful read rules this out because an unknown entry has no assignment. The page parser checks the winner’s claimant against the matching frozen offer. The ingress fixture changes just claimant 19 to 20, expects an unavailable response, then retries on the intact history. Relating the returned rows to actual grants requires faithful SQL reads of the full key and requests on the protected history. The charge flag can be false. Observing this receipt does not authorize another launch or attest to a worker phase or retained artifact.
:::

:::theorem "build-ingress-successful-dispatch" (parent := "build-ingress-adapter") (uses := "build-ingress-observed-grant, successful-dispatch-history, recovered-worker-report, reconciliation-winner") (lean := "Hydra.Controller.BuildIngress.Session.GrantPage, Hydra.Controller.BuildIngress.Session.Reflects, Hydra.Controller.BuildIngress.Session.SuccessfulOffer, Hydra.Controller.BuildIngress.Session.Compared.successful, Hydra.Controller.BuildIngress.Native.observe_success")
Suppose the paired Observe reports success with a grant. Keep the same registration history as above. Require the decision entry and every indexed receipt lookup for the frozen offers to reflect one reachable grant ledger at one cut. Each lookup includes the claimant, no prior assignment and the exact descriptor.

The ledger retains the request and grant. An earlier state had that dispatch pending. A replacement would increase the assignment, so the successful assignment still selects the original operation, claimant and descriptor. Every finite extension of this grant history selects that same dispatch for this key. The evidence it reads can still be absent.

Independent ledgers can agree on the key, operation, claimant and assignment while selecting different descriptors. Matching those fields cannot establish the shared history.
:::

:::theorem "build-ingress-native-handle-refinement" (parent := "build-ingress-adapter") (uses := "build-ingress-receipt-recovery, build-ingress-native-invocation, build-ingress-local-representation, build-ingress-served, build-ingress-default-gzip, build-ingress-refusals, build-ingress-confirmation, build-ingress-observe-after-submit, build-ingress-observed-grant, build-ingress-successful-dispatch, selection-registration-interface") (lean := "Hydra.Controller.BuildIngress.Native.Handle, Hydra.Controller.BuildIngress.Native.Pending, Hydra.Controller.BuildIngress.Native.Pending.receive, Hydra.Controller.BuildIngress.Native.Invocation, Hydra.Controller.BuildIngress.Native.Delivered, Hydra.Controller.BuildIngress.Native.wrong_handle, Hydra.Controller.BuildIngress.Native.Delivered.paired, Hydra.Controller.BuildIngress.Native.Delivered.submit, Hydra.Controller.BuildIngress.Native.Delivered.observe, Hydra.Controller.BuildIngress.Native.Delivered.registered, Hydra.Controller.BuildIngress.Native.Delivered.recovered, Hydra.Controller.BuildIngress.Native.Delivered.decision, Hydra.Controller.BuildIngress.Native.Delivered.success, Hydra.Controller.BuildIngress.Session.Snapshot, Hydra.Controller.BuildIngress.Session.Snapshot.Extends, Hydra.Controller.BuildIngress.Session.Transactions, Hydra.Controller.BuildIngress.Session.SubmittedBy.retained, Hydra.Controller.BuildIngress.Session.ObservedBy.retained, Hydra.Controller.BuildIngress.Session.Approved, Hydra.Controller.BuildIngress.Session.Protected, Hydra.Controller.BuildIngress.Session.MayRegister, Hydra.Controller.BuildIngress.Session.RegistrationSource, Hydra.Controller.BuildIngress.Session.SubmittedBy.source, Hydra.Controller.BuildIngress.Session.Snapshot.confirmed, Hydra.Controller.BuildIngress.Session.DecisionPage, Hydra.Controller.BuildIngress.Session.decision_read, Hydra.Controller.BuildIngress.Session.GrantCut, Hydra.Controller.BuildIngress.Session.GrantCut.reachable, Hydra.Controller.BuildIngress.Session.PageRows, Hydra.Controller.BuildIngress.Session.DecisionPage.exact, Hydra.Controller.BuildIngress.Session.PageRows.reflects")
Which invocation supplied a received reply? Use the native loopback profile with one bounded request, the exact localhost headers without timeout or compression negotiation and one identity-encoded successful response. Give every connection a fresh incarnation and every stream one owner. Require the HTTP/2 transport to preserve the stream index and deliver the callback’s intact headers, data and trailers. The native receiver checks the source handle, unary envelope and retained input. A reply accepted under a bound below 2⁶⁴ bytes projects to that stream’s actual Submit or Observe invocation, including refusals, absence and mismatched keys.

A stale absence can echo exactly the bytes of a later query. Reusing the stream number on a fresh connection still fails the handle check. The Python fixture uses its own gRPC client with deadlines. Its retry test exercises the service separately from the native receiver and the {bpref "build-ingress-default-gzip"}[gzip profile].

For registration, require faithful indexed reads and serialized writes against checked ordered inventories in the realization range. Each lookup observes a snapshot between entry and return. A hit reads the winning bytes, which persist through return. An empty read can arrive after a concurrent registration has committed. On an approved miss the listener selects the exact target. A successful write uses those bytes, while a racing conflict requires a second read of the winner. Each registration path preserves the starting prefix. Require the operator to authorize the writer at the transaction and supply the original approval for retained rows. A later policy can withdraw the target without changing the replay.

In `lean-tests/gateways/BuildIngress.py`, one listener delays an empty SQLite result until a second listener has committed the same build with different placements. The first listener loses the allocation race, reads the winner and replies with the same key. The fixture compares the full inventory and allocator before and after the first listener resumes.

Start from a committed row even if the receipt was lost. A replacement continuing the protected prefix recovers the same evidence and key on a registered read. The allocator keeps keys unique, and exact replay works even after exhaustion. Recovery checks the caller’s saved build.

For the decision page, require the SQL entry, charge and individual scalar comparisons to read one committed view of the named worker history. The worker’s reserve, grant and resolve steps project to a reachable grant ledger. The parser preserves operation order and count. Each comparison checks claimant, absence of a prior assignment and descriptor. Together they reconstruct the complete receipt page. A successful registered read with a grant for the saved build therefore selects the originally issued dispatch through every finite continuation. Charge release can change independently.

Delivery, eventual admission, policy custody and physical fencing remain deployment responsibilities. The SQLite adapter checks the configured evaluation and realization identities and the worker pin inside each registration read and write transaction. Startup checks the accepted pin, journal mode and allocator bounds before setting the worker pin. Copies that retain all identities require protection against competing writers.
:::

:::theorem "build-ingress-owned-client" (parent := "build-ingress-adapter") (uses := "build-ingress-default-gzip, unary-reply-observation, build-ingress-native-handle-refinement") (lean := "Hydra.Controller.BuildIngress.Native.Client, Hydra.Controller.BuildIngress.Native.Client.create, Hydra.Controller.BuildIngress.Native.Client.callBefore, Hydra.Controller.BuildIngress.Native.Client.owned, Hydra.Controller.BuildIngress.Native.Method.name, Hydra.Controller.BuildIngress.Native.Method.outcome, Hydra.Controller.BuildIngress.Native.Received, Hydra.Controller.BuildIngress.Native.finish_checked, Hydra.Controller.BuildIngress.Native.Received.refusal, Hydra.Controller.BuildIngress.Native.Received.submit, Hydra.Controller.BuildIngress.Native.Received.observe")
The Lean loopback caller retains the method and exact protobuf input. Each call opens one socket under an absolute deadline. It allocates a connection number under the client’s mutex, adds one call identifier to Hydra’s gRPC headers, starts one request and awaits the returned stream on that connection. The result carries the local handle and complete response. Keep one client across retries. Two clients can allocate the same number.

The unary decoder checks framing before the method checks the echo. A returned service refusal preserves its status and carries no data. A decoded Submit result or Observe answer agrees with the invoked operation given its intact gzip response, the request and reply representation premises, and the codec round trip at the receiver. These conditions use the client’s loopback authority and stream number. They cannot authenticate a remote listener.

In `lean-tests/gateways/BuildIngress.lean`, two identical Observe calls use stream 1 on distinct connections. They receive absence and then a key mismatch. The fixture also preserves service refusals, discards a successful Submit reply and checks the caller’s explicit retry. The caller rejects a whole earlier response carrying a different call identifier, even when another client reuses the numeric handle.
:::

:::theorem "build-ingress-callback-exchange" (parent := "build-ingress-adapter") (uses := "build-ingress-owned-client, build-ingress-default-gzip, build-ingress-native-invocation, build-ingress-local-representation") (lean := "Hydra.Controller.BuildIngress.Native.Received.FromCallback, Hydra.Controller.BuildIngress.Native.Received.callback, Hydra.Controller.BuildIngress.Native.Received.callback_refusal, Hydra.Controller.BuildIngress.Native.Received.exchange, Hydra.Controller.BuildIngress.Native.GzipFaithful, Hydra.Controller.BuildIngress.Native.Received.invoked_submit, Hydra.Controller.BuildIngress.Native.Received.invoked_observe")
What does a returned native call establish about the installed listener? Start with one bounded, correctly framed request for the retained bytes. After removing the verified call identifier, require the response on the caller’s stream to equal the completed inner callback’s headers, body and trailers without a reset. The default headers name the caller’s loopback port and method. This pairing requires independent evidence of delivery.

A service refusal identifies an invocation of the installed handler with empty data and the same non-success status code. It can arise before an operation runs or during encoding after a successful read. The code alone cannot establish whether an effect committed.

For an application answer, the callback compressed the installed handler’s payload and the caller decompressed the same bytes. A truncated length field would leave trailing bytes, which the unary reader rejects. Neither successful codec call is assumed. To identify the two messages, require a successful read of those compressed bytes to recover the original payload. This gives the scoped Submit invocation and its actual result. Observe additionally requires a limit below 2⁶⁴ bytes and a representable local observation. The accepted answer then identifies the scoped read, including the decision and any grant with its current charge flag.

In `lean-tests/gateways/BuildIngress.lean`, an invalid digest causes a data-free unavailable response. Duplicating a gzip frame fails the unary check. A single intact frame reports the failed build and released charge.
:::

:::theorem "build-ingress-call-identifier" (parent := "build-ingress-adapter") (uses := "build-ingress-attempt, build-ingress-callback-exchange") (lean := "Hydra.Controller.BuildIngress.Native.tagged_start, Hydra.Controller.BuildIngress.Native.Correlation.fresh, Hydra.Controller.BuildIngress.Native.Correlation.serve, Hydra.Controller.BuildIngress.Native.Correlation.accept, Hydra.Controller.BuildIngress.Native.Correlation.intact, Hydra.Controller.BuildIngress.Native.Correlation.dispatch, Hydra.Controller.BuildIngress.Native.Received.Tagged, Hydra.Controller.BuildIngress.Native.Received.owner, Hydra.Controller.BuildIngress.Native.Received.tagged_refusal, Hydra.Controller.BuildIngress.Native.Received.tagged_submit, Hydra.Controller.BuildIngress.Native.Received.tagged_observe")
The native caller encodes 32 random bytes as lowercase hexadecimal in `x-hydra-ingress-call`. The listener also serves standard requests without this header. For a tagged call the caller requires one matching response header and no such trailer, including on refusal. A missing echo after Submit leaves registration uncertain.

Assume an intact response from the configured callback on the same method, route and stream number with a valid identifier. Acceptance implies equality of the two identifiers and recovers the inner callback’s complete response. With the retained request framing and faithful gzip decoding, Submit completes the {bpref "build-ingress-attempt"}[attempt exchange]. Observe additionally uses the configured SQLite service and a reply bound below 2⁶⁴ bytes. A service refusal preserves the handler’s status code.
:::

:::proof "build-ingress-call-identifier"
Remove the unique header on each side and apply the inner callback result. Distinct identifiers rule out a complete response from another such attempt. In `lean-tests/gateways/BuildIngress.lean`, ordinary metadata passes through and malformed or duplicate call headers stop Submit before dispatch. An earlier response body with the current identifier can still report an old absence for the same query. Changing the expected generation fails the request echo check.
:::

:::theorem "build-ingress-registered-success" (parent := "build-ingress-adapter") (uses := "build-ingress-call-identifier, build-ingress-native-handle-refinement, build-ingress-successful-dispatch") (lean := "Hydra.Controller.BuildIngress.Session.SubmittedBy.same_build, Hydra.Controller.BuildIngress.Native.Received.success_after_submit")
A tagged Submit returns a registration. A later tagged Observe for the same scoped token reports success with a grant, possibly from a replacement listener with different approvals. Given intact framed exchanges, faithful gzip decoding and the native Observe bound, each challenge matches its callback. Assume faithful registration transactions on a continuing protected inventory, authorization at the write and original approvals for the retained rows. Require a consistent decision page from one reachable worker history. The replies then identify the same key and full build. The grant selects the original dispatch for that frozen evidence through every finite continuation. The charge flag describes that page read.

This conclusion needs both successful callbacks and an approved direct registration. It does not cover a lost Submit receipt, refusals, absence, pending work, a missing grant or unrelated historical rows. Establishing callback ownership still requires fresh challenges and intact delivery from the intended listener.
:::

:::proof "build-ingress-registered-success"
When loading approvals, decode the generated evidence and compare the full build. An indexed replay and a second lookup after a conflict already decode the winning bytes. The retained registration thus determines the build even when the caller asks by token alone. The decision page reads the matching offer from those bytes.

In `lean-tests/gateways/BuildIngress.py`, two approved policies share a derivation and expected output. Changing the policy under the original token conflicts. A fresh token can register the alternative. After restart with no approved targets, that registration has no grant while the original still reports its own success.
:::

:::theorem "build-ingress-socket-replay" (parent := "build-ingress-adapter") (uses := "build-ingress-call-identifier, build-ingress-callback-exchange, build-ingress-owned-client") (lean := "Hydra.Transport.Grpc.Replay.Request, Hydra.Transport.Grpc.Replay.Capture, Hydra.Transport.Grpc.Replay.Capture.Waiting, Hydra.Transport.Grpc.Replay.server, Hydra.Transport.Grpc.Replay.client, Hydra.Transport.Grpc.Replay.check, Hydra.Transport.Grpc.Replay.checked, Hydra.Controller.BuildIngress.Native.Captured, Hydra.Controller.BuildIngress.Native.Received.PrefixCalls, Hydra.Controller.BuildIngress.Native.Received.replay, Hydra.Controller.BuildIngress.Native.Received.replayed")
Consider a fresh cleartext HTTP/2 connection with one request on stream 1. The replay profile allows one HEADERS frame and one to four nonempty, unpadded DATA frames carrying up to 65,535 bytes in total, including the gRPC envelope. Only the final DATA frame ends the stream. The reply must drain within the initial windows. Independently associate the caller and handle with the accepted socket. Record its reads, every installed callback’s arguments and return, and the completed socket writes in order. Assume faithful recording and the recorded handler evaluations.

Each DATA frame triggers a callback. Until the stream ends, the unary handler sees all bytes accumulated so far and waits. Replay checks the ordered list of these calls and requires empty, unfinished replies. Acceptance identifies each earlier call with a proper prefix of the original uncompressed frame on the same stream, method and challenge. Socket and recorder IO may intervene between calls.

The check uses the pinned HTTP/2 decoder and connection machine. The read bytes select the recorded request and determine the window updates. Framing the callback result with the response headers and send queue must reproduce the completed writes. Replaying those writes at the client must yield both the callback’s headers, body and trailers without reset and the owned caller’s wire response. Acceptance identifies the exact uncompressed request frame, the call identifier and the inner callback response. With the request deframing witness, {bpref "build-ingress-callback-exchange"}[the callback exchange] then identifies the gzip operations on the same compressed bytes or the handler’s refusal.

In `lean-tests/gateways/BuildIngress.lean`, a loopback recorder keeps the callback return before injecting faults. The dropped Submit has a prepared registration and no complete reply. Its explicit retry reports that key on a new socket. Refusals replay successfully. Replaying an old absence with the current identifier can fool the caller, but fails the recorded comparison. Two standard requests deliberately reuse the same identifier and yield identical bytes. Their accepted socket numbers still distinguish the recordings.

Two owned Submit calls carry the same 40,000-character policy on independent sockets. Each reaches the service once after callbacks at 16,384 and 32,768 bytes. Removing window updates leaves a decodable response but fails replay. So do missing or reordered fragments, early stream closure, altered partial replies and a prefix trace from the other socket.
:::

:::theorem "build-ingress-transport-refinement" (parent := "build-ingress-adapter") (uses := "build-ingress-socket-replay, build-ingress-registered-success, build-ingress-call-identifier, build-ingress-callback-exchange, build-ingress-owned-client, build-ingress-native-handle-refinement, build-ingress-receipt-recovery, build-ingress-native-invocation, build-ingress-local-representation, build-ingress-served, build-ingress-default-gzip, build-ingress-refusals, build-ingress-confirmation, build-ingress-observe-after-submit, build-ingress-observed-grant, build-ingress-successful-dispatch, selection-registration-interface") (tags := "open-obligation")
*Open obligation.* Link the {bpref "build-ingress-owned-client"}[owned caller’s] observed stream to the intended listener’s actual callback. Establish the socket assignment and faithful recording required by {bpref "build-ingress-socket-replay"}[frame replay] from the asynchronous loops. Extend the bounded DATA replay to other fragmentation patterns and flow-control stalls. Justify distinct call identifiers, delivery of the intact response and the gzip round trip. The Python client has separate transport behavior. Pair the registration lookup, transaction, second lookup and grant receipt reads with their protected histories through replacement. Account for writer and approval authority at the registration cut. An unauthorized writer or a listener still using a withdrawn approval can leave the same inventory. Reading it proves neither who wrote the row nor which policy was in force at commit.
:::

## Bounded reconciliation

:::definition "bounded-dispatch-reconciliation" (parent := "recoverable-dispatch-implementation") (uses := "current-grant-discovery-interface, recoverable-generation-runner") (lean := "Hydra.Controller.Reconcile.runWith, Hydra.Controller.Reconcile.run, Hydra.Controller.Reconcile.SweepError")
One inventory read supplies generation keys in first-seen order. A bounded local task pool checks current dispatch per key and invokes work and evidence callbacks. The sweep joins tasks and returns results in that order. New keys wait for later sweeps. `run` uses ordinary discovery and execution.
Zero parallelism fails before discovery. Empty inventory succeeds. Discovery errors differ from per-key failure or missing dispatch. Settlement can remove dispatch after inventory. Replacement can invalidate a proposal with both holds charged. The task bound applies per sweep. Global capacity, fairness and launch uniqueness require separate guarantees.
:::

## Standing evaluation on a supplied snapshot

:::theorem "standing-evaluation-snapshot-plan" (parent := "recoverable-dispatch-implementation") (uses := "standing-policy-reconciliation") (lean := "Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines, Hydra.Controller.StandingEvaluation.mem_plan, Hydra.Controller.StandingEvaluation.RegistrationResult.descriptor")
Given exactly the finite source pairs accepted by one scoped evidence rule, the outstanding list denotes unmet standing demand. Each request tests occurrence and effective inputs together. Planning selects precisely outstanding requests permitting the resolved input’s original pair. Recheck demand and authority at decision time.
A registration receipt with key and attempt supplies the original input descriptor. Conflict and exhaustion yield none. Providers must justify committed snapshots and durable registration.
:::

## Evaluation work from a dispatch

:::definition "evaluation-dispatch-work" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, evaluator-journal-capture, remote-evaluation-cursor") (lean := "Hydra.Controller.EvaluationWork.Descriptor, Hydra.Controller.EvaluationWork.runStream, Hydra.Controller.EvaluationWork.workStream, Hydra.Controller.EvaluationWork.observe")
Descriptors bind immutable inputs to an attempt. Only fresh journal binding starts production. The registry takes a producer callback, an event encoder and a terminal projection. Job interpretation belongs to its consumers. Replay observes the same attempt and any stored seal. Unsealed attempts give no terminal evidence. Reruns require new identities.
One bounded page checks attempt and input binding. Evidence pairs descriptor with committed outcome and exclusive report count. Live reads permit partial delivery. Completeness and coverage need separate evidence. `runClassified` can propose failure from sealed unsuccessful exit under original authority. Capture I/O errors skip resolution.
{bpref "discovery-session-refinement"}[The discovery proof] connects protected reports and recovered checkpoints to shared admission. Adapters must establish the protected history and current shared authority. {bpref "completion-session-refinement"}[Completion] still needs a trace connecting starts, callbacks, durable observations and guarded resolution through interruption, replay and replacement.
:::
