import HydraWebGatewayLaws.Jobsets.NamedQueue
import HydraWebGatewayLaws.Jobsets.SuccessorEvaluation
import HydraSystemLaws.Web.Jobsets.NamedPublication.History
import HydraWebGatewayLaws.Jobsets.ScopedRegistration
import HydraDirect.Controller
import HydraDirectLaws.Controller
import HydraAdmission.EvaluationEnrollment.Selection
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import HydraSystemLaws.Delivery.NamedDelivery.Publication
import HydraDeliveryNix.NativePublication
import HydraDeliveryNixLaws.NamedDelivery.Listener
import HydraNotifications.Notifications
import HydraNotificationsPostgres.Postgres
import HydraNotificationsSQLite.SQLite
import HydraSystemLaws.Queue.BuildIngress.Acknowledgment
import HydraSystemLaws.Queue.BuildIngress.TransportRefinement
import HydraSystemLaws.Registry.NativeTriggerRegistry
import HydraSystemLaws.Registry.SeparateAuthority
import HydraSystemLaws.Web.Jobsets.InvocationAllocation
import HydraWebGatewayLaws.Jobsets.InvocationAllocation
import HydraAdmission.PreparedGrant
import HydraRegistryLaws.ReconciliationTrace
import HydraAdmission.Recoverable
import HydraRegistryLaws.StandingEvaluation
import HydraRegistryLaws.Protocol.JobsetRegistration
import HydraTransportLaws.Grpc.Unary
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.Endpoint
import HydraWebLocal.Jobsets
import HydraWebGatewayLaws.Jobsets.SharedResult
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.DurableEvaluator
import HydraWebGatewayLaws.Jobsets.ReadObservation
import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
import HydraWeb.Jobsets.NamedQueue
import HydraWebGatewayLaws.Jobsets.NotificationRecovery
import HydraWeb.Jobsets.NativeWorker
import HydraWeb.Jobsets.Remote
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraWebGatewayLaws.Jobsets.ScheduledRead
import HydraSystemLaws.Web.Jobsets.PublicationReads
import VersoBlueprint
import VersoManual
import HydraDeliveryPostgresLaws.NamedDelivery.Managed
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor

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
  * {bpref "native-registration-transfer"}[Registry client]
  * One logical history
* * Read scheduled work
  * {bpref "web-named-queue"}[Named queue]
  * Original grant
* * Confirm publication
  * {bpref "web-native-worker-realization"}[Gateway]
  * Current evidence
* * Retry dispatch
  * {bpref "recoverable-generation-runner"}[Reconciler]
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

:::theorem "selected-job-admission" (parent := "one-shot-roles") (uses := "discovery-observation, accepted-report-preservation") (lean := "Hydra.Scheduler.admit_iff, Hydra.Scheduler.admit_finish, Hydra.Controller.sealed_reports")
With matching source, admission holds exactly for a positive job declaring the selected output, even without a known path. Sealing and coverage certification preserve the result. Every offer to the sealed table returns the closed disposition, and any finite sequence of further offers leaves the table unchanged.
:::

:::definition "single-job-controller" (parent := "one-shot-roles") (uses := "evaluator-report-interface, selected-job-admission, iets-evaluation-backend") (lean := "Hydra.Controller.runWith, Hydra.Controller.runOne")
For one job and output, `runWith` requires the evaluator to serialize callbacks and finish delivery before returning or raising an I/O error. Until a task is selected, each fresh binding exposes the table to admission under caller-supplied source attribution; at most one task starts before observer notification, equal duplicates change nothing and conflicts raise a consumer error. On either evaluator exit the controller seals without coverage, waits for admitted observers, joins the selected task and returns evaluation and work outcomes separately. `runOne` runs one separate Lean task during one `iets` invocation under caller-supplied source attribution.
:::

The controller serializes admission and sealing for one invocation while observers run outside the lock. The `ControllerLifecycle` fixture holds an observer across evaluator exit and checks that late delivery fails. `hydra-run controller` can overlap the {bpref "nix-realization-agent"}[Nix task] with evaluation and waits for both, whereas `schedule` and `agent` expose separate JSON operations. Later usability still requires destination evidence.

# Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

## What the gateway shows

In the {ref "local-hydra-deployment"}[local example], open *Projects*, then *local*, then *hello*. Choose *Evaluate jobset* and refresh. On the *Builds* tab, select `greeting` for job history or `out` for the build and its *Build steps* tab.

:::table +header
* * Task
  * Gateway evidence
  * Parity interface and remaining limits
* * Find a project
  * Browse jobsets, latest evaluations and reported build counts. Search projects, jobsets and reported builds.
  * Local stateful CRUD (including zero-jobset projects, descriptions, `http(s)` homepage, owner, visibility) via `/api/v1/projects` and `/gateway/projects`. Remote/scheduled backends expose read-only projections and return 501 for mutations.
* * Configure a jobset
  * Read the source, enabled state and selected outputs.
  * Local edit/clone/delete with tombstone history isolation and immutable per-run selections via `/api/v1/jobsets/{p}/{n}/{config,clone,delete}` and `/gateway/jobsets/{p}/{n}/config`. Remote/scheduled backends are read-only (501 on mutation).
* * Inspect an evaluation
  * Open retained runs and compare selected outputs, statuses, source strings and derivation paths. Each run shows its own diagnostics and publication observations. Scheduled jobsets with restart support can accept a retained run as the parent of a new evaluation.
  * Structured pending reasons, publication evidence, configured/input diffs, and cross-jobset/cross-project comparisons via `/diagnostics` and `/api/v1/compare/runs/...` on all backends.
* * Follow a job
  * Currently selected outputs and {bpref "http-gateway-dispatch"}[selections by run], with reported builds when available
  * Local evaluates and records all reported jobs (including unselected), aggregate constituents, and status/duration series via `/evaluated-jobs` and `/jobs/{job}/{constituents,analytics}`. Remote/scheduled expose selected outputs and run-based analytics.
* * Inspect build steps
  * Optional {bpref "http-gateway-dispatch"}[live local steps], numbered activity pages on linked builds, {bpref "http-gateway-dispatch"}[local derivation logs], opt-in {bpref "http-gateway-dispatch"}[direct attempt logs] and {bpref "http-gateway-dispatch"}[archived command results on build steps, via API or CLI]
  * Step progress (with locally recorded attempt bindings) and positional cross-build step comparisons via `/steps/...` and `/api/v1/compare/steps/...`.
* * Check status
  * Latest counts, {bpref "http-gateway-dispatch"}[work across runs], configured executors, {bpref "scheduled-evaluator-selection"}[scheduler routes], {bpref "web-named-queue"}[named worker replies], {bpref "web-named-queue"}[proposal order], {bpref "scheduled-evaluator-selection"}[held grants per route], {bpref "scheduled-evaluator-selection"}[measured populations] and shared queue capacity
  * Global queue ordering, worker liveness, and load telemetry via `/api/v1/queue` and `/gateway/queue` (combining scheduled roster checks, holds, load gauges, and catalog proposals on remote/scheduled backends).
* * Trace dependencies
  * Derivation and output paths and optional {bpref "http-gateway-dispatch"}[declared direct inputs] through the local API and build page
  * Local computes direct, dynamic, transitive, runtime, and reverse edges from observed declarations via `/dependencies/...`. Remote/scheduled expose direct inputs when retained.
* * Obtain a result
  * {bpref "web-native-worker-realization"}[Publication and retention] when checked
  * Product metadata and project/jobset channel pointers on all backends. Real `nix path-info`-backed `{hash}.narinfo` (with `URL: nar/...`) and service-scoped `/nar/*` downloads work only when a colocated local store reader is configured; remote/scheduled backends return 501.
:::

The local gateway reads structured diagnostics alongside the result of the selected Nix build. By default, once the client returns, the gateway reports build, substitution and copy starts in order. A failed dependency can close before the requested derivation starts. The step list omits raw log messages and store addresses. A missing trace means the service supplied no step information; an empty trace records zero observed starts; neither establishes a cache hit or build verdict. Reproduction commands, local build cancel/restart/reprioritization controls, and volatile in-memory admin state (accounts, `evaluationsPaused`, and `clearNonCurrentQueue` cancelling pending builds in non-current runs) are exposed through `parityQuery` and `parityControl` (`Hydra.Jobset.ParityQuery.narInfo_matches_iff`, `Hydra.Jobset.compareRunDetails_added_iff`, `Hydra.Jobset.compareBuildSteps_getElem?`, and `Hydra.Web.Http.Observation.parityQuery_iff`). Persistent RBAC enforcement and artifact streaming without a colocated store remain open.

## From a trigger to a durable run

:::definition "jobset-web-gateway" (parent := "jobset-web-implementation") (uses := "jobset-gateway-session, jobset-service-interface, single-job-controller, selected-job-admission") (lean := "Hydra.Web.Jobsets.openWith, Hydra.Web.Jobsets.openService, Hydra.Web.Http.serve")
The local service lists jobsets, retains runs in memory and coalesces active triggers. Selected work can start on its report, while evaluation and build statuses remain separate. An inconclusive worker observation leaves the build `unconfirmed`, and a {bpref "jobset-service-interface"}[step] belongs to one observed build in a run.

The IPv4 loopback gateway returns 409 for a disabled trigger. The {ref "lean-web-deployment"}[Perl site] checks loopback access and request origin; deployment must restrict access to authorized callers.
:::

:::theorem "typed-gateway-registration" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, scoped-jobset-registration") (lean := "Hydra.Web.Jobsets.DurableService.registered_iff, Hydra.Web.Http.Observation.registration_iff, Hydra.Web.Http.ReadRecovery.protected_trigger")
For nonblank tokens the durable gateway returns a registration exactly when it accepts a receipt matching project, jobset, token and force and reconciles it, reporting invocation and replay even if reconciliation returns false. Scoped lookup and Ensure compare exact force bytes and validate token length (32 bytes on a miss) and schema extensions before encoding.

After a lost registration reply, retrying the project, jobset, nonblank token and force against a protected snapshot recovers the same invocation and reconciliation receipt across independent services and IO states, whereas differing force bytes conflict. A covered latest read of a configured jobset reflects that invocation and source or a larger issued invocation in scope; protected singleton history pages expose the original selection array and restart parent alongside the run observation and log capability.
:::

At a local jobset snapshot, the latest summary shows the active `running` invocation, which an enabled or forced trigger reuses; an unconfirmed dispatch leaves the build `unconfirmed` and propagates to the aggregate unless evaluation discovery or another build failed. Local catalog continuation preserves dense intervals across appended entries. In `lean-tests/gateways/JobsetGateway.lean`, dropping a registration reply after saving run 8 replays run 8 on retry even if the jobset configuration has since changed, whereas an unprotected in-memory row is lost.

:::theorem "http-gateway-dispatch" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, jobset-gateway-checked-reply, jobset-gateway-exchange, jobset-gateway-substitution") (lean := "Hydra.Web.Http.Observation.dispatch_outcome, Hydra.Web.Http.Observation.endpoint_iff, Hydra.Web.Jobsets.DecisionStatus.cancelled_iff")
Each decoded HTTP handler calls the exact service command, checks its reply and admits a complete projected exchange and caller trace (with exceptions yielding unavailability and read failures never misclassified as absence). Returned jobset details match both names and carry log and restart capabilities; synchronous endpoints and Operations/Steps substitutions preserve caller traces exactly when selected callbacks return equal data or both fail.

At the realization decision boundary, a durable run reports `cancelled` exactly when accounting is complete, evaluation succeeded, the builds match the selected names and outputs including multiplicity, at least one build was cancelled and every other build succeeded or was cancelled (a pending or failed sibling keeps the run open or fails it). Direct and shared gateways distinguish `failed` (explicit unsupported-system or runtime refusal under the pinned policy) from `unconfirmed` (interrupted or pending dispatch without a decision), and reserved-publication recovery forwards completion to its recovery loop on the exact earlier claim before accepting confirmation.
:::

The HTTP gateway exposes `GET /api/v1/operations`, `GET /api/v1/steps`, `GET /api/v1/jobsets`, `GET /api/v1/jobsets/{project}/{name}`, `/runs`, `/{epoch}/{id}`, bounded `/runs/page/{limit}/...` (1–256 rows with upper-bound cut verification), `/jobs/{job}/page/{limit}/...`, `/api/v1/catalog/page/{limit}/...` (strictly decreasing invocations within a 40-digit scope), `POST .../trigger` (202 with `reused` or `replayed`), and `POST .../restart`. When `localBuildInputs` (and `HYDRA_JOBSET_BUILD_INPUTS=1`) is enabled without a worker pool, `GET /api/v1/jobsets/{project}/{name}/inputs/{epoch}/{id}/{selection}` projects exact direct source and derivation inputs from the version-4 report under a 1 MiB / 4096-entry limit.

For direct and shared pools, version-2 direct and version-1 reserved-publication bindings pin the default origin, store directory, supported system set, and (when reserved) destination bytes; SQLite openers reject legacy version-1 bindings without migration, and pending claims require independent recovery evidence rather than relaunch. Local provisional step progress (`localBuildProgress`), monotonic-clock elapsed timing, derivation-scoped logs (`logScope`, 64 KiB cap), and opt-in `hydra-direct-gateway` SQLite attempt-log discovery (`/api/v2/jobsets/.../attempt-logs/...`) and archived command results (`/api/v2/jobsets/attempt-result`, `HYDRA_JOBSET_ATTEMPT_LOGS=1`) all bind their observations to the retained run key, step ordinal and subject without falling back across attempts.

### Managed warm and grouped realization

:::definition "managed-warm-scheduled-gateway" (parent := "jobset-web-implementation") (uses := "postgres-first-report-admission, managed-warm-input-retention") (lean := "Hydra.Web.Jobsets.openScheduledGateway, Hydra.Web.Jobsets.openScheduledGatewayFor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.runOnce")
Use `remote.managedWarmQueue` in `hydra-web-gateway` for a configured jobset, profile, protected evaluator and selected output (or set `groupedManaged: true` for an installed {bpref "managed-warm-selection-recovery"}[ordered placement group] accepting `1 ≤ placements.size` uniformly for single-worker and multi-worker fleets, optionally with `managedSuccessor` for evaluator assignment one). Before serving, the gateway verifies the registered histories, native pool bindings and exact report policy (including worker wire history and scope). Setting `readRouteHolds: true` on a single-claimant queue discloses unreleased grant counts across the destination pool.

The companion PostgreSQL reconciler `hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID` checks the installed transfer policy and evaluation placement, runs bounded admission and held-grant rounds across the evaluator roster, reconstructs chunked reports (`reportReconstructionBytes`, default 16 MiB) and transfers each selected child proposal to the destination registry while keeping physical release dependent on join quiescence (`trustDirectSuccess` off by default).
:::

:::theorem "managed-warm-selection-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, postgres-first-report-admission, postgres-named-grant-decision") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.original_granted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit_success, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectedAnyGroup_observed")
For a retained trigger, a successful original-grant check reconstructs the scheduled proposal, verifies its enrollment and finds an assignment-zero receipt (still winning or superseded by a strictly higher assignment without authorizing relaunch). Exact and `--visit-roster` visits recover interrupted pending tickets or missing child enrollments before live admission (`visit_success` / `--recover-selection`), and grouped repair (`repairedGroup`) preserves the complete ordered rule across all candidate placements after restoring the checkpoint and observation snapshot.

For explicit evaluator handoff, `inspectAnyGroup` inspects assignment zero against the original checkpoint, parses assignment one against a recorded replacement transfer receipt and canonical selection ticket (preserving the logical attempt while citing the successor report), and rejects higher assignments.
:::

Placed behind the gateway and reconciler, `selected-placement-set` and PostgreSQL grouped enrollment/admission (`PlacementSet.lean`, `PlacementSetPostgres.lean`, `ManagedWarmGroup.lean`, `ManagedGroupGateway.lean`) lock caller scope, pool, allocator and complete ordered claimant fleet so that refused earlier alternatives still leave later placements selectable and retired placements traceable to their original worker instance. Successor operator commands (`--install-managed-successors`, `--reserve-managed-successors`, `--visit-managed-successors`, `--install-managed-successor-selection`, `--select-grouped-successor`, `--repair-grouped-successor`, and `--poll-roster` with `"managedSuccessorPolicy": { "repair": Bool, "autoSelect": Bool, "autoSettle": Bool }`) separate overlap authorization and ticketed selection from ordinary roster scans.

:::theorem "managed-warm-scheduled-publication" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, managed-warm-selection-recovery, named-sender-delivery") (lean := "Hydra.Controller.NamedDelivery.Publication.Managed.permits_iff, Hydra.Controller.NamedDelivery.Postgres.Managed.issueGroup_checked, Hydra.Web.Jobsets.NamedPublication.trigger_publication")
Given an authenticated trigger, enrolled selection and winning worker receipt, a positive receiving observation confirms the issued invocation, selected output, full dispatch, launch JSON, ordinal, citation bytes and closure table at the bound receiver (`permits_iff`, `received`). On grouped routes (`issueGroup_checked`), the assigned issuer (`hydra-managed-warm-issuer-postgres`) verifies the retired placement's worker instance, execution quiescence and local store root before releasing provisional protection; across HTTP trigger and historical GET (`trigger_publication`), published rows match the checked grant, worker observation and receiving confirmation within the page deadline without altering worker status if confirmation is absent or late.
:::

Managed publication gateways read confirmations from local `acknowledgements` files, a remote loopback `hydra-publication-archive`, or a read-only PostgreSQL `journal` (`--reserve-publication`, `--resume-publication`, `--observe-publication` for grouped journal recovery). Direct sender-to-receiver copies, cache fallback (`cache` / `privateS3Cache`), and `PostgresReadDeadline` statement-timeout enforcement preserve worker results whenever receiving confirmation is pending or unavailable.

### Remote reconciliation and headless operation

:::definition "remote-jobset-registration-recovery" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, jobset-recovery-no-skip, managed-start-recovery") (lean := "Hydra.Web.Jobsets.Recovery.withPolling, Hydra.Web.Jobsets.DurableService.inventoryPage, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open")
Local coordinators scan bounded registry pages at startup and periodically, rotating scopes and advancing the cursor only on acceptance, known submission or an unserviceable binding while reserving bounded concurrency slots. With `remote.headlessReconciliation` enabled, the gateway retains registration and reads without running local worker drivers (`Hydra.Web.Jobsets.RemoteConfig.headless_gateway`).

In planned native-worker mode, detached controllers authorize at most one launch descriptor per matching realization via the shared SQLite/PostgreSQL proposal journal (`authorize_some_iff`), recover missing or existing receipts via `advanceGranted`, and settle terminal decisions while keeping unconfirmed holds for subsequent passes.
:::

## Remote registration and listener replacement

See {ref "native-unary-transport"}[unary dispatch and routing] for the shared client and listener behavior.

:::definition "native-trigger-registry" (parent := "jobset-web-implementation") (uses := "scoped-jobset-registration, journal-invocation-namespace, native-grpc-endpoints") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.register, Hydra.Controller.JobsetRunRegistry.Grpc.serveH2c, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.open")
Native gRPC supports registration, point and latest reads, pages and single-snapshot inventory over SQLite or PostgreSQL, preserving opaque scope, trigger, submission and binding bytes while rejecting oversized replies whole. Colocated SQLite routes bind authority and attachment identity in every transaction; independent pooled registries bind `scopeOwners` and canonical inclusive `UInt64` invocation ranges (`registry-invocation-ranges`) at provisioning so foreign scopes are refused before storage and exhaustion permits replay only.
:::

:::theorem "native-trigger-registry-refinement" (parent := "jobset-web-implementation") (uses := "native-registration-transfer") (lean := "Hydra.SystemLaws.Registry.NativeTriggerRegistry.protected_transfer_recovers_origin, Hydra.SystemLaws.Registry.NativeTriggerRegistry.postgres_write_and_lookup_refine, Hydra.SystemLaws.Registry.NativeTriggerRegistry.postgres_page_refines_cut")
Native trigger registry refinement recovers the original registration across protected authority transfers (`protected_transfer_recovers_origin`), refines PostgreSQL writes and point lookups (`postgres_write_and_lookup_refine`), and refines paged scans to the exact snapshot cut (`postgres_page_refines_cut`).
:::

## Protected replay and identifying runs across registries

In the PostgreSQL and SQLite adapters, `ensure` preserves attempt-zero replay under writer promotion when protected prefixes extend continuously, while native gRPC Page (capped at 256 rows), Lookup and Inventory calls enforce unique triggers/invocations, refuse width/budget violations (`Unavailable` / `ResourceExhausted`), and reject mismatched attachment identities (`FailedPrecondition`). Independent registry owners under disjoint `Allocation` ranges prevent cross-scope key collisions, while shard attempts preserve the parent invocation under distinct chunk indices.

:::theorem "separate-trigger-registry-authority" (parent := "jobset-web-implementation") (uses := "native-registration-transfer, native-trigger-registry, durable-journal-invocation-allocation, scoped-jobset-registration") (lean := "Hydra.SystemLaws.Registry.SeparateAuthority.scope_owner_delegation_or_refusal, Hydra.SystemLaws.Registry.SeparateAuthority.scoped_register_delegates_exact_call, Hydra.SystemLaws.Registry.SeparateAuthority.authorized_owner_replay_across_promotion")
Separate trigger registry authority enforces scope-owner delegation or refusal (`scope_owner_delegation_or_refusal`), delegates the exact scoped registration call (`scoped_register_delegates_exact_call`), ensures the serving listener's policy matches the admitted request (`listener_policy_matches_admitted_request`), and preserves authorized owner replay across writer promotion (`authorized_owner_replay_across_promotion`).
:::

:::theorem "native-registration-transfer" (parent := "jobset-web-implementation") (uses := "native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.protected_retry, Hydra.Protocol.JobsetRegistration.AllocationHistory.protected_retry, Hydra.Web.Jobsets.EvaluationAdmission.Scoped.replay")
Protect an owner's prefix across scopes under a checked allocation and `scopeOwners` map. An admitted acceptance (even if its reply was lost) identifies the stored run and originating candidate; after promotion, any serving view retains the run and retrying the exact scoped trigger and submission against an active writer replays the original binding and in-range invocation despite candidate changes or exhaustion (`RegisterExchange.protected_retry`, `AllocationHistory.protected_retry`).

For scoped evaluation admission (`Scoped.replay`) and scheduled enrollment (`protected_first`), a replacement's lookup recovers the original registration receipt and reconstructs the exact grant request and held evaluator assignment without resolving a new producer, routing Start calls to the matching journal authority, attempt, profile and binding.
:::

:::theorem "durable-journal-invocation-allocation" (parent := "jobset-web-implementation") (uses := "native-registration-transfer, managed-warm-scheduled-publication, remote-jobset-registration-recovery, journal-invocation-namespace, durable-jobset-evaluator-adapter, scheduled-successor-evaluation") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.independent_reopen, Hydra.SystemLaws.Web.Jobsets.InvocationAllocation.forRun_and_open_journal_bind_grant, Hydra.SystemLaws.Web.Jobsets.InvocationAllocation.authorized_provision_replays_invocation")
Durable journal invocation allocation preserves the bound grant across `forRun` and journal open (`forRun_and_open_journal_bind_grant`), keeps allocation identities intact across independent reopen (`EvaluationAdmission.independent_reopen`, `independent_reopen_preserves_allocation`), and replays the original invocation on authorized provisioning (`authorized_provision_replays_invocation`), distinguishing recovered invocations from new allocations after lost replies.
:::

## Reading a scheduled evaluation and its builds

:::definition "web-named-queue" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, durable-jobset-evaluator-adapter, durable-queue-admission, named-report-checkpoint, headless-named-realization-consumer") (lean := "Hydra.Web.Jobsets.NamedQueue.enroll, Hydra.Web.Jobsets.NamedQueue.openSQLite, Hydra.Web.Jobsets.openRemoteService")
With `remote.namedQueue`, the gateway registers and observes while scheduler consumers drive evaluation and workers. Fresh bindings pin `evaluationPlacement` or an ordered `evaluationPlacements` roster alongside SQLite pool limits and ledger identity; `scheduled-linked-restart` verifies parent grant and matching inputs while excluding the parent's journal.

The queue also exposes `ProposalFile` observations of the last planner batch (`scheduled-proposal-view`), pool capacity units (`scheduled-pool-resources`), PostgreSQL native catalog joins (`postgres-native-catalog`), bounded worker route challenges (`scheduled-route-observation`), `Scoped.Portfolio` composition across independent jobsets (`scoped-scheduled-jobsets`), ordered report reading (`scheduled-report-reader`), and retained SQLite worker observations (`named-sqlite-observation`).
:::

:::theorem "scheduled-evaluator-selection" (parent := "jobset-web-implementation") (uses := "web-named-queue, headless-named-evaluation-consumer, grant-receipt") (lean := "Hydra.Controller.EvaluationEnrollment.selectGrant_some, Hydra.Web.Jobsets.ScheduledRead.winner_iff, Hydra.Web.Jobsets.displayRun_succeeded_iff")
The evaluator selector picks a journal, operation and assignment iff exactly one offer holds a matching grant and all other offers are absent or refused (`selectGrant_some`). On the gateway, `winner_iff` links sealed observations to the matching roster route and ordinal-zero journal session; catalog views, route holds and metered route loads preserve roster order under their pinned ledger lineages.

For builds, `reportedPath` preserves literal evaluator paths (`/...`), while `NamedResult.Query.displayed` substitutes the worker's `outputPath` (retained or live-probed under `NamedObservation.replay`) iff generation, assignment, derivation and output match. The durable display verdict (`displayRun_succeeded_iff`) reports success iff report accounting is complete, evaluation and every build succeeded, and the builds match the registered selections up to order with multiplicity.
:::

:::theorem "scheduled-successor-evaluation" (parent := "jobset-web-implementation") (uses := "web-named-queue, scheduled-evaluator-selection") (lean := "Hydra.Web.Jobsets.SuccessorEvaluation.acceptsSuccessor_distinct_valid, Hydra.Web.Jobsets.SuccessorEvaluation.observerAt_available_successor, Hydra.Web.Jobsets.SuccessorEvaluation.inspectAttempt_routes_successor")
When an evaluator succession transfers execution to an assignment-one replacement journal authority, `IetsDurableEvaluator.acceptsSuccessor` accepts only a distinct valid authority matching the winning grant (`acceptsSuccessor_distinct_valid`). `IetsDurableEvaluator.observerAt` and `RemoteEvaluator.inspectAttempt` attach a read-only `DurableEvaluator.sessionAt` pinned to the successor's resolved journal attempt and report source (`observerAt_available_successor`, `inspectAttempt_routes_successor`), enabling terminal evaluation status resolution on replacement evaluators without reopening Start.
:::

### Which output path can the gateway display?

Retained and floating output paths, direct local/shared output observations, bundle checks (`displayed-bundle-check`), displayed release eligibility (`run_eligible_iff`), dependency-change rejection (`changed-publication-dependency`), and SQLite reserved-selection captures (`reserved-selection-publication`, `reserved_get`) ensure that current store paths are displayed only when the registered report, winning dispatch, closure table and receiving store capture agree across all selected outputs of a job.

## Realization and publication through the gateway

The {ref "named-queue-deployment"}[scheduled queue] uses a different completion policy. The {ref "managed-publication-checks"}[replacement test] exercises dynamic SQLite retention.

:::definition "web-native-worker-realization" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, grpc-worker-control, sql-completion-adapters") (lean := "Hydra.Web.Jobsets.NativeWorker.openSQLite, Hydra.Web.Jobsets.NativeWorker.openPostgres, Hydra.Controller.NativePublication.openDestination")
Native worker realization maps derivations and outputs to fixed or dynamic worker routes over SQLite (including movable endpoints) or fixed/routed PostgreSQL, pinning route version, effective source, pool quota and optional receiving destination at activation while discarding release authority when opening the destination. Dynamic evidenced mode (`NativePublication`) checks versioned closure digests on fresh copy, prepared recovery and historical reads.

Shared SQLite gateways (`shared-gateway-realization`) charge one slot per generation/dispatch and verify grant bindings before release, while PostgreSQL evidenced pools split off an opaque `PublicationAuthority` capability (`postgres-native-publication`) and guarded launch journal (`postgres-evidenced-launch-authority`). SQLite reserved-publication gateways (`gateway-retained-publication`) bind completion policy and colocated Nix destination together at initialization.
:::

:::theorem "native-http-historical-publication" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, nix-cited-publication-bridge, retained-selection-transfer") (lean := "Hydra.Web.Jobsets.NativeAttribution.historical_publication, Hydra.Web.Jobsets.Publication.reserved_get, Hydra.Web.Jobsets.PublicationReads.run_eligible_iff")
Matching a durable trigger 202 (or ordinary POST continuation) to an HTTP 200 historical GET in the same scope and epoch ties every published build row to its attempt-filtered realization inventory entry, terminal decision, grant receipt, decoded worker dispatch and verified receiving capture (`historical_publication`, `caller_replay`, `reserved_get`). For multi-output jobs, joint family reads require one coherent receiving observation accepting the union of the recorded closures (`run_eligible_iff`), rejecting dependency-hash mismatches and path swaps while withholding current paths if retention is unconfirmed or a grant is retired.

Terminal state or a strictly later assignment permits requesting retirement of the recovered hold without allowing the superseded assignment to commit a first decision (`retirement_has_no_later_first_commit`).
:::

### Replacing a worker or moving its endpoint

Movable SQLite routes and routed PostgreSQL mode preserve logical worker scope, claimant, grant and launch identities across endpoint moves and writer promotion while requiring external transport authentication and writer fencing.

### Attributing a published result

Original dispatch encoding uniquely determines derivation, evaluator store, report ordinal, segmented name, selected output and expected path; reserved publication refuses mismatched descriptions before transfer or preparation recovery.

# Recoverable dispatch runner

:::group "recoverable-dispatch-implementation"
Recoverable dispatch runner
:::

:::definition "recoverable-generation-runner" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-completion-store, unit-reserved-completion-store, current-dispatch-recovery") (lean := "Hydra.Controller.Recoverable.runWith, Hydra.Controller.Recoverable.runOne, Hydra.Controller.PreparedGrant.run")
`PreparedGrant.run` prepares the exact dispatch call before submission and recovers settled receipts on replacement without new launches. `Recoverable.runWith` and `runOne` run the recorded claimant's action for a known generation against `Execution` views (`completion-execution-view`), guarding resolution on the original claimant and assignment while `RetainedPublication` prepares durable retention prior to proposing success.

`Reconcile.runWith` executes bounded-concurrency sweeps over generation keys in first-seen order (`bounded-dispatch-reconciliation`), and `EvaluationWork` (`evaluation-dispatch-work`) binds immutable descriptors to attempts while reading bounded report pages up to a committed seal.
:::

## Recovering notification acknowledgements

Use {bpref "notification-subscriber-recovery"}[one key per subscriber and event], complete inventory and independent receiver history.

:::definition "build-decision-notification-projection" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract, notification-subscriber-recovery, delivery-record-refinement, sqlite-held-service") (lean := "Hydra.Controller.Notifications.reconcile, Hydra.Web.Jobsets.BuildNotifications.Source.project, Hydra.Controller.Notifications.SQLite.provision")
`Notifications.reconcile` orders authoritative pending inventories by hints, journals immutable occurrence bindings and first acknowledgements across SQLite and PostgreSQL (`provision` / `resume`), and exposes uncertainty for reconciliation. For build decisions, `BuildNotifications.Source.project` scans bounded pages in the pinned publisher history, resolves terminal assigned decisions back to their scoped registration and attempt, and emits version-1 `build-decision` events (`success`, `failure`, `cancelled`) to subscriber inboxes bound to the publisher's identity and subscriber generation.
:::

:::theorem "notification-backend-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-subscriber-recovery, delivery-record-refinement") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.reopened, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.recurring")
For any pairing of SQLite and PostgreSQL sender and inbox journals, each returned gateway sweep reopens both pinned handles, reads the scoped outbox inventory, and admits, verifies and acknowledges pending occurrences (`reopened`). Under ordered committed writes on continuous protected histories, replacements attempt pending rows and skip acknowledged ones (`replacement`), retry committed inbox deposits idempotently after lost replies (`retry`), and eventually settle every correctly routed pending row under recurring joint opportunities (`recurring`).
:::

The shared canonical JSON codec (`JournalJson`) ensures unique representation across SQLite immediate transactions and PostgreSQL key-locked statements (`stale_snapshot` prevents pre-lock misses). Individual lemmas cover handoff invariance across guarded completion steps, sweep boundary errors, single-writer receipt consistency, inbox conflicts (`noReceipt` on mismatched bindings), independent post-settlement retention checks, recheck shortcuts (`alreadyAcknowledged`), retry-equivalence observations and hint-order invariance (`pending_after_receipts`).

## Approved build registration over gRPC
%%%
tag := "build-ingress-implementation"
%%%

:::group "build-ingress-adapter"
Native build ingress
:::

The SQLite service checks the protected queue scope and approval list. It implements the {ref "build-ingress-protocol"}[Submit and Observe protocol] behind a gRPC listener. Placement, admission, execution and publication each require their own authority.

:::theorem "build-ingress-native-handle-refinement" (parent := "build-ingress-adapter") (uses := "build-ingress-receipt-recovery, build-ingress-retry, unary-caller-projection, unary-reply-observation, ordered-runtime-retry, current-dispatch-recovery, registered-worker-start, dispatch-reconciliation-observations, selection-registration-interface") (lean := "Hydra.Controller.BuildIngress.Native.Delivered.submit, Hydra.Controller.BuildIngress.Native.Delivered.observe, Hydra.Controller.BuildIngress.Native.Received.success_after_submit")
Under the loopback HTTP/2 and gzip unary profile with fresh socket/stream handles and `x-hydra-ingress-call` correlation identifiers, an accepted Submit or Observe response projects to the stream's exact scoped service invocation (`Delivered.submit`, `Delivered.observe`) and socket frame replay (`Replay.checked`). Refusals (`rejected`, `exhausted`, `conflict`), absence, key mismatches and racing registration conflicts trace to serialized SQLite inventory transactions and approval checks; pairing a tagged Submit with a subsequent Observe reporting success recovers the exact build, key and originally issued dispatch across every finite continuation of the worker ledger (`Received.success_after_submit`).
:::

:::theorem "build-ingress-transport-refinement" (parent := "build-ingress-adapter") (uses := "build-ingress-native-handle-refinement, build-ingress-receipt-recovery, selection-registration-interface") (lean := "Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement.replayed_submit_refines_callback, Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement.replayed_observe_refines_callback, Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement.cross_listener_success_after_submit")
Build ingress transport refinement relates replayed `Submit` and `Observe` streams to their exact listener callbacks (`replayed_submit_refines_callback`, `replayed_observe_refines_callback`), refines the gzip-compressed `Submit` round trip (`gzip_submit_roundtrip_refines`), and preserves tagged `Observe` success recovery across listener replacement (`cross_listener_success_after_submit`).
:::

## Bounded reconciliation

Bounded reconciliation sweeps (`Reconcile.runWith`, `recoverable-generation-runner`) scan generation keys in first-seen order with bounded local concurrency, distinguishing discovery errors from per-key dispatch gaps while leaving global capacity and fairness to external scheduling.

## Standing evaluation on a supplied snapshot

:::theorem "standing-evaluation-snapshot-plan" (parent := "recoverable-dispatch-implementation") (uses := "standing-policy-reconciliation") (lean := "Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines, Hydra.Controller.StandingEvaluation.mem_plan")
Given exactly the finite source pairs accepted by one scoped evidence rule, the outstanding list denotes unmet standing demand. Each request tests occurrence and effective inputs together. Planning selects precisely outstanding requests permitting the resolved input’s original pair. Recheck demand and authority at decision time.
A registration receipt with key and attempt supplies the original input descriptor. Conflict and exhaustion yield none. Providers must justify committed snapshots and durable registration.
:::

## Evaluation work from a dispatch

Dispatch work descriptors (`Hydra.Controller.EvaluationWork.Descriptor`, `runStream`, `workStream`, `observe`) bind immutable inputs to an attempt so only a fresh journal binding starts production, bounded page reads verify attempt and input binding, and {bpref "discovery-session-refinement"}[discovery] and {bpref "completion-session-refinement"}[completion] bridge reports and checkpoints to guarded resolution.
