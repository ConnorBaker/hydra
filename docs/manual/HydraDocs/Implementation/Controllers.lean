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
import HydraQueueSQLiteLaws.BuildIngress
import HydraRegistryRpcLaws.JobsetRunRegistry.History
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
import HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core
import HydraWeb.Jobsets.NativeWorker
import HydraWeb.Jobsets.Remote
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraWebGatewayLaws.Jobsets.ScheduledRead
import HydraWebGatewayLaws.Jobsets.Remote
import HydraSystemLaws.Web.Jobsets.PublicationReads
import VersoBlueprint
import VersoManual
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Controllers and jobsets" =>

Local acceptance starts or joins a run. A {bpref "typed-gateway-registration"}[durable receipt] confirms registration. Scheduling, execution, and publication have separate observations.

# One-shot controller, scheduler, and agent
%%%
tag := "one-shot-controller"
%%%

:::group "one-shot-roles"
One-shot Lean roles
:::

:::theorem "selected-job-admission" (parent := "one-shot-roles") (uses := "discovery-observation, absence-requires-coverage") (lean := "Hydra.Scheduler.admit_iff, Hydra.Scheduler.admit_finish, Hydra.Controller.sealed_reports, Hydra.Web.Jobsets.selectedOutputs_admissions")
With matching source, admission holds iff a positive job declares the selected output (even without a known path); sealing preserves the result and rejects further offers. On one fresh positive binding, grouped selection gives exactly the admissions obtained by checking each configured selection against that binding, in order and with the same source and complete job (`selectedOutputs_admissions`). This is not a scheduling-order guarantee.
:::

:::definition "single-job-controller" (parent := "one-shot-roles") (uses := "jobset-service-interface, selected-job-admission, iets-evaluation-backend") (lean := "Hydra.Controller.runWith, Hydra.Controller.runOne")
Serializes report acceptance and admission for one job/output selection. `runWith` spawns any selected worker task before notifying the observer outside the gate. It passes the event, accepted name and answer, not the growing report table. `runOne` forwards only the Iets report and line. A spawned task need not have begun execution. Equal repeats do not notify again. Overlapping deliveries can run observers concurrently. On exit it seals without coverage, waits for observers and the worker, and returns evaluation and realization outcomes separately.
:::

# Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

:::definition "jobset-web-gateway" (parent := "jobset-web-implementation") (uses := "jobset-gateway-session, jobset-service-interface, single-job-controller, selected-job-admission") (lean := "Hydra.Web.Jobsets.openWith, Hydra.Web.Jobsets.openService, Hydra.Web.Http.serve")
Serves jobset listings, run history, catalog pages, trigger/restart endpoints, diagnostics, and parity queries (`Hydra.Jobset.ParityQuery.narInfo_matches_iff`, `Hydra.Jobset.compareRunDetails_added_iff`, `Hydra.Web.Http.Observation.parityQuery_iff`). Local stateful CRUD runs in memory; remote/scheduled backends serve read-only projections.

For the process-local service, the executable jobset and editable configuration are projections of one live entry. Each successful configuration edit, clone or deletion commits once. Project membership comes from the same snapshot as the project metadata. Recreating a name starts a fresh report roster and a new history. Old catalog IDs still identify their original runs. A local build restart checks that run’s owner against the live slot at registration. It uses that slot’s current settings. A forced trigger can bypass a pause; a build restart cannot. A cancellation count describes local status changes, not worker exit. The local checks in `ScopedJobsetService.lean` exercise active-run refusal, clone and deletion. The local queue samples the machines first, outside the state lock. Pause, priorities and active builds come from one subsequent local snapshot. The machine sample need not describe that same instant. Separate queries can still straddle a later edit. This does not provide durable or remote mutation.
:::

:::theorem "typed-gateway-registration" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, scoped-jobset-registration") (lean := "Hydra.Web.Jobsets.DurableService.registered_iff, Hydra.Web.Http.Observation.registration_iff, Hydra.Web.Http.ReadRecovery.protected_trigger")
For nonblank tokens, the durable gateway registers iff it accepts a matching receipt; retrying the exact project, jobset, token, and force against a protected snapshot recovers the original invocation and receipt even after reply loss (differing force conflicts).
:::

:::theorem "trigger-history-epoch" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, protected-trigger-page") (lean := "Hydra.Web.Http.Observation.registered_payload, Hydra.Web.Http.Observation.submit_registered_iff, Hydra.Web.Jobsets.NativeAttribution.trigger_history, Hydra.Web.Jobsets.DurableService.history_refused")
The durable POST reply carries the invocation, replay bit and the registration’s optional epoch. For a checked token-bearing registration, protection of its exact row and a faithful page at a serving extension, a successful historical read for that invocation identifies the same receipt and forces the POST epoch to be present and equal to the requested epoch. This holds for both fresh and replayed registrations. An older registration without an epoch can still replay, but no historical link addresses it. Omitting the epoch in a proof of the successful pair would require the same receipt to have both no epoch and a public epoch. `JobsetGateway.lean` exercises both reply shapes, an intervening registration and a crossed epoch. This concerns handler observations, not delivery to the caller.
:::

:::theorem "http-gateway-dispatch" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, jobset-gateway-exchange") (lean := "Hydra.Web.Http.Observation.dispatch_outcome, Hydra.Web.Http.Observation.endpoint_iff, Hydra.Web.Jobsets.DecisionStatus.cancelled_iff")
Each decoded HTTP handler calls the exact service command, checks its reply, and projects to a legal exchange (exceptions yield unavailability); durable runs report `cancelled` iff accounting completes, evaluation succeeded, builds match selections, and at least one build cancelled without failures.
:::

:::definition "managed-warm-scheduled-gateway" (parent := "jobset-web-implementation") (uses := "fresh-admission-after-error, warm-pool-controller") (lean := "Hydra.Web.Jobsets.openScheduledGateway, Hydra.Web.Jobsets.openScheduledGatewayFor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.runOnce")
Managed bootstrap checks registered histories, pool bindings and report policies before opening the gateway. The companion `hydra-evaluation-reconciler-postgres` reconciles chunked reports and transfers selected child proposals while keeping physical release dependent on join quiescence.
:::

:::theorem "managed-warm-selection-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, fresh-admission-after-error, named-sender-delivery, trigger-history-epoch") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit_success, Hydra.Controller.NamedDelivery.Publication.Managed.permits_iff, Hydra.Web.Jobsets.ScheduledRead.mounted, Hydra.Web.Jobsets.NamedPublication.trigger_publication")
A successful `visit` either found a need for recovery, recovered the selection and reported it sent, or followed `runOnce`. The managed delivery guard requires a checked claim for the expected root, including its NAR hash and size. The managed `openScheduledGatewayFor` mounts history on `readScheduledRunAttempt` after obtaining the queue and observer for that receipt (`mounted`). In contrast, `trigger_publication` is for an ordinary scheduled `RemoteService` with its observer installed and `readRun true`. Under protected registration and serving history, a token trigger with `force: false` and a successful historical read of that invocation imply epoch agreement. Each displayed publication comes from the observer on the corresponding returned selection. To relate the grant to the protected row also supply a serving lookup at the assignment input. Report membership and receiving validity require the actual callbacks’ laws. This does not cover the managed opener or promise a publication.
:::

:::definition "native-trigger-registry" (parent := "jobset-web-implementation") (uses := "scoped-jobset-registration, journal-invocation-namespace, native-grpc-endpoints") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.register, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.open, Hydra.Web.Jobsets.NamedQueue.openSQLite")
Native gRPC trigger registries bind authority, `scopeOwners`, and canonical invocation ranges over SQLite or PostgreSQL; `NamedQueue.openSQLite` pins scheduled rosters, pool limits, and ledger identity for gateway reads and recovery.
:::

:::theorem "registration-owner-index" (parent := "jobset-web-implementation") (uses := "native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.Allocation.separated_iff, Hydra.Controller.JobsetRunRegistry.Allocation.binding_perm, Hydra.Controller.JobsetRunRegistry.ScopeOwners.allows_eq, Hydra.Controller.JobsetRunRegistry.ScopeOwners.exclusive")
Sorting and checking successive well-formed ranges with distinct owners tests exactly pairwise separation. Inverted bounds use the full pair test to preserve the first diagnostic. Two successful selections for one owner have identical binding bytes under permutation. This does not relax the {bpref "shared-invocation-owners"}[ordered group check]. On every RPC the index must return the first match for the original bytes, not a parsed or normalized scope. Different listeners selecting different owners under one common plan cannot both authorize a scope.
:::

:::theorem "trigger-registry-exchange" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, registration-owner-index") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.callback_ok_iff, Hydra.Controller.JobsetRunRegistry.Grpc.accept_ok_iff, Hydra.Controller.JobsetRunRegistry.Grpc.Exchange.transfer, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Scoped.invoked")
The method determines the reply type. For an admitted request, callback success requires a matching provider call and successful encoding. A size refusal after registration does not exclude a commit. Given the actual paired delivery and codec agreement, the client interprets that provider answer, including validation errors. To accept a fresh registration the client requires the proposed binding; on replay it can accept an earlier one. Inventory need not be ordered. A successful Page lists distinct trigger keys and strictly increasing invocations after the cursor, within the width cap. An empty reply need not advance it.

A matching payload is not proof of delivery: Latest and Inventory can send identical bytes to different methods. A page response need not identify its original cursor. `Scoped.invoked` concerns the five RPCs. It does not guard a provider’s optional multi-scope read.
:::

:::theorem "native-trigger-registry-refinement" (parent := "jobset-web-implementation") (uses := "trigger-registry-exchange") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.transfer, Hydra.Controller.JobsetRunRegistry.GrpcObservation.RegisterExchange.protected_retry, Hydra.Protocol.JobsetRegistration.AllocationHistory.authorized_retry")
`History.Cut.transfer` relates a protected registration to a later point lookup. For a protected registration on the same allocation, a serving extension and paired exchange with a corresponding provider give the original binding and in-range invocation on exact retry, even with a different candidate or an exhausted allocator (`protected_retry`). `authorized_retry` additionally requires the provisioning pin. An unprotected suffix can be lost before promotion.
:::

:::theorem "protected-trigger-page" (parent := "jobset-web-implementation") (uses := "native-trigger-registry-refinement") (lean := "Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.page, Hydra.Controller.JobsetRunRegistry.GrpcObservation.History.Cut.retained")
Under the exchange and provider premises, `Cut.page` identifies a capped page at its applied cut. After a nonempty Latest at a protected cut, restrict a page from a serving extension to that upper bound to recover the earlier page for the same cursor and width (`Cut.retained`).
:::

:::theorem "gateway-batch-attribution" (parent := "jobset-web-implementation") (uses := "report-row-classification, named-report-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Runtime.step_batch_returns, Hydra.Controller.ReportMaterialization.Runtime.BatchRounds.notified, Hydra.Web.Jobsets.NativeAttribution.batch_positive")
For a successful batch step, polling supplies the rows and the fold supplies the ordered intents. Each returned pair belongs to the submitted batch, with a matching registered reply in its prefix and a successful callback between the preceding and following callbacks. In the ordinary Iets specialization with the matching open cursor, each pair cites a positive row on that same page. The reply may have a surplus suffix. No provider commit or behavior after a failed step follows from this theorem.
:::

:::theorem "checked-remote-modes" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration") (lean := "Hydra.Web.Jobsets.RemoteConfig.mode_constraints, Hydra.Web.Jobsets.RemoteConfig.profilesAt_eq, Hydra.Web.Jobsets.RemoteConfig.headless_gateway")
Every checked configuration separates incompatible modes. Planned realization requires headless reconciliation; a named queue excludes an independent registry. In headless mode the gateway neither starts the supplied poller nor uses the supplied wake callback. A profile lookup returns the full ordered filter for the project and jobset, so two identical matches are not a unique profile. Registry and worker availability still require runtime checks.
:::

:::theorem "indexed-gateway-observations" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, gateway-batch-attribution") (lean := "Hydra.Web.Jobsets.selectedOutputs_eq, Hydra.Web.Jobsets.ScheduledRead.registrationAt_eq, Hydra.Web.Jobsets.ScheduledRead.accounting_exact, Hydra.Jobset.ParityQuery.readSubscribers_matches_iff")
Filtering by segmented job name and offered output preserves configured order and multiplicity. For a found subscriber response, the complete build key must match and the count must include every active occurrence, not just each distinct subscriber. Replay uses the first retained logical origin, substituting only the parent attempt on takeover. It cannot skip that row to find more favorable evidence. Reusing a completed accounting result requires equal snapshots, including the ordered inventory.
:::

:::theorem "visible-proposal-ranks" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration") (lean := "Hydra.Controller.ProposalBatch.Batch.index_exact, Hydra.Web.Jobsets.ScheduledRead.rankIndex_eq")
A successful batch lookup witnesses the checked scope and full proposal row at the reported index. Within the already filtered page, the index for a visible position counts strictly smaller visible occurrences. Ties share a rank and still count separately before later entries. The displayed ordinal adds one; it grants no authority.
:::

:::theorem "routed-evaluator-read" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, checked-remote-modes") (lean := "Hydra.Web.Jobsets.ScheduledRead.unique_openAt, Hydra.Web.Jobsets.ScheduledRead.sealed, Hydra.Web.Jobsets.ScheduledRead.inspectAttempt_routes_successor")
A combined resolver opening successfully selects exactly one available element. For an eligible ordinary inspection with the registered roster and a sealed reply, the assignment scan selects a grant, the report callback supplies its rows and the journal pull uses the sole matching route. For successor inspection with overrides enabled, assignment one and a pinned replacement attempt, a sealed reply retains the original receipt but uses the selected producer source or its specified fallback. Duplicating the winning route must not pick the first copy. These statements do not prove an endpoint truthful or available.
:::

:::theorem "native-http-historical-publication" (parent := "jobset-web-implementation") (uses := "trigger-history-epoch, nix-store-interval, retained-selection-transfer") (lean := "Hydra.Web.Jobsets.NativeAttribution.historical_publication, Hydra.Web.Jobsets.Publication.reserved_get, Hydra.Web.Jobsets.PublicationReads.run_eligible_iff")
On the direct native route with dynamic scope, a durable trigger and successful historical read for its invocation under the token, protection and serving premises imply epoch agreement and identify the matched registration and its attempt-filtered build rows. `historical_publication` links visible published paths to native execution and receiving observations. The page and the inventory are separate reads.

On the direct reserved-retained route, given the installed reader, opened destination and successful historical GET, any visible path requires one joint capture covering all displayed positions (`reserved_get`). This theorem does not supply a trigger or prove one common origin build. Given a successful display, recorded source, discovery membership, bundle checks and joint deliveries coherent in one view, `run_eligible_iff` characterizes eligibility by exact inventory, no fatal diagnostics and one admitted interpretation per registered job supplying all its displayed rows. Neither reader establishes continuing retention.
:::

:::theorem "build-ingress-reply-grammar" (parent := "jobset-web-implementation") (uses := "build-ingress-retry, unary-reply-observation") (lean := "Hydra.Controller.BuildIngress.Native.decodeReceipt_iff, Hydra.Controller.BuildIngress.Native.Received.tagged_submit, Hydra.Controller.BuildIngress.Native.Received.tagged_observe, Hydra.Controller.BuildIngress.Native.Observe.roundtrip")
Submit accepts exactly the canonical receipt for the retained bytes within the request bound. Observe uses the same bounded byte readers but a different grammar: positional outer tags, schema-checked inner fields, and explicit hold status. A missing generation can mean zero in an observed key; omitting it from a Submit receipt fails. The Observe round trip is one-way, for representable native responses within bounds. The tagged loopback results require intact callback delivery and faithful compression. Reattaching the current challenge to an old body defeats correlation alone.
:::

:::theorem "indexed-decision-page" (parent := "jobset-web-implementation") (uses := "build-ingress-reply-grammar") (lean := "Hydra.Controller.BuildIngress.SQLiteLaws.decisionPage_sources")
A successful SQLite decision page returns each key and its offers at the original index. When supplied, the winner callback ran on that key and entry. Matching vector lengths alone would allow repeating one row. On a generic page, reversing two replies for one operation with different descriptors can preserve lengths and keys but change the comparisons. The ingress placement decoder separately rejects duplicate operations.
:::

:::definition "sqlite-ingress-storage" (parent := "jobset-web-implementation") (uses := "indexed-decision-page") (lean := "Hydra.Controller.BuildIngress.SQLiteLaws.sqliteStorage")
The SQLite adapter implements the storage interface with one decision page for the registered key. Its winner-row condition checks the assignment and claimant.
:::

:::theorem "indexed-grant-comparison" (parent := "jobset-web-implementation") (uses := "sqlite-ingress-storage") (lean := "Hydra.Controller.BuildIngress.Session.decision_read, Hydra.Controller.BuildIngress.Session.Compared.claimant, Hydra.Controller.BuildIngress.Session.DecisionPage.exact")
Build ingress pairs the operation and grant receipt at the same offer position and obtains the backend’s winner-row condition for that offer. Given the scalar `PageRows` correspondence at a common ledger cut, the vector gives every exact comparison. Source position alone does not prove database truth.
:::

:::theorem "build-ingress-native-handle-refinement" (parent := "jobset-web-implementation") (uses := "build-ingress-reply-grammar, report-registration-checkpoint, indexed-grant-comparison") (lean := "Hydra.Controller.BuildIngress.Native.Delivered.submit, Hydra.Controller.BuildIngress.Native.Delivered.observe, Hydra.Controller.BuildIngress.Native.Received.success_after_submit")
`Delivered` assumes intact, indexed identity-profile callbacks. With tagged calls, the registration, protection, transaction and worker-page premises of `success_after_submit` tie an observed terminal success with a grant to the submitted build and key and identify the grant at that cut. This does not establish continuing authority.
:::

:::theorem "notification-sql-batches" (parent := "jobset-web-implementation") (uses := "notification-inventory-reconciliation") (lean := "Hydra.Controller.Notifications.JournalJson.RawSql.storeOf_refines, Hydra.Controller.Notifications.JournalJson.RawSql.decodeBatch_ok")
Under `JournalSpec` (representation and canonical codecs), the shared SQL interpreter submits each nonempty batch in one backend call. Canonical replies decode in order with multiplicity; transaction isolation remains a provider obligation.
:::

:::theorem "notification-backend-refinement" (parent := "jobset-web-implementation") (uses := "notification-inventory-reconciliation, recoverable-dispatch, standing-policy-reconciliation, notification-sql-batches") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.reopened, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.recurring, Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines")
Successful reopening identifies the configured client and pinned store (`reopened`). Across protected changes a replacement round attempts an outstanding row or finds it settled (`replacement`); recurring eligible opportunities yield settlement and inbox admission (`recurring`). With exact sources, snapshot planning identifies outstanding requests (`outstanding_refines`).
:::
