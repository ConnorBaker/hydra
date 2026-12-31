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

:::theorem "http-gateway-dispatch" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, jobset-gateway-exchange") (lean := "Hydra.Web.Http.Observation.dispatch_outcome, Hydra.Web.Http.Observation.endpoint_iff, Hydra.Web.Jobsets.DecisionStatus.cancelled_iff")
Each decoded HTTP handler calls the exact service command, checks its reply, and projects to a legal exchange (exceptions yield unavailability); durable runs report `cancelled` iff accounting completes, evaluation succeeded, builds match selections, and at least one build cancelled without failures.
:::

:::definition "managed-warm-scheduled-gateway" (parent := "jobset-web-implementation") (uses := "fresh-admission-after-error, warm-pool-controller") (lean := "Hydra.Web.Jobsets.openScheduledGateway, Hydra.Web.Jobsets.openScheduledGatewayFor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.runOnce")
Verifies registered histories, pool bindings, and report policies before serving; companion `hydra-evaluation-reconciler-postgres` reconciles chunked reports and transfers selected child proposals while keeping physical release dependent on join quiescence.
:::

:::theorem "managed-warm-selection-recovery" (parent := "jobset-web-implementation") (uses := "managed-warm-scheduled-gateway, fresh-admission-after-error, named-sender-delivery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.visit_success, Hydra.Controller.NamedDelivery.Publication.Managed.permits_iff, Hydra.Web.Jobsets.NamedPublication.trigger_publication")
Exact and roster visits recover interrupted pending tickets and missing enrollments (`visit_success`, `inspectAnyGroup`); confirmed receiving observations attest invocation, output, dispatch, launch JSON, ordinal, and closure table (`permits_iff`, `trigger_publication`) without altering worker status when absent.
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

:::theorem "native-http-historical-publication" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, nix-store-interval, retained-selection-transfer") (lean := "Hydra.Web.Jobsets.NativeAttribution.historical_publication, Hydra.Web.Jobsets.Publication.reserved_get, Hydra.Web.Jobsets.PublicationReads.run_eligible_iff")
Matching a durable trigger 202 to an HTTP 200 historical GET ties every published build row to its attempt-filtered inventory, terminal decision, grant receipt, dispatch, and verified receiving capture (`historical_publication`, `reserved_get`); multi-output reads require one coherent receiving view accepting the union of closures (`run_eligible_iff`).
:::

:::theorem "build-ingress-reply-grammar" (parent := "jobset-web-implementation") (uses := "build-ingress-retry, unary-reply-observation") (lean := "Hydra.Controller.BuildIngress.Native.decodeReceipt_iff, Hydra.Controller.BuildIngress.Native.Received.tagged_submit, Hydra.Controller.BuildIngress.Native.Received.tagged_observe, Hydra.Controller.BuildIngress.Native.Observe.roundtrip")
Submit accepts exactly the canonical receipt for the retained bytes within the request bound. Observe uses the same bounded byte readers but a different grammar: positional outer tags, schema-checked inner fields, and explicit hold status. A missing generation can mean zero in an observed key; omitting it from a Submit receipt fails. The Observe round trip is one-way, for representable native responses within bounds. The tagged loopback results require intact callback delivery and faithful compression. Reattaching the current challenge to an old body defeats correlation alone.
:::

:::theorem "build-ingress-native-handle-refinement" (parent := "jobset-web-implementation") (uses := "build-ingress-reply-grammar, report-registration-checkpoint") (lean := "Hydra.Controller.BuildIngress.Native.Delivered.submit, Hydra.Controller.BuildIngress.Native.Delivered.observe, Hydra.Controller.BuildIngress.Native.Received.success_after_submit")
`Delivered` assumes intact, indexed identity-profile callbacks. With tagged calls, the registration, protection, transaction and worker-page premises of `success_after_submit` tie an observed terminal success with a grant to the submitted build and key and identify the grant at that cut. This does not establish continuing authority.
:::

:::theorem "notification-sql-batches" (parent := "jobset-web-implementation") (uses := "notification-inventory-reconciliation") (lean := "Hydra.Controller.Notifications.JournalJson.RawSql.storeOf_refines, Hydra.Controller.Notifications.JournalJson.RawSql.decodeBatch_ok")
Under `JournalSpec` (representation and canonical codecs), the shared SQL interpreter submits each nonempty batch in one backend call. Canonical replies decode in order with multiplicity; transaction isolation remains a provider obligation.
:::

:::theorem "notification-backend-refinement" (parent := "jobset-web-implementation") (uses := "notification-inventory-reconciliation, recoverable-dispatch, standing-policy-reconciliation, notification-sql-batches") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.reopened, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.recurring, Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines")
Successful reopening identifies the configured client and pinned store (`reopened`). Across protected changes a replacement round attempts an outstanding row or finds it settled (`replacement`); recurring eligible opportunities yield settlement and inbox admission (`recurring`). With exact sources, snapshot planning identifies outstanding requests (`outstanding_refines`).
:::
