import Hydra.Agent.Grpc
import Hydra.Agent.RecoveryPostgres.Routing
import Hydra.Agent.ReservationScope
import Hydra.Agent.ReservationScope.Core
import Hydra.Completion.Execution
import Hydra.Completion.Reserved
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteEvidence
import Hydra.Controller
import Hydra.Controller.DurableQueue
import Hydra.Controller.DurableQueue.Capacity
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.EvaluationEnrollment
import Hydra.Controller.EvaluationEnrollment.Selection
import Hydra.Controller.EvaluationWork
import Hydra.Controller.JobsetRunRegistry.Allocation
import Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Controller.JobsetRunRegistry.GrpcObservation
import Hydra.Controller.JobsetRunRegistry.Recovery
import Hydra.Controller.NativePublication
import Hydra.Controller.NativePublication.SQLite
import Hydra.Controller.Notifications
import Hydra.Controller.Notifications.Refinement
import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.PreparedGrant
import Hydra.Controller.PublicationDispatch
import Hydra.Controller.Reconcile
import Hydra.Controller.Recoverable
import Hydra.Controller.RetainedPublication
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.SharedRealization
import Hydra.Controller.StandingEvaluation
import Hydra.Jobset.Service
import Hydra.Protocol.JobsetRegistration.AllocationHistory
import Hydra.Protocol.JobsetRegistration.Realization
import Hydra.Scheduler
import Hydra.Store.Retention
import Hydra.Store.VerifiedTransfer
import Hydra.Transport.Grpc
import Hydra.Web.Http
import Hydra.Web.Http.Observation
import Hydra.Web.Http.ReadRecovery
import Hydra.Web.Jobsets
import Hydra.Web.Jobsets.Durable
import Hydra.Web.Jobsets.DurableEvaluator
import Hydra.Web.Jobsets.Gateway
import Hydra.Web.Jobsets.GatewayObservation
import Hydra.Web.Jobsets.IetsDurableEvaluator
import Hydra.Web.Jobsets.NamedQueue
import Hydra.Web.Jobsets.NamedResult
import Hydra.Web.Jobsets.NativeRegistration
import Hydra.Web.Jobsets.NativeWorker
import Hydra.Web.Jobsets.PostgresMode
import Hydra.Web.Jobsets.Publication
import Hydra.Web.Jobsets.ReadDetail
import Hydra.Web.Jobsets.ReadObservation
import Hydra.Web.Jobsets.Recovery
import Hydra.Web.Jobsets.Remote
import Hydra.Web.Jobsets.SQLiteMode
import Hydra.Web.Jobsets.ScheduledRead
import Hydra.Web.Jobsets.SharedResult
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Controllers and jobsets" =>

A gateway can confirm a registration before any worker starts. The {ref "jobset-gateway-protocol"}[gateway protocol] explains what that reply promises. The {ref "scheduled-cross-host-checks"}[cross-host replay test] follows a trigger across a lost reply.

# One-shot controller, scheduler, and agent
%%%
tag := "one-shot-controller"
%%%

:::group "one-shot-roles"
One-shot Lean roles
:::

The scheduler checks the selected-job rule of the {ref "admission-interface"}[admission interface] for one job and requested output.

:::theorem "selected-job-admission" (parent := "one-shot-roles") (uses := "discovery-observation, accepted-report-preservation, report-table-refinement") (lean := "Hydra.Scheduler.admit_iff, Hydra.Scheduler.admit_finish")
For one job and output selection, admission with the table's source is equivalent to a positive lookup for that job and a declaration of the requested output name. The path of that output may still be unknown. Finishing and any coverage certificate preserve this admission result.
:::

:::definition "controller-with-evaluator" (parent := "one-shot-roles") (uses := "evaluator-report-interface, report-table-refinement") (lean := "Hydra.Controller.runWith, Hydra.Controller.BackendResult")
The controller takes an evaluator backend, a source attribution, an admission policy, and a work action. Each fresh accepted binding lets the policy inspect the table. The controller launches at most one task and does so before calling the report observer. Equal duplicate reports leave the table and task alone. A conflicting report preserves the earlier binding and raises a consumer error. The controller relies on the backend making serial callbacks and ending delivery before it returns or raises an I/O error. It joins any started work, returns evaluation and work outcomes separately, and seals the accepted table without a coverage certificate.
:::

:::definition "single-job-controller" (parent := "one-shot-roles") (uses := "controller-with-evaluator, selected-job-admission, iets-evaluation-backend") (lean := "Hydra.Controller.runOne, Hydra.Controller.RunResult")
This controller specializes the backend-driven controller to an `iets` invocation and a selection of one output from one job. It uses the selected-job admission rule and starts the supplied work when that selection becomes eligible. The caller supplies the source attribution. The evaluator and task run within the scope of one invocation.
:::

The `hydra-run controller` command wires the controller to the {bpref "nix-realization-agent"}[Nix realization agent]. The `schedule` and `agent` commands also expose admission and realization as separate JSON operations. The CLI takes one store selector for realization. Iets receives its own evaluation-store arguments. Each invocation handles one selection. The report callback starts the selected work in a separate Lean task, so build I/O can overlap the continuing evaluator and its serial callbacks. The controller replies after both operations return. In the registration VM fixture, two sequential worker builds finish while the evaluator is still open. A promise of later usability requires evidence from the destination store at the promised observation.

# Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

## From a trigger to a durable run

:::definition "jobset-web-gateway" (parent := "jobset-web-implementation") (uses := "jobset-gateway-session, controller-with-evaluator, selected-job-admission") (lean := "Hydra.Web.Jobsets.openWith, Hydra.Web.Jobsets.openService, Hydra.Web.Http.serve")
The process-local jobset runtime implements the shared list, read, and trigger interface. It keeps the latest run for each configured jobset and coalesces triggers while that run is active. The controller can start a configured realization as soon as a report supplies its selected output. Evaluation and build statuses remain separately observable.

The HTTP adapter serves the same interface over JSON on IPv4 loopback. It maps an unknown jobset to HTTP 404, a disabled trigger to 409, and an accepted trigger to 202 with its run identity. The local response reports reuse. A durable response reports replay. The web application supplies operator authorization. See {ref "lean-web-deployment"}[web deployment].
:::

:::theorem "jobset-recovery-no-skip" (parent := "jobset-web-implementation") (uses := "scoped-jobset-registration") (lean := "Hydra.Controller.JobsetRunRegistry.Recovery.resume_at_cut, Hydra.Controller.JobsetRunRegistry.Recovery.page_at_cut_empty_iff, Hydra.Controller.JobsetRunRegistry.Recovery.eventual_coverage, Hydra.Controller.JobsetRunRegistry.Recovery.advance_after_refusal_skips, Hydra.Controller.JobsetRunRegistry.Recovery.moving_cut_can_prevent_wraparound, Hydra.Controller.JobsetRunRegistry.Recovery.page_at_cut")
With an immutable ordered inventory through a fixed cut, exact keyset pages retain the same eligible prefix as new registrations arrive above that cut. Advancing the cursor just through the confirmed prefix keeps every remaining receipt available in order from the next page. A positive-limit page with no eligible rows certifies that the remainder is empty. If every nonempty remainder eventually yields a nonempty confirmed prefix, finitely many steps observe the entire original sequence.

Advancing to the last offered receipt after the first submission declines skips both receipts in a two-row example. An append-only history can also keep a moving cut ahead of the cursor forever, even when each page confirms its one receipt.
:::

:::theorem "typed-gateway-registration" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, scoped-jobset-registration") (lean := "Hydra.Web.Jobsets.DurableService.gateway, Hydra.Web.Jobsets.DurableService.check, Hydra.Web.Jobsets.DurableService.registered_iff, Hydra.Web.Jobsets.DurableService.opened, Hydra.Web.Jobsets.DurableService.Uses.withField, Hydra.Web.Jobsets.DurableService.Resolved, Hydra.Web.Jobsets.DurableService.Candidate.withField, Hydra.Web.Jobsets.DurableService.candidate, Hydra.Web.Jobsets.DurableService.Candidate, Hydra.Web.Jobsets.DurableService.Recorded, Hydra.Web.Jobsets.DurableService.register_recorded, Hydra.Web.Jobsets.DurableService.retained_of_lookup, Hydra.Web.Jobsets.DurableService.register_retained, Hydra.Web.Jobsets.DurableService.opened_resolved, Hydra.Web.Jobsets.DurableService.Resolved.withField, Hydra.Web.Jobsets.DurableService.invalid_operation")
For a nonblank trigger token, the durable gateway returns a registration exactly when registration accepts a receipt matching the project, jobset, token and force flag and the gateway calls reconciliation on that receipt. The reply carries its invocation number and replay flag. Reconciliation can return false, so the reply alone gives no scheduling guarantee.

The proof traces acceptance to a scoped lookup or to an empty lookup followed by producer resolution and an Ensure call. Both paths check the exact force request bytes. Fresh acceptance requires the exact encoded candidate for the configured source, arguments, selections and resolved producer. A service extension keeps the same registry, adds one disjoint field and validates the entire object before encoding it. A racing replay may return the original binding instead. Looking up that same run after restart replays the receipt even if the jobset has since been disabled or removed.

After an empty lookup for a nonblank trigger, suppose the selected resolver would supply an operation token of any length other than 32 bytes. Registration either stops earlier because the jobset is disabled or returns an error at the resolver’s output state. The check precedes submission even with a service extension. Preserving the registry also requires lookup and resolution themselves to leave it unchanged.

The gateway supplies the scope and token when decoding a run. A misrouted registry could return another trigger's run with the same force flag. Attribution to the correct history still requires a faithful registry and route.
:::

:::theorem "http-gateway-dispatch" (parent := "jobset-web-implementation") (uses := "jobset-gateway-checked-reply, typed-gateway-registration") (lean := "Hydra.Web.Http.Observation.operation, Hydra.Web.Http.Observation.dispatch_outcome, Hydra.Web.Http.Observation.dispatch_exchange, Hydra.Web.Http.Observation.detail_iff, Hydra.Web.Http.Observation.registration_iff, Hydra.Web.Http.Observation.retry_registration, Hydra.Web.Http.Observation.exception_or_cut")
Between HTTP decoding and response encoding, the handler calls the service operation for the exact command and checks its reply. A present detail comes from that read with both names matching. A service exception yields unavailability. Every returned result admits a caller trace and a complete exchange between the projected endpoints. A caller that loses the response ends its session at the cut.

Suppose the durable handler returns a registration, even if the caller misses it. Retry the same project, jobset, nonblank token and force flag in a new session. If the new gateway looks up the same raw run under that key, it calls reconciliation with the identical receipt and returns the same invocation marked as replayed. The proof allows independent services and IO states. Preserving the keyed run, authenticating the caller and delivering the encoded reply remain external obligations.
:::

:::theorem "gateway-read-after-retry" (parent := "jobset-web-implementation") (uses := "http-gateway-dispatch, invoked-registration-history") (lean := "Hydra.Web.Jobsets.DurableService.Displayed, Hydra.Web.Jobsets.DurableService.readDetail, Hydra.Web.Jobsets.DurableService.absent, Hydra.Web.Jobsets.DurableService.detail_origin, Hydra.Web.Http.ReadRecovery.Serves, Hydra.Web.Http.ReadRecovery.Protects, Hydra.Web.Http.ReadRecovery.latest, Hydra.Web.Http.ReadRecovery.retry_and_detail, Hydra.Web.Http.ReadRecovery.unprotected")
Suppose the decoded trigger handler returned a registration, even if its caller missed the reply. Protect the exact scoped token, submission, attempt and launch binding behind that response. An exact retry at a covered lookup on another frontend replays the same invocation and calls the recovery hook with the same receipt.

At an independently covered latest read, a successful detail response for a still configured jobset contains the original invocation and its registered source or a strictly larger invocation number backed by an issued command in that scope. Current jobset settings can differ. This lower bound concerns the protected registration. A single permitted promotion can discard an entire unprotected history.

The provider must associate the original call and subsequent registry observations with the same logical history, justify the issued commands and enforce the applied prefix and writer fence. Routing traffic between healthy frontends supplies none of those guarantees. Handler availability, delivery and execution progress remain open.
:::

:::definition "remote-jobset-registration-recovery" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, jobset-recovery-no-skip, durable-jobset-evaluator-adapter, grpc-evaluation-start") (lean := "Hydra.Web.Jobsets.withRemoteService, Hydra.Web.Jobsets.Recovery.withPolling, Hydra.Web.Jobsets.Recovery.schedule, Hydra.Web.Jobsets.DurableService.inventoryPage, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open")
When the gateway coordinates execution itself, it reads a bounded page of durable trigger receipts at startup and on periodic sweeps. It rotates through configured scopes and fixes each traversal's cut at the latest invocation observed at its start. A cursor advances after the coordinator accepts a receipt for processing, recognizes a previous submission, or determines that the receipt lacks a binding it can serve. The gateway limits concurrent coordinators and leaves capacity for recovery when fresh trigger requests arrive. Completed reconciliation identities are cached within the process. A replacement can reconstruct them from the retained registration and report authorities.

When local coordinator capacity is full, the automatic sweep retains the exact deferred receipt and offers it again before scanning another scope. Once the receipt is accepted, its cursor advances and scope rotation resumes. An active task must eventually leave for capacity to become available. This priority applies within one gateway process.

For an unbound evaluator attempt, the coordinator uses the retained authority, profile binding, and operation token. A transient start or read failure leaves the registration available for another sweep. An open binding lets the gateway resume reading the existing producer, and a sealed binding lets it reconstruct realization registrations. The evaluator's atomic binding and the realization assignment guard control whether either action may launch. An unconfirmed realization can remain pending after its report prefix has been accounted for.

The no-skip theorem assumes exact retained pages and eventual local submission progress. Relating the concurrent gateway and database executions to that model remains a correspondence obligation. The page cursor still revisits retained history. A durable index of outstanding obligations, recovery of a lost producer after begin, and replacement of an authority require separate guarantees.
:::

## Remote registration and listener replacement

:::definition "native-grpc-endpoints" (parent := "jobset-web-implementation") (lean := "Hydra.Transport.Grpc.AddressResolver, Hydra.Transport.Grpc.systemResolve, Hydra.Transport.Grpc.Endpoint.authority, Hydra.Transport.Grpc.Endpoint.deadline, Hydra.Transport.Grpc.Endpoint.withConnectionBefore, Hydra.Transport.Grpc.Endpoint.callBefore, Hydra.Transport.Grpc.boundedUnaryResponse, Hydra.Transport.Grpc.listenH2c")
The native registry client resolves IPv4 and IPv6 literals directly and uses the system resolver for hostnames. The HTTP authority preserves the configured host and brackets IPv6 literals. Resolution, connection attempts, the HTTP/2 handshake and the call share one monotonic deadline. The client can try another address after TCP connection failure. Once connected it runs at most one action and closes its socket on exit. A lost reply leaves the remote effect uncertain. Any replay belongs to the caller's recovery policy.

The trigger registry, evaluator journal reads and protected mutations, and the native scheduler share a receive loop that accommodates fragmented responses. The bounded unary client allows one receive step per byte of the wire budget plus a final completion check. The connection enforces the byte limit and deadline independently.

The listener binds a numeric IPv4 or IPv6 address. The deployment must route every address to the intended logical authority and preserve its history. Individual application configurations can restrict the supported addresses further.
:::

:::definition "native-trigger-registry" (parent := "jobset-web-implementation") (uses := "scoped-jobset-registration, journal-invocation-namespace, native-grpc-endpoints") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.register, Hydra.Controller.JobsetRunRegistry.Grpc.client, Hydra.Controller.JobsetRunRegistry.Grpc.serveH2c")
The standalone native gRPC listener serves registration, point and latest reads, recovery pages, and a single-snapshot inventory using the same callable registry contract. Protobuf carries opaque scope, trigger, submission, and binding bytes. Each request and confirmed reply names the same logical registry and scope. The client rejects an unrelated receipt, a fresh receipt with a changed candidate, and a page that crosses its exclusive cursor or exceeds its count. Replay can return the originally bound candidate.

The server reports an unconfirmed operation when its backend raises an I/O error. It refuses an oversized reply as a whole, so a caller cannot mistake a partial page for the end of an inventory. A client can resolve a different physical listener for each call. The deployment keeps those listeners on the same durable writer or on a protected successor, and the backend still decides atomicity, recovery, and allocation.
:::

:::theorem "native-registration-handler" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, invoked-registration-history") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.Admitted, Hydra.Controller.JobsetRunRegistry.Grpc.registerHandler_eq, Hydra.Controller.JobsetRunRegistry.Grpc.registrationResponse, Hydra.Controller.JobsetRunRegistry.GrpcObservation.installed, Hydra.Controller.JobsetRunRegistry.GrpcObservation.invoked, Hydra.Controller.JobsetRunRegistry.GrpcObservation.unavailable, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Issued, Hydra.Controller.JobsetRunRegistry.GrpcObservation.incompatible, Hydra.Controller.JobsetRunRegistry.GrpcObservation.origin, Hydra.Controller.JobsetRunRegistry.GrpcObservation.Corresponds, Hydra.Controller.JobsetRunRegistry.GrpcObservation.replayed")
For an admitted Register request, the installed handler calls the registry with the decoded scope, trigger, submission and candidate. That call accounts for the handler's response over the same IO boundaries. An unavailable status here requires a registry IO error.

Take a promotion history whose appends cite supplied Register invocations. Each served row has a matching admitted invocation for its original binding. Its registry call either accepted that exact run or returned an IO error. A lone exhaustion, conflict, replay or acceptance of a different attempt cannot explain the append.

After protection, retry the same submission at a replacement representing the active writer. Assume its definitive answers agree with the registration model. A confirmed registry call must replay the original run even if the candidate changes. Encoding that reply can still fail on size.
:::

:::theorem "native-registration-client" (parent := "jobset-web-implementation") (uses := "native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.Grpc.DecodedReplay, Hydra.Controller.JobsetRunRegistry.Grpc.client_replay, Hydra.Controller.JobsetRunRegistry.Grpc.Unanswered, Hydra.Controller.JobsetRunRegistry.Grpc.client_uncertain")
Given a decoded replay for the trigger with the same submission, the client returns that run intact. A call ending in an IO error passes the error to the caller without a receipt.
:::

The deployment must relate actual invocations to the supplied history, justify their timing and distinctness and establish any commit after an unconfirmed call. Linking a handler response to a decoded client reply remains part of the {bpref "native-trigger-registry-refinement"}[transport obligation].

:::definition "web-native-trigger-registration" (parent := "jobset-web-implementation") (uses := "native-trigger-registry, remote-jobset-registration-recovery") (lean := "Hydra.Controller.SQLiteJobsetRunRegistry.openAttachedRegistry, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.open, Hydra.Web.Jobsets.withRemoteService")
The web gateway can use native listeners for its trigger registration, latest reads, and periodic recovery pages. Each listener opens the same SQLite registry as the gateway's direct completion and admission ports. The retained logical authority and correlation identity qualify the canonical local path. Each attached SQL operation compares that identity in the same transaction as its registration or read. Gateway startup still checks the original completion and evaluator admission policies against that database.

The gateway can retry an unconfirmed operation through another configured IPv4 loopback listener of the same history. It has no direct registration fallback in this configuration. The protected path and one writable copy are deployment premises. The attachment identifies the registry and uses its existing invocation allocation.
:::

:::theorem "routed-trigger-registration" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, native-registration-client, web-native-trigger-registration") (lean := "Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Attempts.deterministic, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Routed, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.Route.opened, Hydra.Controller.JobsetRunRegistry.ColocatedSQLite.gateway_registration")
Opening the route requires a successful startup lookup. Each lookup or Ensure reads the preferred listener slot and proceeds in cyclic order. An IO error advances to the next slot. Exhausting the slots returns the last error. A definitive answer, including a conflict, stops the search and updates the preference. Slots can repeat an address. For fixed slots, operation and starting IO state, the attempt sequence determines a unique result.

For a nonblank token, a successful gateway registration through this registry traces to a routed lookup that found the run or a miss followed by producer resolution and a routed Ensure. Ensure can start on a different slot from the lookup. Every retry of that Ensure invokes the client with the same candidate. An IO error may hide a commit, so attributing the reply to one history still requires the registry and transport assumptions.
:::

:::theorem "separate-trigger-registry-authority" (parent := "jobset-web-implementation") (uses := "web-native-trigger-registration, durable-journal-invocation-allocation, scoped-jobset-registration") (tags := "open-obligation")
*Open obligation.* Let trigger registration and work admission use separate persistence services. Establish how a gateway observes an immutable admission policy before it registers work and how completion recovers the resulting scoped registration through interrupted calls and backend replacement. Define which authority can initialize or change policies in the presence of accepted triggers. Account for invocation allocation across all journals reachable from either service. The current attached SQLite composition uses one database for these checks.
:::

## Identifying a run across independent registries

:::definition "registry-invocation-ranges" (parent := "jobset-web-implementation") (uses := "disjoint-invocation-allocation, native-trigger-registry") (lean := "Hydra.Controller.JobsetRunRegistry.Allocation.reserve, Hydra.Controller.SQLiteJobsetRunRegistry.openWithRange, Hydra.Controller.PostgresJobsetRunRegistry.openWithRange")
Two standalone registries can issue invocation numbers for one evaluator without consulting each other on every trigger. Each adapter takes a {bpref "disjoint-invocation-allocation"}[checked allocation]. Both must use the same assignment of disjoint intervals to owners. Each stores its own owner and the canonical assignment before allocating a key. An owner issues positive signed 64-bit keys in its inclusive interval. Exhaustion stops new registrations. An exact retry can still recover the first receipt.

Both adapters reject a changed assignment and refuse to assign an interval over a used registry. Two fresh databases given the same owner would still issue the same first key. Operators must preserve one writable history per owner, distribute one assignment and retire incompatible readers and writers. The attached gateway continues to use the allocator in its own database.
:::

:::theorem "reserved-registration-history" (parent := "jobset-web-implementation") (uses := "registry-invocation-ranges, jobset-registration-service, invocation-history, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.register, Hydra.Protocol.JobsetRegistration.AllocationHistory.recover, Hydra.Protocol.JobsetRegistration.AllocationHistory.next_number, Hydra.Protocol.JobsetRegistration.AllocationHistory.exhausted_iff, Hydra.Protocol.JobsetRegistration.AllocationHistory.in_assignment, Hydra.Protocol.JobsetRegistration.AllocationHistory.originating_call, Hydra.Protocol.JobsetRegistration.AllocationHistory.returned_run, Hydra.Protocol.JobsetRegistration.AllocationHistory.same_invocation, Hydra.Protocol.JobsetRegistration.AllocationHistory.protected_retry")
In the reserved allocation model an empty registry starts at its lower bound. The next number thereafter is one above the greatest retained invocation across all its scopes. Every retained key lies within the owner's interval. Exhaustion refuses only new triggers.

Fix a serial order explaining the observed calls. Each retained binding comes from a submitted candidate, even if the caller missed its reply. Every acceptance or replay identifies a retained run for that scoped trigger and submission. Suppose all owners use the same checked assignment and the two histories compared at any one owner are prefixes of a common history. Equal invocation numbers then identify the same owner, scoped trigger and run.

Once the command prefix containing a run is protected, every subsequent serving view in the promotion model retains that run under the same assignment. Retrying the original submission at the active writer replays it even with a different candidate.
:::

:::theorem "registration-order-fork" (parent := "jobset-web-implementation") (uses := "reserved-registration-history") (lean := "Hydra.Protocol.JobsetRegistration.AllocationHistory.incompatible_orders")
Give one owner a single number and two unanswered calls in different scopes. Either call can win that number in a serial order explaining both calls. Explaining each cut separately would allow the two cuts to disagree on which scope owns the key.
:::

:::theorem "registration-selection-recovery" (parent := "jobset-web-implementation") (uses := "reserved-registration-history, ordered-runtime-hidden-receipt, realization-registration-replay") (lean := "Hydra.Protocol.JobsetRegistration.Realization.Receipt, Hydra.Protocol.JobsetRegistration.Realization.recover_selection, Hydra.Protocol.JobsetRegistration.Realization.Receipt.same_key")
Protect the registration prefix containing a scoped trigger. Suppose the realization registry also recorded an intent under that run’s parent attempt, even if the caller lost its receipt. After promotion the serving view still contains the original run. Retrying at the writer replays that run even with new candidate inputs. Changing the submission at the same trigger conflicts. Repeating the same origin, ordinal and evidence recovers its original completion key after intervening registrations, even when no new keys remain.

Within one valid realization registry, the request number and generation together determine the registration owner, scoped trigger, run, segmented job name, output selection, ordinal and evidence. The owners use one checked range assignment. Observations at the same owner must lie on one history.

For example, two scopes can submit the same token and select the same output. If each starts an independent realization registry at zero, both can receive request zero at generation zero. Forking the registration order can also assign the same parent invocation to either scope. The application must justify the original parent, accepted report and stored evidence. A replacement producer can have a different attempt. The proof supplies no execution or publication observation.
:::

:::theorem "durable-journal-invocation-allocation" (parent := "jobset-web-implementation") (uses := "journal-invocation-namespace, remote-jobset-registration-recovery, durable-evaluation-operation-attribution, registration-order-fork") (tags := "open-obligation")
*Open obligation.* Give every accepted trigger a durable invocation key that distinguishes it from all other triggers that can reach the same journal. Retain admission under the original allocator and bind each launch and retry to its original key and serving authority. A shared allocator serializes acquisition for its key space. If acquisition uses a separate service, a lost reply must be recoverable under the same allocator and trigger identity.

The fixed-writer registry shares a sequence across jobsets. Separate registries may instead use separate journals or the disjoint intervals above. Prove that every path to a shared journal honors that assignment through failover, including recovery from a lost reply. Numerical order across intervals does not order the commits.
:::

## Reading a scheduled evaluation and its builds

:::definition "web-named-queue" (parent := "jobset-web-implementation") (uses := "typed-gateway-registration, durable-jobset-evaluator-adapter, headless-named-capacity-admission, named-report-checkpoint, headless-named-realization-consumer") (lean := "Hydra.Web.Jobsets.DurableService.withField, Hydra.Web.Jobsets.NamedQueue.enroll, Hydra.Web.Jobsets.NamedQueue.openSQLite, Hydra.Controller.DurableQueue.SQLiteIdentity.pin, Hydra.Controller.DurableQueue.SQLiteIdentity.checkLedger, Hydra.Controller.DurableQueue.Capacity.Mode.descriptor, Hydra.Controller.DurableQueue.run, Hydra.Controller.EvaluationEnrollment.expand, Hydra.Controller.SQLiteRealizationRegistration.byAttempt, Hydra.Web.Jobsets.openRemoteService, Hydra.Web.Jobsets.withRemoteService, Hydra.Controller.EvaluationEnrollment.Schedule, Hydra.Controller.EvaluationEnrollment.Schedule.decode, Hydra.Controller.EvaluationEnrollment.Schedule.validate, Hydra.Web.Jobsets.NamedQueue.winner")
With `remote.namedQueue` the gateway registers triggers and observes the evaluator journal and worker decisions. The scheduler and its consumers initiate evaluation, register selected work and drive the worker.

For a fresh trigger the gateway adds one field to the launch binding. With `evaluationPlacement` the producer fixes the journal authority. With `evaluationPlacements` the gateway leaves that authority unset and records an ordered, nonempty roster. The roster requires distinct provisioned journal identities, worker names and grant operations. Each entry specifies a claimant and named demand. All alternatives share the profile, source binding, operation token and selections. This mode excludes sharding and branch inventory.

The decoder rejects extra placement fields, including attempts to override the producer. At startup the gateway checks that every offered route yields the same profile binding. Before registration it checks every offer at the largest supported invocation. The queue expands the retained binding at the allocated attempt. A profile comparison cannot establish that the endpoints use the same inputs or that a journal identity has just one writable history.

Before the first enrollment the gateway binds the SQLite registry to the named pool and limits and pins the ledger's reservation identity in the registration database. Installing the pin requires both registration tables to be empty. A replacement can reopen the same binding after enrollment. A fresh ledger at the same path has a different identity and is refused.

The scheduler checks the pin at startup. Named admission checks again after matching the enrollment and before submitting a grant, including when retrying a pending proposal. This second check covers a scheduler that opened the empty source before the gateway installed the pin. A unit queue rejects placements carrying named demand. The deployment must protect one writable history for each identity.

For a scheduled read the gateway looks up the scoped trigger and compares the force request, allocated attempt and launch binding. It reconstructs the original grant requests, including claimant and demand, and reads their historical receipts. If every receipt is absent or refused, the run remains pending for this read. With one unambiguous grant it uses the winning authority for journal reads and the same grant for report citations and accounting, even after settlement. Changing the configured offers cannot replace a missing journal.

For each selected intent the gateway checks the original evaluator grant, assignment, producer binding, report ordinal, segmented name and requested output against the retained trigger and citation. A launch claim leaves the build pending until a terminal decision is observed. The terminal `Authorized.Entry` keeps the outcome and assignment together. On success it identifies the winning assignment without supplying a worker output path. A configured {bpref "scheduled-result-reader"}[result reader] can separately ask the winning worker for its observation. Recovery also requires preservation of the evaluator journal. This route leaves publication and end-to-end {bpref "web-jobset-publication"}[workflow correspondence] open.
:::

:::theorem "scheduled-evaluator-selection" (parent := "jobset-web-implementation") (uses := "web-named-queue, named-capacity-evaluator-dispatch, read-only-grant-receipt") (lean := "Hydra.Controller.EvaluationEnrollment.GrantRead, Hydra.Controller.EvaluationEnrollment.SelectedGrant, Hydra.Controller.EvaluationEnrollment.selectGrant, Hydra.Controller.EvaluationEnrollment.Unassigned, Hydra.Controller.EvaluationEnrollment.selectGrant_none, Hydra.Controller.EvaluationEnrollment.selectGrant_some, Hydra.Controller.EvaluationEnrollment.created, Hydra.Controller.EvaluationEnrollment.roster_created, Hydra.Controller.EvaluationEnrollment.GrantOffer, Hydra.Controller.EvaluationEnrollment.grantOffer, Hydra.Controller.EvaluationEnrollment.Compatible, Hydra.Controller.EvaluationEnrollment.compatible_offer, Hydra.Controller.EvaluationEnrollment.readAt, Hydra.Controller.EvaluationEnrollment.selected_work, Hydra.Controller.EvaluationEnrollment.relabelled")
The selector returns no assignment exactly when all original grant lookups were absent or refused. It selects a journal, grant operation and assignment exactly when one lookup grants them and every other lookup was absent or refused. A conflict, a claimant mismatch or a second grant is an error, even if two positive replies agree.

A successful roster construction uses a provisioned authority and yields exactly the descriptor that the single-journal constructor would create for the same inputs. The gateway derives each journal label from the charged descriptor it uses for lookup. A separately supplied label could redirect a genuine receipt. In a protected roster, let each named request expect no prior assignment and decode to the work constructed from its provisioned journal and the common registration. Interpret each distinct grant operation at its own ledger observation. The selected record then binds that exact request to the assignment. Its work targets the selected protected journal and preserves the invocation and attempt number, profile name, profile bytes, operation token and attributed journal source.

Establish separately that the roster is complete, the codecs preserve the work and each lookup reports the corresponding ledger observation. The scan alone gives no common snapshot, current dispatch permission or agreement between evaluators about their reports. Replacing a granted attempt is a separate operation.
:::

:::theorem "scheduled-journal-route" (parent := "jobset-web-implementation") (uses := "scheduled-evaluator-selection, durable-jobset-evaluator-adapter") (lean := "Hydra.Web.Jobsets.IetsDurableEvaluator.no_default, Hydra.Web.Jobsets.IetsDurableEvaluator.observer_available")
A registered run without a journal authority matches no direct route in the Iets adapter. Given a winning authority, the scheduled observer marks a route eligible exactly when the run has an operation token and no shards, the route names the winner, and either the retained authority names that same route or the authority was left open and the route name passes the journal identity check.

This checks routing eligibility. It assumes the caller supplies the actual grant. It does not establish endpoint identity, availability, journal contents or the correspondence between the ledger and the submitted alternatives.
:::

:::theorem "scheduled-journal-observation" (parent := "jobset-web-implementation") (uses := "scheduled-journal-route, runtime-page-delivery, remote-evaluation-page-exchange") (lean := "Hydra.Web.Jobsets.RemoteEvaluator.inspect, Hydra.Web.Jobsets.NamedQueue.registeredOffers, Hydra.Web.Jobsets.NamedQueue.readAssignment, Hydra.Web.Jobsets.ScheduledRead.winner_iff, Hydra.Web.Jobsets.ScheduledRead.waiting_iff, Hydra.Web.Jobsets.ScheduledRead.sealed, Hydra.Web.Jobsets.ScheduledRead.attributed")
Given a successful read of the registered offers, the scheduled gateway returns no assignment exactly when the ordered receipt scan completes with only absent or rejected comparisons. That branch returns at the end of the scan, before the report callback or any journal read. A grant missed during the scan can already exist by then.

For a roster trigger with no fixed authority, observing a seal requires a unique positive scan entry, a successful report callback for that grant and a connection to the sole matching route. The resulting session keeps the original receipt and source. Its protected reader returned an accepted page for that attempt and source at ordinal zero with limit one. The typed reply and projected exchange carry this same decoded page and marker. A seal for two reports can arrive on a page containing just the first.

If the roster is compatible with the original profile, binding and operation token and positive lookups reflect ledger states admitted by the deployment, the winning charged request at such a state names the protected journal, attempt, token and source observed by the session. This requires no simultaneous snapshot or continuing dispatch rights. Correspondence of the registry, ledger, report callback and remote reader to actual histories remains external, as do delivery and complete report accounting.
:::

### Which output path can the gateway display?

:::theorem "scheduled-report-path" (parent := "jobset-web-implementation") (uses := "web-named-queue") (lean := "Hydra.Jobset.Build.scheduled, Hydra.Jobset.Build.scheduled_path")
For a successful scheduled selection, the report alone can supply a path beside the derivation. `reportedPath` equals a given string exactly when the decision is successful, precisely one entry matches the selected output name, and that entry supplies that absolute path. An unresolved entry leaves `reportedPath` empty even if a worker has since built the output. This report-only constructor leaves `outputPath` and `publication` empty.

The caller must supply the report entries and decision for this invocation and selection. The constructor cannot certify the bytes, their current presence in a store or a publication destination.
:::

:::definition "scheduled-result-reader" (parent := "jobset-web-implementation") (uses := "web-named-queue, native-grpc-endpoints") (lean := "Hydra.Completion.ResourceReservedSQLite.successfulDispatch, Hydra.Web.Jobsets.NamedResult.Query, Hydra.Web.Jobsets.NamedResult.Reader")
For a successful realization the optional `resultWorkers` reader looks up the winner, even after slot release. Its SQLite query checks the pinned ledger lineage, active worker scope, generation and successful state together. The gateway checks the winning assignment against the completion observation, selects the configured claimant route and asks only for an observation. The probe issues no bind, launch or settlement. Unavailable evidence leaves the report and status intact.
:::

:::theorem "scheduled-worker-result" (parent := "jobset-web-implementation") (uses := "scheduled-result-reader, scheduled-report-path, worker-result-origin") (lean := "Hydra.Web.Jobsets.NamedResult.agrees, Hydra.Web.Jobsets.NamedResult.Result, Hydra.Web.Jobsets.NamedResult.Query.build, Hydra.Web.Jobsets.NamedResult.Query.displayed, Hydra.Web.Jobsets.NamedResult.Result.supported, Hydra.Web.Jobsets.NamedResult.probe, Hydra.Web.Jobsets.NamedResult.observed, Hydra.Web.Jobsets.NamedResult.interpreted")
For a successful selection the result constructor supplies `outputPath` exactly from the worker result, preserving status and `reportedPath` and leaving publication empty. An accepted result agrees on the request generation, assignment, derivation and output name. The grant descriptor must agree with the unique report entry for that output. A known literal must equal the worker path. A floating entry can acquire a path from the worker.

A positive probe through the gRPC client requires a successful unary observation under the supplied scope and full dispatch. If the corresponding worker interpreter served that reply, its observation returned a bundle with exactly that named output and path. The registry must attribute the segmented job name, report and request key to this invocation. The ledger must supply the authentic winner and the route must reach the intended protected worker. Delivery, recovery after restart and continued presence of the output remain external obligations.
:::

## Realization and publication through the gateway

The {ref "named-queue-deployment"}[scheduled queue] and the gateway’s own worker routes use different completion policies. For opt-in retention on the dynamic SQLite route, see {bpref "native-retained-publication"}[publication recovery] and the {ref "managed-publication-checks"}[gateway replacement test].

:::definition "shared-gateway-realization" (parent := "jobset-web-implementation") (uses := "shared-evidenced-realization-lease, durable-worker-launch-permission, remote-jobset-registration-recovery") (lean := "Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.acquire, Hydra.Controller.SharedRealization.Lease.complete")
Gateways using one SQLite registry can opt into a shared unit pool for synchronous realization calls. The reserved ledger binds a registered generation and its exact dispatch before charging a slot. A separate durable claim permits one gateway to issue that call. Replaying a grant or reading an existing claim confers no launch permission. On a capacity refusal the coordinator returns the registration to periodic reconciliation. A checked synchronous realization response releases the slot. A pre-dispatch rejection can also release it because it establishes that nothing launched.

An unavailable realization reply leaves the slot charged across process replacement. The pool accounts for gateway-issued requests. Accounting for independent daemon work and enforcing a common pool across database promotion require separate evidence. The cross-process fixture submits an additional request against the last held slot, checks replay and conflicting dispatch proposals, and reopens after an unconfirmed request.
:::

:::definition "shared-gateway-historical-realizations" (parent := "jobset-web-implementation") (uses := "shared-gateway-realization, nix-realization-observations, realization-dispatch-binding") (lean := "Hydra.Web.Jobsets.SharedResult.complete, Hydra.Web.Jobsets.SharedResult.observe, Hydra.Web.Jobsets.SharedResult.recover, Hydra.Controller.SharedRealization.Pool.terminalDispatch")
The direct shared gateway commits the worker scope, worker name when known, and selected path from the checked build response in the same guarded decision as success. The configured dispatcher associates the worker name with the bundle's store selector when it observes the build. The receipt keeps that selector and the historical name. A replacement reads the exact winning grant and verifies that the receipt names that generation and dispatch. It can finish releasing the slot from the original decision without issuing the call again. A held grant awaiting terminal evidence stays pending and eligible for another reconciliation pass. An inconsistent terminal receipt remains a gateway diagnostic.

The HTTP response projects the historical name and path and leaves the publication field empty. A client seeking current output availability needs a current store or publication observation. The versioned completion binding refuses an older status-only shared registry at startup. That refusal preserves its original data and launch history. A test submits a receipt from a different generation and confirms that it cannot supply a result projection or justify release. The mixed and ordinary shard fixtures replace the gateway after the left build succeeds and require its original worker and path while the right evaluator is still gated.
:::

:::definition "web-native-worker-realization" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, controller-worker-dispatch, exact-worker-launch-descriptor, sql-unit-reserved-grants, postgres-managed-worker-launches") (lean := "Hydra.Web.Jobsets.withRemoteService, Hydra.Web.Jobsets.NativeWorker.Config.binding, Hydra.Web.Jobsets.NativeWorker.openWith, Hydra.Web.Jobsets.NativeWorker.openSQLite, Hydra.Web.Jobsets.NativeWorker.openPostgres, Hydra.Web.Jobsets.PostgresMode.bind, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observe")
The optional gateway route maps an admitted derivation and named output to a fixed worker profile and output path. The configured SQLite or fixed-writer PostgreSQL registration authority binds the versioned route and effective source store before the gateway accepts work. The gateway grants a reservation with the exact launch descriptor and leaves consumption to the native worker. A gateway configured for ordinary or direct shared execution, or with a conflicting route, cannot attach to the same registry. Dial, HTTP/2 handshake, and reply wait share a bounded deadline for each worker command.

For a single evaluator the gateway can revisit a confirmed selection while it is still consuming reports. If a native worker request fails, including when completion or retirement is unconfirmed, the gateway waits two seconds and retries the same intent and key while consumption continues. A worker that claimed a launch before its result was available can therefore supply the result before the evaluator seals. Once report consumption ends, the ordinary recovery sweep handles outstanding retries. A terminal result leaves the hold charged until the worker separately establishes physical quiescence.

The gateway re-reads the exact held dispatch before advancing the worker and again before proposing a result for the admitted derivation and output. The worker's own guard covers changes after the gateway read. A fresh gateway recovers the path only when the exact retained grant matches the terminal assignment. Lost replies and unconfirmed physical retirement return the grant to reconciliation. In fixed-writer PostgreSQL mode the gateway uses one explicit libpq service for registration, mode checks, and the launch authority shared with the worker. The {bpref "web-routed-worker-realization"}[routed composition] adds cooperative writer handoff.

The PostgreSQL managed-worker route currently commits status. A separate {bpref "web-dynamic-worker-realization"}[SQLite evidenced route] recovers the selected artifact for previously unseen derivations. Its {bpref "native-retained-publication"}[publication option] checks retention separately at the chosen destination. Dynamic placement and deployment-wide {bpref "controller-worker-trace-refinement"}[trace correspondence] remain open.
:::

:::definition "web-dynamic-worker-realization" (parent := "jobset-web-implementation") (uses := "remote-jobset-registration-recovery, fresh-scoped-worker-start, native-evidenced-result, sql-unit-reserved-grants") (lean := "Hydra.Web.Jobsets.NativeWorker.Config.evidenceBinding, Hydra.Web.Jobsets.SQLiteMode.bindEvidencedWorker, Hydra.Web.Jobsets.NativeWorker.openSQLite, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observe")
A gateway can admit successive derivations using one provisioned origin, target, and set of supported systems. The gateway checks the selected graph before making a fresh grant. The worker repeats that check before claiming it. An accepted grant retains the exact derivation, output name, route, and any output path already supplied by evaluation. The worker and gateway use the same evidenced SQLite authority. A separate identity retained by that authority guards every native call, including when another database has coincident grant fields.

The worker records its checked artifact atomically with terminal success. After a lost completion reply, a fresh gateway matches the terminal assignment with the original grant and reads its exact receipt. This observation works with the worker offline or the recorded output collected. The output shown by the gateway is historical. Current availability and release of the physical reservation require their respective evidence. The registry binds one fixed endpoint and scope. PostgreSQL, endpoint migration, and fleet placement retain their separate obligations.
:::

:::definition "native-retained-publication" (parent := "jobset-web-implementation") (uses := "web-dynamic-worker-realization, worker-ledger-continuity, nix-verified-output-transfer, nix-retention-registry") (lean := "Hydra.Controller.NativePublication.readCompleted, Hydra.Controller.NativePublication.Journal.read, Hydra.Controller.NativePublication.publish, Hydra.Store.Retention.Registry.matchesReference, Hydra.Controller.NativePublication.observe, Hydra.Controller.NativePublication.Current.exactRoot, Hydra.Controller.NativePublication.SQLite.openJournal, Hydra.Web.Jobsets.NativeWorker.Pool.advance, Hydra.Web.Jobsets.NativeWorker.Pool.observePublication")
The evidenced SQLite route can publish a historical native success to a retaining Nix store. The publication journal checks the completed result's ledger family and identity. SQLite reads and commits each require the matching terminal success, winning assignment, operation, claimant, descriptor and worker receipt in that pinned ledger. Only a matching success without a reference counts as unpublished.

Recovery can resume a prepared root. After a lost commit reply, replay checks the durable reference, destination policy and expected artifact without contacting the source or reinstating a missing root. A separate current observation checks the canonical reference and registered retention. The destination check compares the selected root path, NAR hash and size with the worker's receipt. If the indirect root disappears, the gateway withholds the published path even when the bytes remain. Historical success survives, and physical capacity still requires independent settlement.

The worker receipt binds the selected root. Transfer compares the full closures at the origin and receiver when copying. Each publication authority sharing a root directory needs a unique namespace. Bind the destination policy before dispatch. The deployment must preserve the source dependencies since realization, the meaning of the store selectors and the protected root directory. A current observation gives no guarantee about future retention.
:::

### Replacing a worker or moving its endpoint

:::theorem "native-web-retirement-authority" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, stale-attempt-after-replacement, guarded-completion-preserves-decisions") (lean := "Hydra.Web.Jobsets.NativeWorker.permitsRetirement, Hydra.Web.Jobsets.NativeWorker.retirement_has_no_later_first_commit")
The gateway can seek retirement of the exact recovered hold after observing its terminal generation or a strictly later assignment. In every later finite history of the same completion authority, that older assignment cannot commit a first decision. A pending successor can keep its own held slot while the worker checks the original occurrence for quiescence. The logical cutoff supplies no physical settlement evidence.
:::

:::definition "movable-native-worker-endpoint" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, exact-worker-launch-descriptor") (lean := "Hydra.Web.Jobsets.NativeWorker.Config.movableBinding, Hydra.Web.Jobsets.SQLiteMode.bindMovableWorker, Hydra.Agent.ReservationScope.observeSQLite, Hydra.Agent.Grpc.RouteAuthority, Hydra.Agent.ReservationScope.permits_scoped_iff")
The opt-in SQLite gateway retains the logical worker, exact profiles, origin, store directory, pool, quota, and claimant. Its address only supplies the route for the next native control command. Activation records a scope identity in the reservation database. A legacy upgrade checks the exact previous policy, including its old endpoint, in the same transaction. Existing grant and launch records keep their original bytes and identifiers.

The worker reads the scope from the ledger that supplies its own reservations. Each native command must carry that scope and name the retained claimant before the worker checks its exact launch descriptor and dispatch. The client checks that the reply echoes the same scope and command. Lean proves the equality check for scoped calls. Reaching a worker that uses a different ledger can leave a held grant pending even when the new ledger has coincident grant fields. The scope identifies the protected ledger and helps correlate commands. Transport authentication and fencing independently writable copies of the same ledger require separate mechanisms.
:::

:::definition "web-routed-worker-realization" (parent := "jobset-web-implementation") (uses := "web-native-worker-realization, postgres-routed-launch-authority") (lean := "Hydra.Web.Jobsets.openRemoteService, Hydra.Web.Jobsets.NativeWorker.openWith, Hydra.Web.Jobsets.PostgresMode.bind, Hydra.Agent.RecoveryPostgres.Routing.openPool")
The routed gateway sends trigger, realization registration, scoped completion, and native worker launch-authority calls through the configured PostgreSQL route. Its persisted mode binds that scope and the native worker configuration. Gateway, supervisor, and detached executor share the protected route authority. The cooperative handoff fixture exercises one direct promotion with a live managed worker. Its execution boundary stays on the worker. The {bpref "database-failover-refinement"}[database history] and {bpref "postgres-worker-launch-refinement"}[launch and settlement correspondence] remain open. See {ref "routed-realization-deployment"}[routed deployment].
:::

:::theorem "realization-dispatch-binding" (parent := "jobset-web-implementation") (uses := "realization-registration-replay") (lean := "Hydra.Controller.PublicationDispatch.Description.encode_eq_retainedFormat, Hydra.Controller.PublicationDispatch.Description.matches_unique")
The typed description of a realization dispatch retains its derivation, evaluator store, report ordinal, segmented name, selected output, and expected path. It encodes to the original retained format, and a retained descriptor can match only one such description.
:::

### Attributing a published result

:::theorem "publication-grant-attribution" (parent := "jobset-web-implementation") (uses := "realization-dispatch-binding, shared-evidenced-realization-lease, retained-publication-runner") (lean := "Hydra.Controller.PublicationDispatch.propose_refuses_mismatch")
The reserved publication gate compares the typed description with the original grant. A mismatch refuses the operation before transfer or preparation recovery. The fresh gateway path takes the generation and dispatch together from its acquired lease. The recovery path obtains the dispatch from the original grant receipt.
:::

:::definition "gateway-retained-publication" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, nix-retained-publication-composition, nix-verified-output-transfer, publication-grant-attribution") (lean := "Hydra.Web.Jobsets.ObservedRealization, Hydra.Web.Jobsets.Runtime.observeBundle, Hydra.Completion.SQLiteEvidence.openFresh, Hydra.Store.VerifiedTransfer.copyObserved, Hydra.Web.Jobsets.SQLiteMode.bind, Hydra.Web.Jobsets.Publication.openGateway, Hydra.Web.Jobsets.Publication.Gateway.complete, Hydra.Web.Jobsets.Publication.Gateway.resume, Hydra.Web.Jobsets.Publication.Destination.propose, Hydra.Web.Jobsets.Publication.Destination.recover, Hydra.Web.Jobsets.Publication.Destination.read")
The gateway can select a colocated Nix destination for an unused SQLite registry. The registry remembers the completion policy and exact destination binding. The first grant hands off one admitted derivation and named output. The gateway checks agreement with the accepted report, observes the verified closure from the configured worker, verifies the same closure at the destination, and registers its retention before the guarded history records success.

A repeated assignment can resume an existing preparation. If the original reply was lost before a preparation existed, the assignment remains pending. The point observation after restart gives the exact destination output path when its retained closure can still be verified. The historical success remains visible when that verification fails. The deployment supplies coherent worker and receiving store observations, attribution of the named output to its producing attempt, and preservation of the protected root directory. The gateway has no release authority. See {ref "remote-evaluator-deployment"}[remote deployment].

With shared reservations enabled, the gateway uses one authority for the slot, single-use launch, and evidenced decision. A durable preparation attests to an already returned realization and can be resumed before the guarded success. The held slot remains charged until exact settlement. Recovery preserves the slot when neither a prepared result nor a terminal receipt establishes a completed call. Physical effects outside the returned gateway call still require independent evidence.
:::

# Recoverable dispatch runner

:::group "recoverable-dispatch-implementation"
Recoverable dispatch runner
:::

:::definition "prepared-reserved-grant" (parent := "recoverable-dispatch-implementation") (uses := "grant-proposal-journal-interface, reserved-grant-runtime-trace, read-only-grant-receipt") (lean := "Hydra.Controller.PreparedGrant.run, Hydra.Controller.PreparedGrant.Result, Hydra.Controller.PreparedGrant.recoverReceipt")
The controller prepares the exact call before invoking the reservation authority. A settled preparation returns its historical receipt. An unsettled exact preparation submits the call and records settlement only for a returned comparison receipt. It exposes uncertainty separately at preparation, submission, and settlement. A replacement can present a pending call without recomputing its arguments, using the original logical authority.

A pending call may still be the first submission. The caller must establish that its authorization remains valid through the comparison or use an authority that rechecks it at commit. This operation processes one proposal. Choosing which work to propose and when to retry remains a scheduling policy.

A controller recovering a receipt without submitting work uses the read-only path. It checks the exact durable preparation, looks for its comparison at the original logical authority, and records settlement when it finds the exact receipt. An unrecorded result describes the read snapshot. An outstanding submission can still commit later.
:::

:::definition "completion-execution-view" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-completion-store, unit-reserved-completion-store") (lean := "Hydra.Completion.RecoverableStore.execution, Hydra.Completion.ReservedStore.execution")
Both stores supply the `Execution` capability for dispatch lookup and guarded resolution. The reserved store's lookup selects current pending assignments with a hold. The caller acquires grants and settles physical work through separate operations.
:::

:::definition "recoverable-generation-runner" (parent := "recoverable-dispatch-implementation") (uses := "completion-execution-view, current-dispatch-recovery") (lean := "Hydra.Controller.Recoverable.runClassified, Hydra.Controller.Recoverable.ClassifiedResult, Hydra.Controller.Recoverable.runWith, Hydra.Controller.Recoverable.runOne, Hydra.Controller.Recoverable.Result")
The runner is generic in operation identity, claimant, work descriptor, and evidence. The caller supplies an execution capability, one known request generation, and a work action for the recorded claimant. The runner reads the pending dispatch and passes its descriptor and assignment to that action. With evidence available, `runClassified` asks the caller's policy to propose a terminal outcome or abstain. Missing evidence, abstention, and work or policy I/O errors leave resolution unattempted.
Resolution checks the original claimant and assignment. A replacement can make the proposal stale. The returned result includes the exact proposed outcome whenever resolution was attempted, including a stale receipt or an I/O error that leaves commitment uncertain. This is an in-process observation. Recovering the submitted command after process loss requires durable command evidence. `runWith` retains the Boolean success policy and returns the original stage result. `runOne` supplies the ordinary store's execution capability.
The policy establishes the conditions it actually checks. Concurrent runs and retries can repeat physical effects. Capacity settlement is separate, and a mutable destination needs its own authority check when obsolete attempts can affect it. Recovering publication evidence after a lost response requires the richer completion signature and a backend that persists it.
:::

:::definition "retained-publication-runner" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, completion-without-publication") (lean := "Hydra.Controller.RetainedPublication.Retention, Hydra.Controller.RetainedPublication.run, Hydra.Controller.RetainedPublication.read")
The guarded runner prepares durable retention for the exact work dispatch before proposing success. The persisted success reference can recover the original binding after a lost reply. Reading a historical success and checking present retention produce distinct observations. The {bpref "gateway-retained-publication"}[SQLite web gateway] displays those observations separately. Reclamation from the gateway requires a deployment policy for outstanding completion authority and consumer holds.
:::

## Recovering notification acknowledgements

Use {bpref "notification-subscriber-recovery"}[one key per subscriber and event]. A wake-up can prompt a sweep. The sender still needs a complete inventory and an independent recipient history.

:::definition "notification-reconciliation-runner" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract") (lean := "Hydra.Controller.Notifications.reconcile")
The runner orders the supplied authoritative inventory with optional wake-up hints. It retains a receiver acknowledgement through the journal port and exposes an uncertain step for reconciliation. A deployment must establish the {bpref "notification-backend-refinement"}[persistence and receiver correspondence].
:::

:::theorem "notification-hint-journal-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-reconciliation-runner, independent-notification-orders") (lean := "Hydra.Controller.Notifications.verified_batch_perm, Hydra.Controller.Notifications.hint_order_preserves_journal, Hydra.Controller.Notifications.conflicting_receipts_are_order_sensitive")
In the reference implementation of notification journal writes, every order of an inventory with unique keys records the same bindings and exact receipts when receipt evidence for each row is fixed. Hint loss, duplication, reordering, and stale identifiers leave this observation invariant. Submitting conflicting receipts for one identity can change the retained result because the journal keeps the first one accepted.
An executable run of the reconciliation runner exercised three attempt orders, each with two independently supplied receipts and one missing receipt. A receiver that instead generates a receipt from its global contact order gave different journal contents. The checked law applies once the verified receipt observations are fixed. Connecting that premise to arbitrary receiver effects and failures remains a backend obligation.
:::

## Bounded reconciliation

:::definition "bounded-dispatch-reconciliation" (parent := "recoverable-dispatch-implementation") (uses := "current-grant-discovery-interface, recoverable-generation-runner") (lean := "Hydra.Controller.Reconcile.runWith, Hydra.Controller.Reconcile.run, Hydra.Controller.Reconcile.SweepError")
One sweep reads the supplied inventory once and keeps the first occurrence of each generation key. A pool of at most the requested number of local tasks works through that inventory. Newly visible keys can enter a later sweep. Each task reads the generation's current dispatch through the supplied execution capability and uses the runner's work and evidence callbacks. The sweep waits for its tasks and returns results in first-seen key order. The `run` entry point uses ordinary recoverable discovery and execution.
An empty inventory succeeds. A zero task limit is rejected before discovery, and a failed discovery returns a separate error. Individual results may report work failure or the absence of a current dispatch. With reserved execution, a generation settled after inventory may have no dispatch at lookup. A replacement during work can make the original resolution stale while both holds remain charged. The local bound applies to one sweep. Fairness across sweeps, duplicate physical launches, and global resource capacity need separate guarantees.
:::

## Standing evaluation on a supplied snapshot

:::theorem "standing-evaluation-snapshot-plan" (parent := "recoverable-dispatch-implementation") (uses := "standing-policy-reconciliation") (lean := "Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines, Hydra.Controller.StandingEvaluation.mem_plan, Hydra.Controller.StandingEvaluation.RegistrationResult.descriptor")
When the finite snapshot gives exactly the source pairs from results accepted by one evidence rule for the scope, its outstanding list denotes the outstanding standing demand. Each request can apply its own test to the paired occurrence and effective inputs. A plan selects exactly the outstanding requests that permit the original source pair of the supplied resolved input. The plan describes that snapshot, and a later decision still checks current demand and authority.
A registration receipt carrying a key and attempt supplies the descriptor for that original resolved input. Conflict or exhaustion supplies no descriptor. A backend still has to establish the committed snapshot and durable registration guarantees.
:::

## Evaluation work from a dispatch

:::definition "evaluation-dispatch-work" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, evaluator-journal-capture, remote-evaluation-cursor") (lean := "Hydra.Controller.EvaluationWork.Descriptor, Hydra.Controller.EvaluationWork.run, Hydra.Controller.EvaluationWork.observe, Hydra.Controller.EvaluationWork.work")
The descriptor carries an explicit evaluation attempt identity and its immutable inputs. The capture operation starts the producer only after a fresh journal binding. An exact replay observes that same attempt and recovers a stored seal when available. An open or unsealed attempt supplies no terminal evidence. A replacement that must rerun evaluation needs its own attempt identity.
The recovered evidence carries the descriptor and the journal's committed terminal marker, including the producer outcome and exclusive report count. The observer validates the attempt and input binding on one bounded page. Readers can consume reports while evaluation runs, and complete report delivery and coverage require their own evidence. Under `runClassified`, the caller can propose failure from a known unsuccessful exit recorded in that seal. A capture I/O failure leaves the decision unattempted. The proposed outcome still goes through the original dispatch authority.
The callable operations and their focused probes cover these interactions. The {bpref "discovery-session-refinement"}[discovery] and {bpref "completion-session-refinement"}[completion] refinements still need to relate actual starts, callbacks, durable observations, and guarded resolution to the allowed typed runtime traces across interruption, replay, and replacement.
:::
