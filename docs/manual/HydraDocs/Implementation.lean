import Hydra.Agent
import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.ExecutionAuthority.Completion
import Hydra.Agent.ExecutionAuthority.CompletionHistory
import Hydra.Agent.ExecutionAuthority.Launch
import Hydra.Agent.ExecutionAuthority.Observation
import Hydra.Agent.ExecutionAuthority.Origin
import Hydra.Agent.ExecutionAuthority.Prelaunch
import Hydra.Agent.ExecutionAuthority.Retirement
import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.LaunchScope
import Hydra.Agent.LaunchScope.Preparation
import Hydra.Agent.Grpc
import Hydra.Agent.Grpc.Completion
import Hydra.Agent.Grpc.Footprint
import Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange
import Hydra.Controller.Planning.WorkerLocality.Grpc.Group
import Hydra.Agent.LaunchDescriptor
import Hydra.Agent.NamedAuthority.Nix
import Hydra.Agent.NativeResult
import Hydra.Agent.NixExecutionBoundary
import Hydra.Agent.NixExecutionBoundary.Result
import Hydra.Agent.NixExecutionBoundary.Retirement
import Hydra.Agent.NixExecutionBoundary.OutputRoot
import Hydra.Agent.RealizationTelemetry
import Hydra.Agent.Recovery
import Hydra.Agent.RecoveryPostgres
import Hydra.Agent.ReservationScope
import Hydra.Agent.RemoteExecution
import Hydra.Agent.SupervisedExecution
import Hydra.Completion.Postgres
import Hydra.Completion.Promotion
import Hydra.Completion.PromotionRoute.SQLite
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Hydra.Completion.ReservedSQLite.Retirement
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLite
import Hydra.Completion.SQLiteEvidence
import Hydra.Completion.SQLiteManagedRetention
import Hydra.Controller
import Hydra.Controller.AdmissionLoop
import Hydra.Controller.AdmissionReport
import Hydra.Controller.EvaluationEnrollment
import Hydra.Controller.EvaluationEnrollment.Selection
import Hydra.Controller.NamedDelivery.Command
import Hydra.Controller.NamedDelivery.Confirmation
import Hydra.Controller.NamedDelivery.Issue
import Hydra.Controller.NamedDelivery.Issue.Delivery
import Hydra.Controller.NamedDelivery.Issuance
import Hydra.Controller.NamedDelivery.SQLite.Registration
import Hydra.Controller.NamedDelivery.SQLite.Worker
import Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
import Hydra.Controller.NamedEvaluationMaterialization.Refinement
import Hydra.Controller.NamedEvaluationMaterialization.SQLite
import Hydra.Controller.NamedRealizationConsumer.SQLite
import Hydra.Controller.NamedRealizationConsumer.SQLiteProjection
import Hydra.Controller.NamedRetention
import Hydra.Controller.NativePublication.SQLite
import Hydra.Controller.RetiringAdmission
import Hydra.Controller.DurableQueue
import Hydra.Controller.DurableQueue.Pins
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.EvaluationWork
import Hydra.Controller.JobsetDispatch
import Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
import Hydra.Controller.JobsetRunRegistry.Grpc
import Hydra.Controller.JobsetRunRegistry.GrpcObservation
import Hydra.Controller.JobsetRunRegistry.Recovery
import Hydra.Controller.LiveAdmission
import Hydra.Controller.Planning.Baseline
import Hydra.Controller.Planning.Baseline.Grpc
import Hydra.Controller.Planning.Baseline.Json
import Hydra.Controller.Planning.Baseline.Producer
import Hydra.Controller.Planning.Baseline.Relay
import Hydra.Controller.Planning.Baseline.Relay.Pressure
import Hydra.Controller.Planning.Baseline.Relay.File
import Hydra.Controller.Planning.Measured
import Hydra.Controller.Planning.LocalityFile
import Hydra.Controller.Planning.RecordingFile
import Hydra.Controller.Planning.Scope
import Hydra.Controller.Planning.WorkerLocality
import Hydra.Controller.Planning.WorkerLocality.Trace
import Hydra.Controller.Planning.WorkerLocality.Grouped.Trace
import Hydra.Controller.Planning.WorkerLocality.Grouped.Cost
import Hydra.Controller.Planning.WorkerLocality.Grouped.Groups
import Hydra.Scheduler.Locality.Grouped.Coverage
import Hydra.Scheduler.Locality.Grouped.Cost
import Hydra.Controller.Planning.SystemdBaseline
import Hydra.Controller.ManagedPublication
import Hydra.Controller.ManagedPublication.Reclaim
import Hydra.Controller.Notifications
import Hydra.Controller.Notifications.Refinement
import Hydra.Controller.ParallelEvaluation
import Hydra.Controller.Planning
import Hydra.Controller.PositiveDiscovery
import Hydra.Controller.PostgresRealizationRegistration
import Hydra.Controller.PreparedGrant
import Hydra.Controller.PublicationDispatch
import Hydra.Controller.Reconcile
import Hydra.Controller.Recoverable
import Hydra.Controller.RemoteEvaluationWork.Grpc
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart
import Hydra.Controller.NamedEvaluationConsumer
import Hydra.Controller.NamedEvaluationConsumer.SQLite
import Hydra.Controller.RemoteEvaluationWork.Quiescence
import Hydra.Controller.ReportMaterialization
import Hydra.Controller.ReportMaterialization.Streaming
import Hydra.Controller.RetainedPublication
import Hydra.Controller.ShardAuthority.IetsCoverage
import Hydra.Controller.ShardAuthority.IetsRun
import Hydra.Controller.ShardAuthority.Materialize
import Hydra.Controller.ShardAuthority.Replacement
import Hydra.Controller.ShardAuthority.Sealing
import Hydra.Controller.ShardAuthority.SQLite
import Hydra.Controller.ShardAuthority.SQLite.ReportRefinement
import Hydra.Controller.SharedRealization
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.StandingEvaluation
import Hydra.Controller.SweepWake
import Hydra.Controller.WarmPool.Command
import Hydra.Completion.Sql
import Hydra.Controller.WarmPool.Inspection
import Hydra.Controller.WarmPool.SQLite.Inspection
import Hydra.Controller.WarmPool.Fleet
import Hydra.Controller.WarmPool.History
import Hydra.Controller.WarmPool.Kubernetes
import Hydra.Controller.WarmPool.Kubernetes.Incarnation
import Hydra.Controller.WarmPool.Pressure.Verified
import Hydra.Controller.WarmPool.SQLite
import Hydra.Controller.WarmPool.Verified
import Hydra.Evaluator.ManagedIets.Descriptor
import Hydra.Evaluator.ManagedIets.Detached
import Hydra.Evaluator.ManagedIets.Telemetry
import Hydra.Controller.WorkerDispatch.Grpc
import Hydra.Controller.WorkerDispatch.GrpcHistory
import Hydra.Controller.WorkerDispatch.GrpcObservation
import Hydra.Controller.WorkerDispatch.Observation
import Hydra.Denotation.CompletionJournal
import Hydra.Denotation.JobPublication.Retained
import Hydra.Evaluator.DerivationEvidence
import Hydra.Evaluator.DerivationJson
import Hydra.Evaluator.DerivationPublication
import Hydra.Evaluator.DerivationPublication.Repair
import Hydra.Evaluator.DerivationPublication.Repair.SQLite
import Hydra.Evaluator.JournalAuthority.SQLite
import Hydra.Controller.JobsetRunRegistry.Allocation
import Hydra.Evaluator.Iets
import Hydra.Evaluator.IetsContext
import Hydra.Evaluator.IetsInventory
import Hydra.Evaluator.IetsInventory.Agreement
import Hydra.Evaluator.IetsInventoryJournal
import Hydra.Evaluator.IetsInventoryLive
import Hydra.Evaluator.IetsInventoryProfile
import Hydra.Evaluator.InputStaging
import Hydra.Evaluator.Ingestion
import Hydra.Evaluator.NixEvalJobs
import Hydra.Evaluator.PostgresJournal
import Hydra.Evaluator.Prelaunch
import Hydra.Jobset.Service
import Hydra.Protocol.EvaluationPrelaunch
import Hydra.Protocol.JobsetRegistration.AllocationHistory
import Hydra.Protocol.JobsetRegistration.Realization
import Hydra.Scheduler
import Hydra.Scheduler.CommonDimensions
import Hydra.Scheduler.ForecastGuard
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Grpc.Upload.Correspondence
import Hydra.Scheduler.Grpc.Upload.Allocation
import Hydra.Scheduler.Grpc.Upload.Input
import Hydra.Scheduler.Grpc.Upload.Delivery
import Hydra.Scheduler.Grpc.Upload.Finish
import Hydra.Scheduler.Grpc.Upload.Global
import Hydra.Scheduler.Grpc.Upload.Lifetime
import Hydra.Scheduler.Grpc.Upload.Ordered
import Hydra.Scheduler.Grpc.Upload.Provenance
import Hydra.Scheduler.Grpc.Upload.Read
import Hydra.Scheduler.Grpc.Upload.Response
import Hydra.Scheduler.Grpc.Upload.Session
import Hydra.Scheduler.Grpc.Upload.Trace
import Hydra.Scheduler.Visits
import Hydra.Scheduler.HeldLoad
import Hydra.Scheduler.Highs
import Hydra.Scheduler.Locality
import Hydra.Scheduler.PhaseAdvice
import Hydra.Scheduler.PhaseTelemetry
import Hydra.Scheduler.RecordingForecast
import Hydra.Scheduler.RecordingForecast.Duration
import Hydra.Scheduler.RecordingForecast.Rate
import Hydra.Scheduler.RecordingForecast.Selection
import Hydra.Scheduler.Placement
import Hydra.Scheduler.Placement.Refinement
import Hydra.Scheduler.PlacementComposition
import Hydra.Scheduler.Snapshot
import Hydra.Store.DerivationFootprint
import Hydra.Store.DerivationReplica
import Hydra.Store.DerivationReplica.Advertised
import Hydra.Store.DerivationReplica.SQLite
import Hydra.Store.NamedReceipt
import Hydra.Store.NamedReceipt.Handoff
import Hydra.Store.NamedReceipt.Receiver
import Hydra.Store.NamedReceipt.Recovery
import Hydra.Store.Nix
import Hydra.Store.PublicationEvidence
import Hydra.Store.PublicationEvidence.Capture
import Hydra.Store.PublicationTransfer
import Hydra.Transport.Grpc
import Hydra.Usage.Pause
import Hydra.Usage.PhaseAccounting
import Hydra.Usage.PhaseAlignment
import Hydra.Usage.PhaseProjection
import Hydra.Usage.PhaseRecording
import Hydra.Usage.SystemdTelemetry
import Hydra.Web.Http.Observation
import Hydra.Web.Http.ReadRecovery
import Hydra.Web.Jobsets.DurableEvaluator
import Hydra.Web.Jobsets.GatewayObservation
import Hydra.Web.Jobsets.IetsDurableEvaluator
import Hydra.Store.PublicationRecovery
import Hydra.Store.PublicationRefinement
import Hydra.Store.PublicationRefinement.Joint
import Hydra.Store.Realization
import Hydra.Store.RealizationRefinement
import Hydra.Store.Retention
import Hydra.Store.VerifiedTransfer
import Hydra.Web.Http
import Hydra.Web.Jobsets.EvaluationAdmission
import Hydra.Web.Jobsets.NamedQueue
import Hydra.Web.Jobsets.NativeRegistration
import Hydra.Web.Jobsets.NamedResult
import Hydra.Web.Jobsets.ScheduledRead
import Hydra.Web.Jobsets.NativeWorker
import Hydra.Web.Jobsets.PostgresMode
import Hydra.Web.Jobsets
import Hydra.Web.Jobsets.Publication
import Hydra.Web.Jobsets.SharedResult
import Hydra.Web.Jobsets.SQLiteMode
import Hydra.Web.Jobsets.Remote
import Hydra.Web.Jobsets.Sharded
import VersoBlueprint
import VersoManual
import Hydra.Controller.RealizationHandoff
import Hydra.Evaluator.Capture
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.ReportRanges.Conversation
import Hydra.Evaluator.Grpc.ReportRanges.History
import Hydra.Evaluator.Grpc.ReportRanges.JournalPull
import Hydra.Evaluator.Grpc.ReportRanges.Reader
import Hydra.Evaluator.Grpc.ReportRanges.Refinement
import Hydra.Evaluator.Grpc.ReportRanges.Seal
import Hydra.Evaluator.Grpc.ReportRanges.Session
import Hydra.Evaluator.Grpc.ReportRanges.SQLite
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.Grpc.Start.Observation
import Hydra.Evaluator.IetsJournal
import Hydra.Evaluator.IetsStats
import Hydra.Evaluator.PhaseTelemetry
import Hydra.Evaluator.Profiles
import Hydra.Evaluator.Remote
import Hydra.Evaluator.Remote.Poll
import Hydra.Evaluator.SQLiteJournal
import Hydra.Evaluator.ShardPlanner
import Hydra.Evaluator.Usage
import Hydra.Evaluator.Usage.Execution

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Implementations" =>
%%%
tag := "implementations"
%%%

Lean coordinates evaluation, admission and execution. Adapters call evaluators, Nix and databases. The {ref "backend-conformance"}[conformance criteria] describe what each adapter must preserve. Start with the {ref "component-guide"}[component guide] to follow one request through these adapters.

# Controllers and jobsets

A gateway can confirm a registration before any worker starts. The {ref "jobset-gateway-protocol"}[gateway protocol] explains what that reply promises. The {ref "scheduled-cross-host-checks"}[cross-host replay test] follows a trigger across a lost reply.

## One-shot controller, scheduler, and agent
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

## Jobset web gateway

:::group "jobset-web-implementation"
Jobset service and HTTP gateway
:::

### From a trigger to a durable run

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

### Remote registration and listener replacement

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

### Identifying a run across independent registries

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

### Reading a scheduled evaluation and its builds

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

#### Which output path can the gateway display?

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

### Realization and publication through the gateway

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

#### Replacing a worker or moving its endpoint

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

#### Attributing a published result

:::theorem "publication-grant-attribution" (parent := "jobset-web-implementation") (uses := "realization-dispatch-binding, shared-evidenced-realization-lease, retained-publication-runner") (lean := "Hydra.Controller.PublicationDispatch.propose_refuses_mismatch")
The reserved publication gate compares the typed description with the original grant. A mismatch refuses the operation before transfer or preparation recovery. The fresh gateway path takes the generation and dispatch together from its acquired lease. The recovery path obtains the dispatch from the original grant receipt.
:::

:::definition "gateway-retained-publication" (parent := "jobset-web-implementation") (uses := "jobset-web-gateway, nix-retained-publication-composition, nix-verified-output-transfer, publication-grant-attribution") (lean := "Hydra.Web.Jobsets.ObservedRealization, Hydra.Web.Jobsets.Runtime.observeBundle, Hydra.Completion.SQLiteEvidence.openFresh, Hydra.Store.VerifiedTransfer.copyObserved, Hydra.Web.Jobsets.SQLiteMode.bind, Hydra.Web.Jobsets.Publication.openGateway, Hydra.Web.Jobsets.Publication.Gateway.complete, Hydra.Web.Jobsets.Publication.Gateway.resume, Hydra.Web.Jobsets.Publication.Destination.propose, Hydra.Web.Jobsets.Publication.Destination.recover, Hydra.Web.Jobsets.Publication.Destination.read")
The gateway can select a colocated Nix destination for an unused SQLite registry. The registry remembers the completion policy and exact destination binding. The first grant hands off one admitted derivation and named output. The gateway checks agreement with the accepted report, observes the verified closure from the configured worker, verifies the same closure at the destination, and registers its retention before the guarded history records success.

A repeated assignment can resume an existing preparation. If the original reply was lost before a preparation existed, the assignment remains pending. The point observation after restart gives the exact destination output path when its retained closure can still be verified. The historical success remains visible when that verification fails. The deployment supplies coherent worker and receiving store observations, attribution of the named output to its producing attempt, and preservation of the protected root directory. The gateway has no release authority. See {ref "remote-evaluator-deployment"}[remote deployment].

With shared reservations enabled, the gateway uses one authority for the slot, single-use launch, and evidenced decision. A durable preparation attests to an already returned realization and can be resumed before the guarded success. The held slot remains charged until exact settlement. Recovery preserves the slot when neither a prepared result nor a terminal receipt establishes a completed call. Physical effects outside the returned gateway call still require independent evidence.
:::

## Recoverable dispatch runner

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

### Recovering notification acknowledgements

Use {bpref "notification-subscriber-recovery"}[one key per subscriber and event]. A wake-up can prompt a sweep. The sender still needs a complete inventory and an independent recipient history.

:::definition "notification-reconciliation-runner" (parent := "recoverable-dispatch-implementation") (uses := "notification-contract") (lean := "Hydra.Controller.Notifications.reconcile")
The runner orders the supplied authoritative inventory with optional wake-up hints. It retains a receiver acknowledgement through the journal port and exposes an uncertain step for reconciliation. A deployment must establish the {bpref "notification-backend-refinement"}[persistence and receiver correspondence].
:::

:::theorem "notification-hint-journal-refinement" (parent := "recoverable-dispatch-implementation") (uses := "notification-reconciliation-runner, independent-notification-orders") (lean := "Hydra.Controller.Notifications.verified_batch_perm, Hydra.Controller.Notifications.hint_order_preserves_journal, Hydra.Controller.Notifications.conflicting_receipts_are_order_sensitive")
In the reference implementation of notification journal writes, every order of an inventory with unique keys records the same bindings and exact receipts when receipt evidence for each row is fixed. Hint loss, duplication, reordering, and stale identifiers leave this observation invariant. Submitting conflicting receipts for one identity can change the retained result because the journal keeps the first one accepted.
An executable run of the reconciliation runner exercised three attempt orders, each with two independently supplied receipts and one missing receipt. A receiver that instead generates a receipt from its global contact order gave different journal contents. The checked law applies once the verified receipt observations are fixed. Connecting that premise to arbitrary receiver effects and failures remains a backend obligation.
:::

### Bounded reconciliation

:::definition "bounded-dispatch-reconciliation" (parent := "recoverable-dispatch-implementation") (uses := "current-grant-discovery-interface, recoverable-generation-runner") (lean := "Hydra.Controller.Reconcile.runWith, Hydra.Controller.Reconcile.run, Hydra.Controller.Reconcile.SweepError")
One sweep reads the supplied inventory once and keeps the first occurrence of each generation key. A pool of at most the requested number of local tasks works through that inventory. Newly visible keys can enter a later sweep. Each task reads the generation's current dispatch through the supplied execution capability and uses the runner's work and evidence callbacks. The sweep waits for its tasks and returns results in first-seen key order. The `run` entry point uses ordinary recoverable discovery and execution.
An empty inventory succeeds. A zero task limit is rejected before discovery, and a failed discovery returns a separate error. Individual results may report work failure or the absence of a current dispatch. With reserved execution, a generation settled after inventory may have no dispatch at lookup. A replacement during work can make the original resolution stale while both holds remain charged. The local bound applies to one sweep. Fairness across sweeps, duplicate physical launches, and global resource capacity need separate guarantees.
:::

### Standing evaluation on a supplied snapshot

:::theorem "standing-evaluation-snapshot-plan" (parent := "recoverable-dispatch-implementation") (uses := "standing-policy-reconciliation") (lean := "Hydra.Controller.StandingEvaluation.Snapshot.outstanding_refines, Hydra.Controller.StandingEvaluation.mem_plan, Hydra.Controller.StandingEvaluation.RegistrationResult.descriptor")
When the finite snapshot gives exactly the source pairs from results accepted by one evidence rule for the scope, its outstanding list denotes the outstanding standing demand. Each request can apply its own test to the paired occurrence and effective inputs. A plan selects exactly the outstanding requests that permit the original source pair of the supplied resolved input. The plan describes that snapshot, and a later decision still checks current demand and authority.
A registration receipt carrying a key and attempt supplies the descriptor for that original resolved input. Conflict or exhaustion supplies no descriptor. A backend still has to establish the committed snapshot and durable registration guarantees.
:::

### Evaluation work from a dispatch

:::definition "evaluation-dispatch-work" (parent := "recoverable-dispatch-implementation") (uses := "recoverable-generation-runner, evaluator-journal-capture, remote-evaluation-cursor") (lean := "Hydra.Controller.EvaluationWork.Descriptor, Hydra.Controller.EvaluationWork.run, Hydra.Controller.EvaluationWork.observe, Hydra.Controller.EvaluationWork.work")
The descriptor carries an explicit evaluation attempt identity and its immutable inputs. The capture operation starts the producer only after a fresh journal binding. An exact replay observes that same attempt and recovers a stored seal when available. An open or unsealed attempt supplies no terminal evidence. A replacement that must rerun evaluation needs its own attempt identity.
The recovered evidence carries the descriptor and the journal's committed terminal marker, including the producer outcome and exclusive report count. The observer validates the attempt and input binding on one bounded page. Readers can consume reports while evaluation runs, and complete report delivery and coverage require their own evidence. Under `runClassified`, the caller can propose failure from a known unsuccessful exit recorded in that seal. A capture I/O failure leaves the decision unattempted. The proposed outcome still goes through the original dispatch authority.
The callable operations and their focused probes cover these interactions. The {bpref "discovery-session-refinement"}[discovery] and {bpref "completion-session-refinement"}[completion] refinements still need to relate actual starts, callbacks, durable observations, and guarded resolution to the allowed typed runtime traces across interruption, replay, and replacement.
:::

# Evaluation and reports

Follow a report from the evaluator through the journal to a realization request. The {ref "report-registration-protocol"}[checkpoint protocol] identifies which registrations must survive replay. See the {ref "check-open-producer"}[open evaluation checks] for work admitted before the producer finishes.

## `iets` evaluation adapter
%%%
tag := "iets-evaluator-adapter"
%%%

The `iets` adapter invokes `iets eval-jobs` to supply observations for the {ref "evaluation-interface"}[evaluation interface]. It uses Lean's process and handle APIs to read the producer's stream and report the invocation's outcome.

The caller attributes each report to the invocation and its selected evaluation store. The pinned evaluator instantiates through a Nix worker connection. Its available evaluation-store transports and the separate build choices are described in {ref "candidate-nix-backends"}[the deployment case study].

:::group "evaluator-backend"
`iets` evaluation
:::

:::definition "iets-job-reports" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.Iets.Report, Hydra.Evaluator.Iets.parseLine")
A job report retains its attribute path, derivation path and named outputs. A named output can have an unknown path.
An error report retains its attribute path, diagnostic and fatal flag.
The Lean adapter interprets each JSON line as one of these observations.
:::

:::definition "iets-report-stream" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.Iets.run")
Read a line from the process pipe, decode it, and hand it to the consumer before reading the next line. Callback latency provides backpressure. The invocation reports its terminal process outcome separately.
:::

:::definition "iets-evaluation-backend" (parent := "evaluator-backend") (uses := "iets-report-stream, evaluator-report-interface") (lean := "Hydra.Evaluator.Iets.backend")
The adapter supplies a report and its original line as an event. Its interpretation takes the job name and answer from the decoded report. The run operation delegates to the streaming adapter and passes each event to the consumer.
:::

A consumed prefix is finite. The eventual end of the live stream depends on the producer and consumer. Batteries Finite Streams gives terminating folds over pure streams with a finiteness witness. Lean's process and handle APIs supply effectful reads for this pipe.
[Batteries Finite Streams](https://github.com/fgdorais/batteries-finite-streams) [Lean iterators](https://lean-lang.org/doc/reference/latest/Iterators/Iterator-Definitions/)

### From reported costs to discovery evidence

:::definition "iets-attribute-cost" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.IetsStats.Observation, Hydra.Evaluator.IetsStats.observations")
Project the optional per-attribute measurements from a committed journal page. Each sample retains its attempt, source, attribute name, and report ordinal. The parser accepts either reading independently. Replaying a report supplies the same sample in that journal's namespace. These are scheduling observations, and discovery proceeds when either reading is unavailable.
:::

:::definition "evaluator-cgroup-usage" (parent := "evaluator-backend") (uses := "scoped-cpu-accounting") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.Usage.observeLinuxCgroup")
For a caller-attested dedicated and terminated Linux cgroup, observe CPU microseconds and peak charged memory for the exact physical execution. An unavailable reading remains explicit. Provisioning and retaining such a scope are deployment responsibilities. Physical work outside that cgroup needs its own accounting.
:::

:::theorem "report-table-refinement" (parent := "evaluator-backend") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_initial, Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Evaluator.Ingestion.ReportTable.interpret_finish")
Lookup interprets the hash table as a partial function on segmented attribute paths. The empty table denotes the initial prefix. Applying the table's offer operation and interpreting its next state gives the same disposition and prefix as offering in the model. Interpretation also preserves finishing.
:::

:::theorem "iets-positive-discovery-refinement" (parent := "evaluator-backend") (uses := "report-table-refinement, job-membership") (lean := "Hydra.Controller.PositiveDiscovery.check, Hydra.Controller.PositiveDiscovery.Citation.membership, Hydra.Controller.PositiveDiscovery.Citation.record_lookup")
A successfully materialized prefix can justify positive membership while the producer remains open. A checked citation requires the original attempt and immutable journal binding, the segmented name's first retained ordinal, and the exact positive answer in the accepted table. Recording a compatible result exposes that membership with its original input provenance. Provisioning ties the binding to the source, execution context, and journal authority.
:::

:::theorem "iets-discovery-refinement" (parent := "evaluator-backend") (uses := "iets-report-stream, iets-positive-discovery-refinement, absence-requires-coverage") (tags := "open-obligation")
*Open obligation.* Interpret the full run as discovery for the input snapshot and effective context of the evaluator. Establish which names were covered, including when a walk encounters errors, exits unsuccessfully late, or produces an aggregate report only after traversal. The report journal supplies the observed prefix and the terminal count. Coverage requires its own evidence.
:::

:::proof "iets-discovery-refinement" (uses := "report-table-refinement, accepted-report-preservation")
Relate stream events to the offers and terminal event of the invocation's table. Use the positive checker for reported membership. Complete coverage also needs an interpretation of the evaluator's traversal and effective context.
:::

:::definition "derivation-json-observations" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.DerivationJson.decode, Hydra.Evaluator.DerivationJson.parse, Hydra.Evaluator.DerivationJson.Document.find?, Hydra.Evaluator.DerivationJson.Output.path?")
The Lean decoder reads version 4 of the derivation document. It retains store basenames, named output forms, source dependencies, and the requested outputs in each nested input-derivation tree. A literal output path is available only when the document supplies it.
:::

:::theorem "iets-derivation-correspondence" (parent := "evaluator-backend") (uses := "iets-positive-discovery-refinement, derivation-json-observations") (lean := "Hydra.Controller.PositiveDiscovery.Citation.queryDerivation, Hydra.Agent.observeDerivation, Hydra.Evaluator.DerivationEvidence.Observation, Hydra.Evaluator.DerivationEvidence.Observation.literal_path_eq")
From the accepted job select one reported output. The agent queries the configured Nix client for the exact reported derivation and checks its version 4 document in the declared store namespace. A checked observation retains the exact graph entry and declared output. Known literal paths agree. An unresolved output retains its declaration and the graph retains every input requirement. The caller must bind the configured client to the producer's origin or to a store holding the same derivation object.
[iets command reference](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md) [Derivation JSON](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/api/drvshow.rs)
:::

### Source placement

The Iets process reads its root expression on the evaluator host. A configured worker can {bpref "evaluator-input-staging"}[stage an exact input artifact] before spawning the producer. The {ref "verification"}[Nixpkgs release VM fixture] fetches two fixed-output source snapshots by Git revision and hash and stages their store paths in the evaluator guest. The harness invokes `eval-jobs` in that guest on the staged `pkgs/top-level/release.nix`. It supplies the source path and revision metadata to the jobset, selects two package jobs for the guest's system and the tarball job, and binds each capture to its own source and selection.

For `eval-jobs --flake` at the current Iets pin, stage a remote root first and supply its local path with a matching, complete lock for its declared inputs. A local `git+file:` reference at an explicit revision can also provide the root. Iets can fetch remote locked dependencies after it opens that root. The tested release path uses a classic expression. [Root and lock rules](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/flakes.md#L11-L74) [Command mode selection](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L274-L301)

The default `--eval-store daemon` selects the Nix worker endpoint for instantiation and supported import-from-derivation builds. Evaluation still runs in the Iets process when this endpoint is remote, so its root expression must be readable there. With instantiation enabled, Iets registers each job's derivation and input closure before emitting its report, and installs roots when given `--gc-roots-dir`. The release fixture uses its guest's daemon, distinct root directories per attempt, and disables import from derivation. A worker can realize in a distinct store after a {bpref "nix-derivation-handoff"}[derivation handoff]. [Evaluation defaults](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L93-L154) [Import-from-derivation store](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L302-L333) [Instantiation and roots](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L63-L127)

### Source and compilation caches

The pinned `eval-jobs` command disables the tracing cache for evaluation results. Compiled expression IR caching stays enabled by default, and the Lean adapter preserves the caller's cache settings. The release VM sets `IETS_CACHE=false` to exercise capture with compute caches disabled. Native source lookup stays active under that setting. [Command implementation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L270-L286) [Cache settings](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#L46-L49)

For a locked remote input, `iets` looks for the expected path in the local Nix store and its private input store. It can then try daemon substitution or fetch the source directly. The native fetch verifies the expected NAR hash when inserting the tree. The private store shares file objects across revisions. Warm reads check indexes and rely on the private payload bytes remaining intact. [Fetch path](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L430-L595) [Fetched inputs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/explanation/caching.md#L364-L446)

Mutable Git and forge refs use `tarball-ttl` for refresh. Git can reuse an expired cached ref if refreshing it fails. An explicit Git revision can reuse a locally present commit without refreshing a moving ref. The private store's 30-day idle sweep governs a separate lifetime. [Git fetch and refresh](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/fetch/git.rs#L116-L303) [Forge refs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L1023-L1053) [Cache lifetime](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L52-L60)

Lean sets `IETS_NIX_FALLBACK=never` and otherwise inherits the environment. The process reads the operator's `$XDG_CONFIG_HOME/iets/iets.toml` or `~/.config/iets/iets.toml`. Set `--cache-dir` or `IETS_CACHE_DIR` to relocate the caches from `$XDG_CACHE_HOME/iets` or `~/.cache/iets`. [Cache root](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L90-L111) [Configuration sources](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#iets-toml-files-and-order)

Tarmac is optional for a separate stock Nix tarball workflow configured with its plugin. Its `tarmac://` evaluation store is also a stock Nix plugin feature. A pinned Iets probe rejects that evaluation store selector. The staged-source path uses standard Nix, and Iets uses its native input cache for fetched dependencies. A prefetch workflow still has to place a readable root on the evaluator and meet the required retention policy. See {ref "candidate-nix-backends"}[candidate worker and store capabilities]. [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17) [Tarmac cache and evaluation store](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L71)

## Journal-backed evaluation

The release fixture's harness starts capture on the evaluator guest. An independent controller can poll the native Lean `ReportPages.ReadPage` endpoint during capture or replay its report pages later. The unary call reads an existing attempt and carries its source binding, reports, and terminal marker. The configured evaluator also accepts a separate start call for one of its static profiles. Nix store staging supplies the source and derivation bytes. Keeping the corresponding sources and derivation closures available over a promised interval needs a store retention policy. The {bpref "iets-discovery-refinement"}[evaluator correspondence] must relate the supplied attribution to the bytes and configuration used by the evaluator.

:::group "journal-evaluator-implementation"
Journal-backed evaluation
:::

:::definition "evaluator-journal-capture" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, evaluator-report-interface") (lean := "Hydra.Evaluator.Capture.run")
Bind an attempt to its input observation before starting the producer. Each accepted callback commits the next report before it returns. A journal append fault prevents successful capture even if the producer reports it through a typed outcome. A terminal interpretation supplied by the caller determines whether to record a terminal marker. A replacement producer uses another attempt identity.
:::

:::definition "sqlite-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.openJournal")
The SQLite adapter keeps attempt bindings, ordinal-indexed reports, and terminal outcomes in a local file. One write transaction compares the position or terminal count and commits an immutable record. A page reads the source, reports, and terminal marker through a single read transaction. The adapter retains committed reports for the lifetime of the database. Broader persistence and concurrent-history correspondence remain open.
:::

:::definition "postgres-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.PostgresJournal.openJournal, Hydra.Evaluator.PostgresJournal.reader")
The PostgreSQL adapter stores attempt bindings, reports, and explicit terminal outcomes. Producer operations serialize on the attempt row and acknowledge successful transactions. Each read observes a bounded page and its source and terminal marker together. A reader can reconnect to an initialized journal independently of the producer. Recovery across writer promotion depends on the acknowledged prefix remaining available.
:::

:::definition "iets-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsJournal.capture, Hydra.Evaluator.IetsJournal.reader")
The Iets adapter retains original JSON lines and interprets them with the existing report parser. A collected process exit supplies a success or a command failure. An uncertain write, an invalid stream, or process I/O failure leaves the attempt unsealed for inspection. The reader preserves the original source, positions, and terminal count while decoding the page. For a managed terminal, it checks the embedded attempt and full source against the page before returning the logical outcome. Unmanaged markers use the retained page binding.
:::

### Starting a producer and recovering its binding

:::definition "grpc-evaluator-deadlines" (parent := "journal-evaluator-implementation") (lean := "Hydra.Evaluator.Grpc.Endpoint, Hydra.Evaluator.Grpc.Endpoint.callBefore")
One monotonic deadline bounds dialing, the HTTP/2 preface, and waiting for a unary response. The client closes the call's socket when it finishes or the deadline expires. Each physical call opens its own socket, so a later retry cannot consume a reply on the retired connection. A timeout supplies no observation of the remote effect.
:::

:::definition "grpc-evaluation-start" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, evaluation-start-session, grpc-evaluator-deadlines") (lean := "Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.startOn, Hydra.Evaluator.Grpc.Start.startBoundOn")
The native unary `Start` service accepts a configured profile key and an invocation and attempt identity. The worker configures the executable, source, and evaluation arguments. The bound call also carries an expected binding. A mismatch with the configured binding refuses the call before the journal begin. The client checks the echoed profile and attempt and requires explicit successful gRPC trailers.

The worker returns admission after observing the first committed begin, which permits capture to proceed. An exact repeat observes the existing binding. Admission and replay describe the journal. Subsequent report reads supply evidence of reports and termination. See {bpref "evaluation-start-transport-refinement"}[start correspondence].
:::

:::theorem "legacy-start-trace" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, evaluation-start-exchange, start-operation-correlation") (lean := "Hydra.Evaluator.Profiles.Service.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Submission.Codec, Hydra.Evaluator.Grpc.Start.Legacy.Delivered, Hydra.Evaluator.Grpc.Start.Legacy.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Invocation.Faithful, Hydra.Evaluator.Grpc.Start.Legacy.faithful_of_managed, Hydra.Evaluator.Grpc.Start.Legacy.accepted, Hydra.Evaluator.Grpc.Start.Legacy.refused, Hydra.Evaluator.Grpc.Start.Legacy.retry")
For an attributed Start on the original unary route, assume the protobuf request and replies round trip and the checked response came from the registered handler for this exact submission. An admission identifies the service call with the original attempt, profile, binding and registration token. Local and managed starts both check the configured profile bytes. If the provider's decision follows the journal begin rule, the projected caller and evaluator can exchange the request and this admission. For managed starts the rule need only hold for the selected callback and input.

A matched unknown-profile status identifies an absent profile and an unchanged service world. Its refusal admits a projected exchange without changing the journal. A transport error witnesses an attempted call and leaves its effect uncertain. Suppose the first handler succeeded despite that error and the journal retained its decision. Given the begin rule on both calls, a matched successful retry must report replay. The resulting asynchronous trace assigns local call numbers zero and one.
:::

The legacy reply omits the binding. A matching token, attempt and profile alone cannot pair a response with a particular invocation. A profile mismatch and a conflicting journal entry can both yield the same failed-precondition status. A service failure can precede or follow a committed begin. Delivery, attribution of the hidden callback, physical call order and identity, authority and journal continuity remain explicit obligations.

:::theorem "managed-start-recovery" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, evaluation-start-exchange, evaluation-recovery-projection, prelaunch-winner") (lean := "Hydra.Evaluator.Profiles.Service.managedAt_iff, Hydra.Evaluator.Profiles.Service.managed_admission, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin_sent, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.decision, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.observed, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.existing, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.accepted, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.recovered")
Suppose a named controller decodes the charged descriptor and its named-capacity Begin on a protected route returns admission or a Start error. The controller first read a winning grant receipt, checked the exact dispatch and invoked the adapter indexed by the descriptor's journal authority. These observations need not be simultaneous. An error alone gives no evidence that the evaluator received the call.

On a successful managed Start the service checked the profile binding and passed the attempt, profile, executable and operation token to its callback. Match the controller's positive reply to that service invocation and assume the callback follows the journal's begin rule. The projected caller and evaluator then admit the exchange.

Suppose a Start error hides a successful managed begin and the journal preserves its winner. Retry the same replacement proposal. If both receipt lookups identify the designated successor assignment and the retry matches another successful managed invocation, the reply must report replay. The recovery session numbers the two submissions locally. Delivery, physical call identity and order, route ownership and journal continuity remain external obligations.
:::

Two copies of a journal made before first use can admit the same attempt independently under one authority name. A replay can also observe a prelaunch seal. Admission and replay alone do not establish that a producer is running.

:::definition "durable-evaluation-operation-attribution" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Evaluator.Profiles.journalBinding, Hydra.Evaluator.Grpc.Start.startAttributedOn, Hydra.Web.Jobsets.ProducerBinding.reportSource")
The durable gateway retains an operation token with the configured profile binding. Start separately checks the configured profile and echoes the token on admission or exact replay. The journal binding includes both values, and the gateway requires this binding when accepting pages. The gateway draws 32 random bytes per fresh registration from the operating system. Protection against aliasing assumes that independently allocated tokens differ. For progress, operations sharing a journal also need a shared allocation of attempt numbers or disjoint attempt namespaces. A retained durable gateway receipt without a token provides no attributed evaluator observation.
:::

:::definition "durable-jobset-evaluator-adapter" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution, iets-report-materialization") (lean := "Hydra.Web.Jobsets.DurableEvaluator, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open, Hydra.Web.Jobsets.DurableEvaluator.session, Hydra.Web.Jobsets.IetsDurableEvaluator.resolver, Hydra.Web.Jobsets.DurableEvaluator.Resolver.combine, Hydra.Web.Jobsets.IetsDurableEvaluator.bindingDescriptor, Hydra.Web.Jobsets.IetsDurableEvaluator.binding, Hydra.Evaluator.Profiles.nixEvalJobsDescriptor, Hydra.Evaluator.Profiles.Profile.nixEvalJobs, Hydra.Evaluator.Profiles.Profile.launchBinding, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.NixEvalJobs.backend")
An ordinary durable jobset uses one current evaluator route for new triggers. The gateway can retain other authorities for older runs. Exactly one provider must recognize the committed receipt. Opening its session checks the entire receipt and attributed report source. Launch, status observation and report accounting use that session. Recovery reconstructs the original profile and arguments and compares the profile bytes before using the route.

Iets and `nix-eval-jobs` share a typed report format for jobs and diagnostics. Each supports direct or {bpref "managed-local-evaluator-join"}[managed execution]. A profile selects `nix-eval-jobs` by absolute executable path and may also specify the managed boundary. It cannot combine that provider with Iets context or inventory settings. The worker and gateway derive the binding from the profile key, selected executable, source, arguments and descriptor, including any expected input artifact. The gateway checks the configured single-evaluator binding at startup.

Resuming an unstarted attempt requires its original worker profile and a route to its authority. A shared admission pool fixes its authority roster. The deployment must preserve the meaning of executable paths, inputs and journal routes. A byte comparison alone cannot establish executable identity or agreement between evaluators.
:::

### Staging the evaluator’s inputs

:::definition "evaluator-input-staging" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter, nix-publication-capture") (lean := "Hydra.Evaluator.InputStaging.Artifact, Hydra.Evaluator.InputStaging.Artifact.validate, Hydra.Evaluator.InputStaging.Route, Hydra.Evaluator.InputStaging.Route.stage, Hydra.Evaluator.Profiles.Profile.inputArtifact?, Hydra.Evaluator.Profiles.Profile.prepareInput, Hydra.Evaluator.Profiles.openService, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Store.VerifiedTransfer.copyArtifact, Hydra.Store.VerifiedTransfer.ArtifactReceipt")
The source must name one exact `/nix/store` root. The gateway's `inputArtifact` and the worker profile's matching descriptor bind the expected SHA-256 NAR hash and positive byte size alongside that path. The worker selects one cache route and its Nix tools for this profile through `inputStaging`. These transport choices stay outside the journal binding. This option covers direct and managed single-producer profiles for Iets and `nix-eval-jobs`.

Staging requires a Start with the expected binding and operation token. Only a fresh journal begin authorizes the transfer. Before spawning the producer, the adapter checks the root and its reference closure at the cache, asks Nix to copy it to the evaluator daemon and verifies the receiving closure against the source metadata. Even with a warm destination the adapter checks the configured source. A failed transfer can leave files behind. A recorded preparation rejection has zero reports. Replaying that attempt does not retry the transfer. A new transfer needs a new attempt.

Upgrade all evaluator endpoints and helpers first. Older Iets adapters can ignore the artifact field. The operator must trust the cache's account of dependencies, use the receiving daemon for evaluation, keep the staged paths readable through evaluation and supply any additional inputs. This step does not resolve a revision or establish coverage of the evaluator's observations.
:::

:::theorem "attributed-evaluation-binding-injective" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Profiles.journalBinding_attributed_eq")
For valid operation tokens, equality of attributed journal bindings implies separately equal tokens and equal profile bytes. Sharing an attempt number and profile therefore gives different journal bindings when the tokens differ.
:::

:::theorem "evaluation-start-transport-refinement" (parent := "journal-evaluator-implementation") (uses := "legacy-start-trace, managed-start-recovery, evaluation-start-page-binding, evaluation-start-refusal, start-operation-correlation, attributed-evaluation-binding-injective") (tags := "open-obligation")
*Open obligation.* Discharge the delivery, codec and journal premises of the {bpref "legacy-start-trace"}[original unary route] and {bpref "managed-start-recovery"}[managed recovery]. Establish the immutable profile binding, authorization over the attempt and correlation of a returned reply. Determine which status observations identify a definitive refusal at that authority. A timeout or an uncorroborated failure status may leave the effect uncertain. Relate attributed admissions and accepted report pages to the same journal binding across endpoints and failures.
:::

### Reading pages and reconstructing large reports

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, grpc-evaluator-deadlines") (lean := "Hydra.Evaluator.Grpc.register, Hydra.Evaluator.Grpc.readPage, Hydra.Evaluator.Grpc.reader, Hydra.Transport.Grpc.unaryBody")
The native Lean gRPC adapter carries a bounded page through one unary protobuf call. Its client checks the echoed attempt and offset, report ordinals, terminal bound, and explicit successful trailers. For both ordinary and authority-qualified page and chunk reads, success requires HTTP 200, one protobuf gRPC content type, exactly one message and one successful gRPC status trailer. Each connection allows the reply limit plus 64 KiB for framing, compression overhead and control traffic. Qualified reads include a separate allowance for the authority envelope. For at most 256 requested rows, the server accounts for exact nested protobuf sizes and returns the longest prefix fitting a 4 MiB reply. It preserves the original source and terminal marker. The client can retry resource exhaustion at the same cursor with a smaller limit under the original deadline. If one report still cannot fit, the client can attempt bounded range reads. Peers are trusted to supply observations from the named journal.
:::

:::definition "grpc-evaluation-report-chunks" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.Grpc.registerChunks, Hydra.Evaluator.Grpc.readRetainedReport, Hydra.Evaluator.SQLiteJournal.reportChunks")
The evaluator's SQLite reader supplies byte ranges of one retained report. It slices the stored BLOB before encoding the reply and reads its binding and terminal observation in the same statement. The service limits a range to 1 MiB, the reconstructed report to 16 MiB, and the combined source and outcome bytes to 2 MiB. The caller checks the exact attempt, report ordinal, expected byte offset, declared total length, and source each time. A terminal marker present on the first range must recur with the same count and outcome. If the first range was unsealed, a marker that appears later leaves the returned page at that original unsealed observation.

Only complete reconstruction yields a page for the original ordinal. The range requests share the page read's deadline and do not advance its report cursor or invoke the producer. A subsequent semantic retry can ask for the same ordinal again. The guarantee assumes each range comes from the original immutable report under the named journal authority.
:::

:::theorem "retained-report-chunk-reconstruction" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.Journal.append_report_chunk_preserves_prefix, Hydra.Evaluator.Journal.retained_report_of_complete_prefix")
Appending the next exact byte range of the same retained report preserves the reconstructed prefix. At the complete byte length the prefix equals the retained report. Agreement on lengths and offsets alone supplies no evidence that ranges came from the same report.
:::

:::theorem "retained-report-chunk-reader" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks, retained-report-chunk-reconstruction, remote-evaluation-page-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Session.start, Hydra.Evaluator.Grpc.ReportRanges.Session.accept, Hydra.Evaluator.Grpc.ReportRanges.Session.finish, Hydra.Evaluator.Grpc.ReportRanges.Trace, Hydra.Evaluator.Grpc.ReportRanges.Supplies, Hydra.Evaluator.Grpc.ReportRanges.Session.checked, Hydra.Evaluator.Grpc.ReportRanges.Trace.position, Hydra.Evaluator.Grpc.ReportRanges.Trace.prefix, Hydra.Evaluator.Grpc.ReportRanges.Trace.first_snapshot, Hydra.Evaluator.Grpc.ReportRanges.Trace.exact_page, Hydra.Evaluator.Grpc.ReportRanges.Trace.accepts, Hydra.Evaluator.Grpc.ReportRanges.splice_counterexample")
Start at byte zero and apply the reader's acceptance check to each decoded range. Each accepted range matches the requested authority option, attempt, ordinal and next byte offset. The completed page keeps the source and terminal observation of the first range, even if the journal seals during the pull. Suppose matching replies supply the source, size and corresponding slices of one retained report. Every accepted prefix then agrees with that report. Finishing successfully yields exactly that report at the requested ordinal. Any returned terminal count exceeds the ordinal.

A reader with a prior terminal marker must still be below its count and any returned marker must agree with it. Under these conditions the page satisfies the one-report request and advancing the cursor adds one.
:::

Two reports with bytes `[0, 0]` and `[1, 1]` can share all checked metadata. Switching histories after one byte yields `[0, 1]`, which belongs to neither.

:::theorem "retained-report-chunk-calls" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-reader, ordered-range-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Projected, Hydra.Evaluator.Grpc.ReportRanges.Trace.ranges, Hydra.Evaluator.Grpc.ReportRanges.Trace.projected, Hydra.Evaluator.Grpc.ReportRanges.pull_session, Hydra.Evaluator.Grpc.ReportRanges.projected_splice, Hydra.Evaluator.Grpc.ReportRanges.pull, Hydra.Evaluator.Grpc.ReportRanges.Returns, Hydra.Evaluator.Grpc.ReportRanges.Calls, Hydra.Evaluator.Grpc.ReportRanges.Calls.trace, Hydra.Evaluator.Grpc.ReportRanges.pull_trace")
Whenever the bounded pull succeeds, its calls to the supplied reader form a sequence of accepted ranges within the call limit. Each call uses the preceding call's output IO state and requests the next byte offset. The {bpref "ordered-range-session"}[caller] accepts each exchange in that order. Concatenating their bytes gives the page payload. The first reply supplies the source and terminal observation.

This projection also accepts the mixed report above. It cannot by itself establish a common history or the loop's stopping rule. The reader supplies decoded ranges, so the wire encoding and peer identity remain adapter obligations.
:::

### When do separate reads describe one history?

:::theorem "retained-report-conversation" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, projected-range-session") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Trace.complete, Hydra.Evaluator.Grpc.ReportRanges.History.Answered, Hydra.Evaluator.Grpc.ReportRanges.History.conversation, Hydra.Evaluator.Grpc.ReportRanges.History.pull_conversation, Hydra.Evaluator.Grpc.ReportRanges.premature")
Finishing the reader requires at least one reply. Every reply declares the same total, equal to the length of the assembled payload. Suppose each decoded success matches a handler return at the requested offset and limits. A successful bounded pull then supplies a complete range conversation and the projected endpoints admit that exchange. The matching handler calls can have independent IO states. Their order on the server and the provenance of their bytes remain open.

For example, the first byte of a two-byte report can pass the checks for one range. The projected endpoints can finish that exchange and a page containing just that byte can pass the one-report page check. The reader still refuses to finish.
:::

:::theorem "retained-report-protected-history" (parent := "journal-evaluator-implementation") (uses := "protected-authority-promotion-history, retained-report-chunk-reader") (lean := "Hydra.Evaluator.Grpc.ReportRanges.History.readChunk, Hydra.Evaluator.Grpc.ReportRanges.History.Served, Hydra.Evaluator.Grpc.ReportRanges.History.served_supplies, Hydra.Evaluator.Grpc.ReportRanges.History.protected_page, Hydra.Evaluator.Grpc.ReportRanges.History.unjustified_seal")
Model one attempt as its source followed by report bytes in ordinal order. Suppose the protected prefix already includes the requested report. Suppose each accepted range agrees with a slice of some applied snapshot reachable from that state. Those snapshots may belong to different serving epochs. Every completed pull then returns the original source and report.
:::

The projection omits terminal metadata. With two protected reports, a pull at ordinal zero can still announce any positive count and any outcome. A count of one would hide the second report.

:::theorem "retained-report-seal" (parent := "journal-evaluator-implementation") (uses := "retained-report-protected-history") (lean := "Hydra.Evaluator.Grpc.ReportRanges.Trace.returned_seal, Hydra.Evaluator.Grpc.ReportRanges.History.SealedRange, Hydra.Evaluator.Grpc.ReportRanges.History.sealed_page")
If a completed page carries a terminal marker, every accepted range carried that same count and outcome. Under the protected history assumptions, suppose one range at any offset agrees with a reachable applied snapshot carrying the supplied seal. Its count is the length of that snapshot's complete report list.

The list extends the protected report prefix and the page contains the requested report. Any returned marker agrees with the supplied seal. A pull that started open still returns an unmarked page. In either case a reader already holding that seal can accept the page at the requested ordinal.
:::

:::theorem "protected-journal-pull" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, retained-report-seal") (lean := "Hydra.Evaluator.Grpc.ReportRanges.History.Snapshot, Hydra.Evaluator.Grpc.ReportRanges.History.Snapshot.terminal, Hydra.Evaluator.Grpc.ReportRanges.History.Applied, Hydra.Evaluator.Grpc.ReportRanges.History.Delivered, Hydra.Evaluator.Grpc.ReportRanges.History.Reads, Hydra.Evaluator.Grpc.ReportRanges.History.observed_ranges, Hydra.Evaluator.Grpc.ReportRanges.History.observed_seal, Hydra.Evaluator.Grpc.ReportRanges.History.protected_pull, Hydra.Evaluator.Grpc.ReportRanges.History.protected_session")
Protect the source and reports through the requested ordinal. Suppose the chunk in each decoded success matches the result of some journal handler call at the requested position and limits. Each successful handler call must in turn agree with a permitted applied snapshot of that attempt, using the same snapshot for its metadata and bytes.

The reader checks the authority echo separately. A successful pull then returns the expected echo and exactly the protected report. One such snapshot at byte zero accounts for the whole returned page, including the presence or absence of a seal. If sealed, its count covers every report in that snapshot. Later ranges may have different witnesses. When the page is sealed, every accepted range has a witness with that count and outcome.

For a cursor at this ordinal with the protected source and no prior terminal marker, these same calls yield a page acceptable at limit one. The cursor advances one ordinal and the projected consumer and journal admit a complete exchange of that page.
:::

The deployment must justify which snapshots and outcomes are authentic. Matching bytes alone cannot identify the serving process or establish that a particular response reached the caller.

:::theorem "sqlite-journal-range-reads" (parent := "journal-evaluator-implementation") (uses := "protected-journal-pull, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.Selected, Hydra.Evaluator.SQLiteJournal.Blob, Hydra.Evaluator.SQLiteJournal.TerminalFields, Hydra.Evaluator.SQLiteJournal.RangeRows, Hydra.Evaluator.SQLiteJournal.local_reads, Hydra.Evaluator.SQLiteJournal.protected_reads")
For SQLite, assume each data row returned by the range query describes one permitted applied snapshot. Decoding its fields must recover the source, report length, exact byte slice and either an open status or a seal for the complete row count. Under this assumption both the local reader and the handler obtained by opening the protected journal satisfy the successful handler premise. The protected case uses the authority of that open.
:::

These checks still rely on SQLite's transaction, join and BLOB operations. A join on ordinal alone could return the right position from a different attempt.

:::theorem "grpc-evaluation-large-record-transport" (parent := "journal-evaluator-implementation") (uses := "sqlite-journal-range-reads") (tags := "open-obligation")
*Open obligation.* Establish readability for every record the deployment accepts under its advertised transport bounds. The SQLite fallback covers one report within its reconstruction budget and with bounded metadata. Larger source bindings and terminal outcomes still need their own range reads or admission limits. The ordinary page adapter still observes its report rows before applying the wire budget. Bounding that backing read and retaining progress across interrupted reconstructions remain open.
:::

:::definition "remote-evaluation-cursor" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, remote-evaluation-page-cursor") (lean := "Hydra.Evaluator.Remote.Cursor.acceptPage, Hydra.Evaluator.Remote.Progress, Hydra.Evaluator.Remote.Progress.delivery, Hydra.Evaluator.Remote.poll, Hydra.Evaluator.Remote.backend")
A poll checks the original source and attempt and delivers fresh reports from the validated page. The reader constructs each advance with its cursor and fresh reports together. The public Lean API exposes those observations through projections. The consumer keeps the terminal count while draining later pages. The convenience backend replays from ordinal zero and can stop on a local idle budget or cancellation. A coordinator using one-step polls has to recover both the position and the observations or obligations it recorded through that position.
:::

:::theorem "runtime-page-delivery" (parent := "journal-evaluator-implementation") (uses := "bounded-page-delivery-refinement, remote-evaluation-cursor") (lean := "Hydra.Evaluator.Remote.Poll.fresh, Hydra.Evaluator.Remote.Poll.observed, Hydra.Evaluator.Remote.Poll.response, Hydra.Evaluator.Remote.Poll.retained, Hydra.Evaluator.Remote.Poll.afterPage, Hydra.Evaluator.Remote.Poll.projection, Hydra.Evaluator.Remote.Poll.terminal, Hydra.Evaluator.Remote.Poll.cached, Hydra.Evaluator.Remote.Poll.failed, Hydra.Evaluator.Remote.Poll.retry, Hydra.Evaluator.Remote.Poll.interrupted")
When an open poll succeeds, the actual reader returned a page at the requested cursor. That page satisfies the session checks. The typed reply keeps the reader's page intact. The progress value carries exactly the ordered rows of this page. The cursor retains the first marker, even if a later page omits it. The bounded pull and page project to exactly the progress value's delivery list. A poll that reaches the terminal count ends that list with the retained count and outcome, without certifying coverage. A positive-limit poll of a drained cursor can replay that observation locally.

A propagated I/O exception comes from the reader and can include a decoding error. A successful retry at the same cursor fits the page session. Suppose the first row of the initial poll denotes a job and the next poll at the returned cursor raises an I/O exception. The model inbox has received no end marker from the first poll. That job remains visible under every later delivery.
:::

Two readers can agree on the attempt, source and ordinal yet supply different bytes for the next row. The checks do not compare unread rows with an independent history. The caller supplies the input provenance and report interpretation. Linking them to a real producer, establishing journal continuity, and relating the model inbox to application callbacks and dispatch remain open.

## Durable shard discovery

:::group "shard-discovery-implementation"
Durable shard discovery
:::

:::definition "iets-shard-placement" (parent := "shard-discovery-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Evaluator.ShardPlanner.Geometry, Hydra.Evaluator.ShardPlanner.Geometry.owner_append, Hydra.Evaluator.ShardPlanner.Inventory.plan_valid, Hydra.Evaluator.ShardPlanner.Inventory.validate_offer")
The Iets adapter enumerates bounded hash buckets and retains the exact geometry for each offer. A path keeps its owner when its prefix has reached partition depth. Placement reuses the common finite snapshot planner with compatible evaluator offers. The validator checks its original offers and charge vectors. The result advises assignment. Issued grants and coverage are separate observations.
:::

:::definition "remote-evaluation-chunks" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, evaluation-shard-session") (lean := "Hydra.Controller.ParallelEvaluation.profileFor, Hydra.Controller.ParallelEvaluation.attributionFor, Hydra.Controller.ParallelEvaluation.run, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ParallelEvaluation.Result.allSuccessfulSeals")
The bounded driver takes authorized Iets chunks for a common input and context. Each worker profile binds the snapshot, context, geometry, authority, and origin store. A legacy profile also includes the invocation. An attributed Start can reuse its static profile across operations, with each journal carrying the distinct durable operation token. A callback can consume one worker's attributed reports while independent readers poll. Journal closure accounts for the end of each observed report sequence. Coverage requires its own evidence and a deployment binding to the effective evaluator context.
:::

:::definition "iets-controlled-v2-launch" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsContext.Contract.context, Hydra.Evaluator.IetsContext.fromDescriptor, Hydra.Evaluator.IetsContext.Launch.matches_exact, Hydra.Evaluator.IetsContext.Launch.prepare")
The opt-in binds the expected source and evaluator NAR hashes and the pinned `nix-store` executable in a v2 profile. Configure the controller with `Contract.snapshot`, `Contract.context`, and `rawArgs`. Configure each `hydra-evaluator-worker` with an existing directory at the absolute `controlledScratch` path and the matching profile. Start requires the retained operation and exact profile bytes. A malformed context in the reserved namespace refuses the profile. Before spawning a fresh attempt, the worker verifies both NARs with its local daemon and requires a source with no external store references. It reads a regular UTF-8 source file of at most 64 KiB without NUL bytes and passes the verified text as the evaluator expression.

The worker starts Iets with a fixed directory, a clean process environment, restricted pure evaluation, offline mode, and IFD disabled. The supported subset is self-contained expressions. Relative imports, external fetches, flake resolution, arbitrary evaluator arguments, and aggregate membership require a different launch contract. The deployment supplies trusted pinned Nix and Iets packages, stable store contents, and authorized access to the journal and origin store. This check supplies no evidence about unreported names.
:::

:::theorem "iets-controlled-prelaunch-observation" (parent := "shard-discovery-implementation") (uses := "iets-controlled-v2-launch, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsJournal.observeTerminal_process_error, Hydra.Evaluator.IetsJournal.TerminalOutcome.validReportCount, Hydra.Evaluator.IetsJournal.prelaunch_lookup_unknown")
If controlled input preparation fails before Iets is spawned, the attempt records a preparation refusal with zero reports. Its terminal observation leaves every reported-name query unknown. A spawn or process I/O error leaves the journal open. The direct-evaluator pool can settle the failed attempt and release its original hold through the usual exact grant and release policy.
:::

:::theorem "iets-journal-route-binding" (parent := "shard-discovery-implementation") (uses := "remote-evaluation-chunks, durable-evaluation-operation-attribution") (lean := "Hydra.Controller.ParallelEvaluation.Input.profileBindingFrom_sound")
When reconnecting recovers a worker profile, attributing that profile to the configured operation gives exactly the retained journal binding.
:::

### Which child reports can the parent accept?

:::definition "sqlite-shard-frontier" (parent := "shard-discovery-implementation") (uses := "scoped-shard-frontier, shard-settlement-receipt") (lean := "Hydra.Controller.ShardAuthority.SQLite.openRegistry, Hydra.Controller.ShardAuthority.SQLite.Registry.ensurePartition, Hydra.Controller.ShardAuthority.SQLite.initialPartition_exact, Hydra.Controller.ShardAuthority.SQLite.initialPartition_perm, Hydra.Controller.ShardAuthority.SQLite.Registry.submit, Hydra.Controller.ShardAuthority.SQLite.Registry.snapshot")
The SQLite registry for one immutable parent compares the exact operation and current child epoch. In one transaction it can retire the predecessor, install all declared successors, and retain a receipt. It calls the supplied scope and settlement checker before comparing the current assignment at the write.

Dynamic initialization installs the root obligation. Static initialization commits the immutable parent, partition descriptor, and peer obligations together. The deployment establishes that the peers partition the whole request. Lean proves that normalization retains exactly the supplied nonempty inventory with distinct keys and produces the same descriptor for every ordering. Exact retries recover the initial binding after a peer retires and a new controller opens the ledger.

The shared SQLite client sends batches of at least 64 KiB through standard input, with the same connection settings and exit checks as short batches. The Linux fixture accepts and replays a positive and a partial-failure seal with exact bindings larger than the process argument limit.
:::

:::definition "sqlite-shard-positive-receipts" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-frontier, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.SQLite.Report, Hydra.Controller.ShardAuthority.SQLite.Registry.acceptReport, Hydra.Controller.ShardAuthority.SQLite.Registry.reports")
A fresh positive requires the exact current scope, assignment, and a validated producer ordinal. The write retains both the physical report receipt and the first citation for the segmented job name. An exact historical retry recovers that citation after an assignment change. A compatible replacement keeps the first citation and a conflicting fact is refused.
:::

:::definition "shard-report-realization-materialization" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, realization-registration-replay") (lean := "Hydra.Controller.ShardAuthority.Materialize.workerIdentity, Hydra.Controller.ShardAuthority.Materialize.checkReport, Hydra.Controller.ShardAuthority.Materialize.accept, Hydra.Controller.ShardAuthority.Materialize.intentFor, Hydra.Controller.ShardAuthority.Materialize.reconcile")
The Iets event adapter checks the persisted parent input and exact assigned journal at the cited ordinal. It compares the normalized positive fact and separately returns diagnostics to the caller. The retained citation gives the original journal, ordinal, and origin store even when a replacement produces the same positive fact.

Selected realizations can register as soon as the positive commits. Each registration uses the parent attempt, segmented job name, and whole selected request, with the first citation as immutable evidence. If a registration reply is lost or the consumer stops before registration, a later sweep reuses the retained citation and the same selection policy. Scope, epoch, and the durable binding to the producer are supplied by the provisioning authority.
:::

:::theorem "shard-report-receipt-session" (parent := "shard-discovery-implementation") (uses := "shard-settlement-receipt, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.cite, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.observe, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.exchange_trace, Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.project_trace")
The interpretation maps a SQLite report to its logical parent, scope, assignment, ordinal, job name, and fact. A new or replayed SQLite receipt gives the returned canonical citation, which the controller uses to register selected work. The checked interpretation reuses the two-role choreography and projects a finite caller trace after hiding authority effects and replacements.
:::

:::theorem "shard-report-replacement-cut" (parent := "shard-discovery-implementation") (uses := "shard-report-receipt-session") (lean := "Hydra.Controller.ShardAuthority.SQLite.ReportRefinement.replacement_across_cut")
An authorized predecessor submits the first positive report for a name and sees a connection cut. The same call and cut are possible before and after commit. If a replacement takes effect before the retry, the uncommitted report is refused and the committed report recovers its original citation. Neither retry changes the resulting authority state. Using the earlier journal check as the commit guard would accept the uncommitted predecessor report. The model uses the parent's current assignment at the effect. The {bpref "durable-shard-runtime-refinement"}[durable adapter correspondence] remains open.
:::

:::definition "sqlite-shard-parent-seal" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, absence-requires-coverage") (lean := "Hydra.Controller.ShardAuthority.JournalBinding.Identity, Hydra.Controller.ShardAuthority.Sealing.replay, Hydra.Controller.ShardAuthority.Sealing.Observation.certify, Hydra.Controller.ShardAuthority.Sealing.openDecisionStore")
A successful seal requires every obligation to be settled, a full replay for each assignment, and a supplied root coverage certificate. Replay takes the exact attempt and source from the identity retained with the assignment. The deployment resolves that identity to the configured journal authority. Each page compares its producer attempt and source binding, including a terminal page with zero reports. The policy interprets the producer outcome and diagnostics. The SQLite adapter compares replayed positives with the accepted physical receipts and holds the first terminal receipt. An unresolved frontier defers sealing. An abandoned obligation permits a partial-failure receipt with no absence claims. The coverage policy must also account for first positive citations retained from superseded producers.

A completed request can have a definite unmet eligibility requirement. Its terminal receipt retains a reason and the same exact replay citations required for coverage. A missing route, incomplete journal, or replay exceeding the configured bound supplies no such receipt.
:::

:::theorem "shard-parent-seal-observations" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-parent-seal, scoped-discovery-coverage") (lean := "Hydra.Controller.ShardAuthority.Sealing.Observation.certify_requires_settlement, Hydra.Controller.ShardAuthority.Sealing.Observation.certify_reconciles_positives, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_denotes, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_absent_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
Each obligation in a checked coverage candidate has an exact settled assignment and a journal replay whose positive reports agree with the retained physical receipts at that assignment. The observation's executable lookup denotes the corresponding partial discovery. It reports absence exactly when there is no retained positive at the name and the successful seal's certificate covers the name. A terminal receipt for unmet eligibility keeps every unreported name unknown.
:::

### Restarting discovery within a replay budget

:::definition "iets-shard-headless-run" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, shard-report-realization-materialization, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsRun.openSQLite, Hydra.Controller.ShardAuthority.IetsRun.Service.claim, Hydra.Controller.ShardAuthority.IetsRun.Service.stream, Hydra.Controller.ShardAuthority.IetsRun.Service.reconcile, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
Open a controller for an immutable parent and guarded shard frontier. A deployment can install its static partition and claim each chunk with the exact compiled producer identity. After reopening, the controller recovers the profile, operation, attempt, and artifact origin from retained assignments and resolves them through the configured journal connector. The streaming driver resumes the assigned part of the frontier. Each positive is checked at its committed ordinal and can register realizations before either the producing journal or the parent closes.

Closure replays each settled journal using the same binding and positive projection. After exact replay, a root policy can certify coverage or explain why the completed request did not satisfy its finite selection. The latter retains the checked producer citations and certifies no name absence. Streams bound reader concurrency, page sizes, and idle polling, and retain the materialized prefix. The deployment supplies endpoint deadlines, the effective evaluator context, and the durable selection and coverage policies.
:::

:::definition "iets-shard-replay-budget" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, sqlite-shard-parent-seal") (lean := "Hydra.Controller.ShardAuthority.Sealing.ReplayBudgetExceeded, Hydra.Controller.ShardAuthority.Sealing.replayWithin, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
Closure scans settled child journals sequentially within a per-child row budget. Whole replay asks for at most one row beyond the remaining allowance to detect exhaustion when the terminal marker is unavailable. A checked page that exceeds this budget reports the affected shard, budget, and observed lower bound, while the parent remains open. The worker's exact attempt and the original report ledger remain assigned to the run.

The web gateway uses a runtime replay allowance independent of the retained trigger and evaluator profile. Ordinary finite requests with a positive allowance use durable checkpoints. Mixed replay retains the earlier whole-journal bound and holds its checked inventory frames until closure.
:::

:::definition "iets-durable-replay-checkpoint" (parent := "shard-discovery-implementation") (uses := "iets-shard-replay-budget, sqlite-shard-positive-receipts") (lean := "Hydra.Controller.ShardAuthority.ReplayCheckpoint.openSQLite, Hydra.Controller.ShardAuthority.ReplayCheckpoint.Store.verify, Hydra.Controller.ShardAuthority.Sealing.Observation.checkpointReplay, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_append")
An ordinary Iets manifest checks terminal success and a conjunction of per-report conditions. That conjunction composes across consecutive report ranges. The checkpoint compares the exact parent, retired assignment and settlement, replay policy version, journal identity, and terminal count. Each bounded range compares its normalized positives with the immutable physical receipts and canonical facts in the same SQLite transaction that advances the next ordinal. Verified progress remains pending until every child reaches its terminal count and the parent policy can decide the request.

After reopening, an ordinal-zero probe observes any expired prefix and checks the retained marker and source before a resumed read. A missing route, changed binding, or compaction leaves the request uncertified. The ordinary gateway can finish a journal larger than its allowance through successive passes. It retains only the new page of producer events at a time. The existing parent closure still reads the positive ledger and frontier together. The general SQLite and journal correspondence remains open.
:::

:::definition "iets-report-ownership" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, iets-durable-replay-checkpoint") (lean := "Hydra.Controller.ParallelEvaluation.reportInScope, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.allowsReport")
A nonfatal diagnostic for an unrelated branch can pass the manifest check. It still belongs to the shard that owns its path, even above the split depth. Live delivery checks the whole page before callbacks. Full replay and incremental replay independently check the same ownership rule before accepting a supplied settlement as evidence for a terminal decision. Only a diagnostic at the empty path can come from any shard. It blocks a finite request because the empty path is a prefix of every required name.

Finish ongoing checkpointed runs before upgrading. Version 2 of the ordinary manifest replay policy refuses progress recorded under version 1, which could skip this diagnostic ownership check. Unsealed parents with version 1 checkpoints cannot resume under version 2. Existing parent receipts retain their original meaning.
:::

### Which requests does the inventory cover?

:::definition "iets-finite-request-coverage" (parent := "shard-discovery-implementation") (uses := "iets-job-reports, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.named, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.create, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify")
An operator can bind a finite manifest of required names before launching the shards, optionally fixing their normalized positive facts. Each required name needs a first retained citation and a matching physical positive from a settled assignment. Sealing checks that those physical positives appear in exact journal replays. A failed child, fatal diagnostic, or diagnostic at a prefix of a required name prevents this certificate. Check prefixes across the whole manifest because a shallower error may hide a name assigned to another shard.
:::

:::definition "numbered-iets-replacement" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.Replacement.attempt, Hydra.Controller.ShardAuthority.Replacement.claim")
A headless controller can replace a producer in a retained fixed Iets partition. It numbers journal attempts by chunk and comparison epoch, including the initial claim. Each operation submits that exact attempt to the existing SQLite comparison and receipt interface. Returning to an earlier worker creates a fresh journal key. All claim writers must follow the same numbering, and every reachable producer journal must reserve the invocation for this parent. Deployments sharing a journal authority therefore need disjoint invocation ranges or a shared allocator. Earlier accepted reports retain their first realization citation. Physical capacity and quiescence remain separate from the claim. The web deployment still uses configured producer placement.
:::

:::theorem "numbered-iets-attempt-injectivity" (parent := "shard-discovery-implementation") (uses := "numbered-iets-replacement") (lean := "Hydra.Controller.ShardAuthority.Replacement.attemptNumber_injective, Hydra.Controller.ShardAuthority.Replacement.attempt_injective, Hydra.Controller.ShardAuthority.Replacement.initial_attemptNumber, Hydra.Controller.ShardAuthority.Replacement.attempt_exists_iff, Hydra.Controller.ShardAuthority.Replacement.attempt_invocation")
Within one fixed partition, equal allocated attempt numbers identify the same chunk and compared epoch. The initial comparison uses the existing static numbering. A wire attempt retains the parent invocation and exists exactly when the calculated number fits its unsigned 64-bit field.
:::

:::theorem "iets-finite-request-observations" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-coverage") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify_requires_positive, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.lookup_ne_absent, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_refuses_requested_prefix")
Each covered name has a canonical positive, and agrees with its expected fact if the manifest fixed one. A seal backed by this certificate cannot answer absence. An ignored named diagnostic must be outside the ancestry of every requested name. Unlisted names remain unknown unless a positive citation was independently accepted.
:::

:::theorem "iets-finite-selection-unsatisfied" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-observations, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_refuses_certificate, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_none_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
For the bound manifest, exactly one of a positive certificate or an unmet required name follows from a fixed report inventory. The controller records a terminal selection failure only after every child has settled and exact journal replay agrees with the accepted physical ledger. An unavailable or misrouted journal, an incomplete read, and exhaustion of the replay bound leave the decision pending. The terminal receipt records the unmet request and replay citations. Lookup preserves accepted positives and leaves unreported names unknown.
:::

:::theorem "iets-worker-inventory-coverage" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsInventory.decode, Hydra.Evaluator.IetsInventory.decodeCollector, Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound")
The public `eval-jobs` stream contains jobs and diagnostics. In the pinned probe, a missing path, a scalar attribute, and a derivation hidden by the recursion policy produced identical public streams and successful exits. The private worker channel emits a separate branch inventory containing child names. The checker binds an inventory to its exact producer and queried segmented path. At the split boundary the list includes only children assigned to that worker. For each covered descendant, the proof identifies a missing next segment from the branch's actual child names, conditional on the trusted worker having enumerated its slice. An omitted name outside that slice, a listed but uninspected child, and a diagnostic supply no structural exclusion.
:::

Run `python3 lean-tests/IetsInventoryProbe.py IETS .lake/iets-inventory` with the pinned executable. Check those observations with `lake env lean --run lean-tests/IetsInventory.lean .lake/iets-inventory`.

The optional `iets-with-branch-inventory` package patches that same pin. Its `--emit-branch-inventory` option compares the worker's segmented path with the collector's outstanding branch command before exporting the response as versioned JSONL. It uses the emitter shared by jobs and diagnostics. Lean checks the encoded partition geometry against the configured partition and attributes rows to the producer supplied by the trusted journal resolver. Set `--collector` on the probe to exercise that option. The mode requires worker-backed traversal and excludes aggregate rewriting.

### Checking mixed and overlapping inventories

:::definition "iets-mixed-inventory-journal" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, shard-parent-seal-observations") (lean := "Hydra.Evaluator.IetsInventoryJournal.capture, Hydra.Evaluator.IetsInventoryJournal.replay, Hydra.Evaluator.IetsInventoryJournal.Sealed.project, Hydra.Evaluator.IetsInventoryJournal.Projection.omission")
The mixed journal captures every row's original bytes under one sequence of ordinals. Replay checks the exact attempt and profile binding and requires a managed terminal's embedded attribution to agree before interpreting its outcome. It retains jobs and diagnostics alongside inventories and uses the terminal's exclusive count before projecting. Projection requires a successful exit and rejects duplicate or contradictory paths. A finite lookup follows retained branch inventories to a covered missing edge. An unobserved ancestor, an omitted child outside the inventory's slice, or a diagnostic ancestor leaves the query without an exclusion.
:::

:::definition "iets-live-inventory-capture" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal, iets-report-stream") (lean := "Hydra.Evaluator.Iets.runRaw, Hydra.Evaluator.IetsInventoryLive.prepare, Hydra.Evaluator.IetsInventoryLive.capture")
The headless launcher prepares the opt-in collector and binds its journal authority, attempt, executable, exact arguments, partition, and attested context before spawn. It rejects options that can override the selected traversal. The same serial process reader used for ordinary reports forwards mixed rows into the durable journal, including the original line terminators. Exact retry recovers the existing attempt. A conflicting binding, including a different journal authority, cannot reuse it. Exhausting the row budget leaves the committed prefix without a terminal marker.

The live adapter uses the direct owned-process launcher. Combining it with managed execution and exposing its structural exclusions through the web workflow require additional correspondence. The deployment supplies the trusted collector and attests the effective inputs and environment.
:::

:::definition "iets-mixed-profile-admission" (parent := "shard-discovery-implementation") (uses := "iets-live-inventory-capture, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.IetsInventoryProfile.ofDescriptor, Hydra.Evaluator.IetsInventoryProfile.Mode.executionReader, Hydra.Evaluator.Profiles.Service.start, Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.settle")
An attributed worker profile can select the direct mixed collector through a versioned descriptor. The profile fixes the journal authority and partition. The retained grant carries the exact profile bytes and operation token, and the worker starts only after the matching journal begin. The grant's terminal probe uses this same encoding, so a leading inventory occupies ordinal zero even while an attempted Start reply is lost. It checks the original terminal attribution before consulting the separate quiescence policy. Ordinary reports keep their existing decoder. A direct mixed launch and a managed launch use distinct profile modes and terminal envelopes.
:::

:::theorem "iets-mixed-inventory-observations" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.rows_count, Hydra.Evaluator.IetsInventoryJournal.Sealed.row_identity, Hydra.Evaluator.IetsInventoryJournal.Omission.sound")
The replay includes exactly the terminal count of physical rows, each with its original ordinal and the resolved producer attribution. An omission cites a checked retained inventory. Under that inventory's same-invocation interpretation, the queried descendant has a genuinely missing edge. The SQLite fixture checks retention, bounded replay, refusals, and partial slices using patched collector output. It also tests foreign attempt and source fields inside otherwise matching managed terminal pages. The default web workflow still uses finite positive requirements.
:::

After the collector probe, run `lake env lean --run lean-tests/IetsInventoryJournal.lean SQLITE .lake/iets-inventory.sqlite3 .lake/iets-inventory` with the pinned SQLite executable.

:::theorem "iets-overlapping-inventory-agreement" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-journal, scoped-membership-agreement") (lean := "Hydra.Evaluator.IetsInventory.Frame.agrees_iff_eqOn, Hydra.Evaluator.IetsInventory.Frame.pairwise_agrees_iff_exists_represents, Hydra.Controller.ShardAuthority.Sealing.replayWith, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
Two inventories of the same segmented branch must agree on child membership wherever both enumerate it. The finite comparison decides equality on that common scope. For a family of frames grouped at the branch, the comparisons pass precisely when they admit one common child set on the covered slices. The controller obtains each frame from the same complete replay that checked the settled assignment's producer and source. Disjoint child scopes at the split can list different names. The web gateway still uses positive requirements and leaves unreported names unknown.

The mixed shard SQLite fixture checks agreeing root inventories, disjoint root slices, and contradictory complete journals. The contradiction leaves the parent uncertified even when an accepted positive satisfies the finite request.
:::

:::theorem "iets-inventory-positive-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, canonical-shard-report-citation") (lean := "Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_iff, Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_of_tree, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
In one coherent attribute tree, traversal stops at a job and every edge to a job exists. A branch observed at or below a positive job path conflicts with that leaf. An enumerated ancestor also conflicts if its covered slice omits an edge to the job. The controller checks the retained first citations, including positives from superseded attempts and names outside the finite selection. A conflict leaves the parent uncertified and preserves the original citations.

The SQLite fixture checks a positive leaf that another shard describes as a branch, and convergent replacement inventories that omit a retained positive. Both cases pass a comparison of inventory frames alone. Compatibility is necessary for a joint interpretation. The deployment still has to establish the effective inputs and a common tree for the observations.
:::

:::theorem "iets-inventory-ancestor-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-observations") (lean := "Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
An observed descendant branch requires each edge on its path in the common tree. An ancestor inventory contradicts that observation when its slice covers an omitted edge along the path. The controller checks the exact segmented prefixes of each observed branch across settled journals. A missing ancestor frame or a frame outside the edge's slice leaves the corresponding membership unresolved.

The patched collector emits each ancestor frame before scheduling its children. A faithfully captured complete journal in the static partition therefore retains the ancestors of its observed branches. The SQLite boundary also accepts structurally valid replay sequences with unobserved ancestors. Its fixture supplies such a descendant and a contradictory covered omission from another journal. The conflict keeps the parent uncertified for finite requests with or without retained positives. An unrelated early positive and its realization registration survive. The controls cover both an omitted edge outside the slice and an unobserved ancestor.
:::

:::theorem "iets-unrestricted-discovery-coverage" (parent := "shard-discovery-implementation") (uses := "iets-discovery-refinement, durable-shard-runtime-refinement, iets-mixed-inventory-observations, iets-live-inventory-capture, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency") (tags := "open-obligation")
*Open obligation.* Establish which unreported names a partitioned Iets walk has covered for one effective input. The direct opt-in capture retains matched inventories from the same invocation. A deployment must authenticate worker configuration and justify how unresolved ancestors, skipped nodes, and aggregate membership affect each claim. The finite manifest policy certifies explicitly requested positive facts. Provisioning must still attest the source closure and resolved inputs and match the actual worker configuration. In a pinned pure run with fixed-hash inputs and IFD disabled, changing inherited `IETS_OFFLINE` turned a positive row into a named diagnostic without changing the successful process exit.
:::

:::theorem "durable-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "durable-shard-delegation, shard-report-realization-materialization, shard-parent-seal-observations") (tags := "open-obligation")
*Open obligation.* Relate concurrent SQLite acceptance, settlement, and seal histories to guarded discovery, including restart and replies lost at commit boundaries. The deployment must attach each retained journal identity to its configured authority and establish that all workers use the bound effective input and evaluation context. Configuration files, inherited environment, evaluator options, and resolved store data contribute to that premise. The Iets coverage policy must provide one coherent discovery across replacements, including a diagnostic at an ancestor of names assigned to another shard. Show that selection and replay preserve every request required by the parent policy. The SQLite and NixOS fixtures exercise parts of this correspondence with explicit inputs and policies.
:::

### Resuming shards through the gateway

:::definition "web-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "iets-durable-replay-checkpoint, iets-finite-request-observations, realization-registration-replay") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.evaluation")
A configured static partition uses the same durable web trigger and realization registry as a single evaluator. Registration retains its plan and operation token. Each child gets an exact journal attempt and the first accepted positive retains its own origin store for realization. A restart reconstructs the original plan, retries the same starts, and recovers registrations without waiting for all shards. An exact parent seal supports the terminal evaluation status. Finite coverage is limited to the required positive names and supplies no assertion of unrestricted absence.
:::

:::definition "web-shard-listener-reattachment" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-journal-route-binding") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan.resolve, Hydra.Web.Jobsets.ShardConfig.Plan.resolve_preserves_producer, Hydra.Web.Jobsets.Sharded.coordinate")
The scoped gateway configuration resolves a current listener by retained journal authority, profile, and artifact origin. The current reader parallelism controls processing of the retained partition. The original address still identifies the route that can submit a fresh Start for an existing run. At a different address, the gateway can attach only by observing the exact attempt and source already in that journal. Shared evaluator admission also checks the original grant. An empty or mismatched journal leaves the attempt pending.

Existing trigger encodings retain their original address and parallelism fields. Fresh triggers record the current admission route. Listener reattachment requires continuity of the original durable journal. Relocating an attempt that never reached the original journal, replacing its journal authority, and fencing obsolete launch routes require separate coordination.
:::

:::definition "web-mixed-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-mixed-profile-admission, iets-mixed-inventory-observations, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan, Hydra.Controller.ParallelEvaluation.readerFor, Hydra.Controller.ParallelEvaluation.Row.report?, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Evaluator.IetsInventoryJournal.checkStructure")
A static web plan can retain an `inventoryRowLimit` and use evaluator profiles configured for mixed capture. Paging and settlement count every physical row. The streaming callback and positive reread use the producer's original ordinal, including after one or more inventories. Recovery uses the same retained row mode, operation token, profile, and grant. The ordinary plan encoding is preserved when the option is absent.

Closure checks structural consistency within each journal, agreement on overlapping inventories, and compatibility of each inventory with observed descendant branches and retained positive paths. A contradictory inventory leaves closure uncertified and preserves any previously accepted positives and realization registrations. The web workflow still uses positive requirements and leaves unreported names unknown.
:::

:::theorem "web-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, durable-shard-runtime-refinement") (tags := "open-obligation")
*Open obligation.* Relate repeated gateway commands, static partition claims, and evaluator calls to the exact parent and child histories throughout recovery. The configured mode fixes placement per run and can use {bpref "shared-shard-evaluator-admission"}[shared shard admission] to account for each admitted producer. Dynamic replacement needs to fence old assignments and account for earlier attempts and any overlapping physical work. Settlement depends on the deployment's whole-attempt execution evidence.
:::

## Evaluator admission and report processing
%%%
tag := "evaluation-dispatch-adapters"
%%%

### Reserved remote evaluation

:::group "evaluation-admission-implementation"
Remote evaluation admission
:::

:::definition "reserved-remote-evaluation" (parent := "evaluation-admission-implementation") (uses := "atomic-reservation-and-grant, evaluation-dispatch-work, durable-evaluation-operation-attribution, start-operation-correlation, evaluation-settlement-evidence") (lean := "Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.begin, Hydra.Controller.RemoteEvaluationWork.settle, Hydra.Controller.RemoteEvaluationWork.Endpoint.grpc")
An evaluator offer can use the same immutable attempt descriptor for placement, the guarded grant, and launch. The controller checks the original grant and its current held dispatch before sending Start. The dispatch can change while the request is in flight. Superseding the assignment or losing the reply leaves the hold charged. Report readers can observe open prefixes independently of the Start reply. The controller compares the exact attributed journal marker and asks the execution boundary for quiescence before resolving and releasing that grant. A superseded attempt can release its own hold after quiescence while its stale outcome leaves the current decision unchanged. If Start never arrives, an empty journal alone cannot rule out a later launch.
:::

:::definition "named-capacity-evaluator-dispatch" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, sqlite-named-capacity-ledger") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.interpret, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settle")
A caller can open a named capacity scope and pass its exact prepared grant call to the evaluator admission library. The interpreter extracts the work descriptor for the journal and Start arguments. Receipt lookup and the current dispatch check still compare the complete binding, including demand and original work. Settlement obtains the assignment from that exact grant and presents its original call and attributed terminal marker to the quiescence boundary.

A native evaluator fixture charges the named resources before Start, withholds the grant and Start replies, and recovers the same running attempt in an independent process. A changed demand producing the same work fails the receipt check. A current dispatch with the changed descriptor fails before Start. The gated producer emits a report before exit, and its seal leaves the named resources charged until a separate positive quiescence observation. An exact settlement retry leaves the original release unchanged.

The packaged queue records grants that can be consumed by the {bpref "headless-named-evaluation-consumer"}[headless evaluator]. The {bpref "web-named-queue"}[scheduled gateway] uses this queue. Other gateway modes retain their own admission policies.
:::

:::definition "headless-named-evaluation-consumer" (parent := "evaluation-admission-implementation") (uses := "named-capacity-evaluator-dispatch, headless-named-capacity-admission, durable-window-cursor") (lean := "Hydra.Completion.ResourceReservedSQLite.heldPage, Hydra.Controller.DurableQueue.SQLiteCursor.openEvaluationSweep, Hydra.Controller.NamedEvaluationConsumer.run")
`hydra-scheduler execute-evaluations` opens the initialized named queue storage. A bounded scan over the evaluation request range recovers the exact original calls of charged assignments. Its durable consideration cursor is scoped to the configured evaluator roster. A pass advances through temporarily unavailable work and wraps when it reaches the end. The cursor carries no launch permission. Separate consumers can see the same grant and retry the same attributed Start.

Each observation checks the held grant's exact receipt with the provisioned route. A verified terminal seal can settle an older assignment after positive quiescence. An open attempt can use Start only after a fresh exact current dispatch check. A restarted controller retries the same grant with its original attempt and operation token. A successor grant needs a fresh attempt. The evaluator journal serves positive reports independently while its producer runs. The optional {bpref "named-report-checkpoint"}[report sweep] runs independently of the held scan and can continue after settlement.

The route trusts an ordinary preparation rejection as evidence that the evaluator did not start. The reserved cancellation marker requires a separate {bpref "prelaunch-receipt"}[receipt] in this consumer. A managed producer requires the retained whole-process observation. A deployment can explicitly trust direct successful producer exit for a route whose execution boundary covers all of its work. A direct command failure or a missing observation retains the charge.
:::

#### Sealing an unused attempt and dispatching a replacement

:::definition "prelaunch-receipt" (parent := "evaluation-admission-implementation") (uses := "prelaunch-authority, prelaunch-omissions, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Journal.Prelaunch, Hydra.Evaluator.Journal.PrelaunchResult, Hydra.Evaluator.Prelaunch.Request.validate, Hydra.Evaluator.Prelaunch.encodedOutcome, Hydra.Evaluator.Prelaunch.apply")
An optional journal operation binds and seals an unused evaluator attempt in one decision. It arbitrates with producer admission at the same authority. A fresh seal or an exact replay establishes that this operation won. An ordinary binding is occupied even when the journal contains zero reports and identical terminal bytes. A conflicting binding or changed decision supplies no permission. The operator must protect the origin of the decision together with the binding and terminal.
:::

:::theorem "prelaunch-request-identity" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt") (lean := "Hydra.Evaluator.Prelaunch.Request.eq_of_source, Hydra.Protocol.EvaluationPrelaunch.apply_validated")
Two validated requests with the same attempt and attributed source are equal. Applying a validated request calls the supplied operation with precisely that attempt, source and encoded terminal. The operator separately determines who may invoke the operation at this journal.
:::

:::definition "prelaunch-journals" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt, prelaunch-promotion") (lean := "Hydra.Evaluator.SQLiteJournal.prelaunch, Hydra.Evaluator.PostgresJournal.prelaunch")
SQLite uses a write transaction over the attempt and its provenance record. PostgreSQL arbitrates on the unique attempt key and retains provenance in the attempt row. Both preserve earlier ordinary seals. Copying just the reports, source and terminal can preserve the visible page while changing an exact retry from replayed to occupied. The {ref "prelaunch-checks"}[journal checks] exercise recovery and promotion under controlled writers. An installation still needs one writable history and protection of each decision before acting on it.
:::

:::theorem "authority-indexed-evaluator" (parent := "evaluation-admission-implementation") (uses := "journal-authority-binding, reserved-remote-evaluation, prelaunch-receipt") (lean := "Hydra.Controller.RemoteEvaluationWork.Protected, Hydra.Evaluator.JournalAuthority.Reader, Hydra.Evaluator.JournalAuthority.Receipt, Hydra.Controller.RemoteEvaluationWork.Checked, Hydra.Controller.RemoteEvaluationWork.Checked.bound_of_protected")
Suppose a descriptor requires a protected journal or names one in the reserved namespace. Every checked route for that descriptor contains a protected endpoint whose identity equals the authority in the descriptor. The reader, Start receipt and prelaunch receipt share that identity as a type index. A legacy endpoint cannot supply this case.

Consider two journals containing identical attempts and reports. The sequence Start, then read, can be legal even if the read goes to the other journal. Ordering alone cannot prove agreement on the journal. The endpoint type requires agreement when composing operations. The adapter still has to obtain a reply from the designated history and correlate it with the actual request.
:::

:::definition "protected-evaluator-rpcs" (parent := "evaluation-admission-implementation") (uses := "authority-indexed-evaluator, evaluation-recovery-wrong-authority") (lean := "Hydra.Controller.RemoteEvaluationWork.Endpoint.grpcProtected, Hydra.Evaluator.Grpc.Start.startAtAuthorityOn, Hydra.Evaluator.Grpc.Endpoint.responseBefore, Hydra.Evaluator.Grpc.readerAtAuthority")
The gRPC adapter sends the expected identity on Start and on every page and report chunk. The evaluator checks the identity before admission. The client checks the returned identity before accepting the reply. Changing listeners during a large report therefore requires the replacement to serve the same authority. The protected gateway reader uses this path even when it only polls an earlier request.

Authority-qualified Start and Prelaunch use the {bpref "native-grpc-endpoints"}[bounded unary client]. Their receive loops use the same wire-byte allowance as the connection, with a final step to check completion. A fragmented reply can take more than 200 reads within the original deadline and byte limit. Ordinary Start retains its existing unary client.

Protected calls never fall back to unqualified methods. A protected listener refuses an ordinary Start. Unqualified read methods remain available for ordinary clients. Server wiring and the wire adapter are trusted to pair each observation with its real origin. Lean's index cannot authenticate the server or detect a copied journal.
:::

:::definition "prelaunch-grpc" (parent := "evaluation-admission-implementation") (uses := "prelaunch-request-identity, evaluation-prelaunch-session, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.handlerFor, Hydra.Evaluator.Grpc.Start.prelaunchOn, Hydra.Evaluator.Profiles.Service.profileBinding?, Hydra.Transport.Grpc.unaryBody")
The opt-in native RPC carries the logical authority, attempt, configured profile binding and operation token. The evaluator checks its provisioned identity and profile. The Prelaunch method on the evaluator listener accepts one uncompressed request in the generated field order with canonical encoding. The caller checks the echoed binding and disposition. These wire restrictions belong to this adapter.

After a lost reply the caller can repeat the exact operation. An older listener or a missing profile can prevent recovery. Matching the configured name cannot detect a replacement serving unrelated data. Restrict access to controllers entrusted with deciding supersession.
:::

:::definition "prelaunch-dispatch" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, prelaunch-grpc, prelaunch-journals, evaluation-prelaunch-race") (lean := "Hydra.Completion.ResourceReservation.Store.winnerWhileHeld, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settleSuperseded, Hydra.Controller.NamedEvaluationConsumer.Route.enablePrelaunch, Hydra.Controller.NamedEvaluationConsumer.advance, Hydra.Controller.RemoteEvaluationWork.Seal.quiescent")
To seal a superseded attempt with no journal entry, or to recover the reserved cancellation marker, the headless consumer first checks the exact original hold. It requires a later winner with a different operation and a different pair of journal authority and attempt. A missing dispatch alone cannot justify sealing. Only a winning receipt, a matching zero-report reread and a stale resolution permit release through this path. An ordinary seal follows the separate termination policy. An ordinary preparation failure with the reserved marker can leave the hold charged indefinitely.

This route assumes exclusive allocation of each journal attempt across grants and registries. Every Start, including a delayed one, must reach the same protected history as the reads and cancellation requests. An unqualified Start on a different listener with the same profile would defeat cancellation. The protected route therefore requires the journal identity even when the profile, operation token and attempt all match.
:::

:::definition "evaluation-replacement-command" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, protected-evaluator-rpcs, evaluation-recovery-session, evaluation-replacement-grant, evaluation-attempt-freshness") (lean := "Hydra.Controller.NamedEvaluationConsumer.validReplacement, Hydra.Controller.NamedEvaluationConsumer.replace, Hydra.Controller.NamedEvaluationConsumer.replaceFile")
`hydra-scheduler replace-evaluation` requests a successor for a headless evaluation. For a fresh proposal the command checks the original receipt and hold, assignment, current dispatch and open journal. It preserves the invocation, authority, claimant, profile binding and resource demand. It advances the attempt number and requires a different operation and token from the predecessor. Reusing a profile requires the deployment to keep the effective inputs stable. The atomic grant compares the assignment and charges the successor against all holds still present. The command never releases the predecessor. An exact retry can recover the successor receipt without repeating the fresh proposal checks. The regular consumer checks current dispatch again before Start.

The old producer may still report. The deployment must preserve its charge until separate evidence permits release. The grant transaction does not recheck that the predecessor is still charged. Adjacent token inequality does not establish global uniqueness. Browser selections remain tied to the original grant and the command excludes them. The current report sweep selects initial grants only. Applying a policy to the successor's reports and deciding which earlier positives remain eligible require the {bpref "evaluation-replacement-reports"}[report admission rule] at the point of registration.
:::

### Sharing evaluation capacity across gateways

:::definition "shared-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, remote-jobset-registration-recovery") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.openSQLite, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.start, Hydra.Web.Jobsets.EvaluationAdmission.Producer.observeTerminal")
The gateway can share one SQLite quota for evaluator producers across its configured journal authorities. The registry binds the admission policy and authority roster before accepting triggers. Evaluation and realization quotas use separate reservation namespaces. The gateway submits configured placements and periodically retries capacity refusals. The direct profile trusts an ordinary successful exit for its configured process. The gateway trusts an attributed preparation rejection as evidence that the producer never started. This policy does not recover a seal-if-unused receipt. For either managed exit, {bpref "managed-local-evaluator-join"}[local cgroup evidence] is required to release capacity. A logical terminal remains visible while unconfirmed physical work stays charged.
:::

:::definition "postgres-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, postgres-routed-transaction") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.postgresPolicy, Hydra.Web.Jobsets.EvaluationAdmission.openPostgres, Hydra.Web.Jobsets.PostgresMode.statement, Hydra.Completion.ReservedPostgres.openEvaluationWith")
The PostgreSQL adapter provisions an independent reservation namespace for evaluator requests. Its startup transaction binds the producer authority roster, slot quota, lifecycle policy, and writer scope along with the gateway's completion mode. Existing participants compare the same policy before accepting triggers. Every operation, including receipt recovery and settlement, uses the configured PostgreSQL transaction provider. The same evaluator protocol supplies exact terminal evidence. The deployment preserves each authority's journal and execution boundary independently of writer handoff.
:::

:::theorem "managed-provider-arguments" (parent := "evaluation-admission-implementation") (lean := "Hydra.Evaluator.ManagedIets.Provider.argv, Hydra.Evaluator.ManagedIets.Provider.argv_injective")
For a fixed provider, equal managed argument vectors imply equal configured options in the same order and equal source arguments. The provider matters. Iets with no options produces the same vector as `nix-eval-jobs` with a single `eval-jobs` argument and the same source. The receipt therefore records the provider separately. Equality of vectors says nothing about how an executable interprets them.
:::

:::definition "managed-local-evaluator-join" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, iets-report-stream, managed-provider-arguments") (lean := "Hydra.Evaluator.Profiles.Profile.managedProvider, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.IetsJournal.decodeObservedTerminal, Hydra.Controller.RemoteEvaluationWork.settle")
The Linux opt-in binds the local execution mode to the exact attributed profile before it starts. The gateway records its managed policy in the SQLite quota binding, so a replica using the ordinary policy cannot attach to that registry. The `systemd-cgroup-v2` descriptor selects Iets unless it also names the `nixEvalJobs` executable. Only the Iets adapter prepends the `eval-jobs` subcommand. Both commands append `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` and the source after the configured options.

A transient service contains the producer and its descendants in a protected cgroup. The trusted helper forwards each report as it arrives. Its exit receipt includes the provider, executable, actual arguments, exit code and emitted report count. Capture commits each report through the existing journal callback. The observed count must match before capture can seal.

A successful manager reply for the drained cgroup lets the terminal marker carry an independent execution observation. The reader checks the exact attempt and full journal source, including the operation token, before returning that observation. With a verified report count and observed command exit, a lost manager reply can still yield the logical terminal while the hold remains charged. A truncated stream leaves the attempt open. The capability covers the local producer process tree. Daemon store operations and any work outside that cgroup use their own accounting.
:::

:::definition "detached-managed-evaluator-capture" (parent := "evaluation-admission-implementation") (uses := "managed-local-evaluator-join, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.Profiles.Service.start")
The v2 managed profile delegates capture to an independent local systemd service. The evaluator's gRPC process submits the original attempt, profile, and operation token. The capture service rechecks the provider and executable against the managed profile. It owns the SQLite begin and enters the producer only on a fresh committed begin. Two detached services can receive competing submissions for one attempt, but only the first binding authorizes production.

The gRPC process first checks for the exact existing binding. After submission it waits for a bounded begin acknowledgement tied to that handoff. Losing the acknowledgement leaves the effect uncertain while the independent capture can proceed. A replacement endpoint can recover the exact attempt and stream the journal while the same capture owner continues writing it. Both transient services receive short paths to requests in the protected authority directory. Each service checks and consumes its exact request before acting, so a large legal profile need not fit a systemd command-line argument. An uncertain submission can leave a request file in the protected directory. Keep handoff files private and run matching helper versions throughout capture. The provider and full argument vector change the private command and receipt format. The quota registry binds the v2 profile policy, which preserves the interpretation of execution evidence across endpoint replacement.
:::

:::theorem "managed-evaluator-execution-boundary" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture, worker-replacement-settlement") (tags := "open-obligation")
*Open obligation.* Relate each evaluator reservation to the exact process boundary and launch permission for its attributed producer attempt. Retirement prevents a delayed Start from launching after settlement. The worker preserves evidence of an unused retired permission or completion of every process in the charged boundary. A successor can recover that evidence and release only the original reservation, or keep both attempts charged when spare capacity permits overlap. The controller needs this correspondence through worker failure and replacement.
:::

:::definition "shared-shard-evaluator-admission" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, web-shard-orchestration") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.start")
Each fixed shard uses a separate grant key containing its registered invocation and own attempt. The saved placement checks the producer authority, operation token, and compiled profile. Capacity refusal leaves that child pending. A reader can settle its own hold when the exact marker supplies the required execution evidence, before the rest of the partition finishes. A successor can replay an exact sealed child without sending another Start, including after release or while the hold awaits physical evidence. Parent closure depends on the separate shard settlement and coverage checks.
:::

### Publishing an evaluator's derivations

:::definition "producer-derivation-publication" (parent := "journal-evaluator-implementation") (uses := "detached-managed-evaluator-capture, iets-derivation-correspondence, nix-derivation-handoff, nix-publication-capture") (lean := "Hydra.Evaluator.DerivationPublication.Config.validate, Hydra.Evaluator.DerivationPublication.onAppend, Hydra.Evaluator.DerivationPublication.publish, Hydra.Evaluator.DerivationPublication.Result")
An operator can configure a managed evaluator to export the derivation closure of a selected job. A confirmed append or exact append replay gives the producer one opportunity to publish. It checks the requested outputs against the evaluator's derivation, copies the closure into the provisioned file cache using stock Nix, verifies the cache recursively and compares closure metadata. Each entry must carry the configured signer name. The operator controls the cache, key and origin store.

Publishing runs between records and can delay the next one. A shared polling budget limits the Nix commands. A failed check leaves the report intact and permits discovery to continue. A lost append reply can skip the export. By default the evaluator does not rescan the journal on restart. A successful check makes no promise about retention or visibility through the worker's route. The worker checks that route independently before launch. See the {ref "scheduled-web-checks"}[two-host test].
:::

:::definition "journal-authority-binding" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.JournalAuthority.Id, Hydra.Evaluator.JournalAuthority.SQLite.provision, Hydra.Evaluator.JournalAuthority.SQLite.openDatabase, Hydra.Evaluator.JournalAuthority.SQLite.transaction")
An operator provisions a new SQLite journal once. The evaluator records a fresh random identifier and returns it to the operator. Reopening a protected journal requires the same identifier. The service checks it again within each journal transaction, including calls by detached producers. A missing file cannot silently become an empty history for the same identifier.

The identifier names a history. Copying the database also copies its identifier. The deployment must preserve committed entries, exclude divergent writable copies and retire processes that ignore the identifier. A read-only repair may need the service to recover an interrupted write first.
:::

:::definition "producer-publication-repair" (parent := "journal-evaluator-implementation") (uses := "producer-derivation-publication, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.Citation.decode, Hydra.Evaluator.DerivationPublication.Repair.Valid.authority_unique, Hydra.Evaluator.DerivationPublication.Repair.read, Hydra.Evaluator.DerivationPublication.Repair.run")
An operator can retry a missed export using `--repair-publication`. The citation and the reader share a journal identity in their types. One set of citation fields can validate for at most one identity. The command resolves the original managed profile’s executable, including the configured `nixEvalJobs` path when present. It checks the attributed source, attempt, operation and ordinal against the committed positive report. It compares the selected name, output and derivation with the cited declarations before repeating publication under the configured profile.

Repair can proceed while the evaluation remains open. It does not start another evaluation, advance the journal, establish the controller's selection or promise future availability. The {bpref "producer-publication-sweep"}[optional startup scan] can revisit committed reports without a caller supplying individual citations.
:::

:::definition "producer-publication-sweep" (parent := "journal-evaluator-implementation") (uses := "producer-publication-repair, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.SQLite.sweep, Hydra.Evaluator.DerivationPublication.Repair.republish")
Enabling `repairPublicationOnStartup` requires a provisioned `prelaunchAuthority` and managed `derivationPublication`. Each validated serve invocation starts one background pass over the protected SQLite journal before binding the listener. It can therefore publish even if binding fails. The operator authorizes the current export policy for matching historical reports, including previously published entries. Keep the original profile, executable and store mapping stable.

The scan reads batches of up to 64 report coordinates through the initial maximum SQLite row identifier. Keep the history append-only and avoid `VACUUM` during the pass. Row identifiers only bound the scan. For each matching positive, the evaluator reconstructs a citation, rereads it through the protected reader and retries publication without changing the journal. A failed export leaves later reports eligible. An inventory read failure stops the scan. Concurrent appends beyond the cut and failed exports can require another startup or an explicit repair. The pass provides no delivery guarantee.
:::

### Realization registration from reports

:::definition "realization-registration-recovery" (parent := "recoverable-dispatch-implementation") (uses := "realization-citation-from-membership") (lean := "Hydra.Controller.RealizationHandoff.recover")
A recovery sweep reads committed citations and requests their registration through a supplied capability. The capability promises a stable logical key for exact retries, including after authority changes. A failed scope read stops the sweep. An uncertain registration reply remains local to that citation and can be retried from the committed source. Current demand and assignment authority govern subsequent dispatch.
:::

:::definition "sql-realization-registry" (parent := "recoverable-dispatch-implementation") (uses := "selection-registration-interface, realization-registration-replay") (lean := "Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openRegistration")
Both adapters own a configured exclusive request-ID interval. A transaction compares the exact origin and evidence and either recovers the existing key or allocates a fresh one. Conflicting evidence and exhaustion preserve prior bindings. Their inventory exposes registered requests, including requests awaiting a first grant. Other completion writers must respect the configured interval. PostgreSQL calls must reach the same logical registry or a successor preserving its acknowledged prefix.
:::

#### Selecting and checkpointing named reports

:::theorem "named-report-selection-coverage" (parent := "evaluation-admission-implementation") (uses := "report-registration-checkpoint, accepted-report-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.mem_selectedOutputs_iff, Hydra.Controller.NamedEvaluationMaterialization.First, Hydra.Controller.NamedEvaluationMaterialization.Required, Hydra.Controller.NamedEvaluationMaterialization.pageIntents, Hydra.Controller.NamedEvaluationMaterialization.mem_pageIntents_iff, Hydra.Controller.NamedEvaluationMaterialization.configure, Hydra.Controller.NamedEvaluationMaterialization.selected_iff_required, Hydra.Controller.NamedEvaluationMaterialization.checkpoint_required_recoverable, Hydra.Controller.NamedEvaluationMaterialization.Required.same_ordinal, Hydra.Controller.NamedEvaluationMaterialization.no_empty_checkpoint_of_required")
Fix the accepted prefix, producer rules and evidence function. The configured batch selects exactly the required intents on one page. Each comes from a name absent from the prefix and earlier rows of this page, with a positive answer containing a configured output. An unresolved path still counts. Every requirement for the same name cites the same first ordinal, even across different outputs. If any intent is required, clearing the input batch's intents cannot authorize a checkpoint with an empty secured set.

Given the guarded checkpoint and a path from the ready phase to its working state, each required intent has a recorded binding or retained reconstruction evidence. This model checks exact answers. Establishing the prior prefix and relating the runtime comparison of reordered output maps to the model remain open.
:::

:::theorem "selection-from-open-prefix" (parent := "evaluation-admission-implementation") (uses := "named-report-selection-coverage") (lean := "Hydra.Controller.ReportMaterialization.Core.selectRow, Hydra.Controller.ReportMaterialization.Core.AcceptedReport.intent, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.Offers, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.after_prefix, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_after_prefix_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offered_iff_required, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.repeat_positive")
Start with an open report table, framed rows and selection rules for this producer. After any successful sequence of classification steps, the table retains its input observation and remembers all earlier names, including diagnostics. The next row offers a realization intent exactly when it first binds a name to a job containing a requested output. The output path can still be unknown. The intent cites that row's ordinal, attempt, segmented name and output. Its evidence uses the original input observation and that job.

This decision needs neither a seal nor a successful suffix. A repeated positive answer with the same job observation leaves the table unchanged. A different observation gives a conflict. Over a successfully classified page, the offered intents and required intents agree by membership. Their order, the number of deliveries, attribution of the supplied input to the actual journal, and successful registration require separate arguments.
:::

:::definition "named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, selection-from-open-prefix, iets-report-materialization, report-registration-lost-reply, named-sqlite-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.openSweep, Hydra.Controller.NamedEvaluationMaterialization.SQLite.openJournal, Hydra.Controller.DurableQueue.SQLiteCursor.openReportSweep, Hydra.Evaluator.Remote.pollFresh, Hydra.Controller.ReportMaterialization.Core.registerRows")
The optional sweep visits retained first grants even after evaluator capacity is released. It fixes the selection policy in the ledger and checks the enrollment's selections when supplied. Scheduled browser enrollments require those selections. Each selected grant can supply one bounded page per visit. The reader checks the attempt, attributed source, next offset, contiguous ordinals and consistency with the retained terminal marker.

The journal retains the first report bytes and ordinal for each segmented name. Before advancing the offset it requires receipts for every selected output introduced on the page. A lost registration reply can leave a committed intent. Replaying from the old offset recovers its original key. The ledger records page progress and any newly observed terminal marker together, marking completion once the acknowledged prefix reaches the terminal count.

The {bpref "named-sqlite-replay"}[SQLite replay argument] reconstructs the ordered requests from successful page appends under a first-answer lookup premise. Recovery of the same keys requires immutable producer reports and protected registration and ledger histories. The registration and checkpoint transactions are separate. Their correspondence to the model and eventual visitation of outstanding grants under churn remain open.
:::

#### Retrying materialization from an open journal

:::definition "iets-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "report-materialization-contract, remote-evaluation-cursor") (lean := "Hydra.Controller.ReportMaterialization.Core.step, Hydra.Controller.ReportMaterialization.step")
The shared materializer takes a journal reader, a report interpretation, a job observation, and the caller's selection and evidence functions. It registers selections from the first accepted binding with the original source and ordinal. At a new ordinal, a positive answer with an equal job observation leaves the first answer and its registrations intact. An overlap at an existing ordinal must reproduce the exact journal record. The shared evaluator adapter supplies the parsed job and retains the original report line in the cursor. Its job observation compares the derivation and output mapping independent of the order of the output names.

A successful step returns the advanced cursor and table after the registry confirms all selected requests in the page. An uncertain reply can leave committed records whose exact keys a caller can recover by replay.

The gateway can schedule each request as soon as the registry returns its exact receipt. A contradiction later in the same page leaves the checkpoint unchanged. An earlier confirmed request retains its attribution and remains eligible for guarded dispatch. Once the producer's terminal marker is observable, the contradiction rejects report accounting for the run independently of the producer's exit. General {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] remains open.
:::

:::theorem "open-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "protected-journal-pull, iets-report-materialization, ordered-runtime-retry, ordered-runtime-selection") (lean := "Hydra.Controller.ReportMaterialization.Streaming.OpenPull, Hydra.Controller.ReportMaterialization.Streaming.OpenPull.poll, Hydra.Controller.ReportMaterialization.Streaming.recover, Hydra.Controller.ReportMaterialization.Streaming.receipt_at")
Retry a one-report Iets step from the same open checkpoint with fixed selection rules and evidence function. Both raw reads must agree with successful unmarked pulls at the same authority setting, attempt and next ordinal. Assume the protected source matches the encoded input and the retained report decodes successfully. Each poll then appends that event and advances one position without a seal.

Suppose a registration returns an IO error and the retry succeeds. The registry and callback observations must respect the registration model, with a positive registration of the interrupted intent and its key preserved through retry. The interrupted output belongs to a newly observed job matching a rule. The retry returns the preceding registration pairs in order, then that exact intent and key. The prefix locates the callback even if the same output appears again.
:::

The missing reply alone cannot establish whether this caller allocated the key. The proof assumes agreement between the raw reader and the pull. It leaves input identity, a durable checkpoint write, dispatch and the separate {bpref "named-report-checkpoint"}[named sweep] to their adapters.

# Placement advice

A planner chooses among the alternatives in a {ref "placement-snapshots"}[snapshot]. The service validates proposals against that snapshot. Estimates of load or missing inputs can influence which proposal the caller prefers. The {ref "check-planner"}[planner checks] cover the proposal. Reserving capacity requires a separate grant.

## Build placement and worker supervision
%%%
tag := "build-placement-and-supervision"
%%%

:::group "placement-implementation"
Placement advice and validation
:::

A planner proposes a placement. The {ref "queue-admission-adapters"}[queue] must still reserve capacity and the {bpref "named-instance-claim"}[worker] must claim permission to start. A grant can precede {ref "pool-scaling-adapters"}[worker activation].

:::theorem "finite-placement-validation" (parent := "placement-implementation") (uses := "placement-feasibility, placement-feasibility-composition") (lean := "Hydra.Scheduler.Placement.plan_valid, Hydra.Scheduler.Placement.validate_iff")
The validator accepts a supplied batch exactly when the selections are offered, have distinct work identities, and remain admissible in the simulated states left by earlier selections. The finite reference planner visits work in supplied order and selects the first fitting offer for each identity. It satisfies the same contract.
:::

:::theorem "greedy-placement-order" (parent := "placement-implementation") (uses := "finite-placement-validation") (lean := "Hydra.Scheduler.Placement.reordered_plans_admit_different_work")
With two one-slot workers, the greedy planner can put a flexible job on the only worker eligible for a restricted job. Processing the restricted job first lets the flexible job use the second worker so both fit.
:::

:::theorem "executable-placement-grant" (parent := "placement-implementation") (uses := "finite-placement-validation, validated-placement-grant") (lean := "Hydra.PlacementAuthority.fresh_grant_of_validated_choice")
The validator's correspondence supplies the placement premise of a fresh grant when the checked singleton matches the exact grant request and the validator sees the authority's current state. A successful comparison installs the assignment. The {bpref "sql-unit-reserved-grants"}[SQL unit pool] charges one slot per accepted grant and checks its current holds at the transaction.
:::

### Snapshot planning service

:::theorem "snapshot-placement-validation" (parent := "placement-implementation") (uses := "finite-placement-validation, placement-snapshot-interface") (lean := "Hydra.Scheduler.Snapshot.Valid, Hydra.Scheduler.Snapshot.validate_iff, Hydra.Scheduler.Snapshot.plan_valid, Hydra.Scheduler.Snapshot.validate_selections, Hydra.Scheduler.Snapshot.validate_capacity")
A snapshot supplies a correlation identity, finite resource limits and held charges, and ordered requests with offered machine alternatives. Each request has a stable identifier and an evaluation or realization kind. Resource names can describe machine-local or shared capacity. The caller accounts for still-charged work, including superseded assignments that have yet to settle.

The snapshot adapter interprets held load as the starting allocation and each selected offer as another allocation. Its validator accepts exactly when the input is well formed, the reply names that snapshot, and the interpreted selections satisfy the placement model. A successful reference plan passes this check. Lean proves that an accepted result selects distinct request identities, each with its exact offered kind, machine, and demand. For each declared resource, its held load plus the sum of the selected charges is at most its limit. The caller supplies the coherent inventory and eligible offers. The reservation authority rechecks current eligibility and capacity before recording a grant.
:::

:::theorem "snapshot-validation-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validateFast, Hydra.Scheduler.Snapshot.validate_eq_fast")
For every snapshot and candidate plan, the indexed validator returns exactly the result of the validator that replays reservations. This includes the error message for a malformed snapshot, a mismatched identifier or an invalid selection. Lean registers the equality as a compiler simplification.

After checking the snapshot and its identifier, the indexed validator uses hash sets to check that the selected request identifiers are distinct and each selection matches an entire offer. For each resource it adds all selected charges to the held load and checks the total against the limit. Since charges are nonnegative, this bound also holds for every prefix of the batch.
:::

:::theorem "snapshot-planner-equivalence" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.planFast, Hydra.Scheduler.Snapshot.plan_eq_fast")
For every snapshot the indexed planner returns exactly the reference result, including error messages, skipped requests and the order of selected offers. It starts with the held load, tracks selected request identifiers and updates a running total for each resource after each placement. The first fitting offer still wins. Lean registers this equality as a compiler simplification.
:::

Both equalities preserve the snapshot semantics. The {bpref "greedy-placement-order"}[order example] still applies. Neither equality bounds the running time of the compiled program or establishes that the supplied loads are current.

:::theorem "snapshot-restricted-placements" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Scheduler.Snapshot.validate_of_restriction")
Restricting a snapshot to some of its requests preserves every accepted placement for the restriction. Each included request retains its entire offer list, and both snapshots account for the same resource limits and held load. If the original snapshot is well formed, the same selections pass its validator once the correlation identity is restored. The law applies to one window at a time. Scheduling several windows can require new capacity observations.
:::

### When may advice change a plan?

:::theorem "phase-advice-preserves-hard-plan" (parent := "placement-implementation") (uses := "snapshot-placement-validation, aligned-memory-samples") (lean := "Hydra.Scheduler.PhaseAdvice.Comparison, Hydra.Scheduler.PhaseAdvice.prepare, Hydra.Scheduler.PhaseAdvice.finish, Hydra.Scheduler.PhaseAdvice.finish_refines, Hydra.Scheduler.PhaseAdvice.prepare_finish_refines, Hydra.Scheduler.PhaseAdvice.plan, Hydra.Scheduler.PhaseAdvice.plan_refines")
Suppose preparation succeeds for a snapshot, a planner's first answer and a forecast. For any second answer, including no answer, the final plan preserves the first answer's request identifiers in order and passes the original snapshot validator. The machine and offer can change. The same guarantee holds for the built-in planner when its ordinary and advised calls succeed.

The capacity bound concerns the original hard limits, held load and offer charges. Forecast accuracy, actual resource consumption and the availability of a live grant require separate evidence.
:::

:::theorem "phase-advice-fallback" (parent := "placement-implementation") (uses := "phase-advice-preserves-hard-plan") (lean := "Hydra.Scheduler.PhaseAdvice.finish_none, Hydra.Scheduler.PhaseAdvice.finish_unavailable, Hydra.Scheduler.PhaseAdvice.finish_rejected")
After preparation, the exact first placement survives a missing comparison reply. If no comparison snapshot exists, even an unsolicited reply leaves that placement unchanged. If the comparison validator rejects a reply, restoring the original charges cannot rescue it.
:::

:::theorem "phase-advice-effect" (parent := "placement-implementation") (uses := "phase-advice-fallback") (lean := "Hydra.Scheduler.PhaseAdvice.Effect, Hydra.Scheduler.PhaseAdvice.finishObserved, Hydra.Scheduler.PhaseAdvice.finishObserved_changed_iff, Hydra.Scheduler.PhaseAdvice.Advice, Hydra.Scheduler.PhaseAdvice.Advice.result, Hydra.Scheduler.PhaseAdvice.Advice.result_refines, Hydra.Scheduler.PhaseAdvice.Advice.changed_iff, Hydra.Scheduler.PhaseAdvice.Advice.omitted_iff")
The advice is indexed by the input snapshot and the first plan. If that plan passes hard validation, the final plan preserves its ordered request identifiers and passes the same validator. The result omits its effect exactly when the first selection is empty or comparison is disabled.

The effect is `changed` exactly when the final proposed plan differs from the first plan. The comparison uses complete offers after restoring the hard charges. An accepted comparison that restores the same plan yields `preserved`.

For a nonempty selection with comparison enabled, a missing forecast, unusable projection or absent second plan gives `unavailable`. A second plan that fails validation, restoration or the ordered work check yields `declined`. Both outcomes retain the first plan.
:::

The controls in `lean-tests/PhaseAdvice.lean` separate these observations. A valid reply to the projected snapshot can still reverse the selected requests and be declined. With all forecast charges zero, the planner can choose a different offer on the same machine and report a change. A change alone establishes neither its cause nor an improvement in execution time.

### Choosing and checking a planner

Use the {ref "local-planner-deployment"}[local launcher] to try the reference or HiGHS planner. For the exchange itself, see {ref "planner-rpc-adapters"}[planner RPCs]. The queue can also compare {ref "forecast-adapters"}[recorded load] or {ref "store-comparison-adapters"}[input locations].

:::definition "direct-gateway-placement" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation") (lean := "Hydra.Controller.JobsetDispatch.Pool.openWith, Hydra.Controller.JobsetDispatch.Pool.run, Hydra.Scheduler.Grpc.configuredPlanner")
The process-local gateway supplies its trusted worker inventory to the realization dispatcher. For each selected output, the dispatcher's offers contain the workers eligible for its observed derivation system. The snapshot includes each worker's slot limit and the gateway's current charges. The dispatcher uses the finite planner by default and can instead ask the same advisory gRPC service used by other scheduling callers.

The dispatcher waits for advice outside the pool lock. It checks the result against the submitted snapshot, then rechecks capacity and charges the exact selected worker under the pool lock. A competing charge can require another snapshot. Empty, invalid, and unavailable advice issue no worker call. Charges count live calls in that gateway process. Durable gateway admission requires a route chosen before the grant and recoverable with that exact grant.
:::

:::definition "highs-snapshot-advice" (parent := "placement-implementation") (uses := "grpc-snapshot-planner, snapshot-placement-validation") (lean := "Hydra.Scheduler.Highs.solve, Hydra.Scheduler.Highs.Outcome, Hydra.Scheduler.Highs.interpretSolution")
The opt-in HiGHS planner makes one binary variable for each offered alternative. It constrains each request to at most one alternative and the cumulative charge on each dimension to the observed remaining capacity. Its objective is to maximize the number of placed requests in the supplied snapshot. This is a policy for competing ready placements. Precedence and total work budgets belong to other planning models.

The adapter accepts active resource rows whose residual capacity and sum of coefficients are at most `2^53 - 1`. HiGHS can use numerical tolerances within that domain. The adapter requires exactly one binary value per generated column and uses the original offers and natural-number charges to validate the candidate. The returned type carries that exact validation. Tie choices and solver-reported optimality belong to HiGHS.

The solve records the termination reason separately from a usable incumbent. An empty checked plan can be returned when no proposal fits. A time limit without an incumbent is a planner error. The service uses the same protobuf request and reply as the built-in planner, and the reservation authority rechecks current eligibility and capacity.
:::

:::definition "validated-placement-candidates" (parent := "placement-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Controller.Planning.OfferedAlternative, Hydra.Controller.Planning.Offers.capture, Hydra.Controller.Planning.Offers.callFor, Hydra.Controller.Planning.candidates")
Each offered alternative carries its original grant call and a proof that the call belongs to the offered request generation. The controller derives the snapshot and the local lookup table from those same offers. Lookup returns the call with a proof that its generation matches the selected request identity. The controller validates the entire planner reply against the captured snapshot before recovering calls in reply order. A planner failure, invalid plan, or missing binding prevents the batch from supplying candidates. The caller supplies the eligible placements, and authorization and capacity remain the authority's responsibility at submission.
:::

### Placement inputs and alternatives

The caller can use per-machine platform and feature capabilities to form eligible offers. It can also use observations of which source or derivation closures are already available at a candidate machine, and profiled demand or duration, to order offers or choose their charges. The snapshot service consumes the resulting offers, exact limits, and held charges. Availability and historical measurements can change before dispatch. [Worker capability reports](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/caps.rs#L52-L86) [Worker input availability checks](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/worker/build.rs#L188-L233) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L120)

Tribuchet illustrates alternative policies for ranking eligible workers. Its public placement branch ranks eligible workers with idle agents by projected load relative to their cores and, where comparable, their memory. Estimates use prior runs of a build's package name, with fallbacks for sparse history. This branch logs placements above predicted memory. A later branch checks memory for workers with a running-time limit and known memory. An oversized build can try the largest of those eligible workers when it holds no work. [Placement ranking](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/rank.rs#L45-L105) [Demand history](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement/history.rs#L260-L290) [Dispatch accounting](https://github.com/ConnorBaker/tribuchet/blob/cf3ff83dc98f993d9df86b553671ebc208617b92/crates/tribuchet/src/hub/placement.rs#L158-L163) [Memory admission](https://github.com/ConnorBaker/tribuchet/blob/69d625a24257183662ca561acf8a09acbf2f62ab/crates/tribuchet/src/hub/placement.rs#L118-L126)

Tribuchet's `worker-speed-finish` branch implements its own linear solver for estimating relative worker speeds. It compares runs of the same build key and uses Gaussian elimination to solve the ridge regression's normal equations. The queue scan uses those factors to rank eligible workers for each ready build by estimated finish time under projected load. It can favor slower workers for short builds and falls back to projected load when timing data are missing. The solve estimates speeds across workers. The placement rule makes a greedy choice for each build. [Worker speed model](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L1-L44) [Linear solve](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/speed.rs#L283-L322) [Placement using speed estimates](https://github.com/ConnorBaker/tribuchet/blob/254f4b18c93fdda7a63de6dcf4e3b59ea88bbcab/crates/tribuchet/src/hub/placement/rank.rs#L148-L203)

The {bpref "highs-snapshot-advice"}[HiGHS planner] is one producer of placement advice from these observations. Concurrent planners can each find a feasible assignment from the same last free slot. The {bpref "authority-and-capacity"}[reservation authority] adjudicates the competing grants.

Tribuchet's Linux CPU arbiter samples demand and can freeze parallel followers behind an older saturated build. It checks the memory those followers would keep pinned and observes whether a requested freeze takes effect. The agent thaws a build when its local control lease ends. The worker separately supervises cancellation and counts build timeouts and log silence in running time. An implementation that enforces physical capacity must keep charging resources a frozen or superseded process can still consume. Revoking an assignment can immediately fence its reports while the process still runs, and a running-time limit alone gives no wall-clock bound for a paused process. [CPU arbiter](https://github.com/ConnorBaker/tribuchet/blob/9770ad56ae90af452d22ef032cb28ddf6b6aed8c/crates/tribuchet/src/worker/arbiter.rs#L1-L21) [Freeze control and cleanup](https://github.com/ConnorBaker/tribuchet/blob/539430f846447008a47f31498e6b7723568a6ef8/crates/tribuchet/src/worker/agent/cgroup.rs#L88-L120) [Timeout supervision](https://github.com/ConnorBaker/tribuchet/blob/3a669231227b5638bc94f69954a38b9516341fed/crates/tribuchet/src/worker/build/agent_exec.rs#L252-L290)

Tribuchet records up to 64 points of running time, CPU use, runnable threads, and sampled memory per build. Its profile test distinguishes a long serial phase followed by a parallel burst. The integration branch stores the profile alongside the result, and its placement policy uses aggregate estimates of cores, peak memory, and running time. A future Hydra planner could stagger builds so one build's parallel burst overlaps another's serial phase. Duration and demand estimates can be wrong, so any guaranteed capacity bound still needs corresponding reservations and enforcement. [Late-burst test](https://github.com/ConnorBaker/tribuchet/blob/2fdf37e34928ea166568ccb51d67b37eafc90716/crates/tribuchet/src/worker/arbiter/profile.rs#L156-L180) [Profile recording](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L86-L117) [Aggregate placement](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement.rs#L409-L465)

Tribuchet correlates staging diagnostics with build IDs. Its VM scenarios cover cases where memory pressure should prevent freezing and where a freeze should pause timeout accounting. A delayed progress report can still describe an earlier attempt. The guarded completion interface determines which attempt can resolve the request. Hydra already uses {bpref "phase-forecast-feed"}[recorded profiles] for optional placement advice and supervises {bpref "managed-local-nix-execution"}[managed builds]. The {ref "cpu-arbitration-deployment"}[optional local arbiter] reuses the pinned decision policy. It leaves placement, CPU accounting and timeout clocks unchanged. Using staging diagnostics for placement remains open. [Staging diagnostics](https://github.com/ConnorBaker/tribuchet/blob/f96527d5fbc62cefbb10963c6ac43900867be6af/crates/tribuchet/src/worker/build/report.rs#L8-L27) [Freezing VM scenarios](https://github.com/ConnorBaker/tribuchet/blob/43dcfc70471f11e93a6528b9e1f5f91e01768573/crates/tribuchet/tests/e2e/pairs.rs#L26-L45)

## Planner RPCs and paged uploads
%%%
tag := "planner-rpc-adapters"
%%%

:::group "planner-rpc-implementation"
Planner RPCs and uploads
:::

:::definition "scheduler-payload-envelopes" (parent := "planner-rpc-implementation") (lean := "Hydra.Scheduler.Envelope.Limits, Hydra.Scheduler.Envelope.Limits.checked, Hydra.Scheduler.Envelope.Limits.requestWireBytes, Hydra.Scheduler.Envelope.Limits.receiveWireBytes")
Each endpoint chooses a request and a reply limit for the serialized protobuf payload before compression and gRPC framing. Both default to 256 KiB and can be set independently up to the pinned native decoder's 4 MiB ceiling. A smaller receiving envelope can refuse an otherwise valid message. This leaves the snapshot and placement validation contract unchanged.

The dedicated scheduler listener also bounds the framed request before decoding. Its compressed payload budget allows up to 64 KiB over the application request limit, capped at 4 MiB. The owned client bounds all incoming HTTP/2 bytes on its connection, using the reply limit plus 64 KiB for compression overhead, framing, headers, and control frames. These wire budgets apply independently of the decoded protobuf limits and the headless queue's planning window.
:::

:::definition "grpc-snapshot-planner" (parent := "planner-rpc-implementation") (uses := "snapshot-placement-validation, scheduler-payload-envelopes") (lean := "Grpc.Health.register, Hydra.Scheduler.Grpc.register, Hydra.Scheduler.Grpc.registerWithPlanner, Hydra.Scheduler.Grpc.serveH2c, Hydra.Scheduler.Grpc.planOn")
The `hydra-scheduler` app serves the unary `hydra.scheduler.v1.Scheduler/Plan` RPC over h2c. Start it with `nix run .#hydra-scheduler -- HOST:PORT`. Each protobuf request carries the complete planning input and supplies an explicit held quantity for every declared resource, including zero. Each offer can omit demand entries that have zero charge. All quantities are canonical unsigned decimal strings. The caller establishes every required baseline quantity and offers only machines whose eligibility it has established.

The server validates the full result against the supplied snapshot before replying. The reply echoes the snapshot identity and gives the selected request, alternative, and machine identifiers. A Lean client uses one call at a time per channel, checks successful trailers, reconstructs selected offers from the original request, and validates the decoded plan. The service computes advisory placements. History, reservation, assignment, and dispatch belong to the caller and the services that own those effects.

Both standalone planners expose `grpc.health.v1.Health/Check`, including the reference planner with uploads enabled. The local supervisor probes the listener with an empty service name. The handler ignores that name and returns `SERVING` without invoking the planner. A successful probe can therefore precede a validation error or an unavailable HiGHS solver.
:::

### Reading one plan across pages

:::theorem "placement-upload-lifetime" (parent := "planner-rpc-implementation") (uses := "native-placement-upload") (lean := "Hydra.Scheduler.Grpc.Upload.Lifetime.finish, Hydra.Scheduler.Grpc.Upload.Lifetime.complete, Hydra.Scheduler.Grpc.Upload.Lifetime.release, Hydra.Scheduler.Grpc.Upload.Lifetime.retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finish_compute_iff, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_finish, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_release, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_retain, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_retry, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_receiving, Hydra.Scheduler.Grpc.Upload.Lifetime.expired_finished, Hydra.Scheduler.Grpc.Upload.Lifetime.planning_step, Hydra.Scheduler.Grpc.Upload.Lifetime.compute_once, Hydra.Scheduler.Grpc.Upload.Lifetime.finished_stable, Hydra.Scheduler.Grpc.Upload.Lifetime.lookup_sweep, Hydra.Scheduler.Grpc.Upload.Lifetime.retry_lookup, Hydra.Scheduler.Grpc.Upload.Lifetime.sweep_steps")
For one retained entry, Finish hands pages to the computation exactly when the entry is receiving and both its cursor and the requested extent equal the declared request count. While planning, the entry survives idle checks, refuses Release and answers an exact Finish retry with an unavailable status.

Over any finite sequence of modeled edits for this entry, Finish can hand off the computation at most once. The recorded outcome remains unchanged until removal. Recording it starts a new idle interval. While retained, an exact Finish retry replays the stored success or failure and refreshes that interval. The server sweeps the table before each edit. At or beyond the idle limit the sweep drops receiving and finished entries, even if the caller lost a reply.
:::

The proof assumes that edits follow these transitions for one allocation of the handle. The service serializes edits under a mutex and checks assembly and validity before calling the planner. A stalled computation can keep its slot indefinitely. A new Begin for the same snapshot can start a separate computation.

:::theorem "placement-upload-reader" (parent := "planner-rpc-implementation") (uses := "native-placement-upload, snapshot-placement-service") (lean := "Hydra.Scheduler.Grpc.Upload.Response.Page, Hydra.Scheduler.Grpc.Upload.Response.checkAck, Hydra.Scheduler.Grpc.Upload.Response.push, Hydra.Scheduler.Grpc.Upload.Response.push_decoded, Hydra.Scheduler.Grpc.Upload.Response.Contiguous.within_budget, Hydra.Scheduler.Grpc.Upload.Response.complete, Hydra.Scheduler.Grpc.Upload.Response.reconstruct, Hydra.Scheduler.Grpc.Upload.Response.Contiguous, Hydra.Scheduler.Grpc.Upload.Response.reconstruct_exact, Hydra.Scheduler.Grpc.Upload.Response.caller_trace, Hydra.Scheduler.Grpc.Upload.Response.Slices, Hydra.Scheduler.Grpc.Upload.Response.retained_eq, Hydra.Scheduler.Grpc.Upload.Response.delivered")
Apply the client's checks to a finite list of decoded result pages. Successful reconstruction requires the same upload handle, snapshot identifier and declared count throughout. Each page starts at the next selection and advances the cursor, so the page count cannot exceed the selection count. The result contains exactly the declared count in page order, passes validation against the original snapshot and gives an accepted caller trace.

Suppose Finish supplied the true count for a retained plan with that snapshot identifier and each page supplies its exact slice. The result then equals the retained plan. If the planner produced it for this snapshot, the projected service exchange delivers that plan.
:::

:::theorem "placement-upload-read-calls" (parent := "planner-rpc-implementation") (uses := "placement-upload-reader") (lean := "Hydra.Scheduler.Grpc.Upload.Read.readPlan, Hydra.Scheduler.Grpc.Upload.Read.Trace, Hydra.Scheduler.Grpc.Upload.Read.decode, Hydra.Scheduler.Grpc.Upload.Read.readPlan_trace, Hydra.Scheduler.Grpc.Upload.Read.caller_trace")
Start after Finish with the acknowledged selection count. If the client's Read loop returns a plan, its IO calls form a sequence from offset zero. Each request encodes the handle and current offset. Decoding the response supplies the next page, and the pages reconstruct that exact plan.
:::

:::theorem "placement-upload-delivery" (parent := "planner-rpc-implementation") (uses := "placement-upload-read-calls, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Delivery.encodeRows, Hydra.Scheduler.Grpc.Upload.Delivery.pack, Hydra.Scheduler.Grpc.Upload.Delivery.pack_prefix, Hydra.Scheduler.Grpc.Upload.Delivery.Codec, Hydra.Scheduler.Grpc.Upload.Delivery.Matched, Hydra.Scheduler.Grpc.Upload.Delivery.delivered, Hydra.Scheduler.Grpc.Upload.Delivery.false_zero")
The server packs a contiguous prefix of the remaining encoded selections at the requested offset. That prefix may be empty if the next row exceeds the reply budget.

Fix a plan produced for the original snapshot with its identifier. For each decoded Read reply, suppose the bytes match the server's packing at the requested offset in a surviving entry from the same upload, initially holding that encoded plan. These matches can use separate histories of edits. Assume successful decoding recovers the original selections from any contiguous batch.

For a positive count, the first Read must supply the retained selection count. If Finish reports zero, independently require that the retained plan is empty. Under these conditions a successful Read loop returns the producer's exact plan and realizes the projected placement exchange.
:::

A false zero from Finish lets the loop accept an empty plan without a single Read, even when the reference planner selected work. In that case the result cannot be a delivery from that planner. The {bpref "grpc-placement-session-refinement"}[network correspondence] must account for the Finish reply.

:::theorem "placement-upload-client" (parent := "planner-rpc-implementation") (uses := "placement-upload-delivery, placement-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.sendPages_trace, Hydra.Scheduler.Grpc.Upload.Client.Submitted, Hydra.Scheduler.Grpc.Upload.Client.Cleanup, Hydra.Scheduler.Grpc.Upload.Client.run_return, Hydra.Scheduler.Grpc.Upload.Client.run_success, Hydra.Scheduler.Grpc.Upload.Client.planBefore_trace, Hydra.Scheduler.Grpc.Upload.Client.Calls, Hydra.Scheduler.Grpc.Upload.Client.planBefore_session")
A successful `planBefore` realizes the {bpref "placement-upload-session"}[upload caller session] using the same request and result pages as the native calls. The client's IO calls include an acknowledged Begin, Append calls encoding a partition of the original requests in order, an acknowledged Finish, the reads that reconstruct the plan and a Release attempt. The number of selections declared at Finish cannot exceed the submitted request count.

Once Begin supplies a well-formed handle, even an ordinary error result from the exchange goes through cleanup. Release uses the earlier of the original deadline and 250 milliseconds from the cleanup clock reading. Its returned status can indicate failure. Thrown IO exceptions fall outside this account of ordinary returns.
:::

:::theorem "placement-upload-conversation" (parent := "planner-rpc-implementation") (uses := "placement-upload-client, projected-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Client.Matches, Hydra.Scheduler.Grpc.Upload.Client.delivered, Hydra.Scheduler.Grpc.Upload.Client.planBefore_global")
Suppose each acknowledged submission meets the {bpref "placement-upload-delivery"}[producer, retained result and decoding assumptions], including independent evidence for a zero count. The exact request and result pages of a successful native call then give a service path for the returned plan. Both projected endpoints can exchange its messages in order. This leaves the physical server history open, including whether Release reached it.
:::

Matching page headers alone can hide a change of plan. Suppose two requests each fit on either of two workers in any combination. Taking one row from a plan using only the first worker and the other from a plan using only the second can yield a third valid plan.

### Recovering an interrupted upload

:::theorem "placement-upload-handler" (parent := "planner-rpc-implementation") (uses := "placement-upload-conversation, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Server.solve, Hydra.Scheduler.Grpc.Upload.Server.solve_ok, Hydra.Scheduler.Grpc.Upload.Server.lookup, Hydra.Scheduler.Grpc.Upload.Server.lookup_stable, Hydra.Scheduler.Grpc.Upload.Server.refresh_until, Hydra.Scheduler.Grpc.Upload.Server.render, Hydra.Scheduler.Grpc.Upload.Server.render_ok, Hydra.Scheduler.Grpc.Upload.Server.Served, Hydra.Scheduler.Grpc.Upload.Server.served_matched, Hydra.Scheduler.Grpc.Upload.Server.Origin, Hydra.Scheduler.Grpc.Upload.Server.origin_matches")
A successful solve invokes the planner on the assembled snapshot, validates the plan and encodes its selections within the retained byte budget. During one handle generation, a successful Read lookup after the idle sweep copies that completed result and refreshes its idle timer. Even if the page then fails to fit, the new timer applies. A later Release cannot change the copied bytes.

Match each acknowledged submission to a completed solve for the original snapshot and each decoded Read to a compatible lookup and rendered reply. Suppose zero counts are truthful, the planner implements the producer relation on success and decoding preserves validated selections. These conditions supply the {bpref "placement-upload-conversation"}[delivery premises]. Different lookups may have separate histories. Physical routing, generation identity and a common order of edits remain open.
:::

Reusing a handle after expiry can give identical acknowledgments for two different selections. Matching the reply headers cannot establish which computation supplied a page.

:::theorem "placement-upload-recovery" (parent := "planner-rpc-implementation") (uses := "placement-upload-handler, placement-upload-conversation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.false_zero, Hydra.Scheduler.Grpc.Upload.Client.Submitted.session, Hydra.Scheduler.Grpc.Upload.Client.run_correspondence")
Fix a successful handler solve for the assembled snapshot and a successful Read loop. Suppose every decoded Read matches a compatible lookup from that completed generation and decoding preserves validated selections. The caller recovers the exact planner result if and only if a zero declaration at Finish is truthful. A positive count is checked against the first Read. A false zero after any nonempty solve yields empty advice without calling Read. A different invocation might legitimately return empty advice even though the witnessed invocation did not.

Given the {bpref "placement-upload-handler"}[handler evidence], including a truthful zero count, and the decoding premise, a successful client run gives one planner computation whose returned plan and retained encoding agree with the caller's result. That computation supplies the service trace on the client's ordered input and validated response pages, with a Release attempt after the reads. This result permits separate lookup histories. The {bpref "placement-upload-table"}[table argument] instead assumes one serialized history. Physical execution identity, correspondence to that order and cleanup receipt remain {bpref "grpc-placement-session-refinement"}[open].
:::

:::theorem "placement-upload-table" (parent := "planner-rpc-implementation") (uses := "placement-upload-recovery, placement-upload-lifetime") (lean := "Hydra.Scheduler.Grpc.Upload.Edit.run, Hydra.Scheduler.Grpc.Upload.Edit.Change, Hydra.Scheduler.Grpc.Upload.Edit.history_steps, Hydra.Scheduler.Grpc.Upload.Server.published, Hydra.Scheduler.Grpc.Upload.Server.History, Hydra.Scheduler.Grpc.Upload.Server.Paired, Hydra.Scheduler.Grpc.Upload.Server.History.served, Hydra.Scheduler.Grpc.Upload.Server.History.recovery_iff, Hydra.Scheduler.Grpc.Upload.Server.History.absent, Hydra.Scheduler.Grpc.Upload.Server.History.after_release")
Fix one serialized history of the handler’s table edits without a successful reallocation at the same key. Start at the Finish edit that hands the sealed pages to the planner. Suppose those pages assemble to the submitted snapshot, solving succeeds and the table commits its answer. Match the decoded Reads to an ordered prefix of the observations in this history. Each observation pairs a lookup with a rendered copy. With faithful selection decoding, the successful Read loop recovers this computation exactly if and only if a zero count at Finish is truthful.

A rejected edit still applies its idle sweep. After a sweep removes the key or a Release edit succeeds, no further copy at this key is possible in that generation. Copies already taken can still render.
:::

:::theorem "placement-upload-allocation" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-client") (lean := "Hydra.Hex.encode_injective, Hydra.Scheduler.Grpc.Upload.Server.draw, Hydra.Scheduler.Grpc.Upload.Server.draw_ok, Hydra.Scheduler.Grpc.Upload.Server.begin_ok, Hydra.Scheduler.Grpc.Upload.Edit.commit, Hydra.Scheduler.Grpc.Upload.Server.Log, Hydra.Scheduler.Grpc.Upload.Server.Log.after_begin, Hydra.Scheduler.Grpc.Upload.Server.Log.history, Hydra.Scheduler.Grpc.Upload.Server.Log.reuse, Hydra.Scheduler.Grpc.Upload.Server.Log.stale_release, Hydra.Scheduler.Grpc.Upload.Server.release_effect, Hydra.Scheduler.Grpc.Upload.Server.Log.cleanup")
Begin requests 32 random bytes before taking the lock. In one registered handler, order the edits by table commit. A refused Begin table edit contributes no allocation. A committed allocation still counts if its reply is lost or exceeds the size limit. If later allocations avoid the original draw, the acknowledged key satisfies the {bpref "placement-upload-table"}[single-generation history] condition. Other draws can repeat. After removal, a later successful Release of the same key requires an intervening allocation with exactly the original bytes.

Once an outcome is stored, apply that freshness condition from completion through a delivered Release. The key is then absent even if the caller misses the reply. During planning, Release leaves the key in place. In both cases other keys undergo only the idle sweep.
:::

The history is proof evidence. Its correspondence with concurrent calls, continuity from Begin to completion, freshness and delivery remain external. Drawing bytes earlier need not imply committing first. A new handler after restart has a separate table. The {bpref "placement-upload-client"}[cleanup attempt] alone cannot establish deletion.

After a new allocation reuses the key, a delayed Release can erase the replacement. The proof assumes the interleaving and delivery evidence. It does not establish physical routing, clock behavior, cleanup delivery or eventual progress.

### Validating inputs and finishing the upload

:::theorem "placement-upload-input" (parent := "planner-rpc-implementation") (uses := "placement-upload-table, placement-upload-allocation, placement-upload-conversation") (lean := "Hydra.Protocol.Placement.Upload.assemble_page, Hydra.Scheduler.Grpc.Upload.Edit.history_keeps, Hydra.Scheduler.Grpc.Upload.Server.Appended, Hydra.Scheduler.Grpc.Upload.Server.Appended.assembled, Hydra.Scheduler.Grpc.Upload.Server.Executed, Hydra.Scheduler.Grpc.Upload.Server.Executed.recovery_iff, Hydra.Scheduler.Grpc.Upload.Client.Submitted.ordered, Hydra.Scheduler.Grpc.Upload.Client.run_transcript")
Start from one successful client run. Pair Begin with a committed allocation carrying the complete header. Match each generated Append to its own successful edit in order, within one handle generation. Match the encoded byte charge as well as the batch. Other edits may intervene. An exact replay can find its page already stored. The receiving table preserves accepted pages while the entry remains open for input.

Suppose Finish hands the pages to a successful solve and the result is committed. With faithful request decoding, the planner saw the original snapshot, including all held resources and the request order. Pair Read replies with ordered reads from that generation and assume faithful selection decoding. The client recovers this computation if and only if a zero count announced at Finish implies that the retained result was empty. For that result both roles admit the projected dialogue on the client’s page partitions, with a cleanup attempt.
:::

:::theorem "placement-upload-finish" (parent := "planner-rpc-implementation") (uses := "placement-upload-input, placement-upload-table") (lean := "Hydra.Scheduler.Grpc.Upload.Server.finishReply, Hydra.Scheduler.Grpc.Upload.Server.retained_exact, Hydra.Scheduler.Grpc.Upload.Server.Execution, Hydra.Scheduler.Grpc.Upload.Server.Confirmed, Hydra.Scheduler.Grpc.Upload.Server.Sent, Hydra.Scheduler.Grpc.Upload.Server.Sent.exact, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.count, Hydra.Scheduler.Grpc.Upload.Server.paired_zero, Hydra.Scheduler.Grpc.Upload.Server.Confirmed.recovered, Hydra.Scheduler.Grpc.Upload.Client.run_confirmed, Hydra.Scheduler.Grpc.Upload.Server.release_alias")
The handler forms the Finish count from the number of retained selection rows. A retry that returns a stored outcome in the same generation preserves the header and the outcome, including a solver failure. For a successful run, match the bytes received by the client’s Finish call to the response from the original computation or its replay. Assume the generated acknowledgment round trips through the checked decoder.

With the {bpref "placement-upload-input"}[matched input edits and request decoding], this gives the exact count. A count of zero is equivalent to no Read calls. The result is then the planner’s empty answer without a selection codec premise. For a positive count, pair the Read replies and assume faithful selection decoding. The projected dialogue and the caller’s Release attempt describe the same ordered session.

A `Release` of a live handle with a nonempty result can return the acknowledgement of an empty `Finish` for the same snapshot identifier. If the snapshot admits an empty plan, substituting that reply would suppress every `Read`. The client attempts cleanup and discards its reply. Acknowledgement bytes alone cannot establish the method, invocation, handle generation or successful cleanup.
:::

Two batches with requests in opposite orders can produce identical acknowledgments. Replacing the rejection of a conflicting replay with an earlier acknowledgment can hide the wrong solver input. A reply alone cannot establish delivery of the matching request. A retained Finish needs a link to the original computation. A lost Begin can consume capacity without reaching this successful session.

## Measuring and forecasting worker load
%%%
tag := "forecast-adapters"
%%%

:::group "forecast-implementation"
Worker measurements and forecasts
:::

### Measuring one execution

:::definition "evaluation-phase-source" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.ManagedIets.profileDescriptor, Hydra.Evaluator.ManagedIets.enabled, Hydra.Evaluator.PhaseTelemetry.source, Hydra.Usage.PhaseProfile.Kind, Hydra.Usage.PhaseProfile.validateAttribution, Hydra.Usage.PhaseProfile.RetainedProfile.validate")
An evaluator client can identify a physical execution and recognize the managed profile policy without importing the Linux execution or meter adapters. The execution identity lives in `Hydra.Evaluator.Usage.Execution` and the policy descriptor in `Hydra.Evaluator.ManagedIets.Descriptor`. The `PortableImports.lean` check examines transitive imports of the evaluator profiles, telemetry and queue clients. It leaves the platform provider and its runtime behavior to separate checks.

A provider can supply live readings for one evaluation. The adapter binds the journal authority, invocation, attempt number and physical execution identifier. The provider supplies the meter incarnation, worker, work key, clock and measurement scope. The sampler retains the work kind with the measured intervals. Attribution checks require nonblank names for the execution, incarnation, worker and work key, and for the provider and identity of a supplied scope.

An unavailable reading, an I/O error while reading or a change of meter incarnation ends observation. The sampler retains only complete intervals. It computes CPU use by subtraction when both counters are present and the second is at least the first. Otherwise the increment is unknown. It assigns the ending reading’s memory and runnable gauges to the interval that just ended. A burst between readings can go unseen. An error in the caller's wait action still propagates. Historical Iets wall time and arena allocation alone cannot supply the intervals.
:::

:::theorem "consecutive-phase-accounting" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseAccounting.Chain, Hydra.Usage.PhaseAccounting.Chain.append, Hydra.Usage.PhaseAccounting.Chain.comparable, Hydra.Usage.PhaseAccounting.exists_chain_iff, Hydra.Usage.PhaseAccounting.Chain.elapsed, Hydra.Usage.PhaseAccounting.Advances, Hydra.Usage.PhaseAccounting.cpuTotal, Hydra.Usage.PhaseAccounting.Chain.cpu_exact, Hydra.Usage.PhaseAccounting.Chain.cpu_delta, Hydra.Usage.PhaseAccounting.cpuTotal_append, Hydra.Usage.PhaseAccounting.Chain.cpu_gap")
A nonempty list of readings forms a chain of sampler intervals exactly when each adjacent pair has the same incarnation and a strictly advancing clock. One reading yields no interval. Two such chains compose at a shared boundary reading. The sum of the interval durations equals the difference between the final and initial clock readings, even if a CPU reading is missing.

A CPU total exists exactly when there is at least one interval and the cumulative counters are present and nondecreasing throughout. The total then agrees with the {bpref "scoped-cpu-accounting"}[CPU delta] of any meter matching the endpoint readings. For two nonempty segments the totals add, and either missing total makes the combined total unavailable. These laws assume one interpretation of the clock and counters throughout the chain.
:::

:::definition "elapsed-phase-recording" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting, phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.collectFrom")
Both managed collectors supply an elapsed source and a reference event on the same monotonic clock. The shared sampler records the delay from that event to the first reading separately from the measured intervals. It rejects a source that measures running time instead of elapsed time. A pre-event reading ends collection, and without a complete interval the caller gets no recording. The provider must bind the event and source to the same occurrence. The evaluation marker follows spawn. The realization timestamp denotes the managed service launch.
:::

:::theorem "phase-counter-gap" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAccounting.gap_not_zero, Hydra.Usage.PhaseAccounting.unequal_boundary")
Three samples one microsecond apart have first and last CPU readings of 3 and 5 microseconds. A middle reading of 3 gives measured increments of 0 and 2. If the middle reading is absent, both increments are unknown. A middle reading of 2 leaves the first increment unknown and gives 3 for the second. The elapsed time is the same in all three traces. Only the first supplies a CPU total.

Matching timestamps alone cannot join two recordings. Suppose the CPU counter advances from 3 to 5 in the first interval and from 4 to 6 in the next. The two increments sum to 4. No chain with outer readings 3 and 6 can justify those increments.
:::

:::definition "linux-phase-meter" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.SystemdTelemetry.Attachment, Hydra.Usage.SystemdTelemetry.Attachment.scope, Hydra.Usage.SystemdTelemetry.attach")
The Linux adapter attaches to one systemd service and can require an independently observed invocation identifier. It reads the manager's invocation and cgroup path before and after sampling the cgroup v2 counters. Both observations must match the attachment. Replacing a service at the same path invalidates the reading even when its CPU counter is higher.

The meter supplies a monotonic elapsed timestamp, cumulative CPU use and current charged memory for the service group including descendants. An unavailable counter leaves that metric unknown. A measured zero remains zero. There is no runnable demand reading. Attribution relies on a trusted manager and cgroup mount, a fresh identifier per invocation and a stable cgroup for its lifetime.
:::

:::definition "managed-evaluation-phase-observer" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, evaluation-phase-source, linux-phase-meter, consecutive-phase-accounting, detached-managed-evaluator-capture") (lean := "Hydra.Evaluator.ManagedIets.validNonce, Hydra.Evaluator.ManagedIets.commandUnit, Hydra.Evaluator.ManagedIets.Telemetry.Config, Hydra.Evaluator.ManagedIets.Telemetry.Config.check, Hydra.Evaluator.ManagedIets.Telemetry.Attachment, Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.ManagedIets.Telemetry.markStarted, Hydra.Evaluator.ManagedIets.Telemetry.observe")
An evaluator with a protected journal can enable telemetry for one managed profile. The detached capture opens that journal under the expected authority. The observation settings travel with the private handoff and leave the journal source unchanged. Replaying an existing begin starts no observer.

After spawning either producer, the helper can publish a marker containing the command nonce, the producer unit's invocation and a monotonic timestamp. A separate task in the capture service waits for that marker, derives the unit name from the same nonce and asks the meter for that invocation. The execution identity combines the journal authority, invocation and attempt number with the command nonce. The meter follows the systemd invocation of the producer service, including the helper and its descendants.

With at least one complete interval, the observer can publish a recording containing the unit, profile, stop reason and `postSpawn` reference. Its `offsetUsec` measures the delay from the helper's post-spawn timestamp to the first reading. This offset omits any time before that timestamp. Using the profile on a forecast grid requires accounting for the unmeasured start and any missing tail. A sample limit or lost meter gives no evidence of idle time or capacity release.

Capture requests cancellation after processing the journal outcome. An interrupted observation can still leave a measured prefix. Report delivery and sealing require no observer result. Timely shutdown assumes responsive local storage and bounded calls to the trusted manager.
:::

:::theorem "managed-evaluation-phase-attachment" (parent := "forecast-implementation") (uses := "managed-evaluation-phase-observer, evaluator-cgroup-usage") (tags := "open-obligation")
*Open obligation.* Relate every retained interval to one physical producer launch across retries and service replacement. A journal begin can precede a failed spawn. An evaluator can restart while an earlier producer runs. An invocation identifier reused at the same path could hide a replacement even if the counters increase.

Establish the integrity of the private marker and recording, the manager's invocation identity, the cgroup membership and the meter's clock and counter semantics. Account separately for work outside the service, including work delegated to the Nix daemon. The interval laws alone cannot establish these physical observations.
:::

:::definition "managed-realization-cgroup-telemetry" (parent := "forecast-implementation") (uses := "elapsed-phase-recording, linux-phase-meter, phase-forecast-feed, managed-worker-recovery") (lean := "Hydra.Agent.ExecutionBoundary.Boundary.observesUnjoinedAdmission, Hydra.Agent.NixExecutionBoundary.buildUnitName, Hydra.Agent.RealizationTelemetry.Target.openAdmitted, Hydra.Agent.RealizationTelemetry.openSystemd, Hydra.Agent.RealizationTelemetry.collectRecording")
The realization observer verifies the exact admitted assignment before a join is recorded and derives the build unit name from that occurrence. The managed executor owns the name. Run the observer outside the build cgroup. It pins the first invocation it sees at attachment. The default `hydra-phase-collect CONFIG` output is an array of bare profiles without launch offsets. A profile identifies both the boundary occurrence and the invocation. The observer issues no launch, settlement or result commands.

With `--recording`, the collector requires a positive `ExecMainStartTimestampMonotonic` for that same invocation. Here `launch` means creation of the managed build service's main process. The helper can start before Nix. The manager and observer must share the same monotonic clock, and each start must have a distinct invocation. The collector emits one {bpref "aligned-recording-forecast"}[recording] with the unit, delay to the first reading and stop reason. Without a verified start and at least one complete interval the command fails without emitting a recording. The initial delay and any tail after observation stops remain unmeasured.
:::

:::theorem "macos-realization-telemetry" (parent := "forecast-implementation") (uses := "phase-measurement-source, phase-forecast-feed") (tags := "open-obligation")
*Open obligation.* A macOS observer can offer the same measurement interface for a supervised process or an explicitly owned process population. Its supervisor must bind that population to the retained execution and distinguish process incarnations before attributing readings. Sampled physical footprint can use its declared memory basis. A missing process observation leaves a whole-population reading unavailable when the provider cannot account for that process. A cumulative CPU counter over a changing population must account for exited processes included in its scope. A terminal `wait4` total and a largest-process RSS observation describe separate quantities from live interval metrics. Tribuchet's macOS worker illustrates both reaped usage and samples of an owned UID's footprint. Hydra's adapter and the runtime checks for its scope and identity remain open. [Reaped usage](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/rusage.rs#L1-L24) [Footprint sample](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/darwin.rs#L143-L171)
:::

### Projecting historical demand

:::theorem "phase-forecast-guard" (parent := "forecast-implementation") (lean := "Hydra.Scheduler.ForecastGuard, Hydra.Scheduler.ForecastGuard.validate, Hydra.Scheduler.ForecastGuard.parse, Hydra.Scheduler.ForecastGuard.accepts, Hydra.Scheduler.ForecastGuard.acceptsAt?, Hydra.Scheduler.ForecastGuard.accepts_expiring_iff")
For a forecast with an explicit `validUntilMs`, the guard accepts a supplied time exactly when `originMs` is present, the time is at or after that origin and strictly before expiry, and any supplied `snapshotId` is nonblank and matches the parent snapshot exactly. Times are milliseconds since the Unix epoch. An expiring forecast requires a clock reading.

Without an expiry, only the optional identity restriction applies. The grid origin, slot width and slot count imply no age limit. A queue snapshot identifier can repeat after restart. A file scoped to `1/0/0` can match two captures within its time window even if their held quantities differ. Two identical snapshots can also hide different source descriptors for the same alternative. The file can influence which offer wins in both captures. The controller recovers the current call, but the guard cannot establish that the history describes its workload. The {bpref "scoped-load-observation"}[live comparison] gives local policy access to those calls.
:::

:::definition "phase-forecast-feed" (parent := "forecast-implementation") (uses := "phase-advice-preserves-hard-plan, conservative-phase-envelope, phase-measurement-source, evaluation-phase-source, phase-forecast-guard") (lean := "Hydra.Scheduler.ForecastGuard.fields, Hydra.Usage.PhaseProfile.Kind.fromObject, Hydra.Scheduler.PhaseTelemetry.Measurement, Hydra.Scheduler.PhaseTelemetry.Offer, Hydra.Scheduler.PhaseTelemetry.readTribuchet, Hydra.Scheduler.PhaseTelemetry.project, Hydra.Scheduler.PhaseTelemetry.generate, Hydra.Scheduler.PhaseTelemetry.Report.forecast")
The forecast app can read an array of native profiles without explicit timing offsets. For recordings with a known reference event, use the {bpref "aligned-recording-forecast"}[aligned projection]. A collector can compact intervals with the extracted `phase-profile` crate and pass the retained record to a separate reporting process. Each offer must identify exactly one record by work kind and citation. The citation includes the meter incarnation, worker, work key and recording time. The adapter records when it acquired the profile for projection. A missing or ambiguous match leaves the offer without a charge vector.

On the profile array path an evaluation requires `"kind":"evaluation"` on both the native profile and the offer. An omitted kind means realization for compatibility with earlier profiles and offers. An explicit null or unknown kind fails decoding. Archive rows always describe realizations.

The optional Tribuchet archive importer accepts profiles from successful recorded builds. It rejects an ambiguous result join and checks the archive build ID, record time, work key, and worker. The result row and acquisition time accompany the report. The archive omits the physical `RunId` and measurement scope. The caller can supply the recording's population and memory basis as an explicit per-offer archive assumption. This assumption stays in the report alongside the archive row. The archive read supplies no launch or recovery evidence. [Archive schema](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L35-L74) [Record writer](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record/api.rs#L181-L198)

A phase contributes consumed CPU averaged over its recorded interval, optional sampled runnable demand, or sampled memory in bytes. Each worker's slot uses the maximum of the projected phase values that overlap it. A Tribuchet profile uses its running clock, which excludes time spent frozen. The separate Linux collector records elapsed time. Work outside the measured scope and activity finer than one point remain unknown. The upstream archive uses zero when no runnable or memory reading is available, so its importer treats those zeroes as unknown. The native format and extracted `phase-profile` crate preserve an observed zero. [Tribuchet sampling and compaction](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs#L6-L39)

The caller supplies one clock for the future grid and a measurement population for each worker series. Memory series additionally declare charged bytes or physical-footprint bytes. Held values and limits use their series' declared basis. For a bare profile or archive row, projection starts at slot zero on the historical worker. Removing a recording’s offset can shift its measured load into earlier slots. A projected reading requires the same clock and series basis, regardless of provider identity. The report retains the attribution, tracked duration, clock and scope of the observed profile. It distinguishes missing metadata from incompatible declarations and omits the affected offers. Older inputs can decode with missing metadata and leave advice unavailable. Clock conversion and calibration of historical observations remain open.

The generator takes the origin from `grid.originMs` and rejects a second origin at the top level. It validates the declarations and copies the origin and optional restrictions into the report. Historical reports can be regenerated after expiry. The lower-level `PhaseTelemetry.project` operation alone adds no restrictions.

For direct Lean callers, `PhaseTelemetry.Report.forecast` checks the identifier and time at conversion. If the guard fails or a required time is missing, the forecast supplies no usable charges. Convert the report again for each use because the resulting value has no clock.

For bare profiles and archive rows, an unknown held value leaves the whole forecast unavailable. The generated offers carry the worker and work kind through to the snapshot comparison. Choosing the historical runs and supplying a current fleet baseline remain the caller's responsibility.
:::

:::theorem "phase-forecast-rejection" (parent := "forecast-implementation") (uses := "phase-forecast-feed, phase-advice-effect") (lean := "Hydra.Scheduler.PhaseTelemetry.Report.forecastGuard, Hydra.Scheduler.PhaseAdvice.prepare_empty_dimensions, Hydra.Scheduler.PhaseTelemetry.Report.prepare_rejected")
Suppose the first plan passes validation and the report's guard rejects the snapshot identifier or time. Converting that report for the same observation gives an empty set of forecast dimensions. Preparation succeeds with no comparison snapshot. For every possible second reply, `finishObserved` returns the exact first plan and `unavailable`. The separate {bpref "phase-advice-effect"}[reporting rule] omits the effect for an empty selection.
:::

### Aligning partial recordings

:::theorem "recording-selection" (parent := "forecast-implementation") (uses := "phase-measurement-source") (lean := "Hydra.Usage.PhaseRecording.Reference, Hydra.Usage.PhaseRecording.Recording, Hydra.Usage.PhaseRecording.Recording.validate, Hydra.Usage.PhaseRecording.Selection, Hydra.Usage.PhaseRecording.Selection.check, Hydra.Usage.PhaseRecording.Selection.check_ok_iff, Hydra.Usage.PhaseRecording.Selection.select, Hydra.Usage.PhaseRecording.select_ok_iff, Hydra.Usage.PhaseRecording.select_perm, Hydra.Scheduler.RecordingForecast.duplicate_rejected")
A recording identifies its reference event, the delay to the first reading, the profile and the reason sampling stopped. The reference can be the launch or a marker observed after spawning the producer. The {bpref "managed-evaluation-phase-observer"}[managed evaluator] supplies the latter. A recording requires an explicit work kind, a measured scope, an elapsed clock and at least one interval. Every duration must be positive.

The requested citation must occur exactly once in the supplied history, even if only one of several matches would pass the remaining checks. For that candidate, the check succeeds exactly when the recording passes validation, its citation and historical execution match, the worker, workload key, work kind and reference event agree with the target, and the age test passes. The recording timestamp must be at or before `cutMs`, with age at that cut at most `maxAgeMs`. The earliest reading can be older. Reordering the supplied history preserves the selection result, including the reason for any refusal.
:::

:::theorem "measured-slot-projection" (parent := "forecast-implementation") (uses := "consecutive-phase-accounting") (lean := "Hydra.Usage.PhaseAlignment.Overlaps, Hydra.Usage.PhaseAlignment.estimate, Hydra.Usage.PhaseAlignment.estimate_eq_some_iff")
Place consecutive intervals at a supplied offset. A slot has estimate `v` exactly when the slot has positive width, all interval durations are positive, the slot fits entirely in the recording, every overlapping interval supplies a value at most `v` and at least one attains `v`. Slots and intervals include their start and exclude their end. An interval that merely touches a slot at a boundary contributes nothing.

The maximum bounds only the values assigned to intervals. It leaves peaks between readings and demand on a later execution unconstrained.
:::

:::theorem "sampled-slot-peak" (parent := "forecast-implementation") (uses := "measured-slot-projection, aligned-memory-samples") (lean := "Hydra.Usage.PhaseProjection.samples, Hydra.Usage.PhaseProjection.mem_samples, Hydra.Usage.PhaseProjection.estimate_eq_observeSampledPeak")
For a positive-width slot fully covered by consecutive positive intervals, the estimate equals the sampled peak over points with an occurrence overlapping the slot. Equal points count once. A missing value makes the peak unavailable. An interval crossing a slot boundary contributes to both slots, even when its final gauge reading falls outside the earlier slot.
:::

:::theorem "uniform-slot-sweep" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Usage.PhaseAlignment.sweep, Hydra.Usage.PhaseAlignment.sweep_eq_map")
The sweep visits slots in order and discards intervals that end by the current slot's right edge. For every input, its result equals the array of independent estimates at starts `i * width`, with the same recording offset. This includes missing values. Zero width or a zero-duration interval leaves every slot unavailable.
:::

:::theorem "common-forecast-support" (parent := "forecast-implementation") (uses := "measured-slot-projection") (lean := "Hydra.Scheduler.CommonDimensions.Dimension, Hydra.Scheduler.CommonDimensions.Row, Hydra.Scheduler.CommonDimensions.Supported, Hydra.Scheduler.CommonDimensions.keep, Hydra.Scheduler.CommonDimensions.mem_keep_iff, Hydra.Scheduler.CommonDimensions.peer_kept, Hydra.Scheduler.CommonDimensions.keep_strict, Hydra.Scheduler.CommonDimensions.project?, Hydra.Scheduler.CommonDimensions.project_keep, Hydra.Scheduler.CommonDimensions.project_exact")
Give each alternative one row of estimates and each worker and measurement key one column. A column has support when its held load and the value in every row are known. A column survives exactly when the matrix has the expected shape, it has support on an offered worker and every offered worker has support for that key. The corresponding columns on those workers also survive. Several alternatives can name the same worker. Retained indices are strictly increasing, so the projection preserves the original order without repeating a column.

Projecting the baseline or any of the supplied rows succeeds even for an empty selection of columns. Each result contains exactly one value per retained index, equal to the known value at that index in the source row.

The comparison operates on supplied keys. The caller must use distinct worker and key pairs and give equal keys the same measurement meaning.
:::

:::definition "aligned-recording-forecast" (parent := "forecast-implementation") (uses := "recording-selection, uniform-slot-sweep, common-forecast-support, phase-forecast-feed") (lean := "Hydra.Scheduler.RecordingForecast.Config, Hydra.Scheduler.RecordingForecast.Offer, Hydra.Scheduler.RecordingForecast.Alignment, Hydra.Scheduler.RecordingForecast.Report, Hydra.Scheduler.RecordingForecast.project, Hydra.Scheduler.RecordingForecast.generate, Hydra.Scheduler.PhaseTelemetry.Grid.validate, Hydra.Scheduler.PhaseTelemetry.pointValue, Hydra.Scheduler.PhaseTelemetry.checkMeasurement")
In `recordings` mode the generator reads one recording per file. The operator chooses the history and an age cut no later than the grid origin. For each match the report distinguishes the time the operator chose for this comparison (`cutMs`) from the time the generator acquired the files (`acquiredAtMs`). A later replay can use the same cut. A timestamp before the cut cannot establish that the recording was already available then.

For each matched offer, add the proposed delay from grid origin to the reference event and the measured delay from that event to the first reading. The report records both delays and their sum in microseconds. For example, a proposed post-spawn marker at 300 ms and a first reading 200 ms later place the first reading 500 ms after the grid origin. A slot starting at 400 ms lacks full coverage even if the recording extends past its end. The generator cannot fill either tail from a stop reason.

The adapter averages CPU over each recorded interval, rounding up to milli-threads. The other metrics use the sampled gauges. The adapter sweeps each compatible series on the proposed worker. A measurement key combines metric, slot and population, with the memory basis included for memory. Each destination needs the same key with a known baseline and complete estimates. Missing a reading or held quantity removes that key across destinations. A failed selection leaves the entire row unknown, so no key survives. Without common support, the report supplies no placement comparison.
:::

The zero assigned to an offer on another worker's column assumes that the demand is local. Suppose A has a CPU estimate and B has none. Keeping A's column alone would charge the offer on A while the offer on B contributes zero there. Requiring the key on both workers prevents that asymmetry. Neither worker's missing demand can be inferred from the other's reading.

:::theorem "forecast-selection-coverage" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, phase-forecast-rejection") (lean := "Hydra.Scheduler.RecordingForecast.project_perm, Hydra.Scheduler.RecordingForecast.charge_matches_offer, Hydra.Scheduler.RecordingForecast.charge_requires_selection, Hydra.Scheduler.RecordingForecast.project_missing, Hydra.Scheduler.RecordingForecast.rejected_preserves_incumbent")
Reordering the supplied history preserves the projection at fixed configuration and acquisition time. Suppose a projected report supplies a charge, even a zero vector. Some configured offer matches the request and alternative identifiers, worker and work kind. Every configured offer must have a unique recording by citation that passes its selection checks at the cut.

If even one offer fails selection, any resulting report has empty resource and offer arrays. Preparing a comparison against a valid first plan then yields no comparison snapshot. For any second reply, `finishObserved` keeps the first plan and reports `unavailable`.
:::

Citation uniqueness leaves the measurements unauthenticated. Replacing the only recording with another valid series under that citation can change the estimate.

### What can recorded CPU usage establish?

:::theorem "recorded-cpu-slots" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting, uniform-slot-sweep") (lean := "Hydra.Scheduler.RecordingForecast.Offer.recordedCharges, Hydra.Scheduler.RecordingForecast.ComparableCpu, Hydra.Scheduler.RecordingForecast.Offer.recorded_cpu_iff, Hydra.Scheduler.RecordingForecast.Bounds, Hydra.Scheduler.RecordingForecast.bounds_interval_iff, Hydra.Scheduler.RecordingForecast.pointValue_le_iff, Hydra.Scheduler.RecordingForecast.rates, Hydra.Scheduler.RecordingForecast.cpu_estimate_iff, Hydra.Scheduler.RecordingForecast.sampling_hides_burst")
Consider the CPU series on the proposed worker after selection and before filtering for common support. For a slot in the held array, the projector supplies a local rate exactly when the clocks and population domains are present and agree, the slot has positive width and full coverage after adding both offsets, every interval has positive duration and at least one interval overlaps the slot with all overlapping CPU increments known.

The rate is the least whole number of milli-threads covering each overlapping interval's average. For a sampler interval this means that the counter increase times 1000 is at most the rate times elapsed microseconds. The calculation uses the whole interval even for a partial overlap. Ten microseconds of CPU over twenty microseconds give two ten-microsecond slots 500 each. A reading at the boundary can expose the same total as 1000 followed by zero. The rate alone cannot bound a burst.
:::

:::theorem "duration-and-cpu-totals" (parent := "forecast-implementation") (uses := "recorded-cpu-slots") (lean := "Hydra.Scheduler.RecordingForecast.totals_hide_phase")
Elapsed time and total CPU use cannot determine a job's first CPU slot. For any valid profile attribution with a measurement scope, consider two possible recordings with identical metadata. Both sample at 0, 10 and 20 microseconds and use ten microseconds of CPU. One uses all ten before the middle reading, the other after it.

The same offer selects each recording in its own singleton history. With both offsets zero, the first ten-microsecond slot receives 1000 milli-threads or zero, respectively. These are recorded prefixes. Neither establishes completion, future demand or a grant decision.
:::

:::theorem "paused-forecast" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, paused-accounting") (lean := "Hydra.Usage.Pause.slot_bound, Hydra.Usage.Pause.compression_changes_forecast")
On the proposed worker, a successful local CPU estimate bounds each overlapping sample’s average over its full elapsed duration. With an accepted split, CPU microseconds times 1000 are at most the rate in milli-threads times the sum of paused and eligible microseconds.

Deleting eight microseconds with zero CPU use and 30 sampled bytes moves a later interval into the first slot. That slot now shows 500 milli-threads and 10 bytes. Halving the duration of the later sample doubles its rate with no change in CPU work.
:::

:::theorem "held-load-projection" (parent := "forecast-implementation") (uses := "aligned-recording-forecast, consecutive-phase-accounting") (lean := "Hydra.Scheduler.HeldLoad.Plan, Hydra.Scheduler.HeldLoad.Binding, Hydra.Scheduler.HeldLoad.Sample, Hydra.Scheduler.HeldLoad.Config, Hydra.Scheduler.HeldLoad.observe, Hydra.Scheduler.HeldLoad.held, Hydra.Scheduler.HeldLoad.grid, Hydra.Scheduler.HeldLoad.cell_eq_some_iff, Hydra.Scheduler.HeldLoad.held_prefix, Hydra.Scheduler.HeldLoad.held_of_observe_none, Hydra.Scheduler.HeldLoad.project")
A Lean caller estimates competing load from one expected meter and one reading pair per worker. Duplicate bindings or samples leave estimates unknown, as do bindings that reuse a scope identity or incarnation across workers on one provider and clock. The {bpref "common-forecast-support"}[recording comparison] preserves measured zero and drops unsupported metric and slot pairs across destinations.

An advisory cell carries `v` exactly when the matched observation yields `v` and these conditions hold. The slot index is in range and its width is positive. The cut lies between the last reading and grid origin inclusive. The first reading is at most `maxAgeUsec` old at the cut. The slot ends within `persistUsec` of the last reading, including the delay from cut to grid origin. Before the common support check, every earlier slot in that series carries the same value. Without a matching observation all its slots remain unknown.

The forecast carries forward average CPU rounded up to milli-threads or the final memory or runnable reading. Even measured zero can precede a burst.

`project` supplies a snapshot identifier and exclusive deadline for {bpref "phase-forecast-feed"}[separate checks at use]. It acquires no readings. Operators must establish the mapping from UTC to each elapsed clock, counter continuity and disjoint populations covering all competing work, including superseded executions, while excluding proposed work.
:::

:::theorem "recording-forecast-correspondence" (parent := "forecast-implementation") (uses := "recorded-cpu-slots, held-load-projection, forecast-selection-coverage, managed-evaluation-phase-attachment, queue-recording-forecast") (tags := "open-obligation")
*Open obligation.* Establish that the input history was available at the decision, that its reference events and measurement scopes describe comparable work, and that each worker's baseline accounts for concurrent demand. Justify the assumption that other destinations incur no charge, or model shared demand separately. Determine what coverage remains after dropping incomparable slots. The retained values can omit the busiest part of an execution. A physical bound needs separate reservations and enforcement.
:::

### Checking live readings and historical forecasts

:::definition "scoped-load-observation" (parent := "forecast-implementation") (uses := "validated-placement-candidates, scoped-load-exchange, held-load-projection, phase-advice-effect") (lean := "Hydra.Controller.DurableQueue.LiveComparison, Hydra.Controller.Planning.OfferedRefinement, Hydra.Controller.Planning.Measured.Policy, Hydra.Controller.Planning.Measured.refine, Hydra.Controller.Planning.Scope.Capture.check, Hydra.Controller.Planning.Scope.Capture.check_eq_some_iff")
A Lean caller can supply a live comparison to `DurableQueue.run`. Combining it with a file input is an error. For a validated nonempty first plan, `Measured.refine` verifies the reservation lineage. Local policy selects a recording target from the original grant call for every alternative of each selected request. The adapter checks the request, alternative, machine and work kind. It takes the offers and parent snapshot identity from this capture, overriding the policy template.

The observation callback receives a tag with the ledger domain, identity, pool and a challenge drawn from 32 random bytes. The gate returns the exact payload if and only if all three names are nonblank, the challenge has the required length and the reply echoes the whole tag. Challenge uniqueness is assumed. A repeated tag could admit an earlier reply.

Policy supplies the history before fetching readings. The adapter timestamps acquisition after the fetch. It checks applicability at that time and on both sides of the second planner call, requires nondecreasing clock readings and verifies the lineage again after the call. A missing binding, failed check or caught I/O error leaves the first plan available. The caller must bound the callbacks and establish workload selection, history availability at the cut, clock alignment, meter coverage and truthful observations. This library interface supplies neither a meter service nor grant authorization.

In `lean-tests/MeasuredAdmission.lean`, changing the source on an initially unselected alternative leaves the entire snapshot unchanged. The fixture policy checks that alternative’s call and declines to choose a recording. The original plan survives. This check depends on the policy’s knowledge of the workload.
:::

:::definition "queue-recording-forecast" (parent := "forecast-implementation") (uses := "durable-queue-admission, scoped-load-observation, recorded-cpu-slots, forecast-selection-coverage") (lean := "Hydra.Controller.Planning.RecordingFile.Expected, Hydra.Controller.Planning.RecordingFile.matchesCalls, Hydra.Controller.Planning.RecordingFile.matchesCalls_iff, Hydra.Controller.Planning.RecordingFile.refine, Hydra.Controller.Planning.Measured.compareReport")
Set the queue's `recordingForecast` to the path of a protected {bpref "aligned-recording-forecast"}[recording configuration]. Choose at most one of `forecast`, `recordingForecast`, `localityForecast`, `workerLocality` or a library comparison. The queue rereads the configuration for each nonempty checked plan. Protect it like the queue configuration. It contains local descriptors and selects the files the queue will read. Relative paths use the queue process's working directory.

Supply the reservation lineage's `domain` and identity (`ledger`), its `pool`, the parent `snapshotId` and an exclusive `validUntilMs`. On each recording offer include `operation` and `claimant` as canonical decimal strings and the exact first-grant `descriptor`, including the capacity binding for a named pool. Every listed request and alternative must match a captured call with these inputs. For each request in the incumbent, the comparison needs charges matching the worker and kind on every alternative. A changed descriptor on the second worker can therefore disable the comparison even when the first worker won and the planner sees an identical snapshot.

The queue checks the lineage before reading and after planning. It checks the validity window after projection and on both sides of the advisory call. A failed check leaves the hard plan available. The planner receives projected resources and alternatives. The planner request omits the grant descriptor, claimant and operation. The local planning report can include the operation. Snapshots and calls can recur within the window. With a supplied grid, the queue checks recording age at the configured cut. The operator must establish baseline relevance, workload comparability, history authenticity and bounded reads.
:::

:::theorem "metered-recording-cut" (parent := "forecast-implementation") (uses := "queue-recording-forecast, held-load-projection") (lean := "Hydra.Controller.Planning.Baseline.Pair, Hydra.Controller.Planning.Baseline.Policy, Hydra.Controller.Planning.Baseline.bindAt, Hydra.Controller.Planning.Baseline.bindAt_window_iff, Hydra.Controller.Planning.Baseline.generate, Hydra.Scheduler.RecordingForecast.readHistory")
For a metered baseline the queue reads history files and worker readings before taking a single UTC cut. That cut determines recording age and the start of the elapsed grid. The same execution, worker, kind, reference and deadline checks apply. The alignment records the proposed event offset, first-reading lag and exclusive end of the measured prefix (`observedEndUsec`) on the proposed grid. A sample limit leaves later demand unknown.

For two readings from one worker with increasing elapsed timestamps, let the delay be the time from the final reading to this cut. Binding and both window checks hold exactly when the meter matches, the final timestamp is at or before the cut, the interval duration plus delay fits the age limit, and the delay plus the time from the cut to the slot's end fits the persistence horizon. A 100 μs interval delivered 1 ms later needs at least 1100 μs of age allowance. A slot ending 200 μs after the cut needs at least 1200 μs of persistence. A missing counter supplies no CPU estimate.

The provider must relate its UTC stamp to the final elapsed reading, including clock offset, drift and rounding. Operators must ensure counter continuity, disjoint coverage of competing work, historical attribution including the original population, and bounded reads. A repeated valid file can still pass. A planning reply within the explicit deadline can arrive after a predicted slot ends. The comparison grants no physical capacity.
:::

## Comparing worker stores
%%%
tag := "store-comparison-adapters"
%%%

:::group "worker-locality-implementation"
Worker store comparisons
:::

Two eligible workers can each lack two paths. One needs the derivation and a large builder. The other needs the same derivation and a small data file. Counting paths cannot distinguish them. Compare the uncompressed sizes of the missing inputs before committing either assignment.

:::theorem "placement-transfer-estimate" (parent := "worker-locality-implementation") (uses := "phase-advice-effect, phase-advice-fallback") (lean := "Hydra.Scheduler.Locality.Estimate, Hydra.Scheduler.Locality.total, Hydra.Scheduler.Locality.forecast, Hydra.Scheduler.Locality.prefer, Hydra.Scheduler.Locality.prefer_spec")
Given a validated first plan, the transfer comparison preserves its selected requests in order and passes validation under the original hard limits. Whenever the returned plan differs, both plans have complete transfer estimates and the returned sum is strictly smaller.
:::

:::definition "queue-locality-forecast" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate, queue-recording-forecast, phase-forecast-guard") (lean := "Hydra.Controller.Planning.LocalityFile.refine")
Set `localityForecast` to a protected JSON file. Supply the same reservation `domain`, `ledger`, `pool`, parent `snapshotId` and first-grant call fields as for a {bpref "queue-recording-forecast"}[recording]. Require `originMs` and `validUntilMs` in Unix milliseconds. The queue checks lineage and checks the clock before and after comparison within that half-open interval. Each entry in `offers` names a distinct `request` and `alternative`, the exact `operation`, `claimant` and `descriptor`, a `machine`, a `kind` of `evaluation` or `realization`, and a natural number `transferBytes`. Every listed call must match. For every alternative of every selected request the comparison also needs a matching machine and kind.

The queue asks the same planner once more, adding a resource named `transferBytes` with a limit one byte below the first sum. Unknown costs, a zero first sum, a resource name collision, an expired estimate or a partial reply leave the first plan intact. A complete reply must pass the {bpref "placement-transfer-estimate"}[strict comparison]. For example, a cheaper worker needing three cores cannot displace the first choice under a two-core limit. A different offer is possible only if it was eligible for the initial observation. The grant still uses the original binding and demand.
:::

The operator supplies comparable estimates for the actual stores and routes, including expected verification and import traffic. Even a warm store may require remote verification. A snapshot identifier can recur after restart. Keep estimates tied to the same worker instance and store history until expiry. Adding independent estimates can double-count a dependency shared by two jobs. The comparison establishes neither minimum cost nor actual network savings. For live derivation staging observations, see {bpref "queue-worker-locality"}[worker locality].

### Comparing individual offers

:::theorem "worker-footprint-reply" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Agent.Grpc.Footprint.encodeRequest, Hydra.Agent.Grpc.Footprint.decodeRequest, Hydra.Agent.Grpc.Footprint.encodeReply, Hydra.Agent.Grpc.Footprint.decodeReply_exact, Hydra.Agent.Grpc.Footprint.register, Hydra.Agent.Grpc.Footprint.client")
The unary body decoder accepts a number only in the canonical reply encoding for that number and the SHA-256 digest of the exact request bytes. Each request binds a 32-byte challenge, the configured store scope and the proposed call including its claimant, generation, operation, replacement expectation and named descriptor. A zero requires the explicit decimal string `0`. The `WorkerFootprint.lean` fixture rejects a dropped count and a measured zero replayed for a different invocation of the same proposal.

Requests carry at most 32 KiB and replies at most 132 bytes of protobuf data. The descriptor allows up to 16384 UTF-8 bytes and the count up to 64 decimal digits. The scalar counts missing uncompressed NAR bytes in the requested derivation closure. A trusted route, distinct challenges, stable canonical encoding, absence of digest collisions for the compared calls and a fixed store incarnation over the advice window remain assumptions. The digest authenticates no peer. This check establishes neither physical presence at execution nor actual traffic savings.
:::

:::theorem "worker-locality-probe" (parent := "worker-locality-implementation") (uses := "named-realization-eligibility-adapter, validated-placement-candidates") (lean := "Hydra.Controller.Planning.WorkerLocality.Observe, Hydra.Controller.Planning.WorkerLocality.Target, Hydra.Controller.Planning.WorkerLocality.Observed, Hydra.Controller.Planning.WorkerLocality.probe, Hydra.Controller.Planning.WorkerLocality.probe_observed")
Every score returned by a successful probe batch, including zero, has a successful observation for that captured offer. The call uses the exact request generation and named grant inputs, the endpoint and store scope for its claimant, and the comparison deadline. Matching this observation to a physical store requires trusted routing and worker evidence.
:::

:::theorem "worker-locality-comparison" (parent := "worker-locality-implementation") (uses := "placement-transfer-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.finish, Hydra.Controller.Planning.WorkerLocality.finish_spec")
Starting with a checked plan, the comparison preserves its ordered work and original hard limits. A change requires a strictly smaller reported sum and both planning clock readings in order, at or after the start and strictly before the deadline.
:::

:::definition "queue-worker-locality" (parent := "worker-locality-implementation") (uses := "worker-locality-probe, worker-locality-comparison, worker-footprint-reply, derivation-footprint-estimate") (lean := "Hydra.Controller.Planning.WorkerLocality.Config, Hydra.Controller.Planning.WorkerLocality.Config.validate, Hydra.Controller.Planning.WorkerLocality.refine")
For an eligible batch of realizations the queue requests each worker's {bpref "derivation-footprint-estimate"}[missing uncompressed NAR bytes] for staging the selected derivation closure. It checks all routes before asking. For one request, the alternatives must agree on the derivation path, output name, optional output path and store directory. Operators must ensure the origins agree on the actual derivation and its closure.

The queue checks ledger lineage before probing and again after the second planner call. A missing {bpref "worker-footprint-reply"}[reply] or a failed comparison keeps the original placement. The extra dimension `transferBytes` carries only this staging measure. Admission checks the original binding, eligibility and resources. New probes cannot move an existing grant.
:::

The sum counts each job’s missing inputs separately. Suppose both stores lack each job’s 984-byte derivation and a 1024-byte input for each job. Only job two needs another 128 bytes missing on A and present on B. Moving job two from A to B while keeping job one on A lowers the sum from 4144 to 4016 bytes. If the jobs share the missing 1024-byte path, counting each missing path once per store gives 3120 bytes before the move and 4016 after it. For separate paths the distinct totals are 4144 and 4016. The four scores cannot distinguish these cases. A successful {bpref "worker-footprint-group"}[group observation] of both jobs on A under one profile can distinguish them under stable registrations. The default comparison accepts the smaller sum in either case if all other checks pass. The optional {bpref "worker-locality-grouped"}[per-store check] keeps both jobs on A in the shared case.

The {ref "worker-locality-checks"}[synthetic comparison] concerns proposals. A proposed grant can still lose a race. The estimate excludes source verification, compression, later substitutes and build traffic.

:::theorem "worker-locality-change" (parent := "worker-locality-implementation") (uses := "queue-worker-locality, validated-placement-candidates") (lean := "Hydra.Scheduler.Locality.coverage, Hydra.Scheduler.Locality.total_sum, Hydra.Controller.Planning.WorkerLocality.Improvement, Hydra.Controller.Planning.WorkerLocality.Compared, Hydra.Controller.Planning.WorkerLocality.refine_changed, Hydra.Controller.Planning.WorkerLocality.Bound, Hydra.Controller.Planning.WorkerLocality.candidates_trace")
Suppose candidate generation succeeds with per-offer locality and uses the same planner for initial placement and any comparison. The first call produced a plan that passed validation. The returned calls match the captured bindings in plan order. They follow either that first plan or the result of a successful comparison.

A change requires an observation for every alternative of every selected request, including alternatives selected by neither plan. The two ledger lineage checks succeeded. The same planner’s second answer passed validation on the projected snapshot. The clock reading after the second lineage check was strictly before the deadline. The restored plan satisfies the original hard limits, preserves the ordered requests and has a strictly smaller sum of reported missing bytes. A returned call still needs admission.
:::

With scores of 7, 3 and 0 bytes, a change from 7 to 3 can pass even though 0 is cheaper. Without a reply from the third worker, that change cannot pass. The comparison assumes a reliable clock. It does not use its pool argument to authenticate the ledger.

### What does a worker measure?

:::theorem "worker-footprint-exchange" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-reply") (lean := "Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.caller_trace, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.absent, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.old_zero")
The two projected endpoints can finish with the caller receiving a given count exactly when the request decodes back to the submitted proposal and the worker callback on its descriptor returns that count within the reply field bound. The request includes the store scope and challenge. Completion projects to the caller's request and correlated response. A missing reading cannot supply even zero. If a previous query is reused, a canonical zero can still decode under the codec assumption even when the new observation is missing.
:::

:::theorem "worker-footprint-observation" (parent := "worker-locality-implementation") (uses := "worker-footprint-exchange, worker-locality-probe") (lean := "Hydra.Agent.Grpc.Footprint.fetch, Hydra.Controller.Planning.WorkerLocality.Grpc.endpoint, Hydra.Controller.Planning.WorkerLocality.Grpc.observe, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.Roundtrip, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.stale, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.observed, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.score")
Each returned estimate using the scheduler's worker observer admits such an exchange at the captured claimant and store scope. The client validates its own request, fetches the reply and checks time again. A post-fetch reading at either deadline excludes every score. An OK handler response requires the corresponding callback to have returned a count.

This bridge assumes that successful fetches for the checked requests correspond to OK handler runs on identical bytes at the provisioned worker and that bounded canonical reply values round-trip. Client and worker IO states are separate. The result gives a matching execution for each score, with no chronology across hosts or inventory guarantee at execution time. Protect routing, use distinct challenges and keep store identity fixed.
:::

:::theorem "worker-footprint-selection" (parent := "worker-locality-implementation") (uses := "worker-footprint-observation, named-realization-eligibility-adapter, derivation-footprint-estimate") (lean := "Hydra.Agent.LaunchScope.Preparation.directStores, Hydra.Agent.LaunchScope.Preparation.ProvisionedScope.supportsFootprint, Hydra.Agent.LaunchScope.Preparation.footprintSelection, Hydra.Agent.LaunchScope.Preparation.footprint, Hydra.Controller.Planning.WorkerLocality.Target.Measured, Hydra.Controller.Planning.WorkerLocality.Target.measured, Hydra.Controller.Planning.WorkerLocality.Grpc.Exchange.measured, Hydra.Controller.Planning.WorkerLocality.Target.Measured.direct, Hydra.Controller.Planning.WorkerLocality.Target.split_stores")
Suppose each worker route and store pin select a Nix executable and a table of launch profiles. Assume the footprint reply codec round trip and pair successful fetches with the configured handler. Each observed score then has a completed exchange for the captured proposal. On that exchange’s worker step the callback estimates the derivation named by the offer, using a profile that resolves the same work and output.

For a direct cache, the estimate uses the profile’s cache and target. The worker and offer agree on the origin and target selectors and store directory. If the origin and target selectors differ, this direct profile cannot report even a measured zero. The probe invokes no staging or launch claim. A matching registration can outlive damaged contents.
:::

### Counting shared inputs once per store

:::theorem "worker-footprint-group" (parent := "worker-locality-implementation") (uses := "authority-call-exchange, worker-footprint-selection") (lean := "Hydra.Agent.Grpc.Footprint.Group.decodeRequest, Hydra.Agent.Grpc.Footprint.Group.register, Hydra.Agent.LaunchScope.Preparation.footprintGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.observeGroup, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Query, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.answers, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Delivered, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.exchange_iff, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unavailable, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.unsupported, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.client_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.handler_ok, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.Paired, Hydra.Controller.Planning.WorkerLocality.Grpc.Group.measured")
The projected endpoints can deliver a count from any initial service cell exactly when the reply cites the same query, decoding recovers the exact ordered proposals and its callback on the ordered descriptors returns the count within the reply bound. Reordering distinct proposals changes the query even if their descriptors coincide. A missing reading cannot supply zero. If no fetch can succeed for this group, the client returns no estimate.

For a successful group observation, the client’s clock readings before and after the fetch precede both the route and comparison deadlines. Assume the bounded reply codec round trip and pair each successful fetch with an OK handler run on identical bytes using `footprintGroup` with the configured profile table. The observation then admits such an exchange. The worker resolved every descriptor against the supplied table and selected one profile name. The {bpref "derivation-footprint-estimate"}[group estimator] returned that count for the selected derivation paths using the first selection’s cache or origin, target and store directory.
:::

:::theorem "worker-locality-union" (parent := "worker-locality-implementation") (uses := "worker-locality-change") (lean := "Hydra.Scheduler.Locality.Grouped.compatible, Hydra.Scheduler.Locality.Grouped.improves, Hydra.Scheduler.Locality.Grouped.improves_spec, Hydra.Scheduler.Locality.Grouped.Inventory.cost, Hydra.Scheduler.Locality.Grouped.Inventory.reports, Hydra.Scheduler.Locality.Grouped.Inventory.accounts, Hydra.Scheduler.Locality.Grouped.improves_cost")
The grouped check accepts only a strict decrease in the sum of the changed stores’ joint readings. It requires distinct store identifiers. Each group total must cover every individual estimate and cannot exceed their sum. At each receiving store, a root on both sides must have the same individual estimate. In either direction, adding roots can increase the total by at most their individual estimates.

Interpret every selected offer as its receiving store and derivation. Assume stable missing closures and sizes. Require the changed groups and the same omitted roots to cover each placement exactly, with the omitted groups at other stores. Each group reading must count a complete duplicate-free list of paths missing from its roots’ closures. Acceptance then strictly reduces missing bytes for the full placement. Two roots at one store count a shared path once. A second store missing that path counts it again.

These checks cannot establish complete replies, identify aliases between destinations or guarantee stable registrations. A plausible but incorrect joint reading can pass all the numeric bounds. This comparison establishes neither a global minimum nor fewer bytes on the network.
:::

:::definition "worker-locality-grouped" (parent := "worker-locality-implementation") (uses := "worker-locality-union, worker-footprint-group") (lean := "Hydra.Controller.Planning.WorkerLocality.ObserveGroup, Hydra.Controller.Planning.WorkerLocality.Grouped.costs, Hydra.Controller.Planning.WorkerLocality.Grouped.decideChange, Hydra.Controller.Planning.WorkerLocality.Grouped.refine")
Only a proposed change with a lower additive sum reaches this check. Recover the selected offers from the captured batch. Group them in plan order by claimant and its pinned route, independently of the planner’s machine labels. Require one launch profile per claimant across both plans. Scalar readings for the same claimant, profile and derivation must agree across the batch, including unselected offers.

Identical ordered groups cancel. For each remaining store compare both sides. An empty group costs zero. One job reuses its scalar reading. A larger group requires one joint observation with every exact proposal, including distinct requests for the same derivation. Each derivation contributes once to the bounds. Missing, inconsistent, unsupported or late readings and a tie or increase in the combined cost leave the first plan in place with `unavailable`. There is no third planner call.
:::

:::theorem "worker-locality-grouped-change" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.refine_changed")
Given a valid first plan, a successful `Grouped.refine` that changes the placement supplies the additive comparison trace, successful scalar probes and the strict improvement on the restored offers. Pricing the same two plans with that scalar table returned compatible readings whose combined sum strictly decreased. A final lineage check succeeded and the next clock reading preceded the original deadline.

Stable registrations matter even when the numbers pass every check. Two roots missing 100 bytes each can have 80 bytes in common, giving a joint cost of 120. If the missing paths become disjoint, the same individual scores now give a joint cost of 200. Acting on the earlier reading can reverse the apparent saving.
:::

:::theorem "worker-locality-grouped-cost" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-change, worker-locality-union") (lean := "Hydra.Controller.Planning.WorkerLocality.Grouped.destination, Hydra.Controller.Planning.WorkerLocality.Grouped.destination_target, Hydra.Controller.Planning.WorkerLocality.Grouped.costs_groups, Hydra.Scheduler.Locality.Grouped.coverage, Hydra.Controller.Planning.WorkerLocality.Grouped.moved_cost")
Suppose `Grouped.refine` changes a valid first plan. For any stable inventory that explains both totals at each compared store in that run, including reused singleton counts, the new plan strictly reduces the uncompressed NAR bytes missing across the full placement. Each path counts once per claimant. To interpret this as a physical store comparison, distinct claimants must identify distinct receiving stores.

For every probe target, the original proposal gives exactly the claimant and derivation path used in pricing. At each compared store the priced roots on each side form exactly the selected set. At each omitted store the two sets agree. Adding those common roots back covers both plans without counting a compared store again. This supplies the coverage and separation required by the {bpref "worker-locality-union"}[cost theorem].

In the shared-input example above, dropping B from the comparison would show a fall from 3120 to 2008 bytes at A. The additional 2008 at B brings the total to 4016. B cannot be omitted because its selected roots changed.
:::

:::definition "worker-locality-accounting" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped") (lean := "Hydra.Controller.DurableQueue.WorkerComparison, Hydra.Controller.DurableQueue.Accounting, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.runFile, Hydra.Controller.Planning.WorkerLocality.Grouped.validate")
The named queue defaults to `perOffer` when worker locality is enabled. Selecting `perStore` requires distinct store pins and the group observer supplied by the scheduler. This choice can veto a placement change. Eligibility and hard grant checks remain separate. See {ref "worker-locality-deployment"}[configuration and upgrades].
:::

### Relating an estimate to staging

:::theorem "worker-footprint-staging" (parent := "worker-locality-implementation") (uses := "worker-footprint-selection, named-staged-start") (lean := "Hydra.Controller.Planning.WorkerLocality.Target.Measured.staged_start")
Consider a measured direct profile. Suppose a dispatch carries the proposal’s key, operation, claimant and full reservation descriptor with an assignment. Install the named launch check using the same Nix executable and profile table. If the instance-bound worker returns `.started` for that dispatch, it requested a copy of the measured derivation from the same cache. The receiving store has the measured target selector. The worker still checked the current dispatch, staged the inputs, rechecked the pending handle and acquired the instance claim before submitting work.
:::

Changing only the operator’s profile table can point the same descriptor at a different cache. The scheduler’s eligibility reader can also use its own metadata source. The deployment must bind selectors to the intended stores and authenticate the claim authority. The two calls are separate observations. The theorem establishes neither their temporal order nor whether they reached the same Pod. Registration can change between observations. Neither the estimate nor agreement on selectors establishes a grant, availability or actual transfer size.

:::theorem "worker-locality-correspondence" (parent := "worker-locality-implementation") (uses := "worker-locality-grouped-cost, worker-locality-accounting, worker-footprint-staging, named-realization-eligibility-correspondence, nix-store-refinement") (tags := "open-obligation")
*Open obligation.* Relate each observed registration to the configured worker’s actual store and to a common interpretation of the selected derivation at every origin. The worker and scheduler can agree on an obsolete identifier if the operator restores a different store under the same label. Justify distinct physical stores for distinct claimants and faithful counts under consistent metadata and registrations across calls. Account for changes between observation, admission and launch. To claim less network traffic, measure verification, compression, shared imports, retries and substitutions for the grants that actually won. The {ref "warm-transfer-checks"}[paired cache test] counts completed response bodies. Extra metadata can outweigh a smaller archive. Neither the proposal sum nor this count establishes total network cost.
:::

# Grants and completion

When a reply is lost, the caller needs to know which operation it can retry and which decision it can recover. Read the {ref "completion-interfaces"}[authority contracts] alongside the {ref "check-grant-retry"}[grant replay checks].

## SQL completion adapters
%%%
tag := "sql-completion-adapter"
%%%

PostgreSQL and SQLite provide basic and recoverable variants of the {ref "completion-interfaces"}[completion store interface]. PostgreSQL also provides an assignment guard without durable grant replay. Each mode has its own history schema. The {bpref "sql-completion-refinement"}[SQL correspondence] tracks how transactions and receipts implement the common history under concurrent calls and failures.

:::group "sql-backend"
SQL completion
:::

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface") (lean := "Hydra.Completion.Postgres.openStore, Hydra.Completion.SQLite.openStore")
The PostgreSQL and SQLite adapters expose the same interface through their respective command-line clients. PostgreSQL locks the request generation while classifying a resolution, and SQLite classifies it within its write transaction.
:::

### Routing writes through promotion

:::theorem "promotion-route-history" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.PromotionRoute.State.history_preserves, Hydra.Completion.PromotionRoute.State.begin_denotesWithdraw, Hydra.Completion.PromotionRoute.State.pending_exclusive, Hydra.Completion.PromotionRoute.State.unobserved_install_recovery, Hydra.Completion.PromotionRoute.State.install_denotesPublish")
A scope reserves one exact request and withholds its route while that request is pending. The first reservation denotes withdrawal of a serving route while the journal and writer epoch stay fixed. Finite ledger histories preserve earlier receipts, advance epochs monotonically, and retain covered watermarks. After an unobserved installation, an exact retry recovers either the existing reservation or the first published receipt without changing state. A new installation denotes publication at the already closed journal cut when the deployment interprets the fence and the candidate's applied positions as authoritative prefixes.
:::

:::theorem "promotion-route-ablations" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.State.watermark_matters, Hydra.Completion.PromotionRoute.State.receipt_history_matters")
Two states with the same current writer and epoch can give different reservation decisions when their retained watermarks differ. Erasing the receipt history leaves the active route unchanged and turns an exact retry of a completed promotion into a refused reservation after its predecessor has advanced.
:::

:::definition "sqlite-promotion-route" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.SQLite.openStore, Hydra.Completion.PromotionRoute.pendingView_exact, Hydra.Completion.PromotionRoute.receiptView_exact")
The SQLite transaction publishes the writer, watermark, and receipt together. The checked decoder validates a pending request against its joined scope, operation, route, and watermark. It reconstructs the exact receipt after checking the recorded request and evidence. The ledger requires durable SQLite storage that honors locks and synchronization. The deployment supplies physical fencing and replication.
:::

:::theorem "sqlite-promotion-route-refinement" (parent := "authority-promotion") (uses := "sqlite-promotion-route") (tags := "open-obligation")
*Open obligation.* Relate each committed SQLite snapshot to one ledger state. Establish a linearization for calls and unresolved replies that preserves exact reservation, withdrawal, publication, and receipt recovery. Account for interruption around the commit and storage failures covered by the deployment. The {ref "verification"}[differential fixture] exercises bounded histories.
:::

:::proof "sqlite-promotion-route-refinement" (uses := "promotion-route-history")
Interpret the committed comparisons as steps of the checked route history. Recover an unobserved install by its exact retained receipt. The history theorem then preserves prior receipts and the protected watermark.
:::

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, persistence-contract") (tags := "open-obligation")
*Open obligation.* For each adapter, interpret its persisted rows and its receipts as observations of the sequential completion history. Show that concurrent successful calls admit a legal order consistent with real time, and account for unresolved calls that may have committed before losing their reply. State the storage and visibility assumptions under which acknowledged decisions survive and remain readable after a covered failure. The VM scenario exercises specific histories for these obligations.
:::

### Recovering a guarded decision or grant

:::definition "postgres-guarded-completion" (parent := "sql-backend") (uses := "guarded-completion-store") (lean := "Hydra.Completion.Postgres.openGuardedStore")
The guarded PostgreSQL adapter stores the assignment and completion in the same row and classifies resolution while holding that row's lock. A grant compares the expectation and updates the assignment in one SQL command. A receipt returns to Lean after the database client reports a successful commit. Trusted controllers hold write access and bind worker proposals to the corresponding assignment. The numeric representation bounds successors. An allocation beyond that bound can fail with an I/O error.
:::

:::definition "postgres-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.Postgres.openRecoverableStore")
The PostgreSQL adapter serializes grant and resolution operations on the generation row. It records the first grant result, including a refused comparison, together with the claimant, expectation, and descriptor. A successful grant changes the current assignment in the same transaction. Each confirmed operation returns after commit. The adapter polls one known generation at a time and bounds the work descriptor and assignment representation. Its stored receipts identify earlier grants even after replacement or resolution.
:::

:::definition "sqlite-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.SQLite.openRecoverableStore")
SQLite exposes the same recoverable operations through a local database. An immediate write transaction records the original receipt and advances the current assignment on a successful comparison. The adapter checks claimant and assignment in the transaction that resolves a proposal. Assignment stamps use canonical decimal text, and the descriptor is limited to 16 KiB of UTF-8. This mode uses a rollback journal with extra synchronization.
:::

The guarded adapter must establish {bpref "guarded-outcome-refinement"}[authorized resolution] across concurrent replacement and completion. The recoverable adapter also needs to establish {bpref "assignment-grant-recovery"}[receipt and dispatch recovery]. The fixtures exercise committed operations against a live writer. Both obligations require a precise account of which database failures preserve that history.

The native Lean gRPC fixture exposes reserve, grant, pending dispatch, resolve, and read through the recoverable store. A worker report carries its generation, claimant, and assignment in the {bpref "worker-completion-session"}[local session type]. The fixture supplies trusted identities, and the store compares them with the durable grant. Relating their RPC histories to the completion contract remains part of {bpref "completion-session-refinement"}[runtime refinement].

### Discover current grants

:::definition "sql-dispatch-discovery" (parent := "sql-backend") (uses := "current-grant-discovery-interface, postgres-recoverable-grants, sqlite-recoverable-grants") (lean := "Hydra.Completion.Postgres.openDispatchDiscovery, Hydra.Completion.SQLite.openDispatchDiscovery")
Each SQL adapter can enumerate generation keys that currently have a pending assignment with a recorded grant. The caller selects the configured ledger or the generations of one request. Results contain distinct keys in unspecified order. Terminal generations and reservations without grants are excluded. After discovery the runner reads the current dispatch for the chosen generation, since its grant can change between observations.
:::

### Completion with a unit-slot pool

:::definition "sql-unit-reserved-grants" (parent := "sql-backend") (uses := "unit-reserved-completion-store, atomic-reservation-and-grant") (lean := "Hydra.Completion.ReservedSQLite.openStore, Hydra.Completion.ReservedPostgres.openStore")
Each configured ledger owns one named pool with a fixed quota. Its reserved history is separate from the ordinary recoverable ledger, including when the two use the same numerical request keys. PostgreSQL serializes capacity changes at the pool row. SQLite uses an immediate write transaction. A fresh successful grant records the assignment and its unit hold together. A capacity refusal leaves the operation fresh. An exact retry of an earlier comparison returns its durable receipt even while the pool is full.
Authority reads recover the current or terminal assignment for one generation, including the predecessor after a pending assignment has settled. The held inventory separately observes all outstanding holds, including superseded assignments and resolved generations. Discovery and dispatch require a current pending assignment with a hold. Settlement releases the exact attempt's hold and preserves the recorded authority. The trusted caller must establish that the work charged to that hold has stopped.
The historical receipt lookup reads one operation in the configured authority and applies the same exact comparison as replay, including claimant mismatch and descriptor conflict. It can observe a prior grant after the hold is settled. It performs no comparison for new work and leaves capacity unchanged.
Pinned SQL probes exercised competing grants, independent ledgers, receipt replay, takeover, and exact settlement. The {ref "verification"}[reserved-grants VM fixture] also exercises contention for one slot, recovery after a lost grant reply, and reads of settled pending authority on both engines. The pool bounds held slots. Repeated physical invocations under one grant can consume separate resources, so a bound on physical work needs corresponding launch or accounting guarantees. Relating the SQL operations and failures to the abstract reservation history remains a backend refinement obligation.
:::

### Caller-side grant proposals

:::definition "sqlite-grant-proposal-journal" (parent := "sql-backend") (uses := "grant-proposal-journal-interface") (lean := "Hydra.Controller.SQLiteGrantProposalJournal.openJournal")
SQLite stores the original generation, operation, claimant, expected assignment, and descriptor under a caller-supplied scope. Reopening the same file and scope recovers the exact pending call or its settled receipt. A changed call at that identity conflicts. Settlement accepts a recorded comparison associated with the exact call by the trusted caller. Capacity refusals leave the call pending.

The pinned SQLite probe reopened a prepared call in a fresh process, committed its grant against a separate authority ledger, and killed that process before it recorded settlement. A fresh caller recovered the full original call, retried it against the same authority, and settled the recovered receipt. The probe also exercised scope isolation and conflicts on changed calls and receipts. The storage interpretation for concurrent calls and failures remains open.
:::

## Committed completion journal

:::group "completion-journal-representation"
Completion journal representation
:::

:::theorem "completion-journal-refinement" (parent := "completion-journal-representation") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.Journal.commit_refines, Hydra.Completion.Journal.replay_grant_of_append")
A finite sequence of committed commands provides another representation of the recoverable authority state. Interpreting a committed append produces the same reply and next state as executing the command on the interpreted state. Recovering an extension of the journal preserves the original receipt for an exact grant retry. A storage adapter still has to establish which appends commit, which observations see them, and which appends survive failure.
:::

:::theorem "completion-journal-refusal-counterexample" (parent := "completion-journal-representation") (uses := "completion-journal-refinement") (lean := "Hydra.Completion.Journal.forgetting_refusals_changes_retry")
Two recovered histories have the same pending observation and no pending dispatch. One recorded a refused grant before reservation. Repeating that grant returns the original refusal in that history and grants an assignment in the history that omitted the refusal.
:::

## Reservation authority variants

### Prepared placement retirement

:::definition "sqlite-prepared-placement-retirement" (parent := "sql-backend") (uses := "sql-unit-reserved-grants, prepared-placement-policy-change") (lean := "Hydra.Completion.ReservedSQLite.Retirement.openStore, Hydra.Completion.ReservedSQLite.Retirement.Ledger.retire, Hydra.Completion.ReservedSQLite.Retirement.Ledger.observe, Hydra.Completion.ReservedSQLite.Retirement.Ledger.submit")
The opt-in SQLite port binds retirement and grant comparisons to the same operation key and writer transaction. It stores one exact retirement only where there is no comparison, and returns an existing comparison with its original result. Typed replies distinguish retirement from a recorded rejection. A database insertion guard also fences a delayed grant sent through the ordinary reserved port after an exact retirement. Trusted callers supply current permission for a fresh retirement.

The separate-process fixture stages both orders on a one-slot ledger, leaves the winning reply out of the caller's journal, and reopens the authority to observe the original decision. It checks that retirement permits a separately keyed alternative and that the original grant keeps its dispatch and allocation when it wins. Dynamic fleet enrollment and a caller journal that archives retirement remain open.
:::

### Completion with named capacities

:::definition "sqlite-named-capacity-ledger" (parent := "sql-backend") (uses := "named-capacity-headroom, atomic-reservation-and-grant") (lean := "Hydra.Completion.ResourceReservedSQLite.openStore, Hydra.Completion.ResourceReservation.Binding.encode, Hydra.Completion.ResourceReservation.Store.capacity")
This SQLite adapter provisions immutable named limits in a separate reservation history. A fresh grant checks all demanded resources in one writer transaction and commits the comparison and its exact charge rows together. Named charge order does not affect the encoded proposal. Changing a demand at the same operation conflicts with its retained comparison. Capacity observations count current, superseded, and logically resolved assignments while their holds remain. Exact release clears the charge for one assignment.

The SQLite fixture races two separate worker offers that share one I/O quota. It checks capacity refusal without partial charges, replay, exact release after takeover, and arithmetic at the largest supported signed quantity. The adapter requires one protected SQLite authority. A PostgreSQL vector implementation and correspondence across writer promotion remain open.
:::

## Evidence-bearing completion

:::definition "sqlite-evidenced-completion" (parent := "sql-backend") (uses := "evidenced-completion-store, guarded-completion-store") (lean := "Hydra.Completion.SQLiteEvidence.openStore, Hydra.Controller.Recoverable.runEvidenced")
The runner can submit a full evidenced decision through the existing guarded execution path. In the SQLite evidence history a terminal success and its exact opaque reference commit in the same update. Exact retry recovers the decision. A changed reference conflicts, and a stale assignment cannot resolve the request. The deployment retains the referenced record. General SQLite history refinement remains open.
:::

:::definition "sqlite-reserved-evidence" (parent := "sql-backend") (uses := "reserved-evidence-store") (lean := "Hydra.Completion.ReservedSQLite.openEvidenceStore")
The SQLite adapter keeps the unit pool, exact grants, and terminal history in one ledger. Competing connections compare capacity and record grants in transactions. Guarded resolution records the outcome and reference together without changing a hold. Exact settlement keeps the original terminal reference observable. Its dedicated tables leave existing status-only and unreserved evidence histories intact. Active work needs an explicit migration or retirement before changing authorities. SQLite history refinement and the composition with a release policy remain open.
:::

:::definition "shared-evidenced-realization-lease" (parent := "jobset-web-implementation") (uses := "sqlite-reserved-evidence, durable-worker-launch-permission") (lean := "Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.recoverCompleted")
The evidenced shared realization pool opens matching grant and launch namespaces. An exact held grant provides launch authority once. A replacement can recover an already claimed dispatch and complete settlement from prepared evidence without receiving another launch permission. A missing or inaccessible preparation cannot justify completion. Presenting evidence still requires the caller to have observed the end of the same issued realization call.
:::

The {bpref "evidenced-terminal-history"}[checked model] binds an immutable success reference in the guarded completion transition. Its {bpref "evidenced-completion-store"}[opt-in signature] can read that reference and project it to the ordinary completion status. When the reference names an external record, preserving access to that record is a separate deployment requirement. Later availability and retention need evidence for the requested observation or interval.

# Queue and worker execution

A grant can outlive the controller that issued it. Follow the {ref "worker-control-protocol"}[worker protocol] from dispatch through launch and settlement. The {ref "check-worker-recovery"}[replacement tests] check what a successor can learn.

## Queue admission and execution
%%%
tag := "queue-admission-adapters"
%%%

:::group "queue-admission-implementation"
Queue admission and execution
:::

The {ref "headless-admission-deployment"}[headless example] starts with registered work. With a {ref "named-queue-deployment"}[scheduled gateway], the queue also admits evaluation work. An optional {bpref "named-report-checkpoint"}[report sweep] registers selections from the {ref "evaluation-dispatch-adapters"}[evaluation reports].

:::definition "scoped-grant-admission-loop" (parent := "queue-admission-implementation") (uses := "prepared-reserved-grant") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.AdmissionLoop.reconcilePass, Hydra.Controller.AdmissionLoop.run, Hydra.Controller.AdmissionLoop.runPass")
One reconciliation reads the pending proposal inventory and recovers the exact receipts before considering fresh proposals. An unreadable inventory ends that sweep. A successful lookup with no receipt can lead to resubmitting the original call under authorization that holds through commit. A generation present in the initial pending inventory is deferred for fresh proposals throughout that sweep. Each planning batch considers at most one fresh candidate per remaining generation. Another batch can follow a policy deferral only when the authorization callback left the submission action unused. An attempted submission or an authorization error keeps its generation out of further submissions during the sweep. The loop runs once at startup and again on caller-supplied wakes. Another controller can prepare work concurrently, so operation identity allocation and the authority's grant checks still govern these calls.

A conflicting receipt or claimant mismatch leaves the prepared proposal pending. The {bpref "prepared-placement-policy-change"}[caller recovery model] distinguishes temporary ineligibility from a request to retire the exact operation. The {bpref "retiring-live-admission"}[retirement-aware adapter] can use the authority's retained decision to reconsider an alternative. A worker's started execution continues to require its own settlement evidence.
:::

:::definition "scheduler-admission-reporting" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, scoped-grant-admission-loop, phase-advice-effect") (lean := "Hydra.Controller.Planning.OfferedRefinement, Hydra.Controller.Planning.candidates, Hydra.Controller.Planning.BoundSelection, Hydra.Controller.Planning.Observation, Hydra.Controller.Planning.Observation.phaseAdvice, Hydra.Controller.AdmissionReport.Session.observePlanning, Hydra.Controller.AdmissionReport.Session.finish")
Placement reports record the hard limits and holds, elapsed time through planning, any comparison and local validation, and the proposals bound to the checked selections. The ready count describes the parent snapshot. A remote exchange can see a smaller window. Omission from a proposal establishes no eligibility or progress claim.

For inline planning, `forecastConfigured` covers a manual forecast, a recording file, transfer estimates or a live comparison. The external planner mode remains `remote` with or without a forecast. The queue checks the first plan against the hard snapshot before running a comparison. For either mode, the file adapters, live worker probes and `Measured.refine` report `phaseAdvice` after the controller validates a nonempty selection and binds every selected offer to its original grant call. Empty batches, failed initial plans and binding failures omit the field. A custom callback can also disable advice. A transport failure that leaves no second plan for comparison gives `unavailable`, even if the peer sent a malformed reply.

Admission reports separately record the authority's disposition and the caller journal's receipt settlement. A recovered receipt can describe an earlier sweep. An exact work operation joins a proposal to its submission and to later recovery across scheduler restarts. Reports can be lost on output failure, and dispatch, execution, and physical release require their own observations.
:::

:::definition "live-first-grant-admission" (parent := "queue-admission-implementation") (uses := "validated-placement-candidates, scoped-grant-admission-loop") (lean := "Hydra.Controller.LiveAdmission.evaluations, Hydra.Controller.LiveAdmission.realizations, Hydra.Controller.LiveAdmission.observeOffersUsing, Hydra.Controller.LiveAdmission.runUsing, Hydra.Controller.LiveAdmission.run")
The scoped adapter reads durable evaluation and realization registrations and a capacity observation that aligns the offered descriptors to named resources. Completed work whose hold remains still counts. It validates placements against the exact offered calls, recovers prepared calls with each sweep, and reserves a new generation through the authorized submission. Each replanning batch excludes the exact policy-deferred calls, rereads holds and current assignments, and validates its own plan. The inventory bounds the number of batches. The caller establishes current eligibility, and the reservation authority checks capacity and the expected assignment.

The SQLite admission test inserts a competing hold during a policy deferral and observes the full pool on the next batch. After release, two denied evaluation placements leave the slot available for an eligible realization in the same sweep. Service under churn remains an open {bpref "scheduler-progress"}[progress obligation].
:::

### Checking eligibility before placement

:::theorem "named-realization-eligibility" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, provisioned-worker-launch-scope") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.Policy.allows_iff")
A realization offer may become incompatible after planning. For example, the selected derivation can require a system outside the worker's current scope. Choosing the first configured route and checking the system only at launch could charge a slot that a compatible second route needs.

For a request in the realization range, the check returns true exactly when the original call selects a provisioned scope and its resolver returns a checked observation with the same initial and final IO states. The selection ties the original descriptor to the claimant, profile and route. The graph must declare the selected output and require a system in that scope. Evaluation keys bypass this check.
:::

:::definition "named-realization-eligibility-adapter" (parent := "queue-admission-implementation") (uses := "named-realization-eligibility") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.read, Hydra.Controller.DurableQueue.RealizationEligibility.Selection, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.select, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.withResolver, Hydra.Agent.LaunchScope.Launch.inspect")
The optional policy filters fresh offers before planning and checks an exact call again before authorizing submission, including a pending preparation without a recorded answer. Recovering a recorded grant requires no new check. An unavailable observation can leave a prepared call pending. The worker separately verifies the launch against its own origin.
:::

:::theorem "shared-derivation-entry" (parent := "queue-admission-implementation") (uses := "named-realization-eligibility-adapter") (lean := "Hydra.Agent.ObservedDerivation, Hydra.Agent.ObservedDerivation.same_entry")
Two checked observations at one metadata client and logical store directory identify the same derivation entry if their query replies and selected derivation basenames agree. Their output names can differ. Each observation still needs a declaration and agreement on any mutually known path. A successful check for `out` cannot establish that `dev` exists.
:::

:::definition "batch-derivation-reads" (parent := "queue-admission-implementation") (uses := "shared-derivation-entry, live-first-grant-admission") (lean := "Hydra.Agent.DerivationReader, Hydra.Agent.readDerivationBatch, Hydra.Agent.LaunchScope.Launch.inspectUsing, Hydra.Controller.DurableQueue.RealizationEligibility.Policy.forOffers, Hydra.Controller.LiveAdmission.runUsing")
The named queue opens a fresh reader for each batch of candidate offers, including a replan over the same inventory. Within one sequential batch, the configured Nix reader can reuse a parsed reply for the same metadata client, logical store directory and derivation path. The Nix executable is fixed for that reader. Failed reads, malformed documents and documents missing the requested derivation are retried on the next request. Different workers can share the graph while independently checking their routes, selected outputs and supported systems.

This relies on the trusted source returning immutable metadata for that key. The entry theorem assumes matching replies. It does not establish the source’s behavior or the lifetime of an IO reader. Submission uses the original resolver for a fresh eligibility check. A custom resolver keeps its own read policy.
:::

:::theorem "named-realization-eligibility-correspondence" (parent := "queue-admission-implementation") (uses := "batch-derivation-reads") (tags := "open-obligation")
*Open obligation.* Establish that each registered offer describes the cited selection, that the metadata source agrees with the worker's origin on the exact derivation, and that the same scope and capability remain valid through commit. Justify the stable metadata binding and fresh authorization across replans. The resolver check alone cannot establish that an endpoint still serves that claimant, that a worker is reachable, or that it supports all required build features. Interrupted reads can delay progress.
:::

### From proposals to durable grants

:::definition "retiring-live-admission" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, sqlite-prepared-placement-retirement, prepared-placement-policy-change") (lean := "Hydra.Controller.RetiringAdmission.run")
This opt-in controller reads the exact history for each pending preparation. A successful absent read can lead to an explicit and authorized permanent withdrawal. A confirmed exact retirement removes that operation from the pending view and from fresh offers. Other live preparations observed in the journal still block their generation. A failed withdrawal response leaves it blocked for the sweep, and a subsequent sweep reads the retained fence.

A comparison returned by retirement goes through the existing caller receipt settlement, including when an original grant won concurrently. Its assignment and hold remain authoritative. The adapter retains retired preparations in the original journal and rereads their tombstones each sweep. The scan includes retired history until the journal can archive a typed retirement. The pinned SQLite fixture exercises temporary deferral, a lost retirement reply, two pending operations in one generation, and a grant that wins between lookup and retirement.
:::

:::definition "durable-queue-admission" (parent := "queue-admission-implementation") (uses := "live-first-grant-admission, retiring-live-admission, phase-advice-fallback, phase-forecast-feed, phase-forecast-guard") (lean := "Hydra.Controller.DurableQueue.refineForecastAt, Hydra.Controller.DurableQueue.refineForecast, Hydra.Controller.DurableQueue.withForecast, Hydra.Controller.DurableQueue.planLocal, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.runFile, Hydra.Controller.DurableQueue.SQLiteIdentity.bind")
The headless scheduler reads registered evaluation and realization work from existing durable registries. The configured enrollment binds the eligible worker alternatives and exact grant inputs. The finite inventory interleaves both work classes and changes the first class after each wake. Replay checks the exact request still belongs to this scope before preparing or submitting it.

The SQLite adapter binds the ledger to both registration role identities before admission. The identity checks use retained values, so moving the same registration database preserves access. An independent registration database with the same numeric keys is refused, including after it replaces the file at the original path. A ledger with unbound requests or preparations requires an explicit migration.

This ledger binding alone allows independent ledgers to read the same headless registration source. The {bpref "web-named-queue"}[scheduled gateway] additionally pins its source to one named ledger. An unpinned source retains its original deployment policy.

The unit pool can use an optional startup withdrawal policy that invokes retirement-aware admission. Each permission identifies one complete first-grant call. A matching pending call requires a confirmed retirement to stop blocking alternate offers. A matching fresh call is deferred before preparation, and a payload mismatch withholds authorization. A missing enrollment keeps a pending preparation live. Once the ledger initializes retirement, restarts must continue to use its typed adapter. An empty policy resumes the adapter without supplying new withdrawals.

Both inline and remote planning first ask for placement under the hard limits. An invalid first answer fails planning. Choose at most one of `forecast`, `recordingForecast`, `localityForecast`, `workerLocality` or a library comparison. For a comparison, the queue needs a complete vector for every alternative of every selected request. It checks the request and alternative identifiers, work kind and any supplied machine. A raw forecast row without a kind applies only to realizations. A duplicate request and alternative pair or an unreadable file disables comparison.

For a nonempty first plan with a manual forecast the queue reads that file and applies the {bpref "phase-forecast-guard"}[forecast guard] to the original hard snapshot. A supplied identifier must match that parent exactly. The remote window and forecast projection have separate identifiers. For an expiring file the queue checks wall time before and after the advisory call. A malformed guard, mismatched identifier or missing required clock reading leaves the checked first plan in place. The same fallback applies if either reading falls outside the interval. Even a valid placement returned after expiry gives `unavailable` for the comparison.

The comparison uses the same planner and the original selection order with extra forecast dimensions. A failed second call, a partial answer or a change of order leaves the checked first plan in place. The live authority decides current capacity and assignment. The executable records admissions, and dispatch and settlement consume them separately.

The executable fixture reopens the ledger through three separate invocations and observes a changed placement under phase advice, refusal to exceed the quota, and admission after release when the next forecast is unavailable. A separate fixture case creates identical numeric keys in the two registration tables and confirms that startup rejects the incompatible range before opening the grant authority.
:::

:::definition "headless-named-capacity-admission" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, sqlite-named-capacity-ledger") (lean := "Hydra.Controller.DurableQueue.Capacity.Mode.bind, Hydra.Controller.DurableQueue.Capacity.Mode.descriptor, Hydra.Controller.DurableQueue.Capacity.observeNamed")
Use the scheduler configuration field `resourceLimits` in place of `slots`. Each limit has `name` and `maximum` fields. Each registered placement includes its dispatch `descriptor` and an explicit `demand` array with `name` and `units` fields. An omitted configured dimension contributes zero charge. The queue retains the exact descriptor and named demand together under the original operation identity. A worker integration can recover the original work with the binding codec while retaining the exact granted descriptor for its authority checks.

The SQLite ledger pins its accounting mode before admission. A legacy unit ledger can retain its unit mode. Switching modes or altering named limits requires a separate history and an explicit migration of outstanding claims. The named path supports inline and remote planning. The executable fixture stalls two independent scheduler processes in remote planning at the same empty capacity, submits an evaluation and realization on different workers for a common quota, interrupts winner settlement, and checks cold exact recovery and later retry after release.

The configured demands describe ledger charges. A physical bound requires evidence about execution and settlement. The {bpref "headless-named-evaluation-consumer"}[headless evaluator command] uses grants recovered from this ledger. The {bpref "headless-named-realization-consumer"}[realization consumer] uses the same ledger. The {bpref "web-named-queue"}[scheduled gateway] observes their decisions. Proposal withdrawal in the named ledger and writer promotion remain open.
:::

### Paging through registrations and waking the queue

:::definition "remote-planning-windows" (parent := "queue-admission-implementation") (uses := "grpc-snapshot-planner, snapshot-restricted-placements") (lean := "Hydra.Scheduler.Grpc.selectWindow, Hydra.Scheduler.Grpc.planRemoteBefore")
A planning window carries the parent resource vector and complete requests with their offers. The ready work can exceed the configured window limit. Each window counts the exact encoded envelope and request entries before sending. An individual request that exceeds the limit even by itself is reported and remains waiting. The other complete requests can still be considered.

The scan visits generation identifiers in cyclic order and preserves the current snapshot order among the selected requests. The strict successor rule works when the last considered generation is no longer ready. Each window uses its own correlation identity. Relabeling the validated plan to the parent identity preserves the hard capacity check, and the caller checks it again against its original offers.
:::

:::definition "durable-window-cursor" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, remote-planning-windows") (lean := "Hydra.Controller.DurableQueue.WindowCursor, Hydra.Controller.DurableQueue.SQLiteCursor.openScope")
The SQLite ledger stores a considered-generation anchor for each configured set of evaluation scopes. Its binding fixes the registration identities and reservation pool. Reordering the same scopes preserves the cursor. The first validated window reply in a sweep, including an empty plan, advances the cursor. An unavailable or invalid initial reply leaves the anchor in place. Writes compare the exact observed revision so an older concurrent planner cannot overwrite a successor after wrap.

A remote forecast comparison reuses the sweep's window membership and absolute transport deadline. It has a separate correlation identity and the same per-call byte limits. It cannot advance the cursor again. If the extra dimensions exceed the request limit or transport time runs out on the second call, the first plan remains available. Reading the local forecast file can consume the remaining time. The transport deadline does not bound local file I/O or the live observation callbacks.

The cursor records which window was considered. A replacement can resume the scan before it has granted any of that window's work. Available ungranted generations can return in a later wrap. Receipt recovery precedes fresh planning and the grant authority continues to decide assignment and capacity. Progress with unstable eligibility or an unavailable planner needs its own assumptions.
:::

:::definition "bounded-registration-pages" (parent := "queue-admission-implementation") (uses := "durable-window-cursor, validated-placement-candidates, jobset-recovery-no-skip") (lean := "Hydra.Controller.DurableQueue.SQLiteCursor.openRegistrationPages, Hydra.Controller.SQLiteJobsetRunRegistry.byInvocation, Hydra.Controller.SQLiteRealizationRegistration.page, Hydra.Controller.SQLiteRealizationRegistration.byKey, Hydra.Controller.DurableQueue.run, Hydra.Controller.SQLiteJobsetRunRegistry.latestInvocation, Hydra.Controller.SQLiteRealizationRegistration.lastRequest")
With `registrationPageSize` configured, each fresh SQLite sweep takes one source's turn. Every evaluation scope and the realization registry have independent anchors and cuts. At the start of a round an indexed scalar read fixes the last key. The queue takes at most one bounded page and considers only rows through that key. It retains the next source, anchors and cuts under one cursor revision. An older cursor without cuts resumes its remaining suffix through the latest key on upgrade.

The wire planner considers a prefix in key order, including rows explicitly reported as oversized. The next visit resumes at the unsent suffix. Pending proposals use separate point lookups to check their exact original enrollment and scope. The row limit bounds neither payload bytes nor pending recovery.

With append-only sources, a stable scope set and all writers preserving the cuts, successful advances through nonempty prefixes finish each round. An older deferred row therefore gets another turn even during continuous appends. This applies the {bpref "jobset-recovery-no-skip"}[fixed-cut model] to consideration. Granting work still requires suitable capacity, eligibility and progress at the responsible authorities.
:::

:::theorem "paged-first-fit-progress" (parent := "queue-admission-implementation") (uses := "bounded-registration-pages, snapshot-planner-equivalence") (lean := "Hydra.Scheduler.Visits.Page, Hydra.Scheduler.Visits.Page.visits, Hydra.Scheduler.Visits.Step, Hydra.Scheduler.Visits.Page.delay, Hydra.Scheduler.Visits.decrease, Hydra.Scheduler.Visits.bounded, Hydra.Scheduler.Visits.slot, Hydra.Scheduler.Visits.slot_mod, Hydra.Scheduler.Visits.peak, Hydra.Scheduler.Visits.Room, Hydra.Scheduler.Visits.Listed, Hydra.Scheduler.Visits.Selected, Hydra.Scheduler.Visits.selected, Hydra.Scheduler.Visits.Watch, Hydra.Scheduler.Visits.Watch.submitted, Hydra.Scheduler.Visits.Watch.window, Hydra.Scheduler.Visits.within, Hydra.Scheduler.Visits.recurring")
For either evaluation or realization, count successful cursor advances with a fixed rotation of sources. Project onto one source after the target row is registered. Number rows from zero in immutable append order, even when the keys have gaps. Each turn considers a positive prefix of the remaining rows through the fixed cut. At wrap the new cut includes every old row and the target. If the target lies in the current suffix, count the rows before it. Otherwise count the whole suffix plus the rows before the target on the next pass. That many intervening turns of this source suffice before a visit.

Assume a visit with eligible offers includes the exact fresh request in a well-formed planning batch. In each resource dimension, budget the sum of the largest charges of the preceding requests, taking one maximum per request. On every source turn from the start through the bound, require some eligible alternative to fit alongside the held load and that allowance. The alternative can change across turns. Then the reference planner selects an offered alternative of the given request and kind on a visit within the interval. The allowance suffices even if first fit skips predecessors or selects different offers. A cheaper ordering can succeed with less.

On an unbounded sequence of committed advances, the planner makes recurring selections if such intervals recur and the premises continue to hold. A pending proposal moves to a separate retry path. A deployment must justify successful advances, the fixed cuts, stable identities, actual offers and budget windows. The finite bound is in source turns. Exhausted cursor revisions, elapsed time, arbitrary validating planners, conflicting effects at admission and worker service remain outside this guarantee.
:::

:::theorem "missed-page-budget" (parent := "queue-admission-implementation") (uses := "paged-first-fit-progress") (lean := "Hydra.Scheduler.Visits.batch, Hydra.Scheduler.Visits.Checked, Hydra.Scheduler.Visits.misaligned")
Visit two rows in turn. Present the eligible target on each even turn when the only unit is held. On odd turns the unit is free but the other row supplies no work. Both visits and spare capacity recur. First fit always returns an empty selection. The theorem assumes the validator accepts the empty plan on the two example snapshots. Executable checks cover that premise for both work classes.
:::

:::definition "registration-wake" (parent := "queue-admission-implementation") (uses := "bounded-registration-pages") (lean := "Hydra.Controller.SweepWake.Gate, Hydra.Controller.SweepWake.disabled, Hydra.Controller.SweepWake.watch, Hydra.Controller.SweepWake.file, Hydra.Controller.DurableQueue.Config.wakeOnRegistrationChange, Hydra.Controller.DurableQueue.run")
A continuous reconciler can opt into `wakeOnRegistrationChange` on a local filesystem with bounded metadata reads. It compares the registration file's modification time before reading inventory and at the next wait. A change can skip one sleep. Multiple changes yield at most one hint. A coarse timestamp or a change during sleep may give no hint. An unrelated writer can cause an extra scan. The default, a single pass and equal registration and ledger path strings disable sampling.

The next pass still recovers unsettled proposals and checks fresh work through the usual ledger and cursor. No hint conveys a request or authority. Further scans rely on completion of each pass, metadata reads and timed waits, even without any hints. The worker driver polls separately.
:::

:::theorem "registration-wake-bound" (parent := "queue-admission-implementation") (uses := "registration-wake") (lean := "Hydra.Controller.SweepWake.skip, Hydra.Controller.SweepWake.unavailable, Hydra.Controller.SweepWake.pause, Hydra.Controller.SweepWake.pause_exact, Hydra.Controller.SweepWake.skipped, Hydra.Controller.SweepWake.bounded")
Given a pair of samples and the prior decision, the wait action returns exactly the policy flag. If either sample is missing, it keeps the delay. A skipped delay leaves the input world unchanged. Otherwise the output world is the one returned by the supplied delay. For every finite sample sequence, carrying this flag between decisions preserves at least half the delays rounded down, even on continual changes.

This bound applies to the policy within one serial run. It gives no bound on elapsed time or time to a grant. The proof assumes the queue samples and carries the flag as specified.
:::

:::definition "remote-queue-placement" (parent := "queue-admission-implementation") (uses := "durable-window-cursor, validated-placement-candidates") (lean := "Hydra.Controller.DurableQueue.RemotePlanner, Hydra.Controller.DurableQueue.PlannerSweep, Hydra.Scheduler.Grpc.planRemoteBefore")
The same durable queue can ask a configured placement service for a plan over native gRPC. The selected peer implements the protobuf snapshot protocol for evaluation and realization. Each planning exchange owns its connection. All exchanges in a sweep share one monotonic deadline for the dial, handshake, and RPC. After a policy defers an exact selected operation, a retry uses the remaining eligible offers for that window with freshly observed holds. To accept a plan, the owned client requires exactly one HTTP status 200 and one `content-type` in the initial headers, one framed message, and exactly one successful gRPC status in trailers. It compares the media type before the first semicolon with `application/grpc` or `application/grpc+proto`.

Before submission, the queue checks the complete plan for the current snapshot and restores the exact offered grant calls. The current ledger adjudicates every new grant. A rejected or unavailable initial reply leaves the new offers ungranted for that batch. A failure of the optional forecast comparison leaves the first validated plan available. Already prepared operations continue through the queue's independent recovery path. A valid empty plan supplies no candidate.
:::

### Dispatching a named realization

:::definition "headless-named-realization-consumer" (parent := "queue-admission-implementation") (uses := "headless-named-capacity-admission, worker-ledger-continuity, controller-worker-dispatch, durable-worker-launch-permission") (lean := "Hydra.Controller.NamedRealizationConsumer.runFile, Hydra.Controller.NamedRealizationConsumer.attach, Hydra.Controller.NamedRealizationConsumer.Ledger.verify, Hydra.Controller.NamedRealizationConsumer.advance, Hydra.Controller.WorkerDispatch.ScopedTransport.viaGrpc, Hydra.Completion.ResourceReservedSQLite.openPinnedStore, Hydra.Controller.DurableQueue.SQLiteCursor.openRealizationSweep, Hydra.Completion.ResourceReservedSQLite.heldPage, Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret, Hydra.Controller.WorkerDispatch.Client.advance, Hydra.Controller.WorkerDispatch.Client.retire, Hydra.Agent.Recovery.prepareNamedSQLite, Hydra.Agent.Recovery.openNamedSQLite, Hydra.Agent.ReservationScope.openNamedSQLite, Hydra.Agent.ReservationScope.readNamedSQLite, Hydra.Completion.ResourceReservedSQLite.exactCharges, Hydra.Agent.ExecutionAuthority.openNix")
`hydra-scheduler execute-realizations` visits bounded pages of held realizations with a cursor for the configured claimants. It recovers the original grant and assignment, contacts the current dispatch's worker and compares the returned derivation, output name and any already known path before proposing success. An unconfirmed worker command can leave the same held assignment for a later pass. The diagnostic alone cannot determine whether the worker consumed its permission. A stale grant goes through retirement. The journal can fence an unused permission. A consumed permission can outlive its caller.

A fresh named ledger provisions a launch journal and reservation identity before admission. First activation of the journal requires an empty held inventory. The consumer reads the named lineage and active scope together before opening the reservation store and launch journal. It requires both handles to identify that history and pins the held page and sweep cursor to it. Before each command the SQLite consumer checks the pinned history and activation together in one transaction, then sends the original scope. Writing an unused retirement marker locally requires that scope in the same transaction. The worker checks its reservation history, scope and claimant. A direct worker can delegate reservation and launch operations to a separate authority. The SQLite claim transaction checks the original charges in either placement. Deciding the outcome and releasing capacity require separate evidence. Direct named workers can opt into `trustDirectSuccess` when a successful return covers all physical work. Losing the worker after a claim can leave the charge outstanding.

Held scans wrap on exhaustion. Continuous growth can delay a revisit. The {bpref "bounded-registration-pages"}[fixed registration cuts] apply to fresh admission only. This consumer supplies no publication guarantee.
:::

:::theorem "named-queue-pin-observation" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer") (lean := "Hydra.Controller.DurableQueue.Pins.decode, Hydra.Controller.DurableQueue.Pins.decode_ok")
When the decoder accepts, both registration role identities are valid and distinct and match the ledger binding in order. The returned named identity preserves the valid history and scope from one observation row. If the registration source supplied a pin, it must match the scope. For example, when history and scope differ, substituting history for that pin fails.
:::

`hydra-scheduler named-pins QUEUE_JSON` checks the initialized named pool and its configured limits, reading the binding and both identities in one ledger transaction. It reads the registration source separately. This relies on trusted SQLite schemas and stable file bindings. Replacing the databases between reads can combine a registration source and a ledger that never coexisted. Copying a database preserves its pins and does not fence another writer. Operators must confirm the authoritative files before enrollment.

:::theorem "named-route-verification" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, worker-route-validation") (lean := "Hydra.Agent.ReservationScope.observePinnedSQLite, Hydra.Controller.NamedRealizationConsumer.verifySQLite, Hydra.Controller.NamedRealizationConsumer.Answers, Hydra.Controller.NamedRealizationConsumer.same_snapshot")
Compare the SQLite command check with the generic consumer's separate checks of both handles and the route. Fix one snapshot of the named ledger. Suppose each handle check succeeds exactly when the same binary identity check passes. Require the pinned query to return a row exactly when that check passes and the original route query returns that row. With these assumptions at every initial IO state, the two procedures agree on success. Both reject a row the named decoder cannot parse.

This compares acceptance only. It gives no common snapshot for separate opens of a mutable path and no guarantee that the route remains current until the worker receives the command.
:::

#### Who authorizes a direct worker?

:::theorem "named-worker-claim-source" (parent := "queue-admission-implementation") (uses := "named-authority-port") (lean := "Hydra.Agent.WorkerInstance, Hydra.Agent.WorkerInstance.parse, Hydra.Agent.NamedAuthority.ClaimSource, Hydra.Agent.NamedAuthority.ClaimSource.command, Hydra.Agent.NamedAuthority.UsesJournal, Hydra.Agent.NamedAuthority.UsesJournal.withLaunchCheck, Hydra.Agent.NamedAuthority.openWorker_uses_journal, Hydra.Agent.NamedAuthority.openNix_uses_journal")
Opening a direct worker, including the Nix worker, installs the launch journal for the supplied route, call and claim source. The worker has no managed claim path. Installing a local launch check preserves this journal. The ordinary source requests a claim for the dispatch. The bound source requests a claim for that same dispatch and its configured worker instance.
:::

If the constructor dropped the instance and selected the ordinary journal instead, the completion guard would still refer to the original dispatch. Checking that guard alone would miss the substitution. The worker adapter and wire protocol encode the instance as one to 128 case-sensitive ASCII bytes, allowing letters, digits, dots, underscores and hyphens. The deployment must supply the worker’s own identity and protect calls to the authority. A public identifier alone cannot authenticate a worker.

:::definition "named-direct-authority" (parent := "queue-admission-implementation") (uses := "sqlite-named-capacity-ledger, worker-ledger-continuity, named-route-verification, named-authority-port, named-authority-served-claim, named-authority-lost-claim, named-authority-receipt") (lean := "Hydra.Agent.Recovery.DirectJournal, Hydra.Agent.Recovery.DirectJournal.scope, Hydra.Agent.Recovery.DirectJournal.journal, Hydra.Agent.Recovery.openDirectNamedSQLite, Hydra.Agent.NamedAuthority.Route.observe, Hydra.Agent.NamedAuthority.serve, Hydra.Agent.NamedAuthority.Route.journal, Hydra.Agent.ExecutionAuthority.openDirectWorker, Hydra.Agent.NamedAuthority.openWorker, Hydra.Agent.NamedAuthority.openNix")
A direct worker can use the named reservation and launch authority on another host without opening its SQLite file. Its authority checks the retained history, scope and claimant, then uses the original dispatch for permission, launch, retirement, completion and settlement. The restricted journal exposes no managed execution methods. The permission read, claim and retirement queries check the exact grant and active scope and exclude a managed execution record for that assignment. A direct retirement racing a managed claim needs this check inside the retirement transaction. An earlier permission read can become stale before the write.

For completion the service requires an exact launch record in state `claimed` or `retired-claimed`. Release also accepts `retired-unused`. These checks let the service pass narrower coordinates to the ledger. They depend on immutable records in one protected history.

Only a {bpref "named-authority-lost-claim"}[fresh claim response] authorizes launch. A lost response can strand the charge. A failed release call leaves settlement uncertain. The deployment must protect the route and caller, assign direct work to this claimant and justify whole-attempt quiescence. Managed recovery still requires its own execution boundary.
:::

:::theorem "named-direct-completion" (parent := "queue-admission-implementation") (uses := "named-direct-authority, worker-guarded-completion") (lean := "Hydra.Agent.ExecutionAuthority.Worker.UsesExecutionAt, Hydra.Agent.ExecutionAuthority.Worker.UsesExecutionAt.withLaunchCheck, Hydra.Agent.NamedAuthority.Route.execution, Hydra.Agent.NamedAuthority.openWorker_uses_execution, Hydra.Agent.NamedAuthority.openNix_uses_execution, Hydra.Agent.NamedAuthority.complete_resolve")
Opening the direct worker installs a guard for each dispatch. Adding a launch check preserves that guard. A completed proposal with a returned guard receipt called the typed authority with the original operation, descriptor, key, claimant, assignment and decision and received that receipt. An IO error gives no such conclusion. The transport and ledger must still establish the call's attribution and effect.
:::

:::theorem "worker-sqlite-advance-projection" (parent := "queue-admission-implementation") (uses := "named-route-verification, worker-advance-projection") (lean := "Hydra.Controller.WorkerDispatch.Projected.pinnedRead, Hydra.Controller.WorkerDispatch.Projected.SQLiteClient, Hydra.Controller.WorkerDispatch.Projected.sqlite_client, Hydra.Controller.WorkerDispatch.Projected.sqlite_observed_scope, Hydra.Controller.WorkerDispatch.Projected.sqlite_advance_projection")
Suppose the reservation store and launch journal use the same SQLite path and pin, including the verification actions. For every command that returns a reply through this client, the pinned read starts in the command's initial IO state. It returns the expected ledger history and valid active scope together. The transport call starts in the read's final IO state with that command and scope.

For an advance returning a snapshot, this read supplies the route observation for the {bpref "worker-advance-projection"}[single projected Observe exchange]. The caller must still pair the send with a matching worker invocation. The local check alone cannot establish which worker replied.
:::

For protection after realization, follow the {ref "named-result-handoff"}[named result handoff].

## Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

### Checking a launch before claiming it

:::definition "exact-worker-launch-descriptor" (parent := "worker-control-implementation") (uses := "unit-reserved-completion-store") (lean := "Hydra.Agent.LaunchDescriptor.Expected, Hydra.Agent.LaunchDescriptor.encode, Hydra.Agent.LaunchDescriptor.decode, Hydra.Agent.LaunchDescriptor.resolve")
A versioned descriptor retains the profile alias, derivation path, named output and any specified store selectors, store directory and expected output path. The worker compares that selection with its configured profile before binding or claiming the grant. Ordinary and managed workers use the same lookup. The decoder keeps untagged aliases for legacy clients and refuses malformed tags and unsupported versions.
:::

:::theorem "exact-worker-launch-selection" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor") (lean := "Hydra.Agent.LaunchDescriptor.resolve_exact")
Given a decoded exact descriptor, a successful resolution returns the configured work at its alias. The derivation, named output, and every specified store selector, store directory, and output path agree with the retained selection.
:::

:::theorem "native-evidenced-result" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor, nix-realization-observations, reserved-evidence-store, sqlite-reserved-evidence") (lean := "Hydra.Agent.NativeResult.capture, Hydra.Agent.NativeResult.read, Hydra.Agent.NativeResult.Receipt.known_output, Hydra.Agent.Grpc.registerEvidenced")
A native worker accepts completion for the checked result of its held launch. It checks the echoed derivation, name, and learned path against its realization result before verifying that path's NAR and closure at the target store. The receipt includes the exact grant, target store, path, NAR hash, and size. The adapter relies on a coherent observation of the provisioned store. Lean establishes agreement with the derivation, output name, and any previously known path in the exact descriptor.

The guarded ledger records the first accepted receipt with success. Replaying completion for the same grant and unchanged result reads that committed receipt. A changed result conflicts. A receipt from a different grant fails the binding check. Reading the receipt establishes the historical artifact observation. The observing party needs independent evidence for retention at a destination.
:::

:::theorem "provisioned-worker-launch-scope" (parent := "worker-control-implementation") (uses := "exact-worker-launch-descriptor, iets-derivation-correspondence") (lean := "Hydra.Agent.LaunchScope.resolve_exact, Hydra.Agent.LaunchScope.Launch.same_work, Hydra.Agent.LaunchScope.Launch.prepare")
A worker scope can check a newly discovered derivation using fixed origin and target selectors, a store directory, and eligible systems. The retained descriptor must name the entire route and the exact derivation and output. If two scope configurations accept the same descriptor, they select the same store addresses and work. The preflight checks the required system from the provisioned origin's exact derivation document. The existing held grant still governs launch authority. An unknown output path stays unknown at admission. Recovering its path after logical success needs retained result evidence.
:::

:::definition "fresh-scoped-worker-start" (parent := "worker-control-implementation") (uses := "provisioned-worker-launch-scope, durable-worker-launch-permission, nix-verified-derivation-replica, nix-advertised-staging-closure") (lean := "Hydra.Agent.ExecutionAuthority.Worker.withLaunchCheck, Hydra.Agent.ExecutionAuthority.Worker.start, Hydra.Store.DerivationReplica.observeAndStage, Hydra.Agent.LaunchScope.Preparation.LaunchCache, Hydra.Agent.LaunchScope.Preparation.scopeFor, Hydra.Agent.LaunchScope.Preparation.endpoints, Hydra.Agent.LaunchScope.Preparation.prepareLaunch, Hydra.Agent.LaunchScope.Preparation.preflight, Hydra.Agent.LaunchScope.Preparation.checkLaunches")
The status-only worker can provision launch scopes alongside fixed profiles. Evidenced results require scopes without fixed profiles. A fresh dispatch using a scope needs a positive origin check before the worker consumes its launch permission. The check runs outside the local lock. A successful check followed by supersession still cannot acquire the older dispatch's durable claim. Existing starts and observations continue through the retained handle. The scope uses the existing version 1 launch descriptor and requires explicit route fields.

A managed dynamic scope requires `local` for both stores and `/nix/store` for the store directory. With `derivationCache`, each launch check verifies the reported derivation and its closure once at the operator-selected cache. That observation supplies the source evidence for this transfer. After Nix copies or reuses registered paths, the worker verifies the local contents and compares their full metadata with the observed closure. The managed worker may download archives for verification even with every path present. Nix enforces configured trust. The deployment must establish agreement with the evaluator’s original closure and keep the inputs available through use. Concurrent checks may repeat staging while the guarded claim still controls execution.

Direct named workers can use the {bpref "advertised-derivation-staging"}[advertised closure] instead. Their launch scope identifies one receiving store as both origin and target. The worker checks the prepared local derivation, chosen output and system. This observation can succeed without all source archives still present. The launch action needs no further explicit copy from that cache. A pending handle and a current assignment do not guarantee a later claim. Staging may still repeat or populate a store whose worker loses permission.
:::

:::theorem "worker-prelaunch-check" (parent := "worker-control-implementation") (uses := "worker-cache-start, fresh-scoped-worker-start") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Probed, Hydra.Agent.ExecutionAuthority.Worker.Rechecked, Hydra.Agent.ExecutionAuthority.Worker.Handoff.checked, Hydra.Agent.ExecutionAuthority.Worker.Probed.failed")
With a launch check installed, each handoff requires two observations of the exact handle in the pending phase. Between them the execution authority reported the dispatch current and the configured check returned true. The second read is under the lock at the claim boundary. If the callback instead raises an error after the first read and current observation, Start propagates that error before this invocation reaches its claim.
:::

The check runs outside the lock. Two Starts can both reach the check while the entry remains pending. If one then claims and posts the action, the other can return `existing` despite having run the check. Staging can also precede an instance refusal or repeat after a lost claim response.

:::definition "worker-ledger-continuity" (parent := "worker-control-implementation") (uses := "worker-route-validation, unit-reserved-completion-store") (lean := "Hydra.Completion.LedgerLineage, Hydra.Completion.SQLiteHistory.pin, Hydra.Completion.SQLiteHistory.queryPinned, Hydra.Agent.ExecutionAuthority.openWorker, Hydra.Agent.ExecutionAuthority.Worker.ledgerIdentity, Hydra.Agent.ReservationScope.prepareSQLite, Hydra.Agent.ReservationScope.observeSQLite, Hydra.Agent.ReservationScope.permitsWorker_iff")
Which reservation history owns a worker's cached execution? The SQLite adapter pins a ledger family and its persistent identity. The status-only, evidenced and named capacity pools use distinct namespaces. The worker checks that its reservation and launch handles agree at opening. A missing identity in an existing lineage table prevents opening.

For each scoped command the SQLite worker reads lineage and route activation together. The guard requires the observed lineage to match the cache. An active route also requires the submitted token and claimant to match. Before activation the scalar route accepts only an empty token and skips the claimant comparison. Activation can change how a caller reaches the same history.

The ledger can change between that read and the effect. The SQLite adapters check the pinned identity inside the transaction that reads or changes the reservation or launch record. A copied database can retain the same identity. The deployment must preserve one writable history, fence former writers and establish which worker answered. Adapters without a pinned identity must supply their own continuity argument.
:::

### Binding a dispatch and starting work

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-port, worker-control-session, worker-ledger-continuity, unit-reserved-completion-store, nix-derivation-handoff, exact-worker-launch-descriptor") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.ExecutionAuthority.Worker.start, Hydra.Agent.ExecutionAuthority.Worker.confirmQuiescence, Hydra.Agent.ExecutionAuthority.Worker.settle, Hydra.Agent.Grpc.register, Hydra.Agent.Grpc.callVia, Hydra.Agent.Grpc.callOn, Hydra.Controller.WorkerDispatch.Client.viaGrpc")
The native `Control` service binds a dispatch in the receiving worker's local cache. A successful fresh Start rechecks the held dispatch and records one local action. While that action remains active in the same cache, an exact Start retry observes it. Another worker can bind the same dispatch in a separate cache. A shared {bpref "durable-worker-launch-permission"}[launch journal] can prevent a second start even when that cache still reports pending.

The client requires successful gRPC trailers and checks the echoed dispatch, command and route scope. Completion uses the generated canonical request encoding. Every completion status echoes the submitted output evidence, and the client compares the entire encoded response against the expected reply. An omitted or changed echo leaves completion unconfirmed. The worker supplies observations for one named output and proposes guarded completion when the submitted evidence matches its recorded result.

The client adapter interprets the configured worker's explicit preliminary refusal statuses as launch or scope refusals. Other failed or unusable replies supply no command observation. The refusal interpretation requires a route to the configured worker authority.

A quiescence command consults the worker's execution verifier. Its caller supplies the handle. The default packaged Nix worker's verifier declines to attest after launch, so a returned result leaves the launched hold charged. The worker can revoke and settle a permission that never started. This process-local authority requires additional {bpref "worker-execution-refinement"}[correspondence] for worker restart and effects outside the local action.
:::

:::definition "controller-worker-dispatch" (parent := "worker-control-implementation") (uses := "worker-control-port, read-only-grant-receipt") (lean := "Hydra.Controller.WorkerDispatch.current, Hydra.Controller.WorkerDispatch.recover, Hydra.Controller.WorkerDispatch.Client.advance, Hydra.Controller.WorkerDispatch.Client.retire")
A controller can observe a current grant or recover the exact handle from the authoritative receipt for its retained original proposal. That historical lookup remains available after logical completion or supersession. An advance binds the recovered identity, starts a pending binding, and proposes success only for a local report accepted by caller policy. A missing usable observation leaves the interrupted command uncertain. The controller can obtain a new route to the same authority and advance that exact grant again.

Explicit retirement reattaches the same grant, revokes it, and asks the worker boundary about quiescence. Only an observed quiescent or settled phase permits sending settlement. The controller uses the worker's settlement operation, and the worker checks the same hold at the effect. The deployment supplies the worker endpoint for the ledger and the protecting execution scope.
:::

:::theorem "worker-advance-observation" (parent := "worker-control-implementation") (uses := "controller-worker-dispatch, worker-dispatch-observation, worker-control-session") (lean := "Hydra.Controller.WorkerDispatch.Sent, Hydra.Controller.WorkerDispatch.BeforeObservation, Hydra.Controller.WorkerDispatch.Proposal, Hydra.Controller.WorkerDispatch.advance_observed")
Suppose `Client.advance` returns an observation containing a snapshot. Its direct calls use the grant's exact handle. A successful bind precedes the first observation. If that snapshot is pending, the controller calls Start and observes again, even if Start declines. Otherwise the first snapshot is final for this advance.

Only a local success in the final snapshot goes to the policy. If the policy accepts, the controller sends that evidence for completion and returns the completion reply. The proof follows the IO state through these calls. The adapter and policy can perform other effects.
:::

For example, an adapter can acknowledge Bind and answer Observe with the phase `held`. The controller can return that snapshot. No two-step Bind and Observe trace in the {bpref "worker-control-session"}[local session] ends in that phase.

:::theorem "worker-cache-observation" (parent := "worker-control-implementation") (uses := "grpc-worker-control") (lean := "Hydra.Agent.ExecutionAuthority.Worker.observe, Hydra.Agent.ExecutionAuthority.Worker.CacheRead, Hydra.Agent.ExecutionAuthority.Worker.observe_cache, Hydra.Agent.Grpc.Interpreted, Hydra.Agent.Grpc.interpreted_observation")
A snapshot returned by the native Observe interpreter corresponds to a worker observation for that handle with the same phase and IO boundaries. The interpreter preserves an absent local result, reduces a local failure to a failure indication and requires selected evidence from a successful bundle.

When the worker returns an observation, its verification call succeeded and its locked cache read contained the exact handle paired with the returned phase. Managed recovery can supply a result after this read. The phase describes the cache at the read and can already have changed by the time the controller receives a reply.
:::

:::theorem "worker-grpc-observation" (parent := "worker-control-implementation") (uses := "worker-advance-projection, worker-cache-observation") (lean := "Hydra.Controller.WorkerDispatch.GrpcObservation.via_observation, Hydra.Controller.WorkerDispatch.GrpcObservation.matched_interpreter, Hydra.Controller.WorkerDispatch.GrpcObservation.paired")
When the scoped gRPC client returns a snapshot for Observe, the underlying unary adapter returns that snapshot for the same handle and scope with the same IO boundaries. Suppose each such call is linked to a server invocation that passes the activated route check and interprets Observe with that snapshot. The link then supplies the matching worker observation required for the projected step. Identical replies alone cannot identify the server invocation.
:::

:::theorem "worker-cache-start" (parent := "worker-control-implementation") (uses := "grpc-worker-control, durable-worker-launch-permission") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Journaled, Hydra.Agent.ExecutionAuthority.Worker.opened, Hydra.Agent.ExecutionAuthority.Worker.openedManaged, Hydra.Agent.ExecutionAuthority.Worker.Attachment, Hydra.Agent.ExecutionAuthority.Worker.bind_attachment, Hydra.Agent.ExecutionAuthority.Worker.Missing, Hydra.Agent.ExecutionAuthority.Worker.start_read, Hydra.Agent.ExecutionAuthority.Worker.StartRead, Hydra.Agent.ExecutionAuthority.Worker.Handoff.pending, Hydra.Agent.ExecutionAuthority.Worker.Acquired, Hydra.Agent.ExecutionAuthority.Worker.Handoff, Hydra.Agent.ExecutionAuthority.Worker.start_handoff, Hydra.Agent.ExecutionAuthority.Worker.start_pending")
A successful Bind finds the exact handle in this cache or inserts an entry in the pending, active or quiescent phase. A replacement can recover an existing managed claim directly into the active phase. Bind alone gives no evidence of a fresh launch. Start reads the cache again and reports unavailability if the handle is missing.

Suppose a worker with a launch journal returns `started`. Verification and the fresh launch check succeeded. Under its cache lock the worker found the exact handle pending and acquired a claim for that dispatch. A managed claim also named the execution occurrence chosen by the boundary. The worker submitted the action to Lean's task runtime, recorded the task and active phase at the same entry, then released the lock.
:::

The reply can be lost after the worker returns. A queued task can still be waiting to run. To rule out duplicate launches the journal must enforce exclusion across every worker that can claim this dispatch.

### From an observed result to a completion decision

:::theorem "worker-result-origin" (parent := "worker-control-implementation") (uses := "worker-cache-start, worker-cache-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Carries, Hydra.Agent.ExecutionAuthority.Worker.AtSample, Hydra.Agent.ExecutionAuthority.Worker.submitted, Hydra.Agent.ExecutionAuthority.Worker.Sampled, Hydra.Agent.ExecutionAuthority.Worker.Recovered, Hydra.Agent.ExecutionAuthority.Worker.Recovered.calls, Hydra.Agent.ExecutionAuthority.Worker.Origin, Hydra.Agent.ExecutionAuthority.Worker.start_origin")
Suppose a worker with a launch journal returns `started` and observes a successful result for the same handle. Assume the first exact cache match at observation carries the action recorded by Start. Its position can change. If the phase was also preserved, the observed phase is active.

Either the submitted task yielded that result at the sample, or managed recovery supplied it after the sample showed an unfinished or failed task. In the latter case the journal read and recovery callback match the execution identity used for the managed claim.
:::

Lean compares tasks by their results. The runtime must preserve the actual task and sample its readiness faithfully. Neither source of a result establishes quiescence.

:::theorem "worker-guarded-completion" (parent := "worker-control-implementation") (uses := "worker-cache-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.complete, Hydra.Agent.ExecutionAuthority.Worker.UsesExecution, Hydra.Agent.ExecutionAuthority.Worker.ordinary_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.managed_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.Guard, Hydra.Agent.ExecutionAuthority.Worker.Guard.call, Hydra.Agent.ExecutionAuthority.Worker.complete_proposed")
The ordinary and managed constructors that take a ledger install its execution authority for every handle. Suppose the worker's completion proposal returns a receipt from its installed authority. The worker observed a local reply for the exact handle, its classifier chose the proposed decision for that reply, and the authority returned that receipt for the decision, request key, claimant and assignment. The phase came from the worker's locked cache read and can change before the decision.
:::

A classifier can choose a decision for a local error. The authority can also refuse a proposal, for example after another assignment superseded this one. A returned receipt alone establishes neither successful execution nor settlement of the hold.

:::theorem "worker-native-completion" (parent := "worker-control-implementation") (uses := "worker-guarded-completion, native-evidenced-result") (lean := "Hydra.Agent.Grpc.Completion.read_encode, Hydra.Agent.Grpc.Completion.capture_echo, Hydra.Agent.Grpc.Completion.Fresh, Hydra.Agent.Grpc.Completion.Source, Hydra.Agent.Grpc.Completion.fresh_proposal, Hydra.Agent.Grpc.InterpretedCompletion, Hydra.Agent.Grpc.interpreted_completion")
Suppose the native interpreter using the evidenced completion callback returns `committed` or `alreadyCommitted`. In either case the receipt for the exact handle matches the submitted evidence.

A read of an existing success must supply the exact encoded receipt and yields `alreadyCommitted`. Otherwise the worker observed a successful bundle, captured a matching receipt and proposed its encoding through the guard. This second path can also return `alreadyCommitted`, for example if a concurrent proposal won.
:::

:::theorem "worker-completion-history" (parent := "worker-control-implementation") (uses := "worker-native-completion") (lean := "Hydra.Agent.ExecutionAuthority.CompletionHistory.Step, Hydra.Agent.ExecutionAuthority.CompletionHistory.retained, Hydra.Agent.ExecutionAuthority.CompletionHistory.positive_read, Hydra.Agent.ExecutionAuthority.CompletionHistory.unchecked_writer, Hydra.Agent.Grpc.Completion.Aligned, Hydra.Agent.Grpc.Completion.Source.agrees_with_commit")
In the evidenced decision model, reservation, grant and resolution preserve an existing success and its exact bytes. Suppose the interpreter's read or guard and a successful commit for that key extend to a common state through these transitions. The receipt explaining a positive interpreter reply then encodes exactly the committed bytes.

Identifying the writer needs more. Assignment one can supersede assignment zero for the same claimant and commit arbitrary bytes, even a receipt naming the older assignment. The older assignment's proposal then returns stale.
:::

Every writer must bind its evidence to its own grant to justify that attribution. Replaying a historical receipt can succeed after the store has collected the output.

### Retiring an assignment and checking controller calls

:::theorem "worker-retirement-observation" (parent := "worker-control-implementation") (uses := "worker-pending-retirement, managed-worker-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.DeferredRevoke, Hydra.Agent.ExecutionAuthority.Worker.revoke_pending, Hydra.Agent.ExecutionAuthority.Worker.PendingConfirmation, Hydra.Agent.ExecutionAuthority.Worker.QuietRead, Hydra.Agent.ExecutionAuthority.Worker.RetirementRoute, Hydra.Agent.ExecutionAuthority.Worker.confirm_pending_quiescent")
When Revoke returns pending, the managed worker found the exact cache entry pending and its launch journal reported a claimed dispatch. That report alone supplies no quiescence evidence.

If ConfirmQuiescence observes pending and returns quiescent, the managed permission names the execution identity configured for the handle. Either the journal already contained a quiescence record or retirement reported a claim, the boundary supplied evidence for that identity and the journal accepted it.
:::

The journal and execution boundary must preserve the same occurrence. Even a stored record needs an interpretation covering the whole execution before the worker can safely release its hold.

:::theorem "worker-advance-commit" (parent := "worker-control-implementation") (uses := "worker-advance-observation, worker-result-origin, worker-native-completion, worker-control-exchange") (lean := "Hydra.Agent.Grpc.InterpretedCommand, Hydra.Agent.Grpc.InterpretedCommand.bind, Hydra.Agent.Grpc.InterpretedCommand.start, Hydra.Agent.Grpc.InterpretedCommand.observation, Hydra.Controller.WorkerDispatch.GrpcHistory.Accepted, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_accepted, Hydra.Controller.WorkerDispatch.GrpcHistory.Calls, Hydra.Controller.WorkerDispatch.GrpcHistory.Served, Hydra.Controller.WorkerDispatch.GrpcHistory.Continuous, Hydra.Controller.WorkerDispatch.GrpcHistory.Committed, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_committed, Hydra.Controller.WorkerDispatch.GrpcHistory.advance_projection")
Suppose one controller advance returns a snapshot, `started` and `committed`. Its five calls for the same handle bind, observe pending, start, observe a result and request completion. The controller's policy accepted the evidence from the second observation and the controller submitted that evidence.

Match those replies to the native interpreter of one worker with a launch journal. Assume the cache preserves the launched action and phase through both the result observation and the separate observation inside completion. Both observations then show an active phase and successful results with the same selected evidence. Their full bundles may differ. Completion captures the receipt from its own observation and the guard returns `committed` for its encoded bytes.

With the worker's ledger identity pinned, the projected phase exchange starts at the first pending observation and covers Observe, Start, Observe and Complete. Bind remains outside this projection because its initial phase is unknown. The last active phase comes from the sample inside completion. There is no post-commit cache read.
:::

The interpreter calls have separate IO boundaries. Matching them alone establishes neither their order at the worker nor a persistent decision. The completion read and guard still need a common ledger history.

:::theorem "controller-worker-trace-refinement" (parent := "worker-control-implementation") (uses := "worker-grpc-observation, worker-advance-commit, worker-cache-traces, worker-shared-start, worker-retirement-observation, worker-completion-history, worker-ledger-continuity, worker-scoped-trace, worker-control-exchange, managed-worker-recovery-traces, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Interpret native worker commands and replies, including committed commands with lost replies, as a trace at the same bound dispatch and execution occurrence. Relate reattachment to the retained scope across controller replacement. Justify phase continuity within each cache and align every accepted effect with its destination. Relate the separate histories through one launch journal. Show that positive quiescence observations cover physical work at settlement and that accepted logical reports do not advance that physical phase. Passing the observed cut fixtures leaves the general trace argument and endpoint selection open.
:::

:::proof "controller-worker-trace-refinement" (uses := "managed-nix-result-recovery")
The {bpref "worker-dispatch-observation"}[grant lookup] establishes which handle the store returned. Connect the {bpref "worker-advance-observation"}[controller's calls] to the serving worker's {bpref "worker-cache-observation"}[cache reads]. Track each cache separately. Even with the same ledger and dispatch, a worker with a pending entry can answer after another worker has started. Account for each cache's initial phase and the commands that intervene between its observations. Account for a missing reply by considering whether the operation took effect before retry. A dispatch lookup alone cannot determine which case occurred.

For the managed local Nix adapter, relate the retained transcript to a result of the original execution occurrence. Interpret its recovered output as a historical report at the exact binding and relate settlement to separately confirmed quiescence. Other executors need a {bpref "remote-execution-boundary"}[boundary covering their own work].
:::

### Recovering a launch after worker replacement

:::definition "durable-worker-launch-permission" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-replacement-settlement") (lean := "Hydra.Agent.Recovery.openSQLite, Hydra.Agent.Recovery.openEvidenceSQLite")
An optional SQLite launch journal commits a single-use permission for the exact held assignment before the worker calls Nix. A replacement refuses to start a consumed permit and preserves its capacity charge. Retiring an unused permission writes a durable marker that prevents later launch and can be recovered for settlement. All launchers for the pool must share the journal and preserve exact profile bindings. Consuming a permit leaves open whether the external process started. Reclaiming that hold after worker loss requires a covered whole-attempt quiescence observation.

The status-only pool and the pool that retains completion evidence have separate launch journals. Each journal refers to the grants and holds of its own pool. A deployment provisions a matching execution boundary scope for each pool.
:::

:::definition "managed-worker-recovery" (parent := "worker-control-implementation") (uses := "durable-worker-launch-permission, worker-replacement-settlement") (lean := "Hydra.Agent.ExecutionAuthority.ManagedExecution, Hydra.Agent.ExecutionAuthority.openManagedWorker, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.ExecutionBoundary.Boundary.pinLedger, Hydra.Agent.ExecutionBoundary.Boundary.requireLedger, Hydra.Agent.ExecutionBoundary.Boundary.managed, Hydra.Agent.ExecutionBoundary.Boundary.retire")
A managed worker atomically binds the consumed permission to an immutable execution occurrence. Its replacement can recover the exact handle, including after its logical decision or supersession. Start remains refused. Evidence from the trusted execution boundary must cover the entire occurrence and exclude later starts. The worker retains this evidence before allowing release of the exact hold. Reopening the journal replays confirmation or settlement without asking the executor to start again.

The managed worker pins its file-backed boundary to the scope and ledger origin in `ledger.json` before accepting work. It refuses to adopt preexisting decision or quiescence files without that binding. It also records the absence of a pinned lineage for externally coordinated adapters. Such a record cannot distinguish two PostgreSQL writers. The deployment must preserve their logical authority across promotion.

The file-backed boundary arbitrates launch and prevention in a protected local namespace. It records completion after the trusted executor has joined the entire action. An executor lost after admission can leave the hold charged indefinitely. Persistence across host or storage failure and a whole-attempt boundary for the packaged Nix worker's daemon or remote builds remain {bpref "worker-execution-refinement"}[correspondence obligations].
:::

:::definition "supervised-executor-settlement" (parent := "worker-control-implementation") (uses := "managed-worker-recovery") (lean := "Hydra.Agent.SupervisedExecution.Binding, Hydra.Agent.SupervisedExecution.Executor, Hydra.Agent.SupervisedExecution.Executor.managed, Hydra.Agent.SupervisedExecution.check")
An independent executor receives the retained boundary, occurrence, and complete grant. Closing admits no further start for that binding and returns a stable fence reference. The observation of joined work cites the same binding and fence, including work the executor delegated. The adapter validates both replies before the worker retains a quiescence receipt. An unavailable manager, missing observation, or mismatched receipt leaves the hold charged. Result observation and completion use separate operations.
:::

:::theorem "supervised-executor-checked-evidence" (parent := "worker-control-implementation") (uses := "supervised-executor-settlement, routed-worker-quiescence") (lean := "Hydra.Agent.SupervisedExecution.check_exact, Hydra.Agent.SupervisedExecution.checked_quiet_at_effect")
Every accepted receipt names the same execution and full grant in both observations and cites the returned fence. If the executor's observation covers its entire attributed inventory and the fence excludes newly outstanding work, the attempt stays quiet at a later settlement effect. The executor supplies the authenticated observations and their physical interpretation.
:::

### Accounting for remote execution

:::definition "remote-execution-boundary" (parent := "worker-control-implementation") (uses := "supervised-executor-checked-evidence, worker-replacement-settlement") (lean := "Hydra.Agent.RemoteExecution.attempt, Hydra.Agent.RemoteExecution.Adopts, Hydra.Agent.RemoteExecution.History, Hydra.Agent.RemoteExecution.History.Frozen, Hydra.Agent.RemoteExecution.History.Drain, Hydra.Agent.RemoteExecution.Calls")
In the model a public name may change on reconnect. Recover the executor occurrence and full grant, then check for live work in the observed scope at the requested epoch. The reservation uses only the completion key and assignment within one history. Count each independent live run or exercisable start once. Within a run, several authorities can cover the same work. To retire it, close admission to new routes and obtain an empty observation under a lasting fence for each route on the retained roster.
:::

:::theorem "remote-run-accounting" (parent := "worker-control-implementation") (uses := "remote-execution-boundary, worker-start-replay, authority-history-safety") (lean := "Hydra.Agent.RemoteExecution.adopts_iff, Hydra.Agent.RemoteExecution.lost_start, Hydra.Agent.RemoteExecution.charged")
With an exact scoped observation, adoption succeeds exactly when the name resolves to the requested binding, the observed binding and epoch match, and the item is live in scope. A Start that consumes a pending permission retains the hold even if its reply is lost. When two names resolve to the same binding in one phase history, even intervening events cannot turn the retry into a second fresh Start. In a safe authority history, if independent outstanding runs map to distinct outstanding attempts, each is held and every finite selection of their assigned charges fits capacity.
:::

:::theorem "remote-executor-retirement" (parent := "worker-control-implementation") (uses := "remote-execution-boundary, routed-worker-quiescence") (lean := "Hydra.Agent.RemoteExecution.History.covers, Hydra.Agent.RemoteExecution.History.quiet, Hydra.Agent.RemoteExecution.calls_of_quiesce, Hydra.Agent.RemoteExecution.managed_quiet, Hydra.Agent.RemoteExecution.late_authority, Hydra.Agent.RemoteExecution.same_reference")
A positive managed quiescence call through the supervised executor passes the executor's close reference to its join query and checks their evidence together. Suppose each outstanding item falls under a recorded route and the matching calls establish the stated admission and local fences and empty observations by the receipt cut. The observations can come from different cuts. No live work or launch right remains at any later settlement.

Without closed admission a second route can acquire permission after the original route drains, then start work. Reusing an occurrence and join reference can also give two different bindings identical retained receipts even when crossing their original evidence fails.
:::

:::theorem "remote-executor-correspondence" (parent := "worker-control-implementation") (uses := "remote-run-accounting, remote-executor-retirement") (tags := "open-obligation")
*Open obligation.* Bind the authorized grant to the original run before Start. Justify shared launch arbitration across aliases, truthful scoped samples and complete accounting for delegated work and delayed starts. A retained start claim alone leaves physical activity uncertain. Register each new route before granting it authority and charge every independently overlapping run separately. Authenticate the observations and preserve fences across route replacement. Keep the charge until the whole run has drained and the exact evidence is durable. Recover it by full binding after a lost reply or cleanup.

Tribuchet's integration branch uses a worker agent's identity plus its saved run record to re-adopt a build. A reconnect can rotate the hub's build ID while retaining the physical `RunId`. The request deduplication key omits client limits. The reconnect tests also allow another worker to take over after a grace period. [Run identity](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L50-L83) [Deduplication key](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/submit.rs#L164-L186) [Re-adoption](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume.rs#L98-L135) [Reroute fixture](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/tests/reconnect.rs#L35-L70)

A start can reach the agent before the worker writes its resume record. The worker can record a failure after losing its connection to the agent, and it persists its result before agent cleanup. Unclaimed results can expire. These paths leave gaps between replaying a build result and proving that the old route cannot start or continue work. [Start and resume ordering](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L144-L202) [Result and cleanup ordering](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L398-L471) [Result expiry](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery.rs#L44-L77)

Tribuchet's sandbox agent lease and `Adopt` and `Status` calls can carry the executor binding. Before exposing retirement, the port would need to bind the Hydra grant to the original run before Start, record a fence checked by delayed starts, and retain its whole-work observation after cleanup forgets the run. The builder's exit notice describes the builder. In builder RPC mode the agent hands off the listening socket and keeps no copy. A fence and drain for that build must also cover the delegated authority using the listener. [Sandbox agent protocol](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/proto/agent.proto#L63-L140)

The nix-grpc-store worker inventory includes running builds and expected starts. Its scheduler revokes by derivation path, and its worker uses the `BuildDerivation` assignment ID for correlation. These interfaces support inventory and cancellation, while recovery of a retained receipt for Hydra's exact grant needs additional executor state. Store queries can establish artifact observations independently. [Build request](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L51-L64) [Worker inventory](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L210-L237) [Admission and revocation](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/coordinator.cc#L76-L123)
:::

### Recovering holds through PostgreSQL

:::definition "scoped-worker-recovery-sweep" (parent := "worker-control-implementation") (uses := "managed-worker-recovery") (lean := "Hydra.Agent.Recovery.ManagedBinding, Hydra.Agent.Recovery.ManagedScan, Hydra.Agent.Recovery.ManagedJournal.unsettled, Hydra.Agent.Recovery.ManagedJournal.retireUnsettled, Hydra.Agent.ExecutionAuthority.Worker.recoverUnsettled, Hydra.Agent.ExecutionAuthority.Worker.reconcileManagedPage")
The worker reads bounded pages of still-held managed claims in its protected execution scope from startup onward. Each page contains exact grant and occurrence identities from one committed snapshot. The authority rechecks those identities before retiring already retired, superseded, or resolved work. A current unretired dispatch is eligible only after a verified joined command failure. Settlement requires exact durable quiescence evidence and releases the original hold at most once. Unused permissions and ordinary launches have no managed execution binding.

A failed inventory read leaves the cursor unchanged. A failed observation for one occurrence leaves that hold intact while the worker can continue processing other records in the page. After reaching the end of the scope, a later pass can revisit records whose physical executions were still active. This supports recovery when the authority and boundary become available and the sweep reaches the retained entry.
:::

:::definition "postgres-managed-worker-launches" (parent := "worker-control-implementation") (uses := "sql-unit-reserved-grants, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.RecoveryPostgres.openService, Hydra.Agent.RecoveryPostgres.readClaim")
The PostgreSQL adapter opens the unit pool and its managed launch journal together on one configured writer. Its reserved history is independent of the ordinary slot pool. A claim locks the current generation and its exact held grant, then records a single-use permission bound to a unique physical occurrence. The settlement guard accepts a retired unused permission or an exact retained quiescence receipt. Without a managed occurrence, a claim is refused. Separate clients can recover the same journal through the existing managed worker interface.

The standalone managed worker and detached Nix executor use one explicit libpq service and its protected configuration. The detached read checks the configured pool, slot quota, grant, and physical occurrence before local handoff. That read requires no schema initialization. Changing the fixed writer must satisfy the {bpref "postgres-worker-launch-refinement"}[launch and settlement correspondence].

Status-only and evidenced completion can share this authority once exact result references are stored in the transaction that guards and records terminal success. An evidence-retaining adapter must enforce that rule at the terminal write. A separate evidence ledger places the result at a different authority from the grant and launch. The current PostgreSQL launch pool records status and leaves the evidenced adapter open.
:::

:::definition "postgres-routed-launch-authority" (parent := "worker-control-implementation") (uses := "postgres-routed-transaction, postgres-managed-worker-launches, promotion-route-authority") (lean := "Hydra.Agent.RecoveryPostgres.openWith, Hydra.Agent.RecoveryPostgres.Routing.Provider, Hydra.Agent.RecoveryPostgres.Routing.openPool, Hydra.Agent.RecoveryPostgres.Routing.Target.transaction, Hydra.Agent.RecoveryPostgres.readClaimWith, Hydra.Agent.NixExecutionBoundary.LaunchLedger.readClaim")
The routed launch adapter supplies one transaction port to capacity, completion, and the launch journal. A detached executor resolves its serialized provider to the exact local SQLite ledger or named shared PostgreSQL authority. It reads the exact claim and pool binding without initializing either authority. An external route is checked against its own named database and supplies only a writer in the separately identified data cluster. Deployment must preserve the worker-local execution boundary and keep every participating SQL operation on the shared authority scope.

First provisioning binds the managed pool to the fixed writer mode or its exact routing scope and external provider identity in the same transaction as the pool configuration. Existing fixed and local routed pools retain their bindings and support older detached descriptors. A different mode, scope, or external provider cannot reopen the pool or confirm its detached claims. Deployments must use the mode-aware adapters throughout and resolve each routing scope to one retained route authority.
:::

:::theorem "postgres-worker-launch-refinement" (parent := "worker-control-implementation") (uses := "postgres-routed-launch-authority, fenced-route-refinement, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Interpret every PostgreSQL grant, claim, physical occurrence, and settlement as one authoritative worker history. When the writer can change, route all of these operations through the same fence and preserve their applied prefix. Show that partial replies and writer replacement leave a previously consumed permission nonreplayable. The fixed-writer fixture exercises only histories with a retained database and trusted evidence.
:::

### Running Nix under local supervision

:::definition "managed-local-nix-execution" (parent := "worker-control-implementation") (uses := "managed-worker-recovery, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.NixExecutionBoundary.supports, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.NixExecutionBoundary.buildCommand, Hydra.Agent.NixExecutionBoundary.buildHelper?, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.NixExecutionBoundary.LaunchLedger.readClaim")
The worker passes the exact grant and selected work to a transient systemd executor service. The executor requires the existing boundary and ledger binding from the handoff. For SQLite it checks the original lineage in the claim read without initializing a missing ledger. It verifies the durable claim, takes the file-backed handoff, and starts a separate build service. The build command uses the explicit local store and disables remote builders, substitution, and build hooks. Nix sandboxes the builders under the build-user group, and the service uses a private network and a protected cgroup hierarchy. For dispatched builds, the executor waits for the system manager to confirm that the entire build cgroup has emptied before recording quiescence. A derivation rejected before launch or a joined report that cannot be interpreted can yield a quiescence-only record.

In the Linux package the build service invokes a pinned companion executable. Standalone workers retain their own helper entry. Both use the same command forms and pipe for child output. The executor requires a complete response for the matching unit, including the observed child exit and captured output. Missing or ambiguous helper evidence can leave the admission unresolved without authorizing a second build.

This adapter assumes the local manager, kernel cgroup ownership, Nix sandbox, and protected journal state. An unsuccessful service exit, a lost executor, or an unavailable manager may leave an admitted occurrence without a terminal receipt. External daemon and remote workers need evidence at the authority controlling their own physical scope. Host and storage failure correspondence remains open.
:::

:::theorem "managed-nix-retirement" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, worker-retirement-observation, remote-executor-retirement") (lean := "Hydra.Agent.NixExecutionBoundary.Observed, Hydra.Agent.NixExecutionBoundary.Observed.classify, Hydra.Agent.NixExecutionBoundary.observed_of_retire, Hydra.Agent.NixExecutionBoundary.observed_of_open, Hydra.Agent.NixExecutionBoundary.Issued, Hydra.Agent.NixExecutionBoundary.Logged, Hydra.Agent.NixExecutionBoundary.confirmed, Hydra.Agent.NixExecutionBoundary.confirmed_quiet, Hydra.Agent.NixExecutionBoundary.unissued")
Suppose the managed Nix worker’s `confirmQuiescence` reads a pending entry and returns quiescent. For fresh evidence the launch journal reports a claimed dispatch, the configured adapter issues a receipt and the managed journal accepts it. For a retained receipt, require that a managed Nix adapter issued it for the very same handle and identity. A journal can satisfy the worker’s read test with a string no such adapter returns.

A positive adapter call reads the decision again after any attempt to prevent entry. It finds either prevention for this grant or the grant’s admission and a successful join check. A legacy admission can have a bare join marker. Neither kind of retirement requires a build result.

The deployment must relate the journal and directory observations to one physical history across all aliases. Suppose that by confirmation the deployment has closed admission to new routes and observed every route on that roster empty under a lasting fence. At every later cut there is then no live work or exercisable launch permission for this binding. This requires coverage of delegated work and delayed starts. Capacity release is separate.
:::

#### CPU arbitration and managed builder routes

The {ref "cpu-arbitration-deployment"}[optional Linux arbiter] considers exactly two registered managed build services. A wrapper locks a private registration and puts its nonce in the unit description. The arbiter checks the invocation, monotonic start time and cgroup identity. It reads demand through a separate process that can suggest holding one follower or clearing a hold. A missing thread, a changed incarnation or ambiguous membership invalidates the pair’s sample history.

A single `systemctl` call retrieves the two records by unit identifier. Duplicate or incomplete records invalidate the observation. The samples remain successive observations. A peer can disappear after the final check. Existing elapsed profiles do not supply the aligned cumulative pause readings required by {bpref "paused-accounting"}[the duration split].

A separate transient service opens the follower’s freezer control file, checks both targets again and consumes that invocation’s opportunity before attempting a pause. On a clear decision, loss of the control pipe or expiry of its own timer, it requests thaw through the same open file. A new process at the old path must never become the target. Observing a cleared request does not prove that execution resumed.

:::theorem "cpu-arbitration-refinement" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, paused-resumption, paused-forecast") (tags := "open-obligation")
*Open obligation.* Relate registration and cgroup lifetime to one granted occurrence across replacement. Show that each invocation gets at most one bounded pause window. Establish exclusive control, independent watchdog service and a bound on actual thaw or disappearance. Account for suspended work in every recovery inventory. Relate meter readings to the same physical intervals before attributing a pause. Even a correctly targeted pause can delay another build when the follower holds a store lock.
:::

:::definition "kubernetes-managed-builder-endpoints" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, exact-worker-launch-selection, controller-worker-dispatch") (lean := "Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.ExecutionBoundary.Boundary.retire")
A Kubernetes Service can route native worker control to a single provisioned execution authority on a cluster node. The selectorless Service's EndpointSlice names the node address. A separately provisioned stock-Nix worker holds its protected host state and exact build cgroup on that node. A signed HTTP cache supplies the derivation and recursive inputs before admission. Two such services can direct different grants to different nodes.

The worker confirms quiescence at its host execution boundary. Kubernetes supplies network routing and an endpoint identity, while the build cgroup supplies the physical observation. Automatic replacement of a failed builder host still requires evidence that covers its original execution and outstanding launches.
:::

:::definition "routed-worker-pre-entry-retry" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, postgres-routed-launch-authority") (lean := "Hydra.Agent.RecoveryPostgres.Routing.LaunchObservation, Hydra.Agent.RecoveryPostgres.Routing.observeLaunch, Hydra.Agent.RecoveryPostgres.readLaunchableWith, Hydra.Agent.NixExecutionBoundary.ExecutionDisposition")
If the retained route is still pending when claim observation expires, the detached executor can ask systemd to restart the same unit after a backoff. The unit keeps the original handoff. When a writer is published, the executor reads the exact current, held, unretired claim under that writer's gate. The local filesystem makes a separate decision about entry and arbitrates with retirement. Both invocations refer to the same grant and physical occurrence.

If a published route's database is unreachable or its gate is closed, the executor can repeat the read within its observation budget. Exhausting that read returns an ordinary error. Missing or malformed routing data, cancellation, an ineligible claim, and failures after local admission supply no restart disposition. Recovery when the manager has lost the unit remains open.
:::

#### Recovering the selected output or a failure

:::theorem "managed-nix-floating-selection" (parent := "worker-control-implementation") (uses := "derivation-json-observations") (lean := "Hydra.Agent.NixExecutionBoundary.BuildMode.floating_requires_declaration")
If the mode computed from a checked observation is floating, lookup by the requested basename found the observed derivation in the document. Its outputs include a floating declaration for the selected name, with a hash algorithm and method. An unknown path alone cannot justify that choice.
:::

:::definition "managed-nix-result-recovery" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, exact-worker-launch-selection, nix-realization-agent, managed-nix-floating-selection, managed-nix-cold-result-interpretation") (lean := "Hydra.Agent.NixExecutionBoundary.BuildMode.ofDeclaration, Hydra.Agent.NixExecutionBoundary.runBuildCommand, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.NixExecutionBoundary.Result.Payload.interpret, Hydra.Agent.ExecutionBoundary.Boundary.runRetaining, Hydra.Agent.ExecutionBoundary.Boundary.recoverResult, Hydra.Agent.ExecutionAuthority.Worker.observe")
The executor captures the selected store's derivation document before the build. For a selected floating content-addressed output it asks the helper to enable `ca-derivations`. The selected path can remain unknown in the original report. The executor checks the reported selected output after the build cgroup joins, and records the checked transcript in the same immutable terminal record. A replacement worker checks the retained occurrence in the launch journal. The record must match its scope, full grant, and selected work. Rechecking the stored document and report recovers the named output without a live store query. A missing, stale, or malformed transcript supplies no result. Legacy terminal markers can establish quiescence without a historical result.

An observed historical result supports a guarded completion decision. The worker must separately confirm quiescence to authorize capacity release. Current usability or retention of the output still requires store evidence.
:::

:::theorem "managed-nix-cold-result-interpretation" (parent := "worker-control-implementation") (uses := "cold-worker-result-correspondence, nix-realization-agent") (lean := "Hydra.Agent.NixExecutionBoundary.Result.Payload.check_recovers_bundle, Hydra.Agent.NixExecutionBoundary.Result.observed_nix_result, Hydra.Agent.NativeResult.evidenceOf_exact")
Interpreting a successful cold observation identifies an accepted Nix bundle for the exact retained derivation document and build report. The worker reply names that bundle's derivation and sole output. The interpretation uses the same bundle-to-evidence projection as a live worker reply. Deployment must establish that the protected record came from the original execution and that the resolved selection still denotes its work.
:::

:::definition "managed-nix-joined-failure" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, managed-nix-result-recovery, scoped-worker-recovery-sweep") (lean := "Hydra.Agent.NixExecutionBoundary.runBuildCommand, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.ExecutionAuthority.ManagedExecution.recoverJoinedFailure, Hydra.Agent.ExecutionAuthority.Worker.reapJoinedFailures, Hydra.Agent.ExecutionAuthority.Worker.withTerminalJoinedFailure, Hydra.Agent.ExecutionAuthority.Worker.reconcileManagedPage, Hydra.Agent.ExecutionAuthority.Worker.settle")
When the helper observes a nonzero Nix exit and systemd confirms that the build cgroup has emptied, the executor records the exit and selected work for that occurrence. By default a verified record permits retirement without deciding the generation. The separate `reapJoinedFailures` operation never proposes a decision. After separate confirmation of quiescence, other work can reuse the capacity. The retired grant cannot launch again. A pending generation needs a separate policy for another attempt.

A managed `named-sqlite` worker can opt in with `ledger.terminalJoinedFailure`. The bounded `reconcileManagedPage` sweep can then propose failure for the configured claimant's current held assignment only when the retained nonzero exit matches the managed occurrence and selected work. All workers serving the protected boundary must agree to treat even infrastructure failures reported by a nonzero Nix exit as terminal. A local I/O error, lost reply, missing or contradictory record, or quiescence alone cannot justify that proposal.

With this policy a consumed claim stays charged until the worker observes a decision or supersession and independently confirms quiescence. Revoking the launch permission or losing the decision reply cannot by itself free capacity. The SQLite fixture supplies retained records in place of a system manager and interrupts resolution before and after commit. Relating the worker's local proposal and settlement to the {bpref "controller-worker-trace-refinement"}[native session] remains open.
:::

## Scaling a pool of named workers
%%%
tag := "pool-scaling-adapters"
%%%

:::group "warm-pool-implementation"
Worker pool scaling
:::

A scheduler can grant an output to a worker with no running Pod. Who brings that worker up, and when can it be taken down? Keep the identities stable and vary the number of running workers. Grant decisions belong to the scheduler. The scaling controller follows those decisions. An optional pressure rule can also prepare a standby before it gets a grant.

:::definition "warm-pool-controller" (parent := "warm-pool-implementation") (uses := "headless-named-realization-consumer") (lean := "Hydra.Controller.WarmPool.Worker, Hydra.Controller.WarmPool.Demand, Hydra.Controller.WarmPool.Ledger, Hydra.Controller.WarmPool.View, Hydra.Controller.WarmPool.Provider, Hydra.Controller.WarmPool.Idle, Hydra.Controller.WarmPool.Action, Hydra.Controller.WarmPool.reconcile")
One controller serializes turns for each worker in a fixed roster. It requests one replica for each baseline worker and for every worker with a charged assignment, including an obsolete assignment still awaiting settlement. Other workers can return to zero after an idle interval. A new grant can arrive while launches are closed. Its charge creates demand for the next turn. The controller never settles an assignment. For each claimant, the ledger identifies the instance admitted to launch work, if any. The provider separately identifies the instance observed ready to serve.
:::

:::theorem "warm-pool-turns" (parent := "warm-pool-implementation") (uses := "warm-pool-controller") (lean := "Hydra.Controller.WarmPool.running, Hydra.Controller.WarmPool.scaledDown, Hydra.Controller.WarmPool.activated, Hydra.Controller.WarmPool.lostDown")
A successful contraction first reads the charge history and the replica version. It receives a positive close for that grant count before the provider accepts a conditional request for zero replicas. With a matching retained idle sample, when the request to change one desired replica to zero loses its answer after the close, the controller returns the error without reopening. The write may still take effect.

A turn reporting `running` observes one desired replica serving exactly the instance read from the gate. A successful activation requires a conditional request for one replica even if one was already desired. A subsequent observation must show a changed version and one desired replica. Reopening uses exactly the ready instance from that observation. These statements follow the actual sequence of IO results. The delayed contraction result below concerns commit and requires one writer for that identity, single-use version checks, fresh reads after completed writes and the same protected gate across restarts. Readiness can change again after the observation.
:::

:::theorem "warm-pool-idle" (parent := "warm-pool-implementation") (uses := "warm-pool-turns") (lean := "Hydra.Controller.WarmPool.Carries, Hydra.Controller.WarmPool.Origin, Hydra.Controller.WarmPool.Carries.origin, Hydra.Controller.WarmPool.grace, Hydra.Controller.WarmPool.uninterrupted, Hydra.Controller.WarmPool.continuous, Hydra.Controller.WarmPool.missedBurst")
Start without a remembered interval and carry each successful result to the next turn of that worker. A contraction concerns a nonbaseline worker. Its grace period starts at a clock sample after an uncharged observation in this history. By contraction the full interval has elapsed, and the atomic close checks the same cumulative grant count. With positive grace, a different count, worker identity or backward clock step prevents using the previous sample.

Two idle observations alone miss a grant released between them. In an append-only history of distinct assignments, equal grant counts at the initial read and close exclude any intervening grant. If every initial assignment is settled and settlement persists, every intervening cut is free of charges. Relating these finite sets to the returned counts, the idle bit and the atomic close requires an authoritative history in call order, an advancing monotonic clock and exact settlement accounting. Discard remembered intervals on error, restart or authority replacement. A request for zero replicas gives no deadline for physical termination.
:::

:::definition "warm-worker-launch-gate" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, named-direct-authority, named-worker-claim-source") (lean := "Hydra.Controller.WarmPool.SQLite.openLedger, Hydra.Agent.Recovery.openDirectNamedSQLite, Hydra.Agent.Recovery.DirectJournal.claimAt")
The named SQLite adapter counts all successful assignments for the claimant. It closes in a write transaction only at the supplied count and with no held grant. Even a superseded assignment, a terminal result or a request for zero units can still have a hold. A later grant can queue behind the closed gate. A closed gate stores SQL null. An open gate stores the exact instance bytes. Enrollment preserves existing bindings.

A warm authority requires the bound claim command. Inserting a fresh launch checks the presented instance against the gate in the same write that checks the active scope and exact charged assignment. An ordinary journal cannot bypass enrollment. A change from A to B excludes a later claim presenting A, even if sent earlier. It leaves earlier permissions intact. A dispatch reaching B can still consume an unused authorization for the original assignment.

An orphaned SQLite command could otherwise reopen launches after a replacement closed the gate and requested zero replicas. The scaler first reads a retained counter. In a second transaction, enrollment checks that value and assigns its successor to the counter and the selected claimants together. A delayed enrollment with an old value fails. Even a lost reply can leave a committed replacement. Every gate read, close and reopen checks the claimant's current enrollment inside its transaction. Enrollment preserves the gate states and holds. Only the selected claimants change owners. See `lean/Hydra/Agent/Recovery/WarmSQLite.lean` for the transaction predicates.

The named schema requires every held grant to have an assignment. Repeating that condition in the hold check lets SQLite look up the claimant and hold flag in the existing partial index. The grant count still visits retained assignments for that claimant, including released ones. Omitting them would miss a whole grant and release between two idle reads.
:::

:::definition "kubernetes-warm-worker-scaling" (parent := "warm-pool-implementation") (uses := "warm-worker-launch-gate, warm-pool-idle") (lean := "Hydra.Controller.WarmPool.Kubernetes.activationRevision, Hydra.Controller.WarmPool.Kubernetes.nextActivation, Hydra.Controller.WarmPool.Kubernetes.decode, Hydra.Controller.WarmPool.Kubernetes.provider, Hydra.Controller.WarmPool.runFile")
Pin the Deployment UID, ledger history, worker scope and claimant. The adapter supplies the observed opaque `resourceVersion` and UID on every merge patch. A transition from zero replicas to one requires the current generation to have been observed, zero replica counts and an empty list of Pods matching the Service selector. Omitted counts default to zero. A terminating Pod can still block activation when its count is absent.

That patch sets `hydra.io/activation` on the Deployment and its Pod template to `active-` followed by the generation observed at zero. The acknowledgement must show a later generation. Keep-one and scale-down requests use a nonce in `hydra.io/scale-revision` and preserve the Pod template. Even a request to keep one replica must advance the version to fence a delayed conditional scale-down. After a successful request for one replica, the next read must retain that revision and activation and show one current, updated, ready and available replica before opening.

A Deployment alone cannot identify the serving worker. Every ready observation, including initial enrollment and steady service, requires one Ready Pod with no deletion timestamp among all Pods matching the Service selector. The scaler checks the Pod's controlling ReplicaSet and that set's controlling Deployment by name and UID. Both children must be in the configured namespace and carry the expected worker labels and activation, if present. A retained older ReplicaSet can coexist with the current one. The view reports the exact Pod UID. A replacement Pod can change that identity while the Deployment version and activation stay unchanged.
:::

### From a meter to a standby

:::theorem "systemd-baseline-export" (parent := "warm-pool-implementation") (uses := "linux-phase-meter, metered-recording-cut") (lean := "Hydra.Controller.Planning.SystemdBaseline.collect, Hydra.Controller.Planning.SystemdBaseline.encode, Hydra.Controller.Planning.SystemdBaseline.endpointMs, Hydra.Controller.Planning.SystemdBaseline.endpointMs_iff")
The Linux collector exports a pair of readings for one unit's charged cgroup population, including descendants. It checks the invocation and cgroup around both reads and the boot ID across the pair. Measured zero survives. Missing or decreasing CPU or a nonadvancing elapsed clock prevents export. A hidden reset followed by catch-up remains undetectable.

A slow manager response after the final reading must not renew that reading. The collector reads UTC, then the elapsed clock. It subtracts the elapsed delay since the last meter timestamp and rounds down to Unix milliseconds. The theorem characterizes the resulting millisecond interval exactly. A 200 ms delay consumes 200 ms of freshness when the clocks advance together. Clock synchronization, suspend, drift, the gap between counter reads and elapsed timestamps, and stable population membership require deployment checks. Neither a positive rate nor a simultaneous charge shows which job used that CPU or whether the charge spanned the observation.
:::

:::definition "warm-pool-pressure" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, phase-measurement-source") (lean := "Hydra.Controller.WarmPool.Pressure.Rule, Hydra.Controller.WarmPool.Pressure.identified, Hydra.Controller.WarmPool.Pressure.rate, Hydra.Controller.WarmPool.Pressure.evaluate, Hydra.Controller.WarmPool.Pressure.effective")
Each configured rule can raise the target for one compatible standby to one replica for a turn. The finite standby roster bounds the extra targets. The source must have a charge when queried. An independent meter reports CPU consumed by a dedicated population over an interval. This measurement may include other work, and a charge may have begun after the interval. Neither observation identifies a busy job. Operators must choose scopes that actually measure relevant load, including work delegated to another host.
:::

:::theorem "warm-pool-lanes" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-pressure") (lean := "Hydra.Controller.WarmPool.Fleet.Descriptor, Hydra.Controller.WarmPool.Fleet.State, Hydra.Controller.WarmPool.Fleet.lanes, Hydra.Controller.WarmPool.Fleet.lanes_count, Hydra.Controller.WarmPool.Fleet.lanes_balanced, Hydra.Controller.WarmPool.Fleet.lanes_preserve, Hydra.Controller.WarmPool.Fleet.lanes_disjoint")
With a positive limit, the scaler partitions its roster into as many lanes as the smaller of the limit and the roster size. Each lane has at least one worker and their sizes differ by at most one. Concatenating them recovers the workers and their names in order with their original providers and pressure rules, empty idle histories and zero watermarks. Distinct claimant IDs ensure each claimant occurs in exactly one lane and only once there.

For a roster of two named workers sharing one claimant, a limit of two puts that claimant in both lanes. The configuration check excludes this case. A standby may still read another lane’s charge as a pressure input.
:::

:::theorem "warm-pool-pressure-evidence" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure, metered-recording-cut") (lean := "Hydra.Controller.WarmPool.Pressure.Accepted, Hydra.Controller.WarmPool.Pressure.accepted_iff, Hydra.Controller.WarmPool.Pressure.consumed, Hydra.Controller.WarmPool.Pressure.replay")
Given a pair and the caller’s authoritative observation of the configured source claimant, the policy supplies a value exactly for a distinct configured standby, at least one held source assignment, matching identified meter and valid CPU interval whose rounded-up average reaches the positive threshold. The interval must meet the minimum duration. Its end must advance beyond the retained elapsed reading. At the decision cut the pair must already have ended, with first and last ages separately within their inclusive limits. New intervals can overlap.

Retaining the end reading excludes replay at every subsequent cut. Forgetting it allows the same evidence again at the same cut. The command therefore requires a report ending after startup. This relies on truthful meter continuity and synchronized clocks with nondecreasing UTC cuts across restarts. A pair reporting 799001 microseconds of CPU in one second meets a threshold of 800 milli-threads. That says nothing about instantaneous or future saturation.
:::

:::theorem "warm-pool-pressure-grace" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure-evidence, warm-pool-idle") (lean := "Hydra.Controller.WarmPool.Pressure.warm, Hydra.Controller.WarmPool.Pressure.carries")
With an extra warm target every successful turn returns running, warming or activated and discards any idle interval. Without a signal the original controller runs unchanged. The original worker's idle invariant therefore persists across changing signals, with an empty history after each positive turn. Loss of pressure cannot revive old grace or remove a charge. A later contraction still requires the independent authority close.
:::

:::definition "warm-pool-pressure-command" (parent := "warm-pool-implementation") (uses := "warm-pool-fleet-turn, warm-pool-pressure-evidence, warm-pool-pressure-grace, kubernetes-warm-worker-scaling") (lean := "Hydra.Controller.WarmPool.checkPressure, Hydra.Controller.WarmPool.runFile")
The command prepares the roster and enrolls all claimants before polling. It supplies the pressure check with the shared ledger and startup time. Each continuous lane owns a consecutive group and starts its next pass after its own sleep. Extra workers go one apiece to the first lanes. A reconciliation error clears only that worker’s idle evidence. The lane reports the error and continues. The command holds one lock through each output write and flush. If a lane exits unexpectedly, the supervisor requests cancellation and joins all launched tasks before returning. Cancellation is cooperative between workers and during sleep. An outstanding call can block the join indefinitely.

A standby has at most one configured source. The controller checks the sample against its own startup time, observes charges for that source and reads UTC again for the decision cut. A missing sample or source observation leaves the ordinary demand rule in effect. The controller retains the elapsed watermark even if the provider call fails. A previously accepted pair therefore cannot keep a standby warm by appearing again on every turn. This relies on continuous meter identity and trustworthy UTC across restarts. The file reader needs protected, bounded local access. The command cannot verify how a provider attributes its CPU or align two hosts' clocks.
:::

### Sampling and forwarding the baseline

:::definition "baseline-sampling-task" (parent := "warm-pool-implementation") (uses := "systemd-baseline-export") (lean := "Hydra.Controller.Planning.Baseline.Producer.new, Hydra.Controller.Planning.Baseline.Producer.latest, Hydra.Controller.Planning.Baseline.Producer.refresh, Hydra.Controller.Planning.Baseline.Producer.pause, Hydra.Controller.Planning.Baseline.Producer.withLatest")
One dedicated task samples the chosen Linux population independently of RPC traffic. The listener receives only a read action. The protected cell starts empty. The writer collects the entire interval outside the lock and publishes both readings together. A reader can obtain the previous pair during collection. Only a completed observation supplies new timestamps. Polling leaves them unchanged. A failed observation clears the cell. A stalled manager can leave an old pair readable, so the relay and the pressure consumer must check freshness independently.

The command attaches to the configured unit for each new pair. A later start can therefore supply a different invocation. The consumer must keep its own expected identity. The listener returning or throwing requests cancellation and joins the sampler before clearing the cell. Cancellation checks during interval waits cannot interrupt an external command. Service supervision must bound blocked reads and shutdown.
:::

:::theorem "baseline-rpc-body" (parent := "warm-pool-implementation") (uses := "metered-recording-cut") (lean := "Hydra.Controller.Planning.Baseline.Grpc.decodeRequest_exact, Hydra.Controller.Planning.Baseline.Grpc.decodeReply_exact")
Every accepted request body is the canonical encoding of its challenge. Every accepted reply body is the canonical encoding of the returned measurement pair and the reader's challenge. A read takes no unit or path. The client requests 32 random bytes for its challenge. The reply carries at most 16 KiB of protobuf data. A missing CPU field and the explicit decimal `0` give distinct observations.

Replaying a reply under a different challenge fails the check. Reading an unchanged cell under a new challenge can succeed with the same measurement and timestamp. The {bpref "warm-pool-pressure-evidence"}[pressure check] needs a separate elapsed watermark. The endpoint requires trusted routing, challenge freshness and independent evidence of meter identity and clock alignment.
:::

The decoder cannot establish freshness. A repeated 32-byte challenge in canonical form still passes request decoding.

:::definition "baseline-file-relay" (parent := "warm-pool-implementation") (uses := "warm-pool-pressure-command, baseline-sampling-task, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Pair.encode, Hydra.Controller.Planning.Baseline.Relay.compatible, Hydra.Controller.Planning.Baseline.Relay.accepts, Hydra.Controller.Planning.Baseline.Relay.relayOnce, Hydra.Controller.Planning.Baseline.Relay.runFile")
The relay accepts a CPU interval from the expected meter, including a measured zero. It checks both age bounds and the local monotonic deadline on receipt and again after writing a temporary file, before replacement. The previous file supplies the elapsed end time and UTC stamp even after expiry. A later stamp on the same elapsed end could otherwise make an old reading appear fresh. Intervals may overlap. Their elapsed end must advance and their UTC stamp cannot regress. The producer must maintain counter continuity between intervals. File replacement relies on one trusted writer and atomic rename. Scheduling and rename can delay visibility beyond the check. The controller checks freshness and eligibility independently at use.
:::

:::theorem "baseline-publication-trace" (parent := "warm-pool-implementation") (uses := "baseline-file-relay, baseline-relay-replay, warm-pressure-activation") (lean := "Hydra.Controller.Planning.Baseline.Relay.Checked, Hydra.Controller.Planning.Baseline.Relay.Published, Hydra.Controller.Planning.Baseline.Relay.publication, Hydra.Controller.Planning.Baseline.Relay.Published.checks, Hydra.Controller.Planning.Baseline.Relay.Visible, Hydra.Controller.Planning.Baseline.Relay.published_pressure_iff, Hydra.Controller.Planning.Baseline.Relay.published_activation")
When `relayOnce` returns a pair, its poll returned that pair. The relay staged at most 65,536 bytes of its encoded JSON and successfully renamed the file to the configured destination. Both checks accepted the pair against the same retained observation, if any. Both monotonic readings were below the same deadline. The second check precedes the rename. The deadline does not bound the rename or the pressure reader’s observation.

Suppose the pressure rule reads that path and any successful decode at this read gives the same pair. The command returns a positive signal exactly when it reads the pair, checks the endpoint against startup, observes the source and satisfies the pressure rule at its own cut. Its new watermark is the elapsed endpoint. Under these premises, an activation of an uncharged standby outside the baseline requires this evidence.
:::

A single writer can replace a high interval with a measured zero before the read. The path and meter stay the same while the decision changes. Even exact agreement on the pair leaves the order of the two operations open. The same contents could already have been present. A failed read satisfies the agreement premise vacuously and yields no positive signal. The {bpref "baseline-published-poll"}[paired poll] addresses the separate question of which handler supplied the relay’s input.

### When can a delayed contraction commit?

:::definition "warm-pool-history" (parent := "warm-pool-implementation") (uses := "warm-pool-idle, destination-publication-authority, worker-execution-authority") (lean := "Hydra.Controller.WarmPool.History.Gate, Hydra.Controller.WarmPool.History.NoABA, Hydra.Controller.WarmPool.History.Openings, Hydra.Controller.WarmPool.History.Step")
For one claimant, number the observations and commits in order. Project the gate to whether it admits any instance. This Boolean history forgets which worker can launch. A provider version may persist, but cannot recur after changing. The activation turn observes the version before requesting one replica, then checks a new version and readiness. An enrollment epoch identifies the writer allowed to reopen the gate. A stale writer cannot reopen it. If an activation began before an idle close and remains in flight, it must belong to an earlier epoch and cannot reopen the gate after that close. This requires serialization through gate effects within each enrollment and fencing across replacement. The worker history tracks each distinct assignment separately, including unexercised permissions.
:::

:::theorem "warm-pool-commit-safety" (parent := "warm-pool-implementation") (uses := "warm-pool-history, warm-pool-turns, worker-settlement-quiescence") (lean := "Hydra.Controller.WarmPool.History.reopen_suffix, Hydra.Controller.WarmPool.History.rebind, Hydra.Controller.WarmPool.History.replaced, Hydra.Controller.WarmPool.History.closed_until, Hydra.Controller.WarmPool.History.closed_step, Hydra.Controller.WarmPool.History.safe")
The controller observes a provider version and closes an idle gate. Suppose a conditional write for zero replicas matches that version at commit. The comparison uses the state immediately before the write changes it. Under the history assumptions the gate remains closed from closure through comparison. For each assignment with no hold at close whose steps respect that gate, neither unused permission nor live execution can be outstanding anywhere in that interval. A new grant can wait. The write may be delayed and its reply may be lost.

After a successful activation write and read, the controller attempts reopening for the observed instance only if it sees one desired replica, a ready instance and a different version. It propagates any error from the gate call. A lost reply can still leave an effective command. The history result assumes truthful accounting at close and an atomic gate check when issuing permission.

For a baseline or charged worker whose serving executor differs from the admitted one, the controller takes the activation path. If the executor changes again by the second read, a successful rebind uses that last observation. A lost gate reply can still leave the rebind effective. Consider an open gate for A and a desired, ready B. Both Boolean tests pass. The controller instead attempts the conditional write and propagates its conflict. The old binding can still issue permission until a close or replacement commits.
:::

:::theorem "warm-pool-retirement-limits" (parent := "warm-pool-implementation") (uses := "warm-pool-commit-safety") (lean := "Hydra.Controller.WarmPool.History.missed_permission, Hydra.Controller.WarmPool.History.later_launch, Hydra.Controller.WarmPool.History.exampleGate, Hydra.Controller.WarmPool.History.orphan, Hydra.Controller.WarmPool.History.reused_version, Hydra.Controller.WarmPool.History.late_deletion")
A pending permission missed at close can start through a closed gate. A delayed unconditional reopening by a previous writer can enable a new launch while the old version still matches. With version reuse even an authorized reopening can leave a delayed contraction able to commit.

Physical deletion needs a separate guarantee. A zero write may commit at cut two and an activation may reopen the gate at five without reusing any version. Work can be active by cut seven. If deletion from the earlier write can still affect the worker serving this launch, safety at commit does not protect that work.
:::

:::theorem "warm-pool-incarnation" (parent := "warm-pool-implementation") (uses := "warm-pool-commit-safety") (lean := "Hydra.Controller.WarmPool.Incarnation.Issue, Hydra.Controller.WarmPool.Incarnation.issue_of_outstanding, Hydra.Controller.WarmPool.Incarnation.Rotates, Hydra.Controller.WarmPool.Incarnation.fresh_after")
Trace each assignment separately. Any pending permission or live execution after a quiet cut has an intervening issue of permission through an open gate. A grant alone is insufficient. Separately, suppose each desired replica keeps the preceding desired template marker or receives one distinct from all earlier markers. Then any desired template after a write for zero differs from every template through the pre-write cut.
:::

:::theorem "kubernetes-activation-marker" (parent := "warm-pool-implementation") (uses := "warm-pool-incarnation, kubernetes-warm-worker-scaling") (lean := "Hydra.Controller.WarmPool.Kubernetes.activation_injective, Hydra.Controller.WarmPool.Kubernetes.acknowledged_advance, Hydra.Controller.WarmPool.Kubernetes.activation_rotates")
Fix a Deployment UID. Start unmarked or with a marker from an earlier generation. Assume generation never decreases and advances strictly at each transition from zero to one. The adapter’s template update rule then gives the required marker changes, including across retries. The decimal encoding distinguishes generations. For an acknowledged zero-to-one transition, matching the expected marker and accepting it as an earlier generation imply strict advance. Connecting these predicates to JSON decoding remains open. This law concerns the marker calculation. Its application requires every committed update, even one whose reply was lost, to follow the rule.
:::

:::theorem "warm-pool-delayed-deletion" (parent := "warm-pool-implementation") (uses := "warm-pool-incarnation, kubernetes-activation-marker, warm-pool-retirement-limits") (lean := "Hydra.Controller.WarmPool.Incarnation.Instance, Hydra.Controller.WarmPool.Incarnation.separate, Hydra.Controller.WarmPool.Incarnation.distinct_name, Hydra.Controller.WarmPool.Incarnation.ambiguous_target")
Suppose a pending or live attempt still depends on its serving instance when an earlier deletion takes effect. Under the commit and marker assumptions above, the attempt received permission strictly after the write for zero. If permission went to the then-current desired rollout and the deletion targets a rollout from before that write, the serving and targeted markers differ. Their deletion addresses must also differ if an address stays bound to one marker while the deletion can still apply.

The same gate and template history leaves three possibilities open. An old connection could receive permission, the new worker could inherit a deleted name, or the deletion could choose its target from the current population. A rollout marker alone cannot distinguish replacements within one rollout.
:::

:::definition "warm-pool-inspection" (parent := "warm-pool-implementation") (uses := "warm-worker-launch-gate, kubernetes-warm-worker-scaling, warm-pool-pressure-command") (lean := "Hydra.Controller.WarmPool.inspectFile, Hydra.Controller.WarmPool.SQLite.inspect, Hydra.Completion.Sql.readOnlySQLite, Hydra.Controller.WarmPool.Inspection.observe, Hydra.Controller.WarmPool.Inspection.matched, Hydra.Controller.WarmPool.Inspection.pressure")
One read-only SQLite query checks the named history, active scope, gate schema and enrollment of each configured worker. The charge test assumes a protected ledger with retained history and an assignment for every held grant. The command pairs each ledger row with a later provider read. An unavailable provider leaves the comparison unknown. The pressure preview evaluates an available interval against the observed source charge with an initial watermark of zero. The live scaler may already have consumed it.
:::

:::theorem "warm-pool-correspondence" (parent := "warm-pool-implementation") (uses := "warm-pool-inspection, warm-pool-inspection-match, warm-pool-fleet-turn, baseline-published-poll, warm-pool-delayed-deletion, named-replacement-bind, named-staged-start, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Establish which ledger and provider histories the inspector reads and that the configured clients preserve authority state on observation. Show how the {bpref "warm-pool-projection"}[projected turns], SQLite enrollments, launch claims and provider writes give the ordered histories above, including uncertain outcomes and restarts. Establish that every pending permission and live attempt remains charged. Justify the provider’s version and readiness observations. Show that every committed update preserves the template history, that a delayed deletion can target only the intended old instance and that each launch permission goes to the current worker. Relate the reported instance to the actual caller and the SQL transaction to one protected history. A delayed call can still reach an earlier listener. Account for a competing claim between the permission and current-dispatch reads of a {bpref "named-replacement-bind"}[replacement worker]. The service must preserve worker identity from issue through use of the permission. Bind imported and reused inputs to the publisher and preserve them through execution. Account for repeated staging and imports by a superseded Pod even when its claim fails. A lost worker can leave a build running at its daemon.

Identify which concurrent turn issued each request and received its reply. For pressure rules, justify the measured population, clock alignment and continuity across restarts. Establish network pairing and which file replacement a particular read observed. Account for failed publication, stale reads and loss of replay state. Prove service separately under explicit assumptions on provider availability, routing, retry and settlement.
:::

# Nix builds and artifact stores

Nix can realize a selected output in the worker’s store. To establish whether another store can supply it, follow the {ref "named-result-handoff"}[handoff] and the {ref "scheduled-receiver-checks"}[receiver checks]. The {ref "joint-observation-protocol"}[joint observation] explains why separate receipts can leave availability of the whole selection unknown.

## Nix realization adapter
%%%
tag := "nix-realization-adapter"
%%%

The Lean agent invokes Nix for one specified output and supplies the build observations used by the {ref "realization-interface"}[realization interface]. The same observation code can interpret the result of a one-hop dynamic build.

:::group "nix-realization-backend"
Nix realization
:::

:::definition "nix-realization-observations" (parent := "nix-realization-backend") (uses := "derivation-json-observations, dynamic-output-lookup") (lean := "Hydra.Store.Realization.observeBuild, Hydra.Store.Realization.Bundle.interpretation, Hydra.Store.Realization.Bundle.generatedDerivation?, Hydra.Store.Realization.observeGeneratedBuild")
Given a successful single-derivation build report and a derivation document from the selected store, the Lean adapter checks the derivation path, the declared output names, and any paths already present in the document. The reported paths form a partial interpretation for that one derivation. For one generated derivation, it checks the producer path, selected output, and generated path against the earlier bundle and a document listing the generated derivation.
:::

:::definition "nix-realization-agent" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Agent.realize")
For a reported derivation and one selected output, the Lean agent obtains the derivation document and invokes Nix in the selected store. It checks that the successful build report contains that output and agrees with any path known from the report or document. The result is a bundle scoped to the build's store. Availability is checked by a separate store query.
:::

:::theorem "nix-generated-build-identity" (parent := "nix-realization-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Realization.observeGeneratedBuild_sound")
If observing the build of a generated derivation succeeds, the returned derivation path is exactly the producer output identified as a derivation in the supplied document. The child bundle preserves the producer's store client and store directory. The theorem relates the supplied observations. The adapter proof still needs to establish their origin and admissibility.
:::

:::theorem "nix-generated-path-coherence" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, compose-output-lookups") (lean := "Hydra.Store.Realization.Bundle.selectOutput_sound, Hydra.Store.Realization.Observations.accept_output_iff, Hydra.Store.Realization.observeGeneratedChain_sound, Hydra.Store.Realization.observeGeneratedChain_output")
The accepted path observations form one partial interpretation of the generated chain. Extending it adds the reported named outputs and rejects a conflict with an earlier binding. Observing the chain and selecting an output agrees with lookup in that interpretation. The origin, admissibility, artifact bytes, and destination require evidence beyond path coherence.
:::

:::theorem "nix-realization-refinement" (parent := "nix-realization-backend") (uses := "nix-generated-build-identity, realization-witness, nix-generated-path-coherence") (tags := "open-obligation")
*Open obligation.* Interpret an external Nix realization as one admissible witness for the requested derivation and its named output bundle. Generated derivation lookup interprets the selected output in that witness as the next derivation identity. Establish that repeated requests to the adapter used to discharge one demand compose in a coherent interpretation. The {bpref "nix-exact-publication-selection"}[single-origin selector] checks the generated chain and reads every requested output from one terminal build report. Its interpretation still needs the deployment's account of build provenance and admissibility.
:::

## Nix artifact store adapter
%%%
tag := "nix-store-adapter"
%%%

The Nix client provides store queries and transfer operations for the {ref "artifact-store-interface"}[artifact store interface]. Callers select the store for each query and the source and destination for each transfer.

:::group "nix-store-backend"
Nix store queries and transfer
:::

:::definition "nix-store-queries" (parent := "nix-store-backend") (lean := "Hydra.Store.Nix.Client, Hydra.Store.Nix.Client.references, Hydra.Store.Nix.Client.requisites, Hydra.Store.Realization.Bundle.requisitesAt")
For a requested path and selected store, Lean asks Nix for its immediate references or its transitive requisites. The requisite query for a named output uses the output path from its build bundle and the supplied store client. A reference query can succeed with an empty result. A failed process is reported as a query error.
:::

:::definition "nix-output-transfer" (parent := "nix-store-backend") (uses := "nix-realization-observations") (lean := "Hydra.Store.Nix.Client.copyTo, Hydra.Store.Realization.Bundle.copyTo")
The adapter selects a named output from a bundle and asks Nix to copy that path and its references from the build's store to an explicitly selected destination. Nix enforces its signing and trust settings. The command's outcome and the destination's available paths are observed through separate operations.
:::

:::definition "nix-derivation-handoff" (parent := "nix-store-backend") (uses := "nix-realization-agent") (lean := "Hydra.Store.Nix.Client.copyDerivationTo, Hydra.Agent.realizeFrom")
The agent accepts an admitted derivation and one output name with separate selectors for the evaluation and build stores. Both stores must use the same store namespace. When the selectors differ, the agent asks Nix to copy the derivation itself and its referenced closure to the build store, under the configured trust policy. It then reads the derivation and checks the named build result in that store. A failed copy can leave objects registered there. Observing the resulting output at a publication destination remains a separate operation.
:::

In the {ref "verification"}[registration VM fixture], `nix copy --derivation` exports the derivation closure from the evaluator daemon to a signed `file://` cache. The worker uses ordinary Nix store selectors to copy from the same cache over HTTP into its separate local build store. This path works with stock Nix store transports. See {ref "candidate-nix-backends"}[candidate worker and store capabilities] for optional Nix gRPC store plugins.

### What does the destination check establish?

:::definition "nix-publication-capture" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure-certificate") (lean := "Hydra.Store.PublicationEvidence.capture, Hydra.Store.PublicationEvidence.checkClosure_sound, Hydra.Store.PublicationEvidence.sameMetadata_lookup, Hydra.Store.PublicationEvidence.Receipt.usable")
The checker compares exact roots and resolves every reference of the captured table. The adapter asks Nix to verify NAR contents and configured trust for all captured paths. A second read detects visible metadata drift. An optional origin table requires matching resolved identities throughout the closure. Given one coherent observation satisfying the interpretation premises, Lean proves usability at that destination. Retention needs a further observation or promise.
:::

:::theorem "publication-capture-calls" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.Command, Hydra.Store.PublicationEvidence.Query, Hydra.Store.PublicationEvidence.capture_calls, Hydra.Store.PublicationEvidence.capture_result")
A successful capture preserves the caller’s scope, the client’s store selector and the requested roots in order, including repetitions. Two recursive `path-info` calls on all those roots returned equal parsed tables. The table also equals any supplied expectation. Between the reads, one `store verify --stdin` command received every address in the first table and returned exit code zero.

A provider could report unchanged metadata while checking the first object, removing it and then checking the second. Even this call sequence needs an independent guarantee that both objects were available together.
:::

### Estimating and staging build inputs

:::theorem "derivation-footprint-estimate" (parent := "nix-store-backend") (uses := "nix-publication-capture") (lean := "Hydra.Store.DerivationFootprint.missing, Hydra.Store.DerivationFootprint.missing_eq_some_iff, Hydra.Store.DerivationFootprint.missing_zero_iff, Hydra.Store.DerivationFootprint.estimate, Hydra.Store.DerivationFootprint.estimateGroup")
Given a list of required rows and a table of local registrations, the comparison returns a number exactly when each local match agrees on NAR hash, size and direct references. Repeated rows contribute repeatedly. The number sums uncompressed NAR sizes for the absent rows. With positive source sizes, zero means every required row has an exact match.

The worker starts all distinct derivation roots together and follows direct references in batches. It expands each path once and queries the destination once for their union. A shared input contributes once. Different paths with equal NAR hashes count separately. A successful local query must answer every request. Only an explicit JSON null counts as absent. Present registrations must include their references in the local store and the total must fit in 64 unsigned bits. A failed query, truncated answer or conflict makes the estimate unavailable. These are Nix adapter checks. A missing file can still have a registration, so zero cannot replace verification at launch.

The score excludes build products outside the derivation’s reference closure, wire compression, cache verification and retries. For example, a managed worker may fetch every remote archive to verify its launch source even though no paths are missing. The observer can contact the cache for metadata. It performs no staging or archive verification. The operator must establish common source identity, the association with the intended destination store and freshness of the observations.
:::

:::theorem "nix-verified-derivation-replica" (parent := "nix-store-backend") (uses := "nix-derivation-handoff, nix-publication-capture, iets-derivation-correspondence") (lean := "Hydra.Store.DerivationReplica.Origin, Hydra.Store.DerivationReplica.observe, Hydra.Store.DerivationReplica.stage, Hydra.Store.DerivationReplica.Receipt.confirms, Hydra.Store.DerivationReplica.Receipt.metadata_eq, Hydra.Agent.realizeFromReplicas")
An exact derivation closure observed at the provisioned evaluation origin allows a worker to recover the same derivation through another store after the origin becomes unavailable. The adapter checks independently configured sources against the original NAR identities and reference table, copies the derivation and verifies the receiving closure. Lean proves agreement for every registered address and usability in a coherent receiving view. The worker then uses its own store for realization. The deployment supplies the origin attribution, preservation of the origin witness, replicas, and local availability between verification and use. The adapter exposes failed source attempts. Placement, storage of the witness, and retry after a build starts belong to the caller.
:::

:::definition "advertised-derivation-staging" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.PublicationEvidence.advertiseAt, Hydra.Store.DerivationReplica.AdvertisedReceipt, Hydra.Store.DerivationReplica.stageAdvertised")
A direct worker can stage a reported derivation using the recursive metadata advertised by a provisioned cache. Only the receiver supplies a contents receipt. The operator binds the cache and store namespace to the intended publisher. The client’s view may include cached metadata. Nix can accept a content address without a signature.
:::

:::theorem "nix-advertised-staging-trace" (parent := "nix-store-backend") (uses := "advertised-derivation-staging, nix-publication-capture") (lean := "Hydra.Store.DerivationReplica.stage_trace, Hydra.Store.DerivationReplica.Observed, Hydra.Store.DerivationReplica.stage_checks, Hydra.Store.DerivationReplica.AdvertisedReceipt.metadata_eq")
A successful staging call uses the same store directory at both endpoints. The source advertises the reported derivation. The worker requests a copy of that derivation between the source check and an independent capture at the configured receiving store. At each endpoint, the adapter passes every path from its first metadata read to Nix verification. A second read agrees with the first. The source command uses `--no-contents`. The receiving command checks contents too, including paths already present. The two tables agree at every address, including hashes, sizes and direct references.
:::

The successful call identifies the source client and arguments supplied to Nix. The returned registration data alone cannot establish that attribution. The source can lack an archive or change between observations. Nix may reuse local data. A completed copy request supplies no measure of bytes transferred.

:::theorem "nix-advertised-staging-closure" (parent := "nix-store-backend") (uses := "nix-advertised-staging-trace, derivation-footprint-estimate") (lean := "Hydra.Store.DerivationReplica.stage_confirms, Hydra.Store.DerivationReplica.AdvertisedReceipt.none_missing, Hydra.Store.DerivationReplica.AdvertisedReceipt.missing_body")
Suppose the receiving store gives a coherent view of its captured table. Then the reported derivation path resolves to the advertised artifact and its entire reference closure is usable there. The proof requires no continuing availability at the source. Using just the two observed tables, the missing registration score is zero.

Keep those tables and the same address resolution but remove one direct dependency from the accepted artifacts. The score remains zero even though the closure is unusable. The deployment must bind the advertisement to the intended evaluator and keep the receiving closure available until use.
:::

:::definition "nix-durable-derivation-origin" (parent := "nix-store-backend") (uses := "nix-verified-derivation-replica") (lean := "Hydra.Store.DerivationReplica.SQLite.openRegistry, Hydra.Store.DerivationReplica.SQLite.Registry.record, Hydra.Store.DerivationReplica.SQLite.Registry.load")
The direct CLI stores the canonical admitted report with its source attribution, exact output selection, and verified closure in a protected SQLite registry. The registry binds its provisioned primary and store namespace. A new recording checks the primary before inserting the witness. A replay uses the first committed witness and rejects a different attribution. Cold recovery checks that binding and the recorded closure before verifying any of the configured sources. Recovery depends on the SQLite file surviving, the primary selector consistently identifying the provisioned origin at capture, and the worker retaining the closure until use.
:::

`hydra-run agent record-origin NIX NIX-STORE ORIGIN STORE-DIR SQLITE DATABASE KEY` reads an admission emitted by `hydra-run schedule`. Feed the same admission to `hydra-run agent from-replicas NIX NIX-STORE WORKER STORE-DIR SQLITE DATABASE KEY ORIGIN [REPLICA ...]` to realize through the supplied stores in order. An empty list uses the primary. With a replica list, the original selector identifies the durable binding and can stay unreachable during staging. Managed gateway workers keep their existing launch and settlement authorities.

### Transferring selected outputs

:::theorem "nix-verified-output-transfer" (parent := "nix-store-backend") (uses := "nix-output-transfer, nix-publication-capture") (lean := "Hydra.Store.VerifiedTransfer.copy, Hydra.Store.VerifiedTransfer.Receipt.confirms, Hydra.Store.VerifiedTransfer.Receipt.metadata_eq")
Given the expected exact identity of a selected output, the adapter checks the realization bundle, captures the verified origin closure, copies through Nix, and verifies the receiving closure against the origin table. A receipt preserves the selected binding and the per-address metadata of both captures. Coherent observations justify usability at the destination. An output path alone supplies no expected NAR identity, and a receipt makes no later retention promise.
:::

:::definition "nix-exact-publication-selection" (parent := "nix-store-backend") (uses := "nix-generated-path-coherence, nix-publication-capture") (lean := "Hydra.Store.PublicationRefinement.exactView, Hydra.Store.PublicationRefinement.exactView_output, Hydra.Store.PublicationRefinement.select, Hydra.Store.PublicationRefinement.Selected.output_origin, Hydra.Store.PublicationRefinement.checkDestination, Hydra.Store.PublicationRefinement.agreesOnRows_lookup")
Resolve reported paths through one origin metadata table in the checked build's store. The path resolution gives an exact NAR identity. A generated step must use that exact identity and a derivation from the checked transcript. Every selected name must appear in the same terminal report. The receiving capture must identify the expected scope and selector, cover precisely those selected roots, and agree with the origin on the metadata and references of every receiving object. Intermediate derivation objects may remain at the origin.
:::

:::theorem "nix-cited-publication-bridge" (parent := "end-to-end") (uses := "nix-exact-publication-selection, attributed-job-publication") (lean := "Hydra.Store.PublicationRefinement.checkDestination_usable, Hydra.Store.PublicationRefinement.checkDestination_scope, Hydra.Store.PublicationRefinement.Selected.cited_realization, Hydra.Store.PublicationRefinement.Selected.cited_publication")
A checked Nix selection and matching receiving capture justify the published outputs of a historical job. The caller establishes that the job requests this root, that its policy admits the fixed origin view and generated derivation classifications, and that the receiving table describes one coherent observation. The proof supplies one joint realization and a closed certificate for the same exact artifacts. This establishes usability at the capture. A retention promise requires further evidence.
:::

### Retaining and releasing GC roots

:::group "retained-publication-implementation"
Retained publication
:::

:::definition "nix-retention-registry" (parent := "retained-publication-implementation") (uses := "nix-publication-capture") (lean := "Hydra.Store.Retention.openLocal, Hydra.Store.Retention.Retained.usable")
The local Nix adapter binds a verified closure to an immutable operation, installs its GC roots, and checks registration and the exact closure again. Process restart recovers unfinished preparations when filesystem state survives. A tombstone prevents new retention for a released operation, and reserved root names exclude delayed installation. The deployment must preserve the registry and its tombstones, protect the root namespace, and supply the same local store and trust configuration. Persistence across power or storage loss requires a further guarantee. Collection before root installation requires exact rematerialization.
:::

:::theorem "nix-publication-recovery" (parent := "retained-publication-implementation") (uses := "nix-exact-publication-selection, nix-retention-registry, artifact-publication, completion-without-publication, store-retention-release") (lean := "Hydra.Store.PublicationRecovery.checkRecovery, Hydra.Store.PublicationRecovery.checkRecovery_destination, Hydra.Store.PublicationRecovery.usable_after_collection_iff, Hydra.Store.PublicationRecovery.endpoint_checks_allow_gap")
Suppose the destination check passed for a selection but the reply was lost. Preserve the receiving capture, operation key and reference under a stable authority. Recovery checks that key and reference, the destination, store namespace, selector, requested observation tag, ordered root paths and receiving metadata. A matching retention observation passes the destination check for the original selection with the requested tag, even if the origin is now offline.

Given a coherent receiving view with fixed declarations and resolutions, removing artifacts preserves usability of the selected outputs exactly when removal misses their joint transitive closure. The proof exhibits a gap in usability by making the accepted set empty between two observations with the same accepted artifacts. The checks establish neither observation timing nor permission to release the source.
:::

:::definition "nix-retained-publication-composition" (parent := "retained-publication-implementation") (uses := "retained-publication-runner, nix-retention-registry, sqlite-evidenced-completion") (lean := "Hydra.Controller.RetainedPublication.nixRetention")
The tested composition uses the local Nix retention registry and SQLite completion evidence. Process restart recovers the exact reference when their state is preserved. The owner of release authority must defer release across outstanding guarded completion and any promised retention period.
:::

:::definition "sqlite-retention-authority" (parent := "retained-publication-implementation") (uses := "managed-publication-retention, sqlite-evidenced-completion") (lean := "Hydra.Completion.SQLiteManagedRetention.openStore")
The opt-in completion history and its reference lifecycle share one SQLite authority. A fresh success checks the exact open reference against the winning grant and requires a recorded confirmation of live retention. Retirement checks whether the staging grant can still resolve, including while its preparation awaits confirmation. After that grant settles or is superseded, the retirement transaction closes new hold admission and reports readiness only after all admitted holds end. Exact historical success remains readable. Keep the history, hold end markers, and close records intact across recovery.
:::

:::definition "managed-nix-publication" (parent := "retained-publication-implementation") (uses := "sqlite-retention-authority, nix-retention-registry, retained-publication-runner") (lean := "Hydra.Controller.ManagedPublication.run, Hydra.Store.Retention.Registry.reserve, Hydra.Controller.ManagedPublication.nixPreparation, Hydra.Controller.ManagedPublication.nixReleaser")
The controller records the immutable reference, stages it with completion authority, then installs and observes its root before resolving. Loss before staging can leave a manifest without a root. An acknowledged retirement names the exact owner. The reclaimer checks that owner against the Nix registry namespace and fences later root installation. An uncertain physical release can retry the same retirement and effect. Nix garbage collection still accounts for independent roots and shared dependencies.

The {bpref "retention-release-authority-refinement"}[correspondence obligation] includes the authority's actual transactions and Nix's root arbitration. Deployments must give each scope an exclusive registry namespace, supply an exact policy for ending holds, and preserve both authorities. The ordinary publication reader exposes a point observation. A workload that needs an interval must explicitly arrange a hold.
:::

:::theorem "managed-release-acknowledgment" (parent := "retained-publication-implementation") (uses := "managed-nix-publication, managed-publication-retention") (lean := "Hydra.Completion.ManagedRetention.reclaim_ready_iff, Hydra.Completion.ManagedRetention.reclaim_blocked, Hydra.Controller.ManagedPublication.nix_reclaim_iff")
If retirement declines release, reclamation returns that status unchanged. Reclamation returns `ready` for an owner exactly when retirement names that owner and the backend then acknowledges release of the same reference for that owner. With the Nix adapter the reference must decode to a handle keyed by the configured namespace, owner key and operation. The release authority must return true for that handle.
:::

The acknowledgment alone leaves physical collection and the safety of other consumers open.

### Handing a named result to another store
%%%
tag := "named-result-handoff"
%%%

Use {ref "named-retention-deployment"}[worker retention] to protect a completed result. For {ref "named-receipt-deployment"}[manual import], arrange the cache upload and carry the evidence to the receiver. Alternatively, provision the same order at both sites and run the {ref "named-delivery-deployment"}[delivery command]. It coordinates the upload and receiving checks for one selected output. The {ref "scheduled-niks3-checks"}[niks3 example] exercises both routes.

:::definition "named-worker-retention" (parent := "retained-publication-implementation") (uses := "headless-named-realization-consumer, managed-nix-result-recovery, nix-retention-registry") (lean := "Hydra.Completion.ResourceReservedSQLite.recordedGrant, Hydra.Controller.NamedRetention.retain")
The worker’s `--retain-named` command checks the winning named SQLite grant, its successful terminal assignment and a retired, quiescent claim at the original execution boundary. It relies on that trusted boundary to recover the joined result, checks the selected output and verifies its current local closure. The registry binds an indirect root to the ledger history, request and generation. A retry can require the same reference.

By default, collection can remove the output before this command runs. A successful check establishes local retention under the registry's rules. It neither settles a charge nor publishes the output to a browser or another store.
:::

:::definition "named-output-handover" (parent := "retained-publication-implementation") (uses := "named-worker-retention, managed-local-nix-execution") (lean := "Hydra.Agent.NixExecutionBoundary.OutputRoot.reserve, Hydra.Agent.NixExecutionBoundary.OutputRoot.check, Hydra.Agent.NixExecutionBoundary.OutputRoot.present, Hydra.Agent.NixExecutionBoundary.OutputRoot.release, Hydra.Store.Retention.Registry.withRetained, Hydra.Store.Retention.Registry.observeReference, Hydra.Controller.NamedRetention.retain")
A named SQLite worker can set `managedNix.retentionDirectory` to the absolute path of its retention registry. In this mode, after admission and successful derivation inspection, the executor reserves a separate fresh directory for that occurrence under the execution boundary. The build uses `--out-link` there. A protected success requires the selected output's link to be registered with Nix for the learned path. The retained success records the protection mode. Recovery requires that same mode.

The `--retain-named` command requires the configured registry path. It verifies the closure and installs or recovers the registry root. Under the lock shared with registry release, it checks the exact binding and active roots again before removing the provisional link. An interruption can leave both roots in place. If the provisional link is already absent, a retry needs the exact active registry binding. A manifest alone cannot supply it.

Keep one fixed, operator-controlled registry history and local store per execution boundary. Preserve the ledger, boundary, reserved directories and registry across restarts. Protection begins when Nix registers the provisional root. It relies on Nix honoring registered roots and on exclusive control of the links. An uncertain build can leave a link behind. The first NAR observation can still follow completion. This mechanism does not detect earlier replacement or protect against storage loss.
:::

:::definition "named-receipt-recovery" (parent := "retained-publication-implementation") (uses := "named-worker-retention, nix-retention-registry, nix-publication-capture") (lean := "Hydra.Store.PublicationEvidence.checkAdvertisement, Hydra.Store.NamedReceipt.encode, Hydra.Store.NamedReceipt.decode, Hydra.Store.NamedReceipt.Claim.key, Hydra.Store.NamedReceipt.Claim.destination, Hydra.Store.NamedReceipt.receive, Hydra.Store.NamedReceipt.observe")
An operator can carry the worker’s full receipt and separately selected reference to another store. Protect their association with the intended ledger, request and generation. A registry reference identifies a binding but cannot authenticate the receipt. The receiver checks the reference, one selected artifact and its closure. It derives a local key from the worker key and binds the destination to the worker reference.

For a new or pending binding, `--receive-named` compares the cache’s advertised closure with the authenticated worker receipt and checks Nix trust without reading archive contents. Nix can reuse local paths during the copy. The receiver checks Nix trust locally and compares verified local contents and declared direct references against the worker evidence before requesting retention. This says nothing about whether the cache can still serve a reused archive. A failed attempt can leave unrooted paths. With the same registry and store, a retry can recover a matching active binding without the cache. A missing root can leave a pending binding that another receive can repair. A released binding or one that disappears between lookup and observation causes the command to fail.

Keep the receiver’s own reference. With that reference and the original worker evidence, `--observe-received` checks active retention locally without contacting the cache or reinstalling a missing root. Neither command changes job completion or releases the worker’s root.
:::

:::theorem "named-receipt-handoff" (parent := "retained-publication-implementation") (uses := "receipt-handoff-session, named-receipt-recovery") (lean := "Hydra.Store.NamedReceipt.Handoff.request, Hydra.Store.NamedReceipt.Handoff.answer, Hydra.Store.NamedReceipt.Handoff.Corresponds, Hydra.Store.NamedReceipt.Handoff.receive_returns, Hydra.Store.NamedReceipt.Handoff.observe_returns, Hydra.Store.NamedReceipt.Handoff.other_source")
Each successful Lean receive or observe call yields a possible projected acknowledgment and a legal caller trace. The subject fixes the source operation, worker reference, receiving directory, selected roots and all closure metadata lookups. An acknowledgment for a different worker reference cannot answer this request even for the same artifact. Observation also checks the supplied receiving reference byte for byte.

The caller must authenticate the worker receipt and select the receiver. A directory can recur on another host. The worker key identifies the ledger history, request and generation. Attribution to a named output, grant assignment and delivery attempt remains external. The {bpref "receipt-handoff-retry"}[retry argument] assumes the registry preserves the installed binding. These return laws leave physical message delivery, observation freshness and later availability open.
:::

:::theorem "saved-receipt-recheck" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Store.NamedReceipt.Handoff.matchesReport, Hydra.Store.NamedReceipt.Handoff.Saved, Hydra.Store.NamedReceipt.Handoff.checkSaved, Hydra.Store.NamedReceipt.Handoff.Saved.ack, Hydra.Store.NamedReceipt.Handoff.Saved.corresponds, Hydra.Store.NamedReceipt.Handoff.recheck, Hydra.Store.NamedReceipt.Handoff.recheck_returns")
A caller can ask `hydra-worker --recheck-received DIRECTORY RECEIPT.json SOURCE_REFERENCE SAVED.json` to validate a saved receiving report against trusted worker evidence and observe the same binding locally. The saved JSON value must match the selected closure and a canonical reference for the intended registry. A successful recheck admits both exchanges in the caller model with the same receiving reference. The live reply carries its own observation tag.

A stale report from a replaced registry at the same directory can pass the first check and fail the live observation. Changing only the nonempty tag need not invalidate the binding. The checks leave the prior response's origin and occurrence open. The caller still chooses the receiving authority, authenticates and transports evidence, provisions any transfer source and persists the report.
:::

:::theorem "named-receipt-active-retry" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff, publication-capture-calls") (lean := "Hydra.Store.NamedReceipt.Handoff.Tagged, Hydra.Store.NamedReceipt.Handoff.active_capture, Hydra.Store.NamedReceipt.Handoff.observe_active, Hydra.Store.NamedReceipt.Handoff.receive_retry, Hydra.Store.NamedReceipt.Handoff.receive_released, Hydra.Store.NamedReceipt.Handoff.observe_inactive")
Suppose receive returned locally but the caller lost the reply. Retry with the same authenticated claim and receiving registry. Assume the original reference decodes to its handle. If the retry generates a tag, finds that reference and observes active retention with the exact root and matching metadata, it returns the same reference with this retry’s tag for any transfer source. The reply fits the projected handoff and caller session.

A successful local observe matched the historical binding and read active retention with its own tag. In both cases the registry performed a destination capture against the recorded table. Tags can repeat. A deployment must still justify the capture’s coherence and correlate the response with the call.

Release can intervene between a historical match and the active check. If that check reports release, both commands return an inactive error at the end of the read. Receive stops before copying or installing. Observe also refuses pending or missing bindings. A receive that saw a pending binding may already have copied paths by the time installation discovers release. The calls acquire locks separately. An earlier positive reply may arrive after release.
:::

### Delivering one retained output

:::definition "named-delivery-controller" (parent := "retained-publication-implementation") (uses := "named-receipt-handoff") (lean := "Hydra.Controller.NamedDelivery.Order, Hydra.Controller.NamedDelivery.Order.check, Hydra.Controller.NamedDelivery.prepare, Hydra.Controller.NamedDelivery.perform, Hydra.Controller.NamedDelivery.Request.accept, Hydra.Controller.NamedDelivery.Session.send, Hydra.Controller.NamedDelivery.Session.run, Hydra.Controller.NamedDelivery.deliver")
The issuer must authenticate the link from the worker report to the job, selected output and winning assignment. Two outputs can have the same contents. The worker key alone identifies only the ledger history, request and generation. The controller checks the source reference and rejects a known output path that disagrees with the report. When the descriptor omits the path, the controller relies on the issuer for that association.

With no receiving reference, the controller probes first. Only a matching request for publication in the probe reply permits an upload. The controller asks for installation only after the publisher succeeds. With a known reference it asks only for observation. A refusal ends the attempt. A lost reply leaves the effect uncertain. Retry the same order with the original worker report.
:::

:::definition "named-delivery-registration" (parent := "retained-publication-implementation") (uses := "web-named-queue, named-report-checkpoint, named-queue-pin-observation") (lean := "Hydra.Controller.NamedDelivery.SQLite.Registration.read")
For a scheduled SQLite run, the issuer looks up the project, jobset and trigger, checks the invocation and selects one registered intent by segmented job name and output. It requires a pinned source, matching ledger history, worker scope and limits, and one successful evaluator grant matching an enrolled alternative. The producer must use the registered attempt.

The first checkpointed answer for that name must be positive at the cited ordinal and contain the selected output exactly once. The issuer reconstructs the registration evidence from the grant, answer and retained placement policy and compares the bytes, including the worker offers. A later report for the same name cannot substitute for the first. If registration committed ahead of the checkpoint, retry after the report sweep advances. The evaluator need not have finished.

This adapter relies on protected, unforked histories and faithful report checkpoints across separate reads. The resulting offers still require a winning worker result.
:::

:::theorem "named-delivery-worker-read" (parent := "retained-publication-implementation") (uses := "named-worker-retention, named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.SQLite.Worker.read_winner")
A successful worker read traces the scoped terminal dispatch, the managed selection check for its exact original proposal at the winning assignment, and a live observation of the supplied retention reference. The returned report covers the selected path under the key for that history, request and generation. The ledger checks bracket these calls. No active scheduler hold is required.

Two generations can retain identical output bytes under different keys. Using the other generation’s reference fails even while its root is live. A replacement grant can still justify retention. Scheduled issuance requires the registered offer with no predecessor.

This traces successive calls. It assumes faithful SQLite, launch and registry histories and a coherent store. The managed boundary interprets the saved transcript. The read does not prove that the original report was authentic, bind it to a job name by itself or promise continuing protection. The issuer compares the current observation with the original receipt and checks the citation separately.
:::

:::theorem "named-delivery-attribution" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Issue.Offer, Hydra.Controller.NamedDelivery.Issue.Citation, Hydra.Controller.NamedDelivery.Issue.Winner, Hydra.Controller.NamedDelivery.Issue.Target, Hydra.Controller.NamedDelivery.Issue.assemble, Hydra.Controller.NamedDelivery.Issue.attributed")
Successful assembly matches the requested job segments and output to the supplied citation. The winner agrees on ledger history, launch scope, request and generation. Its operation, claimant and entire descriptor occur together in one registered alternative. The parsed launch agrees with the cited derivation, output and optional path. The joined result supplies the actual path, which must match any known path and the retained root.

For a floating output, the {bpref "named-delivery-controller"}[order check] alone can accept a descriptor for `dev` in place of `out`. Assembly rejects that substitution even if the supplied alternatives and winner both contain the wrong descriptor. The order keeps the original report and target. The worker observation must agree on source reference, root and every closure entry, including dependencies. Its tag may differ.

The readers must tie the citation to the intended run and the winner to a successful assignment and worker observation. The assignment comes from the winner alone. Preserve the issuance record and protect these inputs.
:::

:::definition "named-delivery-issuance" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-registration, named-delivery-worker-read") (lean := "Hydra.Controller.NamedDelivery.Issuance.Selection, Hydra.Controller.NamedDelivery.Issuance.Request, Hydra.Controller.NamedDelivery.Issuance.read, Hydra.Controller.NamedDelivery.Issuance.run")
`hydra-worker --issue-named` ties one scheduled selection to a delivery order. Under a local lock the issuer checks the registration and worker evidence, assembles the order and saves the request, citation, report reference and order together before exporting the order. A retry checks the live evidence again. A new observation tag can validate the original receipt. Replacing that receipt or changing the receiver fails.

If export stops after saving the record, an agreeing retry can recreate the missing order. An order alone cannot recover the attribution. For example, `["early.job"]` and `["early", "job"]` can name separate occurrences of the same work. Preserve the issuer’s record even when the orders coincide.

This requires protected local inputs and histories, exclusive file names, cooperating writers, atomic rename and preservation of the first record. The checks span several reads. They neither authenticate the operator nor deliver the result.
:::

:::theorem "named-delivery-confirmation" (parent := "retained-publication-implementation") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Ack.valid, Hydra.Controller.NamedDelivery.Ack.pinned, Hydra.Controller.NamedDelivery.confirmed")
For a prepared session, every typed acknowledgment has a canonical receiving reference. Its handle fixes the receiving directory, a key derived from the worker key and a destination derived from the worker reference. Its report matches the selected root and the worker’s full closure metadata. Any previously supplied receiving reference agrees exactly.

A respondent could echo a new challenge with an old report. The {bpref "named-delivery-echo"}[reply check] alone cannot establish a current observation. Authenticate the channel and both peers.
:::

:::theorem "issued-delivery-report" (parent := "retained-publication-implementation") (uses := "named-delivery-attribution, named-delivery-confirmation, named-delivery-session") (lean := "Hydra.Controller.NamedDelivery.Issue.delivered_report, Hydra.Controller.NamedDelivery.Issue.pinned_retry, Hydra.Controller.NamedDelivery.Issue.substitute_job")
For an assembled order, a successful {bpref "named-delivery-session"}[delivery] returns a report matching the worker observation at issuance, including the resolved output path and every closure entry. If the citation specifies an output path, it agrees. The order accepts the receiving reference decoded from the report.

If a successful retry uses the reference checked from the first successful delivery, both reports name that reference and match the same held closure. Their observation tags can differ. Without the pin a different receiving reference can pass. A trusted receiver must establish current possession because an old report in a matching reply can pass these checks.

For example, changing both job names from one segment `a.b` to two segments `a` and `b` preserves the assembled order. Keep the protected citation to distinguish the jobs.
:::

:::theorem "named-receiver-probe" (parent := "retained-publication-implementation") (uses := "named-receipt-active-retry, saved-receipt-recheck") (lean := "Hydra.Store.NamedReceipt.Handoff.Bound, Hydra.Store.NamedReceipt.Handoff.checkBound, Hydra.Store.NamedReceipt.Receiver.checkReport, Hydra.Store.NamedReceipt.Receiver.probe, Hydra.Store.NamedReceipt.Receiver.probe_returns, Hydra.Store.NamedReceipt.Receiver.openCall")
A successful local probe can request publication only when it received no reference. Every positive report encodes the result of a local observation using the supplied reference when present. If a known reference matches the historical record but the managed root has disappeared, observation fails. That failure cannot authorize another upload. Neither a refusal nor a failed observation establishes release or absence.
:::

The `--serve-named-receiver` listener binds one order to the receiving key before serving calls. It refuses an existing binding without the corresponding order record. Before replying it saves the first confirmation. Even if that reply is lost, the next probe observes the saved reference.

Without a known reference, the receiver can request publication for an absent binding or a matching preparation without a managed link. It checks for release, conflicts and read errors. Installation rechecks the order and registry after copying outside the local locks. Two callers can copy twice. A concurrent release can leave imported bytes without a root.

The {bpref "named-delivery-session"}[sender’s session] requires a probe before upload and successful publication before installation. On each valid call the receiver checks its provisioned order and current local state. It requires no transcript of an earlier probe.

:::definition "named-delivery-command" (parent := "retained-publication-implementation") (uses := "named-delivery-confirmation, named-receiver-probe") (lean := "Hydra.Controller.NamedDelivery.Command.sender, Hydra.Controller.NamedDelivery.Command.listener, Hydra.Controller.NamedDelivery.Command.publish, Hydra.Controller.NamedDelivery.Command.run")
The sender’s `--deliver-named` command saves the order before the first probe. Only a request for publication triggers a live check of the worker’s root, reference and closure followed by the configured publisher’s `push` command. A successful push alone cannot confirm receipt. The sender keeps the first checked confirmation and returns the report checked on this attempt. With a saved confirmation, `--check-named-delivery` asks the receiver to observe the same reference without reading the worker store or contacting the cache.

Preserve the sender file and the receiver’s order record, registry and release markers across restarts. Losing the registry history can hide a prior release. Keep the store identities, cache route, per-key locks and atomic file replacement under operator control. Protect the source through confirmation. Neither delivery nor rechecking releases a root.
:::

### When are all the outputs available together?

:::theorem "retained-job-transfer" (parent := "end-to-end") (uses := "attributed-job-publication, retained-routes, addressed-closure-certificate") (lean := "Hydra.JobPublication.DestinationObservation.resolved, Hydra.JobPublication.Transfer, Hydra.JobPublication.Transfer.exact, Hydra.JobPublication.retained_citation, Hydra.JobPublication.missing_address")
Fix a cited job, its input observation and one admitted answer for the requested output names. The citation alone can admit several answers. A transfer certificate covers the chosen roots with a set of artifacts accepted by the receiver. For each certified artifact both stores declare the same reference addresses, and each address resolves at both stores to the same certified identity.

The certificate can include unrelated artifacts. The reachable closures are equal and the receiver can use the roots. Comparing resolved edges alone would miss a receiver that accepts the same objects but declares an extra dependency that fails to resolve.

Suppose such a certificate relates one historical worker observation to the designated receiving route at every promised time. Then the receiver publishes that same answer throughout the interval and keeps the exact closure promise. No later worker observation is required.
:::

:::theorem "named-receipt-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-recovery, retained-job-transfer, nix-exact-publication-selection") (lean := "Hydra.Store.NamedReceipt.Confirmed.key, Hydra.Store.NamedReceipt.Confirmed.destination, Hydra.Store.NamedReceipt.Confirmed.roots, Hydra.Store.NamedReceipt.Confirmed.metadata_eq, Hydra.Store.PublicationRefinement.agreesOnRows_of_sameMetadata, Hydra.Store.PublicationRefinement.transfer_of_receipt, Hydra.Store.PublicationRefinement.named_receipt_transfer")
Suppose each table describes one store observation. All its captured rows must be accepted together, resolve at their own paths and carry exactly the declared references. Matching every receiving row to its origin metadata then gives a transfer certificate for the receipt’s roots. A confirmed named receipt fixes the receiving key and destination, preserves one exact root and equates metadata lookup at every address, including dependencies.

To apply {bpref "retained-job-transfer"}[the interval result], authenticate the worker evidence and tie the selected root to the chosen answer. A single receipt covers only that root and its closure. Establish coverage for all selected outputs and coherence at the original capture and every promised receiving observation. One confirmation cannot establish continuous protection through collection or independence from a worker failure.
:::

:::theorem "named-output-set-transfer" (parent := "retained-publication-implementation") (uses := "named-receipt-transfer, nix-cited-publication-bridge, retained-job-transfer") (lean := "Hydra.JobPublication.Transfer.range_iff, Hydra.JobPublication.separate_transfers, Hydra.Store.PublicationRefinement.Selected.named_transfer")
Fix one checked Nix selection. For each requested output name, supply a confirmed worker claim at that output’s path. The selection’s origin table and all worker claims must describe one coherent worker observation. Path agreement then fixes the exact artifact, including its NAR hash and size. If all receiving tables describe one coherent receiving observation, the individual certificates combine into a transfer of the whole selection, including shared dependencies.

Tie the selection to an accepted job and its realization policy using the {bpref "nix-cited-publication-bridge"}[historical citation]. Applying the {bpref "retained-job-transfer"}[retention result] requires a joint transfer at each promised observation. The deployment must authenticate the claims, attribute each to its job and output, and identify the receiving store. It must establish common observations, for example through overlapping retention with stable contents and references.

A receiver can hold only the first output at one observation and only the second at the next. Both individual transfers succeed. Even with no dependencies, neither observation supplies the pair.
:::

:::theorem "joint-capture-transfer" (parent := "retained-publication-implementation") (uses := "joint-observation-exchange, publication-capture-calls, nix-cited-publication-bridge, named-receipt-transfer") (lean := "Hydra.Store.PublicationRefinement.Joint.Query, Hydra.Store.PublicationRefinement.Joint.check, Hydra.Store.PublicationRefinement.Joint.capture_iff, Hydra.Store.PublicationRefinement.Joint.roots_eq, Hydra.Store.PublicationRefinement.Joint.missing, Hydra.Store.PublicationRefinement.Joint.transfer")
The caller retains a checked selection from one terminal bundle, the expected destination, observation label, store directory and selector. Given a successful Nix capture, the projected exchange admits that receipt exactly when the capture arguments match this scope, both stores share a path namespace, the captured root set equals the selected artifacts and every receiving row agrees with the origin table. The order of roots is immaterial. Two output names may select the same artifact.

Suppose `out` and `dev` select distinct artifacts. A receipt listing only one as a root cannot complete this exchange, even if a second receipt lists the other under the same observation label. An accepted joint capture with coherent origin and receiving observations establishes a transfer of the whole selection and its dependencies.

The caller’s selection fixes the mapping from names to artifacts. Swapping two names can leave the same root set. The deployment must authenticate the request and response, associate the receipt with the intended capture and establish that its rows were available together. Comparing labels or collecting separate replies cannot establish those facts. A previously accepted receipt can still pass after collection. Later availability requires {bpref "nix-publication-recovery"}[fresh evidence or continued protection].
:::

### Store assumptions still to establish

:::theorem "nix-store-refinement" (parent := "nix-store-backend") (uses := "nix-store-queries, reference-closure, nix-publication-capture") (tags := "open-obligation")
*Open obligation.* Interpret successful reference and requisite queries as the immediate reference relation and its reflexive transitive closure. Establish completeness for the queried objects.
Relate the checked paths and their complete outgoing references to one observation in the selected store. The {bpref "nix-cited-publication-bridge"}[publication bridge] derives usability from a matching receiving capture and these coherence premises. A proof using queries taken at different times needs a store guarantee that lets those results be combined. For example, a retained root suffices when the store also keeps its requisite closure accessible while the root is retained. If the caller asks for availability over an interval, establish a usable observation throughout that interval.
:::
