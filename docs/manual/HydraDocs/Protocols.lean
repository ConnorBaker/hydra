import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraDeliveryLaws.Protocol.NamedDelivery
import HydraAdmissionLaws.LiveAdmission
import Cslib.Languages.Mech.Choreography.Basic
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryLaws.ReconciliationTrace
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraQueueLaws.ReportMaterialization.Streaming
import HydraAdmission.ReservationGrantTrace
import HydraWorker.WorkerDispatch
import HydraQueueLaws.WorkerDispatch.Projected
import HydraQueueRpcLaws.BuildIngress
import HydraSemantics.TwoStageLedger
import HydraTransportLaws.Grpc.Unary
import HydraIngestion.ReportDelivery
import HydraIngestion.ReportStream
import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import HydraSessions.AuthorityCall
import HydraSessions.AsyncAuthorityCall
import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
import HydraSessions.AuthorityCall.Projection
import HydraSessions.AuthorityCall.Unary
import HydraEvaluationLaws.Execution.CausalAdmission
import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
import HydraCompletionLaws.Execution.Persistence
import HydraAuthoritySession.Execution.Protocol.CompletionSession
import HydraAuthorityLaws.Execution.ExecutionAuthority
import HydraSessions.Dialogue
import HydraSessions.Discovery
import HydraSessions.DiscoveryProjection
import HydraEvaluationSession.Protocol.EvaluationPages
import HydraEvaluationSession.Protocol.EvaluationPrelaunch
import HydraRegistryLaws.Protocol.EvaluationRecovery
import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraWorkerSession.Protocol.EvaluationSettlement
import HydraWorkerSession.Protocol.ManagedProgress
import HydraEvaluationSession.Protocol.EvaluationShard
import HydraEvaluationSession.Protocol.EvaluationStart
import HydraEvaluationSession.Protocol.EvaluationSweeps
import HydraEvaluationLaws.Protocol.EvaluationStartEdit
import HydraSessions.JointObservation
import HydraJobsetSession.Protocol.JobsetGateway
import HydraJobsetLaws.Protocol.JobsetGateway.Handler
import HydraJobsetSession.Protocol.JobsetGateway.Service
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.Endpoint
import HydraWebGatewayLaws.Http.Pipeline
import HydraWebGatewayLaws.Http.Historical
import HydraPlacementRpcLaws.Grpc.Upload.History
import HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core
import HydraRegistryLaws.Protocol.JobsetRegistration
import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import HydraRegistryLaws.Protocol.JobsetRegistryRead
import HydraWorkerLaws.Protocol.NamedAuthority
import HydraPlacementRpcLaws.Grpc.Upload
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraDeliverySession.Protocol.NamedDelivery
import HydraEvaluationSession.Protocol.PagedReportDelivery
import HydraPlacementSession.Protocol.Placement
import HydraPlacementLaws.Protocol.Placement
import HydraPlacementSession.Protocol.Placement.Service
import HydraPlacementSession.Protocol.PlacementUpload
import HydraPlacementLaws.Protocol.PlacementUpload
import HydraSessions.Progress
import HydraEvaluationSession.Protocol.RangeSession
import HydraEvaluationSession.Protocol.RangeSession.Global
import HydraRegistryLaws.Protocol.ReportMaterialization
import HydraSessions.ReceiptHandoff
import HydraSessions.ReceiptHandoff.Retention
import HydraSessions.RequestReply
import HydraAuthoritySession.Protocol.ReservationGrant
import HydraElasticityLaws.WarmPool.Pressure
import HydraElasticitySession.Protocol.WarmPool
import HydraElasticityLaws.Protocol.WarmPool.Fleet
import HydraElasticityLaws.Protocol.WarmPool.Inspection
import HydraWorkerSession.Protocol.WorkerControl
import HydraWorker.Protocol.WorkerControl.ColdResult
import HydraWorkerSession.Protocol.WorkerControl.Exchange
import HydraWorkerSession.Protocol.WorkerControl.Scoped
import HydraDocs.Diagrams.RangeData
import HydraDocs.Diagrams.Render
import HydraDocs.Diagrams.SessionData
import HydraSessions.AuthorityCall.Reply
import VersoBlueprint
import VersoManual
import HydraDirectoryLaws.ExecutorDirectory

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Protocols and sessions" =>
%%%
tag := "protocols"
file := "Protocols"
%%%
A *choreography* specifies communication among roles; *endpoint projection* derives each role’s program; a *local session* specifies legal transitions and evidence for one participant. The {ref "protocol-guide"}[matrix] distinguishes projected endpoints, local sessions, and adapter checks. Matching a trace alone cannot establish delivery or commitment.

# Which exchanges are checked?
%%%
tag := "protocol-guide"
%%%

:::table +header
* * Exchange
  * Checked property
  * Required evidence
* * {ref "jobset-gateway-protocol"}[Trigger]
  * {bpref "protected-registration-read"}[Replay of a protected run]
  * {bpref "native-trigger-registry-refinement"}[Serving history]
* * {ref "jobset-gateway-protocol"}[Run history]
  * {bpref "http-gateway-dispatch"}[Follow a handle] to a {bpref "http-gateway-dispatch"}[checked reply]
  * {bpref "jobset-gateway-transport-refinement"}[Preserve the handle and original selections]
* * {ref "build-ingress-protocol"}[Build ingress]
  * {bpref "build-ingress-retry"}[Retry either call] and {bpref "build-ingress-receipt-recovery"}[recover the receipt for a saved submission]
  * {bpref "build-ingress-transport-refinement"}[Read the retained registration]
* * {bpref "early-dispatch-trace"}[Discovery]
  * Projected endpoints permit dispatch before seal
  * {bpref "discovery-session-refinement"}[Membership and authority]
* * {ref "evaluation-start-protocol"}[Start]
  * {bpref "evaluation-report-before-start-reply"}[Reports can precede replies]
  * {bpref "evaluation-start-transport-refinement"}[Common journal history]
* * {ref "remote-evaluation-protocol"}[Report pages]
  * {bpref "ordered-report-checkpoint"}[Ordered checkpoint] for {ref "report-registration-protocol"}[registration]
  * {bpref "ordered-runtime-retry"}[Stable retry bindings]
* * {ref "placement-protocol"}[Placement]
  * {bpref "snapshot-placement-service"}[Feasible advice]
  * {ref "reservation-grant-protocol"}[Grant] before dispatch
* * {bpref "worker-completion-session"}[Completion]
  * Local paths preserve {bpref "worker-completion-paths"}[issued identity]
  * {bpref "completion-session-refinement"}[Commit history]
* * {bpref "executor-directory"}[Executor routes]
  * {bpref "executor-registration"}[A committed change makes exact retries stale]
  * Same identity and nondecreasing role revision
* * {ref "worker-control-protocol"}[Worker]
  * Matched calls explain {bpref "worker-advance-projection"}[one cache observation]
  * {bpref "controller-worker-trace-refinement"}[Continuity across replacement]
* * {ref "worker-scaling-protocol"}[Activation]
  * Reopening matches the {bpref "warm-pool-fleet-turn"}[reported instance]
  * Trusted provider and {bpref "named-authority-exchange"}[instance claim]
* * {ref "dispatch-reconciliation-protocol"}[Dispatch recovery]
  * {bpref "dispatch-reconciliation-paths"}[Worker messages] preserve generation and assignment
  * {bpref "database-failover-refinement"}[Authority continuity]
* * Notification replay
  * {bpref "replay-unacknowledged-delivery"}[Retry and settlement] from surviving journal records
  * {bpref "notification-backend-refinement"}[Journal continuity and faithful replies]
* * {ref "receipt-handoff"}[Retention]
  * Controller calls match {bpref "named-delivery-session"}[single-output exchanges]
  * Live receiving check
* * {ref "joint-observation-protocol"}[Joint observation]
  * {bpref "joint-observation-exchange"}[One certificate]
  * {bpref "retained-selection-transfer"}[Coherent receiving view]
:::

## Reading a proof and its diagram

* *Trace.* Sequence diagrams show selected communications ({bpref "named-delivery-session"}[sender] orders three calls; {bpref "projected-dialogue"}[range and upload projections] assume a shared transcript); acceptance requires payload checks.
* *State.* Phase diagrams omit state arguments and guards ({bpref "placement-upload-session"}[Finish] requires every input row; {bpref "worker-scoped-trace"}[route projection] assumes aligned routing).
* *Effect.* Acknowledgments can leave commitment uncertain; {ref "protocol-progress"}[progress] requires separate service assumptions.

# Choreography model

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Choreography, Hydra.Protocol.Dialogue.exchange, Hydra.Protocol.Dialogue.network")
CSLib Mech specifies local computations, messages and branch selections in one global program.
:::
The pinned module lacks asynchronous communication and recursive procedures ([CSLib Mech](https://api.cslib.io/docs/Cslib/Languages/Mech/Choreography/Basic.html), [TraceEq](https://api.cslib.io/docs/Cslib/Foundations/Semantics/LTS/TraceEq.html), [Mech](https://arxiv.org/html/2607.15174v1), [Nyarlathotep](https://arxiv.org/html/2611.24649v1)).
:::theorem "projected-dialogue" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Dialogue.endpoint_projection, Hydra.Protocol.Dialogue.trace, Hydra.Protocol.Dialogue.completed_trace")
Projecting a finite transcript onto both roles delivers the whole transcript in order from arbitrary stores; every finite run delivers a prefix, and joint termination requires exactly the prescribed communications (receive stores values without comparison, so {bpref "evaluation-report-before-start-reply"}[separate transcripts] can disagree).
:::

## What survives a lost reply?

:::definition "authority-call-session" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.exchange, Hydra.Protocol.AuthorityCall.serviceLts, Hydra.Protocol.AuthorityCall.endpointLts")
Global request–reply choreography and projected service and endpoint labelled transition systems for a single authority call.
:::

:::theorem "authority-call-exchange" (parent := "protocols") (uses := "mech-syntax, authority-call-session") (lean := "Hydra.Protocol.AuthorityCall.service_completed_trace, Hydra.Protocol.AuthorityCall.exchange_trace, Hydra.Protocol.AuthorityCall.completed_trace")
From any service cell, each permitted reply admits a terminating synchronous exchange retaining request and reply; deterministic operations fix the reply, though the service cell cannot attest successor commitment.
:::
:::theorem "unary-caller-projection" (parent := "protocols") (uses := "authority-call-exchange, snapshot-placement-service") (lean := "Hydra.Protocol.AuthorityCall.projected_iff, Hydra.Protocol.AuthorityCall.answered_iff, Hydra.Protocol.AuthorityCall.acceptsBy_sound_iff")
Projecting terminating synchronous exchanges yields exactly the local caller's accepted traces (`no_second_request`, `answered_iff`); checking by key is sound iff equal keys imply identical reply sets (`acceptsBy_sound_iff`).
:::
:::definition "authority-call-network" (parent := "protocols") (uses := "authority-call-session") (lean := "Hydra.Protocol.AuthorityCall.caller, Hydra.Protocol.AuthorityCall.network")
Local unary caller session and asynchronous cut-and-retry network transition system over an authority cell.
:::
:::theorem "authority-call-retry" (parent := "protocols") (uses := "authority-call-network") (lean := "Hydra.Protocol.AuthorityCall.trace_projection, Hydra.Protocol.AuthorityCall.cut_hides_application, Hydra.Protocol.AuthorityCall.recovered_reply_trace")
Retaining the request across cuts, every finite network trace projects to a legal caller trace; cuts before and after application match, and delivered answers reflect applying the request to some reachable state.
:::
:::definition "dependent-authority-call-session" (parent := "protocols") (uses := "authority-call-session") (lean := "Hydra.Protocol.AuthorityCall.Dep.exchange, Hydra.Protocol.AuthorityCall.Dep.serviceLts, Hydra.Protocol.AuthorityCall.Dep.caller")
Request-indexed authority choreography, projected endpoint service transition system and local caller session where the reply type depends on the submitted request.
:::

## Changing an executor route

A fixed deployment can supply routes directly. For a mutable {bpref "executor-directory"}[directory], a worker or an operator could act as registrar. The registrar submits the directory identity, executor role, expected revision and proposed change. The directory checks the caller’s policy before invoking its provider.

{choreography_sequence HydraDocs.ChoreographyDiagramData.executorRegistration "One executor route change and its Boolean reply"}

:::theorem "executor-registration" (parent := "protocols") (uses := "executor-directory, unary-caller-projection, authority-call-retry") (lean := "Hydra.Protocol.ExecutorRegistration.applied_iff, Hydra.Protocol.ExecutorRegistration.projected_success_iff, Hydra.Protocol.ExecutorRegistration.retry_after_commit")
At a fixed snapshot, the projected caller can observe success exactly when policy permits the request, identity and role revision match, and any drain or withdrawal targets an existing entry. Registration may add or replace a route, preserving directory identity, consuming one revision on success, and keeping other roles unchanged.

If the change commits and its reply is lost, every answered retry of the same request returns false while replacements preserve identity and the role’s revision never decreases; for an occupied role, a failed drain retry cannot distinguish a committed drain from a competing withdrawal without reading the current entry.
:::

Read the current entry to learn which route is recorded. A {bpref "jobset-registration-protected-replay"}[trigger retry] can instead recover the original run because the registry retains its binding. Adapters must justify caller authentication, the order of actual calls and reads across controllers, and where a connection cut occurred.

# Jobset gateway
%%%
tag := "jobset-gateway-protocol"
%%%

:::group "jobset-gateway-protocol"
Jobset gateway exchanges
:::

The gateway checks command and reply correlation. Durable replay requires the registry to preserve the trigger binding across retries, including {ref "scheduled-cross-host-checks"}[gateway restart after a lost HTTP reply].

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "standing-policy-reconciliation, dependent-authority-call-session") (lean := "Hydra.Protocol.JobsetGateway.caller, Hydra.Protocol.JobsetGateway.exchange, Hydra.Protocol.JobsetGateway.endpointLts")
Read commands cover `List`, `Operations` (listing, roles, limits/usage), `Steps` (latest visible run per jobset), `Read` (unknown/empty/latest), `Catalog` (paged visible invocations with winning grant), `History` / `History page` (bounded handles), `Job page` (segmented names per run), `Run` (project/jobset/epoch/run lookup), and `Log` (optional step/build diagnostics). Mutating commands cover `Trigger` (name, force, optional occurrence ID; durable replay vs conflict/exhaustion) and `Restart` (scoped parent handle, force, occurrence ID; child has strictly greater run number and distinct epoch).
:::

{session_table HydraDocs.SessionDiagramData.jobsetGatewayTable "Each gateway command starts a separate caller session. Operations and Steps can observe different runs."}

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.JobsetGateway.exchange_trace, Hydra.Protocol.JobsetGateway.detail_matches, Hydra.Protocol.JobsetGateway.cut_ends")
For a command and observation satisfying the supplied relation, the projected CSLib endpoints can exchange both synchronously and terminate. A typed read fixes the project and jobset of every present detail; a delivered reply completes the two-event session, while a cut ends it after the request alone and can leave a trigger’s effect unknown.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jobsetHistory "For project p and jobset n, the caller selects a nonblank epoch and run number from the returned history. The second exchange can still report absence."}

The result type permits a durable replay for an anonymous trigger. The {bpref "http-gateway-dispatch"}[handler] checks the decoded command before returning a result.

:::theorem "jobset-gateway-checked-reply" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.checkedRead_observed_iff, Hydra.Protocol.JobsetGateway.checkedTrigger_registered_iff, Hydra.Protocol.JobsetGateway.checked_exchange")
A present detail or history passes exactly when the project and jobset match. A present run must also match the requested nonblank epoch and run number. Present jobset details advertise the mounted log and restart handlers. Run details advertise log support. Restart eligibility and authorization require evidence about the selected run, and follow-up lookups of a restarted child (`JobsetGateway.lean`) must cite the original parent epoch and run number. The checker preserves a registered run and replay flag iff the trigger identity is nonempty after trimming ASCII whitespace. Mismatch yields unavailability. Explicit absence stays absent.

For a restart the checker also requires a valid parent and a distinct greater child handle. For every decoded command and service answer the projected endpoints can complete the checked exchange. A cut precludes later receipt in that local session.
:::

:::theorem "jobset-gateway-substitution" (parent := "jobset-gateway-protocol") (uses := "jobset-service-interface, jobset-gateway-checked-reply, jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.handle_outcome, Hydra.Protocol.JobsetGateway.callerTraces_subset_iff, Hydra.Protocol.JobsetGateway.replies_eq")
Fix one decoded command. Both caller sessions permit waiting and a cut without a reply. The replacement introduces no new finite caller trace exactly when each answer it can deliver occurs in a projected exchange for that command under the original reply relation. On an exception the shared handler tries to report the error and returns unavailability. Completed answers additionally correlate with their originating call positions (`Occurrence.session`).
:::

Force authorization and a {bpref "jobset-registration-protected-replay"}[retained submission] require separate evidence.

:::theorem "jobset-gateway-transport-refinement" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-substitution, http-gateway-dispatch, typed-gateway-registration, jobset-registration-protected-replay") (lean := "Hydra.Web.Http.Observation.Serial.detail, Hydra.Web.Http.Observation.Serial.attemptBindings, Hydra.Web.Http.Attempt.capability")
Under the stated connection, dispatch, codec, and authentication premises, HTTP gateway reads refine captured jobset details and ordered attempt bindings (`Serial.detail`, `Serial.attemptBindings`), and discovery capability probes report the mounted reader presence directly (`Attempt.capability`).
:::

## Registering a trigger and retrying it

:::theorem "jobset-registration-service" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistration.Service.exchange_iff")
Every completed synchronous exchange leaves the scoped trigger, submission and candidate input binding at the registry and its correlated reply at the caller: fresh triggers allocate and record (or report exhaustion); known triggers conflict on changed submissions or replay the original run unchanged even if the candidate changed.
:::

The reply cites the current candidate even on replay. Endpoint stores cannot establish durable commitment, allocation freshness or invocation order.

:::theorem "jobset-registration-protected-replay" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-retry") (lean := "Hydra.Protocol.JobsetRegistration.lost_reply_replayed, Hydra.Protocol.JobsetRegistration.Service.retry_after_cut")
After commitment and reply loss, retry through a replacement preserving the history recovers the original binding and attempt for the same scoped submission. Replay leaves the replacement history unchanged regardless of its resolver. The caller trace includes submission, cut, retry and receipt; without retention, a cut can yield a fresh attempt.
:::

## Reading a registry snapshot

:::theorem "jobset-registry-read-exchange" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, snapshot-placement-service, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.accepted_iff, Hydra.Protocol.JobsetRegistryRead.wrong_query, Hydra.Protocol.JobsetRegistryRead.exchange_trace")
A snapshot has distinct triggers and strictly increasing positive invocation numbers per scope (`Inventory`, `Lookup`, `Latest`, and `Page` at the effective ceiling, where the {bpref "native-registration-transfer"}[native adapter] retains the original request). The {bpref "placement-caller-session"}[caller session] accepts exactly the request followed by a reply pairing that command with its snapshot observation, where the query key must identify the entire query and appending registrations preserves lookups and earlier page cuts.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.registry "Independent registry calls. Replay cites the current candidate and returns the original binding. The read has its own snapshot."}

The {bpref "native-trigger-registry"}[gRPC reply] supplies authority, scope, result and entries. The original call supplies method, cursor and limit. These fields alone cannot establish completeness.

## What survives a change of writer?

:::theorem "protected-registration-read" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-protected-replay, jobset-registry-read-exchange, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistryRead.represents_iff, Hydra.Protocol.JobsetRegistryRead.protected_registration_read, Hydra.Protocol.JobsetRegistration.Promotion.protected_replay")
A snapshot represents a writer’s scoped binding map iff every lookup agrees. Fresh acceptance appends one row; replay, conflict and exhaustion preserve all rows. Assume an empty-to-invoked or represented writer where the protected log covers the fresh acceptance. After any finite history of replication and promotion, an authorized applied snapshot serving that scope (even lagging) recovers the run by lookup, inventory and a one-row page after the previous last invocation, and a replacement representing the active writer replays the original submission unchanged despite a different candidate. Backfilling behind an existing invocation still misses cursor-based traversal past that invocation.
:::

# Submitting and observing a build
%%%
tag := "build-ingress-protocol"
%%%

:::group "build-ingress-exchanges"
Build ingress exchanges
:::

:::theorem "build-ingress-retry" (parent := "build-ingress-exchanges") (uses := "unary-caller-projection, authority-call-retry") (lean := "Hydra.Controller.BuildIngress.Session.submit_retry, Hydra.Controller.BuildIngress.Session.observe_retry, Hydra.Controller.BuildIngress.Session.owned_iff")
Submit and Observe have independent request and reply sessions. After one interrupted attempt, the caller repeats the original request (optionally choosing a fresh attempt identifier matched by the endpoint). Each accepted retry projects to the final request and reply exchange, and scoped Submit/Observe answers pair with the application invocation that produced them. A Submit reply echoes the full request; Observe checks the echoed query and agrees with any supplied expected key.
:::

:::theorem "build-ingress-receipt-recovery" (parent := "build-ingress-exchanges") (uses := "build-ingress-retry") (lean := "Hydra.Controller.BuildIngress.replay_registered_iff, Hydra.Controller.BuildIngress.Session.retry_recovers_iff, Hydra.Controller.BuildIngress.Session.missing_path")
After a cut, a registered observation recovers the receipt for the saved submission exactly when the echoed query and original scoped identity agree, the optional expected key agrees, and replaying the full saved immutable build against the returned binding gives that key. A reply with the same identity and key can pass the Observe checks while dropping a requested output path. Recovering the original receipt requires that path in the returned build.
:::

See {ref "build-ingress-implementation"}[the native adapter] for evidence tying these exchanges to its configured service.

# Discovery and early dispatch

:::definition "early-dispatch-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Discovery.admitBeforeFinish, Hydra.Protocol.Discovery.endpointLts")
The workflow permits dispatch of a reported job before the evaluator selects successful termination.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.discovery "Early dispatch sequence generated from the CSLib choreography"}

:::theorem "early-dispatch-trace" (parent := "protocols") (uses := "early-dispatch-exchange") (lean := "Hydra.Protocol.Discovery.endpoints_programs, Hydra.Protocol.Discovery.admitBeforeFinish_completeTrace, Hydra.Protocol.Discovery.admitBeforeFinish_tracePrefix")
Projection covers the straight-line communications and selection shown above, with the scheduler forwarding the received job before accepting the evaluator’s terminal selection. From arbitrary local stores, synchronous endpoints admit the complete trace shown and every finite trace is a prefix. Delivery labels establish neither worker execution nor evaluator process exit.
:::

Admission requires policy eligibility. A lack of capacity can delay dispatch past evaluation’s end.

## Reordered report delivery

:::group "discovery-delivery"
Discovery report delivery
:::

The {ref "evaluation-interface"}[invocation] scopes positions, evidence and the terminal marker across reconnections. A fresh run has its own sequence even for identical inputs. {bpref "evaluation-reuse"}[Admissibility] governs reuse across invocations.

:::definition "ordered-report-projection" (parent := "discovery-delivery") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.ReportStream.EndMarker, Hydra.Evaluator.ReportStream.Reports, Hydra.Evaluator.ReportStream.Reports.project")
A receiver indexes compatible reports by position. It exposes each accepted report immediately. An end marker supplies a terminal observation, an exclusive position bound and optional coverage. The prefix seals exactly when the marker is present and positions match its declared range.
:::

:::theorem "report-delivery-refinement" (parent := "discovery-delivery") (uses := "ordered-report-projection, absence-requires-coverage, accepted-report-preservation") (lean := "Hydra.Evaluator.ReportDelivery.State.step_refines, Hydra.Evaluator.ReportDelivery.State.run_refines, Hydra.Evaluator.ReportDelivery.State.report_replay")
For one invocation, the empty receiver denotes the initial prefix. After any finite delivery history in any arrival order, projection equals the fold of visible offers and seals, preserving the first marker and keeping jobs visible across gaps while blocking absence until complete covered receipt. A late report may offer and seal in one step. Exact replay emits nothing and leaves the receiver unchanged.
:::

## Discovery session refinement

:::theorem "discovery-session-refinement" (parent := "protocols") (uses := "early-job-admission, accepted-report-prefix, causal-policy") (lean := "Hydra.CausalAdmission.Discovery.resume, Hydra.CausalAdmission.Discovery.suffix, Hydra.CausalAdmission.Discovery.no_second_dispatch")
Follow one protected evaluator journal from an empty inbox. Assume compatible positions, independent evidence for the terminal result and coverage, and a common order of policy changes and first assignments at one authority. Only pages matching the invocation, source and journal contribute reports or a marker. The receiver needs the marker and every declared position to seal. A cut preserves the inbox and shared authority. Reordering and retry with the same delivered events preserve final discovery. Earlier decisions can differ.

Every first dispatch identifies a delivered positive report, its source and a selected output. At the decision the worker must still be permitted, compatible and able to use the inputs. The same transaction installs the assignment and charges shared capacity within its limits. Across these contacts, which include no release, even a rival controller with a fresh operation cannot dispatch the generation a second time.
:::

:::proof "discovery-session-refinement" (uses := "report-delivery-refinement, report-inbox-exact-retention, causal-admission-safety")
Flatten each prefix's accepted pages; {bpref "report-inbox-exact-retention"}[exact retention] locates the delivered ordinal per positive lookup, {bpref "report-delivery-refinement"}[receiver refinement] extends from the checkpoint, and {bpref "causal-admission-safety"}[first admission] charges shared capacity once per generation (policy changes preserve holds). Adapters must justify page authenticity, journal/checkpoint continuity, current policy, and shared transactions.
:::

{ref "admission-interface"}[Admission] may precede staging. Execution needs each input when consumed, through prior staging, realization on demand or remote reads. A closure requirement needs evidence in the worker’s reading context. Policy may accept a cached result.

# Starting a configured evaluator
%%%
tag := "evaluation-start-protocol"
%%%

:::group "evaluation-start-protocol"
Evaluation start and replay
:::

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationStart.caller, Hydra.Protocol.EvaluationStart.exchange, Hydra.Protocol.EvaluationStart.endpointLts")
Start fixes attempt, invocation and configured profile (optional fields constrain binding and operation): admission reports a new or existing binding, refusal marks unknown profile/precondition/conflict, and cuts permit exact retry.
:::

{session_table HydraDocs.SessionDiagramData.evaluationStartTable "Evaluation start caller transitions (value-level TransitionTable)"}

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, configuration-edit-composition") (lean := "Hydra.Protocol.EvaluationStart.recorded_journal_binding, Hydra.Protocol.EvaluationStart.replay_after_cut_with, Hydra.Protocol.EvaluationStart.exchange_trace")
A fresh begin records the result of applying the journal’s binding function to the configured profile bytes and optional operation, and both projected endpoints complete the synchronous exchange; an existing reply observes that prior binding, while refusal preserves the attempt even for an unknown profile. An inventory edit before Start preserves acceptance iff the selected profile still supplies the expected binding; after a cut, an attributed retry replays `existing` when the journal retains the matching token and profile. A cursor for the confirmed attempt and derived binding accepts only pages citing both.
:::

:::definition "async-evaluation-start-transport" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session") (lean := "Hydra.Protocol.AsyncAuthorityCall.transport, Hydra.Protocol.AsyncEvaluationStart.transport")
Generic call-ID correlation and stale-reply discard transport (`AsyncAuthorityCall.transport`), instantiated for caller-side asynchronous Start tracking physical call identities, cuts, discards and authoritative confirmations.
:::

:::theorem "async-evaluation-start-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, async-evaluation-start-transport, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.project_trace, Hydra.Protocol.AsyncEvaluationStart.retired_call_never_confirms, Hydra.Protocol.AsyncEvaluationStart.confirmation_records_expected_binding")
Finite asynchronous caller traces project to Start. Each retry keeps the request and changes the physical call identity. Confirmation requires the expected method, attempt, profile, token and authoritative evidence for the current call. A retired call identity or wrong token cannot confirm and permits silent discard without changing state.

Relabeling a retired reply cannot transfer evidence of a fresh admission to a retry. But if both calls observe one existing binding, relabeling yields the identical retry value. {bpref "evaluation-start-transport-refinement"}[Transport correspondence] must establish physical attribution.
:::

{session_table HydraDocs.SessionDiagramData.asyncEvaluationStartTable "Start transport steps. A cut permits retry. An authoritative refusal ends the call. Discard leaves the current state intact."}

{bpref "durable-jobset-evaluator-adapter"}[Operation identity] must distinguish invocations sharing an attempt key. Allocation and encoding belong to the gateway adapter.

The {bpref "managed-start-recovery"}[original unary reply] omits the binding. Given faithful codecs and journal decisions, matching admission to its submission yields the projected exchange. A transport error leaves commitment unknown. A retained unseen begin yields replay on a matched successful retry. The {bpref "managed-start-recovery"}[authority-qualified method] also checks the binding and journal identity. {bpref "evaluation-start-transport-refinement"}[Delivery, order and journal continuity] remain external.

Prelaunch and replacement validate grant data using shared profile, token and terminal types. The evaluator must compare the full expected binding with its configured profile and executable.

## Preventing a delayed Start

An unused attempt can still admit an in-flight Start after grant replacement. Exclusion requires a decision at the producer admission authority.

:::definition "evaluation-prelaunch-session" (parent := "evaluation-start-protocol") (uses := "prelaunch-authority, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationPrelaunch.perform, Hydra.Protocol.EvaluationPrelaunch.caller, Hydra.Protocol.EvaluationPrelaunch.network")
After authorization and profile validation, prelaunch binds and seals one unused attempt; creation/replay confirms exclusion, `occupied` marks an ordinary begin, `conflict` marks incompatible bindings, and cuts permit exact retry.
:::
{session_table HydraDocs.SessionDiagramData.evaluationPrelaunchTable "Prelaunch caller phases (omitting the retained request)"}
:::theorem "evaluation-prelaunch-race" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-retry, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationPrelaunch.project_trace, Hydra.Protocol.EvaluationPrelaunch.confirmed_fences_start, Hydra.Protocol.EvaluationPrelaunch.exchange_trace")
Hiding authority steps projects every finite network trace to the caller session and terminating synchronous exchange; cuts before/after application look identical until retry distinguishes `occupied` from `replayed`.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.prelaunch "One delivered prelaunch exchange generated from the CSLib choreography"}

{bpref "prelaunch-winner"}[A zero-report terminal] can follow an ordinary begin. A Start refusal can leave an attempt unused. Refusal before prelaunch arbitration supplies no exclusion. Deployment must serialize racing and delayed calls, correlate replies and preserve winners across replacement. An ordinary winner needs its own {bpref "evaluation-settlement-evidence"}[settlement evidence].

{bpref "durable-jobset-evaluator-adapter"}[Staging failure] after ordinary begin can produce `prelaunchRejected` before command launch. Exact Start replays that attempt. Retrying transfer requires a new attempt. Owner loss before sealing can leave the journal open.

## Replacing an interrupted evaluation

Start replay recovers a retained binding even after producer loss. Received reports keep their original attempt. {bpref "evaluation-prelaunch-session"}[Prelaunch] cannot exclude an ordinary winner.

A {bpref "evaluation-replacement-grant"}[new grant] overlaps the earlier charge. Capacity for only one evaluation can block replacement until the earlier producer has {bpref "evaluation-settlement-evidence"}[settlement evidence].

:::definition "evaluation-recovery-session" (parent := "evaluation-start-protocol") (uses := "evaluation-replacement-grant, reserved-grant-planner-session, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationRecovery.Plan, Hydra.Protocol.EvaluationRecovery.Observation, Hydra.Protocol.EvaluationRecovery.session")
Replacement compares the designated assignment, preserves completion key, claimant and demand, rotates the grant operation, and checks the predecessor’s journal identity before starting the successor attempt and token.
:::
{session_table HydraDocs.SessionDiagramData.evaluationRecoveryTable "Recovery phases (omitting call numbers and evidence carried by each transition)"}
:::theorem "evaluation-recovery-confirmation" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-session, reserved-grant-cut-replay, async-evaluation-start-projection") (lean := "Hydra.Protocol.EvaluationRecovery.project_trace, Hydra.Protocol.EvaluationRecovery.submission_requires_grant, Hydra.Protocol.EvaluationRecovery.confirmed_successor")
Grant events project to a planner trace and Start events to an asynchronous successor trace; confirmation witnesses begin, preserves authority/profile/binding/invocation, advances attempt, rotates token, and matches the planned journal identifier.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.recovery "Two separate CSLib exchanges on a recovery path without cuts. The controller acts first as planner, then as Start caller."}

Recovery orders grant before Start with an intervening dispatch check omitted here. Commits are independent.

{bpref "managed-start-recovery"}[Managed Start] can recover a retained begin after reply loss. Deployment must justify grant, dispatch, journal history per authority and physical reply attribution. Fresh attempts require allocator coordination. The successor needs its own history. {bpref "evaluation-replacement-reports"}[Committed reports] can retain their original citations on retry. Replacement supplies no terminal for an interrupted prefix.

## Scoped evaluator session

:::group "evaluation-shard-protocol"
Evaluation shard session
:::

:::definition "evaluation-shard-session" (parent := "evaluation-shard-protocol") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationShard.Assignment, Hydra.Protocol.EvaluationShard.Phase, Hydra.Protocol.EvaluationShard.exchange")
A shard binds attempt, parent, exact input and scope; begin and replay agree on assignment, and the reader accepts attributed pages within scope.
:::
{session_table HydraDocs.SessionDiagramData.evaluationShardTable "Evaluation shard caller transitions"}
:::theorem "evaluation-shard-publication" (parent := "evaluation-shard-protocol") (uses := "evaluation-shard-session, mech-syntax, scoped-shard-frontier, authority-call-retry") (tags := "open-obligation") (lean := "Hydra.Protocol.EvaluationShard.Path.publication, Hydra.Protocol.EvaluationShard.publication_trace, Hydra.Protocol.ShardDelegation.exact_receipt_after_cut")
Publication requires a drained journal at the cited terminal count and valid scope evidence; settlement cuts before/after commit match at the caller and replay the exact receipt when retained. Asynchronous delivery, durable settlement and replacement authority remain open.
:::
{session_table HydraDocs.SessionDiagramData.authorityCallTable "The shard settlement caller uses the shared authority session. After a cut, the caller cannot tell whether settlement took effect."}

### Report receipts across shard replacement

A {bpref "canonical-shard-report-citation"}[report] retains attribution and first receipt across replacement. Fresh commitment needs authority at its effect. The {bpref "sqlite-static-shard-recovery"}[SQLite interpretation] admits {bpref "sqlite-static-shard-recovery"}[both cut outcomes]. Combining jobs requires compatible interpretations for one input. Candidate validation leaves parent seal commitment open.

## Resuming remote evaluation reports
%%%
tag := "remote-evaluation-protocol"
%%%

:::group "remote-evaluation-protocol"
Remote evaluation report pages
:::

The {bpref "durable-evaluation-journal"}[journal] serves bounded pages per attempt. An open page can be empty. A terminal count fixes the sequence extent even before the reader drains it. {bpref "absence-requires-coverage"}[Name absence] requires independent coverage.

:::definition "remote-evaluation-page-session" (parent := "remote-evaluation-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationPages.Cursor, Hydra.Protocol.EvaluationPages.exchange, Hydra.Protocol.EvaluationPages.endpointLts")
Pull requests a positive limit at the current cursor; acceptance checks attempt, source, position, consecutive reports, and marker agreement (unknown attempt, offset ahead of prefix, and retention expiry stay distinct; cuts permit retry at the same cursor).
:::
{session_table HydraDocs.SessionDiagramData.evaluationPagesTable "Remote report reader transitions"}
:::definition "paged-report-delivery-transport" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session") (lean := "Hydra.Protocol.PagedReportDelivery.inbox, Hydra.Protocol.PagedReportDelivery.transport")
Local report-page inbox and bounded-limit retry transport transition systems for one attributed evaluation attempt.
:::
:::theorem "bounded-page-delivery-refinement" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session, paged-report-delivery-transport, report-delivery-refinement") (lean := "Hydra.Protocol.EvaluationPages.exchange_trace, Hydra.Protocol.PagedReportDelivery.resource_retry_same_cursor, Hydra.Protocol.PagedReportDelivery.trace_refines_prefix")
Every finite path preserves attempt/source and advances the cursor by accepted report count; exhaustion retry preserves the cursor and halves the positive limit, refining the local inbox without establishing name coverage.
:::

A deadline or size failure at limit one can stop the reader. Progress needs responsive calls, readable retained pages and polling after idle pages. The producer can remain open without appending.

### Reading one report in byte ranges

:::theorem "ordered-range-session" (parent := "remote-evaluation-protocol") (uses := "placement-caller-session, bounded-page-delivery-refinement, projected-dialogue") (lean := "Hydra.Protocol.RangeSession.page_exchange_iff, Hydra.Protocol.RangeSession.Complete.progress, Hydra.Protocol.RangeSession.crossed")
Fix optional authority, attempt, ordinal and positive byte limit. Each {bpref "placement-caller-session"}[accepted request–reply pair] starts at the combined length of all earlier payloads, echoing all identifiers and the offset. At report limit one, page acceptance is equivalent to both a legal page transition and a terminating projected exchange; with matching size and interior offsets, projecting both roles from one complete transcript pairs consecutive requests and replies through the final byte, whereas separate transcripts can disagree on authority.
:::

{session_sequence HydraDocs.RangeDiagramData.orderedRanges "One reader accepts two replies for the same report. The three-byte prefix determines the next offset. The arrows show the caller’s observations assuming delivery."}

A reader requesting one byte can accept the first byte of a two-byte report and stop. That exchange terminates with half the report unread.

The adapter must tie the {bpref "qualified-acknowledged-range"}[transcript] to actual calls and a common source and journal history.

{bpref "qualified-acknowledged-range"}[Chunked reads] keep the first terminal observation. A page seal implies all accepted ranges carried that count and outcome. Proving {bpref "qualified-acknowledged-range"}[journal sealing] requires matching the served snapshots. The adapter must also justify {bpref "grpc-evaluation-large-record-transport"}[bounded readability] and relate ordinary decoded pages to the bound journal.

A shard callback can fail after partial delivery but before cursor advance. Durable acceptance and recovery must cover this prefix. See {ref "verification"}[runtime checks].

## Revisiting an open evaluation

The {ref "evaluation-start-protocol"}[Start caller] and {ref "remote-evaluation-protocol"}[reader] observe different sessions. Either may receive the first reply. Later sweeps can resume at retained checkpoints.

:::definition "evaluation-sweep-sessions" (parent := "remote-evaluation-protocol") (uses := "async-evaluation-start-projection, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationSweeps.Plan, Hydra.Protocol.EvaluationSweeps.State, Hydra.Protocol.EvaluationSweeps.sweeps")
Aligned checkpoints identify the same attempt and journal binding; sweeps interleave Start retries/cuts, pending settlement, and accepted reads while tracking session number, admission confirmation, and cursor.
:::
:::theorem "evaluation-report-before-start-reply" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, async-evaluation-start-projection, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationSweeps.retained, Hydra.Protocol.EvaluationSweeps.checkpoint, Hydra.Protocol.EvaluationSweeps.Causality.early")
Aligned sweeps preserve attempt, binding, and marker across Start retries and cuts; a nonempty accepted page aligned with a protected first-use history implies an ordinary begin won before the Start reply arrived.
:::

Delivery order cannot establish this prefix relation. Deployment must justify journal observations for the page and each physical call, report contents and retention. Common history requires {bpref "evaluation-start-transport-refinement"}[Start correspondence] and a durable {bpref "report-registration-checkpoint"}[registration checkpoint].

## Settling a reserved evaluation
%%%
tag := "evaluation-settlement-protocol"
%%%

:::group "evaluation-settlement-protocol"
Evaluation observations and reservation settlement
:::

:::definition "evaluation-settlement-session" (parent := "evaluation-settlement-protocol") (uses := "bounded-page-delivery-refinement, managed-worker-recovery-session") (lean := "Hydra.Protocol.EvaluationSettlement.Observation, Hydra.Protocol.EvaluationSettlement.session")
Interleaves reader and reservation sessions for one consumed grant; only verified whole-attempt evidence in the reservation session releases the grant.
:::
:::theorem "evaluation-settlement-evidence" (parent := "evaluation-settlement-protocol") (uses := "evaluation-settlement-session, managed-worker-recovery-traces") (lean := "Hydra.Protocol.EvaluationSettlement.project_trace, Hydra.Protocol.EvaluationSettlement.release_requires_whole_attempt, Hydra.Protocol.EvaluationSettlement.reported_exit_can_leave_hold_busy")
Projection preserves both traces; reports, command receipts, and cuts alone leave the reservation charged, while release requires retained whole-attempt evidence matching grant, occurrence, and epoch.
:::

{bpref "managed-evaluator-execution-boundary"}[Managed settlement] must connect grant and assignment to journal attempt, source and execution unit. Iets can retain command outcome without manager confirmation. The unit must cover every charged occurrence and keep permission closed across delayed starts and replacement. Remote or daemon work outside the unit needs separate evidence.

# Registering selected work before checkpointing
%%%
tag := "report-registration-protocol"
%%%

:::group "report-registration-protocol"
Evaluation-to-registration checkpoint
:::

A positive first report can justify selection before seal. {bpref "selection-registration-interface"}[Registration] preserves attempt, exact name, selection and canonical evidence. Its receipt names a completion generation. Scheduling policy governs grants separately.

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "bounded-page-delivery-refinement, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch.session, Hydra.Protocol.ReportMaterialization.exchange, Hydra.Protocol.ReportMaterialization.endpointLts")
Set-based registration session: each intent cites a positioned report and justification, receipts record the matching generation, and checkpointing requires every intent secured by receipt or exact reconstruction evidence.
:::
{session_table HydraDocs.SessionDiagramData.reportMaterializationTable "Report registration caller transitions"}
:::theorem "report-registration-checkpoint" (parent := "report-registration-protocol") (uses := "report-registration-session, realization-registration-replay, mech-syntax") (lean := "Hydra.Protocol.ReportMaterialization.Path.checkpoint_recoverable, Hydra.Protocol.ReportMaterialization.lost_reply_then_replay, Hydra.Protocol.ReportMaterialization.Batch.exchange_trace")
Reaching checkpoint supplies a receipt or reconstruction evidence per selected intent and induces a terminating synchronous exchange; lost replies block checkpointing until exact retry recovers the generation.
:::

Changing only the receipt intent can leave the projected consumer unchanged. Deployment must correlate receipt and request and justify the registry binding for the returned generation. An empty intent list passes even if the page introduces a selected job; {bpref "sqlite-report-admission"}[selector coverage] derives the list from the accepted prefix, page, rules and evidence function.

## Registering every occurrence in order
%%%
tag := "ordered-report-session"
%%%

One receipt can secure a repeated intent in the set session. Ordered registration also requires one callback return per occurrence.

:::definition "ordered-report-session" (parent := "report-registration-protocol") (uses := "report-registration-session") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.Prefix, Hydra.Protocol.ReportMaterialization.Ordered.State, Hydra.Protocol.ReportMaterialization.Ordered.session")
Traverses a fixed list requiring request, justified receipt, and normal callback return per occurrence; reply loss, refusal, or callback failure ends the pass while leaving prior receipts secured.
:::
{session_table HydraDocs.SessionDiagramData.reportMaterializationOrderedTable "One ordered pass (omitting the selected list, keys and guard proofs)"}
:::theorem "ordered-report-checkpoint" (parent := "report-registration-protocol") (uses := "ordered-report-session, report-registration-checkpoint") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_iff, Hydra.Protocol.ReportMaterialization.Ordered.project_trace, Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace")
Reaches checkpoint iff delivery precedes ordered request/receipt/callback per occurrence, optional nonempty notification, and checkpoint; ordered traces project to the set session without reconstruction.
:::

## From rows and open pages to a checkpoint

:::theorem "ordered-runtime-retry" (parent := "report-registration-protocol") (uses := "ordered-report-checkpoint, ordered-registration-correspondence, selection-registration-interface") (lean := "Hydra.Controller.ReportMaterialization.Runtime.step_returns, Hydra.Controller.ReportMaterialization.Runtime.hidden_receipt, Hydra.Controller.ReportMaterialization.Runtime.model_retry")
`Core.registerRows` and `Core.step` advance through polling, classification and ordered receipt callbacks; on registration I/O error or notification failure after commit, the old checkpoint remains while any represented state preserving confirmed and committed pairs (justified against inventory prefix extension) admits exact model replay of the confirmed prefix and unanswered pair on retry (`ReportMaterialization.lean`).
:::

:::theorem "open-report-pass" (parent := "report-registration-protocol") (uses := "sqlite-report-admission, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.exact, Hydra.Controller.ReportMaterialization.Streaming.Run.receipt_iff, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_receipt")
Chain successful single-report steps from ordinal zero by checkpoint, under {bpref "sqlite-report-admission"}[relay and storage premises] and matching protection cuts covering the encoded source and prefix. Only a name’s first report contributes, with no intents for diagnostics; matching jobs preserve repeated selections in order with citations at their original ordinals, and restart from zero against an extending registry inventory recovers the exact original keys (`PositiveDiscovery.lean`).
:::

:::theorem "open-report-membership" (parent := "report-registration-protocol") (uses := "open-report-pass, qualified-acknowledged-range, absence-requires-coverage") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.positive, Hydra.Controller.ReportMaterialization.Streaming.crossed, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_membership")
Applying an {bpref "qualified-acknowledged-range"}[unmarked relay] to the next protected row rejects mismatched attempt/source before registration; a first positive answer at an unseen name records the line and receipt when the step and notification gate succeed (leaving the checkpoint open). Replaying from zero across snapshots extending the protected payload cut recovers membership, line, and accepted report exactly when passing that ordinal; names absent from the decoded prefix stay unknown.
:::

## Replaying the named queue’s journal

:::theorem "named-report-visit" (parent := "report-registration-protocol") (uses := "ordered-runtime-retry") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified.exact, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.checked_iff_perm")
Normal return for a grant requires enrollment checks (exact permutation of distinct authority/profile-filtered selection pairs) followed by descriptor and assignment checks, polling, restoration of journal answers below the frontier, ordered positive registrations and checkpoint append. Request order agrees with independent prefix replay given prior membership agreement; authenticate polling and lookup separately (`named-sqlite-replay`).
:::

# Advisory placement exchange
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (lean := "Hydra.Protocol.RequestReply.caller, Hydra.Protocol.Placement.caller, Hydra.Protocol.Placement.Service.network")
A session fixes a request and a reply relation. For placement the request is a snapshot and the reply proposes a plan.

A new exchange may use any request.
:::

:::table +header
* * Caller observation
  * Consequence
* * Decline / cut
  * No planner call / no observed reply
* * Unsuccessful status or invalid reply
  * No accepted plan
* * Accepted plan
  * Satisfies the relation for this snapshot
:::

{session_table HydraDocs.SessionDiagramData.requestReplyTable "The request and reply session used for a placement call or a single range read"}

## Checking a proposal against its snapshot

:::theorem "snapshot-placement-service" (parent := "placement-protocol") (uses := "placement-caller-session, snapshot-placement-validation, authority-call-exchange") (lean := "Hydra.Protocol.Placement.accepted_in_model, Hydra.Protocol.Placement.Service.exchange_iff, Hydra.Protocol.Placement.Service.firstFit_iff")
Caller acceptance is equivalent to the two-event trace submitting the snapshot and receiving a plan validated against its offers and held charges. Delivery from every initial planner cell is possible iff the producer admits it and validation succeeds, with reference delivery coinciding with `Snapshot.plan`. Snapshot IDs alone cannot identify the offers or producer.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.placement "One completed placement exchange. The snapshot includes the supplied offers and held charges. Individual upload calls are omitted."}

Transport must correlate the answer with the full snapshot. Producers may be partial or nondeterministic. Neither progress nor optimality follows.

## Correlating a load observation

:::definition "scoped-placement-caller" (parent := "placement-protocol") (uses := "placement-caller-session") (lean := "Hydra.Protocol.Placement.Scope.caller")
Challenge-tagged placement caller session requiring the reply to echo the full authority, ledger, pool and challenge tag.
:::

:::theorem "scoped-load-exchange" (parent := "placement-protocol") (uses := "scoped-placement-caller, snapshot-placement-service, validated-placement-candidates") (lean := "Hydra.Protocol.Placement.Scope.check_iff_trace, Hydra.Protocol.Placement.Scope.accepted_unique, Hydra.Protocol.Placement.Scope.changed_trace")
The caller accepts a payload iff it matches the two-event trace echoing the full nonblank authority, ledger, pool and 32-byte challenge tag; mismatches preserve the incumbent plan, and a changed plan requires an accepted trace and `changed` comparison.
:::

The {bpref "queue-recording-forecast"}[adapter] needs a fresh challenge on every comparison. Identical snapshots can refer to different grant calls. Authentication, current demand and live trace correspondence require separate evidence. The {bpref "snapshot-placement-validation"}[grant decision] checks actual availability.

## Uploading a snapshot in pages

:::definition "placement-upload-exchange" (parent := "placement-protocol") (uses := "placement-caller-session") (lean := "Hydra.Protocol.Placement.Upload.Session.caller, Hydra.Protocol.Placement.Upload.Global.service, Hydra.Protocol.Placement.Upload.Global.exchange")
Paged placement upload caller session, listener service transition system and global upload choreography.
:::
:::theorem "placement-upload-session" (parent := "placement-protocol") (uses := "placement-upload-exchange, placement-snapshot-interface, snapshot-placement-service, projected-dialogue") (lean := "Hydra.Protocol.Placement.Upload.assemble_exact, Hydra.Protocol.Placement.Upload.Session.accepted, Hydra.Protocol.Placement.Upload.Global.exchange_trace")
Finite uploads assemble pages into the exact header, resources, and ordered requests (`Begin`, `Append`, `Finish` requiring all requests, `Read`, `Release`), terminating synchronously on finite service paths.
:::
{session_table HydraDocs.SessionDiagramData.placementUploadTable "A successful placement upload as seen by the caller. Append and Read advance their respective prefixes within a phase. Release is an attempt."}

Finish requires all requests. Zero declared selections skip Read. Release needs no acknowledgement. The {bpref "placement-upload-page-origins"}[service] may expire idle inputs or results. Active planning survives the idle check.

In the native gRPC upload client (`PlacementUpload.lean`), transport/status failures or local packing-size refusals after Begin preserve the acknowledged Append prefix and attempt Release, while server-side Release removes only the matching listener allocation (`NOT_FOUND` on a replacement or already-removed upload).

:::theorem "grpc-placement-session-refinement" (parent := "placement-protocol") (uses := "placement-upload-page-origins, native-grpc-endpoints, snapshot-placement-service, placement-upload-session") (lean := "Hydra.Scheduler.Grpc.Upload.Refinement.input_prefix_survives, Hydra.Scheduler.Grpc.Upload.Refinement.finished_plan_immutable, Hydra.Scheduler.Grpc.Upload.Refinement.read_delivers_retained")
Under the stated listener, connection, mutex-order, and codec premises for gRPC placement upload histories, accepted input prefixes survive permitted concurrent table edits (`input_prefix_survives`), finalized plans remain immutable (`finished_plan_immutable`), and accepted Read calls deliver the retained plan (`read_delivers_retained`, `read_after_edit_history`). The {bpref "reserved-grant-planner-session"}[grant exchange] separately checks eligibility, assignment, and capacity.
:::

# Planner reservation and grant
%%%
tag := "reservation-grant-protocol"
%%%

:::group "reservation-grant-protocol"
Reservation and grant session
:::

:::definition "reserved-grant-planner-session" (parent := "reservation-grant-protocol") (uses := "atomic-reservation-and-grant") (lean := "Hydra.Protocol.ReservationGrant.planner, Hydra.Protocol.ReservationGrant.exchange, Hydra.Protocol.ReservationGrant.endpointLts")
Fixes generation, operation, expected assignment, claimant, and placement; reservation refusal and cuts permit exact retry, while an observed grant result ends the session.
:::
{session_table HydraDocs.SessionDiagramData.reservationGrantTable "Planner reservation and grant transitions"}
:::theorem "reserved-grant-cut-replay" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, atomic-reservation-and-grant, mech-syntax, unit-reserved-completion-store") (lean := "Hydra.Protocol.ReservationGrant.replay_after_cut, Hydra.Protocol.ReservationGrant.exchange_trace, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
Every phase and event retains the proposal and admits a synchronous exchange; when the authority retains the comparison across a cut, exact retry returns the recorded receipt unchanged.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.reservationGrant "The controller acts as planner. It sends one proposal and receives the grant authority’s result for that proposal. The local session above shows uncertainty and exact retry."}

A pending proposal permits receipt lookup and local settlement. One saved run permits repeated retries. Adapters must relate concurrent replies and promotions to one advancing history. Process recovery requires the proposal and authority scope specified by the {bpref "grant-proposal-journal-interface"}[journal contract].

# Completion and worker sessions

:::definition "completion-exchange" (parent := "protocols") (uses := "mech-syntax, sequential-completion-history") (lean := "Hydra.Protocol.CompletionRecovery.exchange, Hydra.Protocol.CompletionRecovery.endpoints, Hydra.Protocol.CompletionRecovery.endpointLts")
Reads one generation directly or after an advisory wake-up; projection yields caller, authority, and optional notifier endpoints.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.completionOnDemand "Completion read initiated by the caller"}
{choreography_sequence HydraDocs.ChoreographyDiagramData.completionAfterWake "Completion read after an advisory wake-up"}
:::definition "completion-waiter" (parent := "protocols") (uses := "persistence-contract, notification-contract") (lean := "Hydra.Protocol.CompletionRecovery.Exposed, Hydra.Protocol.CompletionRecovery.Waiter, Hydra.Protocol.CompletionRecovery.Waiter.Reconciles")
Tracks one generation under a covered history containing exposure and every post-exposure read; timers/hints prompt reads while responsiveness supplies finite-time replies when connected.
:::
:::theorem "recover-committed-completion" (parent := "protocols") (uses := "completion-waiter, completion-exchange, persistent-terminal-visibility, completion-preserves-decisions") (lean := "Hydra.Protocol.CompletionRecovery.recovered_read, Hydra.Protocol.CompletionRecovery.recovered_conflict, Hydra.Protocol.CompletionRecovery.Waiter.eventual")
*Safety.* Projected networks return the history’s answer; post-exposure reads return the decision and conflicting retries fail without mutation. *Progress.* Recurring timer opportunities, eventual connectivity, and responsiveness deliver the decision even without hints.
:::

:::proof "recover-committed-completion" (uses := "persistent-terminal-visibility, completion-preserves-decisions")
Response precedence places exposure before any later call; terminal visibility fixes its value for reads and conflicts, and a timer opportunity after exposure and connectivity forces either an already-arrived reply or a new answered read. A waiter relying solely on missed wake-ups can wait forever.
:::

## Which assignment can report completion?

:::definition "worker-completion-session" (parent := "protocols") (lean := "Hydra.Protocol.CompletionSession.Phase, Hydra.Protocol.CompletionSession.Message, Hydra.Protocol.CompletionSession.Path")
A local session issues one identity and accepts its matching terminal report. Messages index both phases. Identity can include generation and assignment. The enclosing protocol handles queries and exact retries.
:::

{session_table HydraDocs.SessionDiagramData.completionSessionTable "Worker completion session transitions"}

Message indices constrain the {bpref "worker-completion-paths"}[assignment paths].

:::theorem "worker-completion-paths" (parent := "protocols") (uses := "worker-completion-session") (lean := "Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Protocol.CompletionSession.completion_path, Hydra.Protocol.CompletionSession.terminal_has_no_path")
Completion requires issuing the reported identity. The two-step path exists, every intermediate phase retains that identity and the completed phase has no outgoing transition. Worker authentication and durable assignment ownership remain external.
:::

:::theorem "worker-report-replay" (parent := "protocols") (uses := "worker-native-completion, worker-completion-paths, guarded-completion-preserves-decisions, current-dispatch-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Report.superseded, Hydra.Agent.ExecutionAuthority.Worker.Report.retry, Hydra.Agent.ExecutionAuthority.Worker.Report.session")
Interpret each installed guard call in one legal history of recoverable grants and decisions. For ordinary proposals returning guard receipts, a higher assignment makes earlier assignments stale. After commitment, exact replays return `alreadyCommitted`, changed outcomes conflict, and wrong claimants or assignments are stale, leaving no pending dispatch or session transition. Distinct operations and descriptors may share guard identity; check the full handle separately.
:::

:::theorem "named-worker-completion-exchange" (parent := "protocols") (uses := "recover-committed-completion, worker-completion-paths, worker-report-replay, evidenced-completion-store, grant-receipt-replay, worker-native-completion, authority-handoff-history") (lean := "Hydra.Agent.ExecutionAuthority.CompletionExchange.paired, Hydra.Agent.ExecutionAuthority.CompletionExchange.committed, Hydra.Agent.ExecutionAuthority.CompletionExchange.recover_after_cut")
For ordinary worker outcomes, follow the original grant lookup and installed guard through one protected grant and decision history from empty (including evidenced success proposals across handoffs and takeovers). Assume authenticated pairing of each returned proposal with its named server invocation and place each actual ledger effect in that history.

The first commit requires that exact pending dispatch; a newer assignment makes the old report stale, while terminal retries preserve the ledger and original grant receipt. Even after a lost commit response, a covered continuation retains the terminal answer and returns it on an authoritative read under recurring lookup, dispatch and timer-poll opportunities.
:::

:::proof "named-worker-completion-exchange" (uses := "recover-committed-completion, named-authority-exchange, completion-waiter")
Invert the completion call and projected exchange to recover the issue from the receipt, compare the assignment at the guard, place any hidden commit at the server effect, and extend that cut through lookup and read (retrying after connectivity returns for progress). Stale replies hold while a replacement is pending or failed; old receipts identify neither winner nor live hold.
:::

Wire and ledger recovery fixtures (`NamedNativeResult.lean`, `WarmLedgerPostgres.lean`) check failed worker proposals, HTTP/2 half-close dispatcher pairing, recovered commit retries after client cuts or gRPC `UNAVAILABLE` errors, and unanswered PostgreSQL completion commits against the protected grant history.

:::theorem "completion-session-refinement" (parent := "protocols") (uses := "named-worker-completion-exchange, recover-committed-completion, worker-completion-paths, worker-report-replay, guarded-outcome-refinement, worker-native-completion") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.Paired.interpreted, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.recovered_retry, Hydra.Agent.ExecutionAuthority.CompletionExchange.paired")
Under the stated authenticated-pairing and protected-history premises, paired worker completion calls interpret cleanly and recover retries across cuts (`Paired.interpreted`, `Paired.recovered_retry`), and routed replacements pair with the protected grant and decision history (`CompletionExchange.paired`).
:::

# Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.session, Hydra.Protocol.WorkerControl.Exchange.exchange, Hydra.Protocol.WorkerControl.Exchange.network")
Fixes one dispatch outside the phase/command indices; local traces coincide with CSLib transitions on the same commands and endpoints (`[verified]` transitions require positive whole-attempt quiescence evidence).
:::
{worker_control_fsm "Phase-changing commands of the typed worker execution session"}
:::definition "worker-pending-start" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.pendingStart")
Refusal can precede any claim or follow a competing claim; positive Start includes launch authorization, and cuts leave the stopping point unknown.
:::
:::theorem "worker-rebind-retry" (parent := "worker-control-protocol") (uses := "worker-pending-start, worker-start-replay, worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.trace_iff_mtr, Hydra.Protocol.WorkerControl.bind_iff, Hydra.Protocol.WorkerControl.pending_start_iff")
Exact live rebind preserves phase, charge, and `Phase.start`; preflight refusal stays pending and charged, and no trace rearms Start after active execution or recorded retirement.
:::

The same commands (Bind, Observe, Start, Observe) admit two endpoints if their observations are omitted: pending allows retrying unused permission, while active allows recovering only the existing execution. The native SQLite fixture checks an unclaimed permission and hold after refusal, loses the retry reply, then checks one claimed launch, a conflicting claimant and disabled Start after settlement.

:::theorem "worker-control-live-without-quiescence" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.verified_settlement_trace, Hydra.Protocol.WorkerControl.live_without_quiescence")
Positive whole-attempt quiescence gates the verified settlement path from held dispatch through Bind, Start, observation, completion proposal and revocation. Without positive quiescence evidence, every finite typed trace from active or stopping remains potentially active and charged, including after logical completion, revocation or attempted settlement.
:::

## Which worker supplied the observation?

Two ledgers can issue the same dispatch handle. An earlier SQLite worker could revoke unused permission in A, cache quiescence, then follow a redirected database path to B. B’s route token passed. A’s cached answer released B’s hold while B’s action was blocked.

:::definition "worker-scoped-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Scoped.Route, Hydra.Protocol.WorkerControl.Scoped.State, Hydra.Protocol.WorkerControl.Scoped.session")
Pairs ledger lineage with dispatch handle (`origin`) and target history (`destination`); aligned policies accept deliveries only when origin matches destination.
:::
:::theorem "worker-scoped-trace" (parent := "worker-control-protocol") (uses := "worker-scoped-session, worker-control-live-without-quiescence") (lean := "Hydra.Protocol.WorkerControl.Scoped.project_trace, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_no_false_release, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_stable")
Under alignment, filtering by destination yields a legal local trace preserving live charges absent positive evidence; route-only policies stay aligned iff no unattested state settles an active destination.
:::
:::theorem "worker-instance-check-exchange" (parent := "worker-control-protocol") (uses := "grpc-worker-control, unary-caller-projection") (lean := "Hydra.Agent.Grpc.RouteCheck.paired_iff, Hydra.Agent.Grpc.RouteCheck.instance_trace, Hydra.Agent.Grpc.RouteCheck.instance_observed")
Positive `WorkerRoute.Check` results yield the fresh challenge, unary exchange, and monotonic pre-deadline reading paired with the pinned history, claimant, and expected instance.
:::

## Exchanging commands with one worker

:::theorem "worker-control-exchange" (parent := "worker-control-protocol") (uses := "mech-syntax, worker-scoped-session, worker-pending-start") (lean := "Hydra.Protocol.WorkerControl.Exchange.endpoint_projection, Hydra.Protocol.WorkerControl.Exchange.sound, Hydra.Protocol.WorkerControl.Exchange.last_observation")
Fix origin, initial phase, quiescence predicate and finite commands. Legal local traces admit terminating synchronous executions of the projected endpoints, and every terminating execution follows the local steps in order; different origins prevent completion, and until Start replies, identical labels permit pending or active at the worker while the controller records pending.
:::

The native reply body carries dispatch, operation, scope, and status (omitting internal lineage and phase pair): only `FOUND` on Observe/Revoke/ConfirmQuiescence reports a phase, `COMPLETE` echoes proposal evidence, and preliminary gRPC refusals may carry status alone. The {bpref "controller-worker-trace-refinement"}[correspondence obligation] connects statuses, cuts, and retries to one history.

## Applying the session to a named realization

Across journaled caches (`Caches.Shared`), at most one completed Start handler can report `started`, and a pending controller advance reads the current or recovered grant and checks the route before issuing Observe at the matched worker cache.

:::theorem "worker-advance-projection" (parent := "worker-control-protocol") (uses := "worker-control-port, grant-receipt, worker-scoped-trace, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.current_iff, Hydra.Controller.WorkerDispatch.recover_iff, Hydra.Controller.WorkerDispatch.Projected.advance_projection")
The {bpref "grpc-worker-control"}[controller] obtains a grant from current lookup or winning receipt recovery; when `Client.advance` returns a snapshot through a named ledger and scoped transport, the pre-Observe guard matches history, scope and claimant and projects to a phase-preserving Observe exchange at the worker cache (excluding active-then-pending at one origin).
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.workerObserve "One matched Observe at a single worker cache. Between the messages the worker reads its phase without changing it. The diagram shows only communications."}

An unconstrained relation allows stale observations. The adapter must establish delivery, payload and links to Start and completion. Phase can change before delivery. A cut may reveal none.

The {bpref "headless-named-realization-consumer"}[consumer] needs a trusted store and matching worker scope. Its descriptor binds resource demand and selected derivation and output.

:::table +header
* * Effect
  * Required evidence
* * Fresh launch
  * Current held assignment, matching charges and single-use claim
* * Logical success
  * Checked output (execution may remain active)
* * Charge release
  * Fence unused permission or whole-attempt quiescence
* * Remove provisional root
  * Registry protection of the selected output
:::

Revocation can leave work stopping with {bpref "worker-control-live-without-quiescence"}[all charges held]. A lost claim reply may leave a replacement unable to release them safely.

A cut during {bpref "nix-retention-registry"}[retention handoff] can leave both roots. Root ownership and execution settlement are independent.

The open {bpref "controller-worker-trace-refinement"}[native correspondence] must tie durable claim, cache observations, result and any release to one dispatch and execution occurrence. Phase transitions alone cannot establish physical join.

## Calling the reservation authority

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedAuthority "One delivered direct worker call. A refusal also completes both roles."}

:::definition "named-authority-network" (parent := "worker-control-protocol") (uses := "authority-call-session") (lean := "Hydra.Protocol.NamedAuthority.network")
Projected synchronous network transition system for direct worker claim, completion, release and staged-start calls to the reservation authority.
:::
:::theorem "named-authority-exchange" (parent := "worker-control-protocol") (uses := "named-authority-network, authority-call-exchange, authority-call-retry, worker-settlement-quiescence") (lean := "Hydra.Protocol.NamedAuthority.exchange_iff, Hydra.Protocol.NamedAuthority.served_claim, Hydra.Protocol.NamedAuthority.served_resolve")
Terminating projections deliver exact history, scope, claimant, and command (unused retirement excludes claim consumption; lost claim replies replay `alreadyClaimed`); cuts leave commitment unknown.
:::

:::table +header
* * Observation
  * Bind result
* * Exact hit
  * Bound in existing phase without permission or lookup
* * Miss (unrecorded, current / not current)
  * Pending / Unavailable
* * Miss (unknown, claimed, or retired after claim)
  * Unavailable
* * Miss (retired unused)
  * Quiescent
:::

Neither staging failure nor disconnection identifies permission state. The physical outcome after consumption may remain unknown.

The {bpref "headless-named-realization-consumer"}[authority adapter] checks the command and its {bpref "registered-worker-start"}[receipt]. A route-blind callback can pass local types, so deployment requires authenticated routing, fresh tokens and attribution on one protected history.

## Recovering a managed launch

:::definition "managed-worker-recovery-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Managed.Binding, Hydra.Protocol.WorkerControl.Managed.session, Hydra.Protocol.WorkerControl.Managed.Stale.session")
Starts with consumed permission; replacements reattach without changing claim or physical phase, and unconfirmed work stays charged.
:::
:::theorem "managed-worker-recovery-traces" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-rebind-retry") (lean := "Hydra.Protocol.WorkerControl.Managed.consumed_never_rearms, Hydra.Protocol.WorkerControl.Managed.settlement_requires_exact_evidence, Hydra.Protocol.WorkerControl.Managed.served_iff")
No recovery trace rearms Start (even from stale caches); release requires exact quiescence evidence for attempt, occurrence, epoch, scope, and closed launch boundary.
:::
:::definition "cold-worker-result-observation" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Readback, Hydra.Protocol.WorkerControl.ColdResult.Terminal, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe")
Reads local attachment phase, managed claim, and terminal boundary record; joined results yield evidence only for matching dispatch, occurrence, and selection.
:::

:::theorem "cold-worker-result-correspondence" (parent := "worker-control-protocol") (uses := "cold-worker-result-observation, managed-worker-recovery-traces") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.observed_success_iff, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_and_phase_cuts")
Successful observation returns interpreted evidence for the exact claim and work and commutes with projection; a joined record without result permits quiescence without success, historical evidence can coexist with an active hold, and changed binding or selection rejects the record even at quiescence.
:::

*Correspondence note.* The {bpref "worker-execution-refinement"}[execution refinement law] relates {bpref "grpc-worker-control"}[native] and {bpref "managed-worker-recovery"}[managed] replies to typed steps under its stated boundary and quiescence premises. The {bpref "managed-nix-lifetime"}[Nix adapter] supplies one result projection.

# Resizing a named worker
%%%
tag := "worker-scaling-protocol"
%%%

:::group "warm-pool-sessions"
Worker pool sessions
:::

:::definition "warm-pool-session" (parent := "warm-pool-sessions") (uses := "mech-syntax") (lean := "Hydra.Protocol.WarmPool.exchange, Hydra.Protocol.WarmPool.network, Hydra.Protocol.WarmPool.Fleet.parallel")
Global choreography and projected endpoint/fleet networks for resizing a named worker pool.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.contractWorker "Worker 7 has no charge. Grant count 3 guards closure and provider version v5 guards the write. The local clock read is hidden."}
{choreography_sequence HydraDocs.ChoreographyDiagramData.activateWorker "A fourth grant needs worker 7. The scaler requests one replica, observes a changed version with instance B ready and reopens launches for B."}
## Interleaving scaling decisions
:::theorem "warm-pool-fleet-turn" (parent := "warm-pool-sessions") (uses := "warm-pool-session, warm-pool-pressure-evidence") (lean := "Hydra.Protocol.WarmPool.endpoint_projection, Hydra.Protocol.WarmPool.activated_trace, Hydra.Protocol.WarmPool.Fleet.turn_result")
The scaler interleaves serial lane transcripts independently: `scaledDown` closes against observed grant count and provider version; `activated` observes changed version, one desired replica, and serving instance before reopening.
:::
## Does an inspection establish readiness?
:::theorem "warm-pool-inspection-match" (parent := "warm-pool-sessions") (uses := "warm-pool-fleet-turn") (lean := "Hydra.Protocol.WarmPool.Inspection.matched_iff, Hydra.Protocol.WarmPool.Inspection.running_iff, Hydra.Protocol.WarmPool.Inspection.signal_iff")
Successful reads match a gate iff `desired = 1` and both observations name the same non-absent instance; reconciliation returns `running` without idle sample iff matched with baseline or charge.
:::

## Polling the latest baseline

{choreography_sequence HydraDocs.ChoreographyDiagramData.baselinePoll "One successful poll. A new challenge can return the same interval as an earlier poll."}

A {bpref "warm-pool-pressure-evidence"}[poll] must correspond to a read by the intended producer. The {bpref "warm-pool-pressure-evidence"}[relay file and pressure rule] independently guard against repeated intervals.

# Dispatch reconciliation
%%%
tag := "dispatch-reconciliation-protocol"
%%%

:::group "reconciliation-protocol"
Inventory and per-generation reconciliation
:::

The {bpref "recoverable-completion-store"}[inventory] lists eligible generations in scope at one committed state. Empty means none were eligible then. A read error leaves eligibility unknown.

The {bpref "recoverable-completion-store"}[dispatch lookup] may find a replacement assignment or no dispatch. An exact grant retry by the original claimant returns the {bpref "grant-receipt-replay"}[committed receipt] without changing the {bpref "current-dispatch-keys"}[current inventory].

:::definition "dispatch-reconciliation-session" (parent := "reconciliation-protocol") (uses := "recoverable-completion-store, worker-completion-session") (lean := "Hydra.Protocol.Reconciliation.Cycle.exchange, Hydra.Protocol.Reconciliation.endpointLts, Hydra.Protocol.Reconciliation.payloadChoreography")
Binds each lookup to a listed generation and each worker report to its dispatch; local sessions also admit read failure and uncertain resolution.
:::
{session_table HydraDocs.SessionDiagramData.reconciliationTable "Reconciliation cycle transitions"}
:::theorem "dispatch-reconciliation-paths" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, current-dispatch-recovery") (lean := "Hydra.Protocol.Reconciliation.Cycle.sessionPath, Hydra.Protocol.Reconciliation.Cycle.exchangeTrace, Hydra.Completion.GrantRecovery.State.resolve_success_iff")
Each cycle reads keys first (stopping on read failure or absent dispatch), preserves generation and assignment on worker messages, and returns the exact decision matching the grant history.
:::
## Correspondence with an observed sweep
:::definition "dispatch-reconciliation-observations" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, recoverable-generation-runner") (lean := "Hydra.Controller.ReconciliationTrace.Observation, Hydra.Controller.ReconciliationTrace.run, Hydra.Controller.ReconciliationTrace.Witness")
Records interleaved inventory, lookup, callback, evidence and resolution observations per generation; scope checks distinguish empty success from failure, accepted evidence supplies a success report for that assignment, and resolution returns a receipt or marks uncertainty on I/O failure.
:::
:::theorem "dispatch-reconciliation-observed-trace" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-observations") (lean := "Hydra.Controller.ReconciliationTrace.Witness.path, Hydra.Controller.ReconciliationTrace.Recorded.resolved, Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace")
Every witness begins with an inventory request, appends receipts on resolution, retains submissions on uncertainty, and projects to terminating endpoints in order.
:::

The {ref "verification"}[bounded sweep fixture] checks stale and committed receipts, missing dispatch and empty inventory.

The deployment identifies the authority, authorized claimants and evidence policy. Asynchronous effects must fit {bpref "completion-session-refinement"}[one advancing authority history]. Writer promotion must {bpref "database-failover-refinement"}[preserve that history].

# Replay and delivery recovery

:::group "protocol-delivery-recovery"
Protocol delivery and replay
:::

Delivery tracks acknowledgments by occurrence. Wake-ups are advisory. A {bpref "standing-delivery-recovery"}[service window] can expire with delivery pending. Interrupting shared work requires authority and a fresh check of remaining demand.

:::theorem "delivery-record-refinement" (parent := "protocol-delivery-recovery") (uses := "dispatch-obligation") (lean := "Hydra.Semantics.TwoStageLedger.Journal.recover_record, Hydra.Semantics.TwoStageLedger.Journal.recover_acknowledge, Hydra.Semantics.TwoStageLedger.Journal.recover_applyChanges")
Recovery preserves acknowledgments. Pending occurrences equal recorded occurrences minus acknowledged occurrences. Recovery commutes with recording, acknowledgment and every finite sequence of these operations.
:::

Acknowledging an unrecorded occurrence leaves the acknowledgment set unchanged. Early acknowledgments require buffering or retry. Per-occurrence success discharges only covered occurrences. An atomic batch requires acknowledgment of the whole batch.

:::theorem "replay-unacknowledged-delivery" (parent := "protocol-delivery-recovery") (uses := "notification-contract, recoverable-dispatch, delivery-record-refinement, notification-subscriber-recovery, notification-backend-refinement, exactly-once-recovery-counterexample") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.projections, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.recover, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.service")
Start with a pending build decision. Preserve the scoped sender and subscriber inbox independently across replacement (with distinct publication keys so distinct publishers/events get separate admissions). Allow publications, inbox updates and sender submissions licensed by a successful gateway verification against a continuing inbox history, counting committed writes even when replies disappear (covering projection cuts before sender recording and sender acknowledgement errors).

* At every finite cut, the original binding remains pending or the sender holds the occurrence as receipt with matching inbox admission; complete inventory sweeps skip acknowledged rows and retry pending rows, while recurring connected visits to sender and inbox eventually settle every routed row (`check-notification-providers`).
:::

# Confirming retention at another store
%%%
tag := "receipt-handoff"
%%%

A receive request names a subject to retain. Supplying a receiving reference restricts the operation to observation.

{choreography_sequence HydraDocs.ChoreographyDiagramData.receiptHandoff "One projected exchange. Supplying a receiving reference requests observation only. The reply carries either an acknowledgment or a refusal."}

:::definition "receipt-retention-phase" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.Phase, Hydra.Protocol.ReceiptHandoff.Retention.session, Hydra.Protocol.ReceiptHandoff.exchange")
The session tracks one registry and one binding. Preparation fixes the subject and reference. Between attempts the registry may prepare, install, lose roots, repair or authorize release.

A positive answer requires a tag supplied by an independent successful store check for that attempt. Tag text alone cannot attest to the check. Refusal or a missing tag supplies no positive evidence.
:::

Each operation starts in the indicated phase. Receive and observe assume matching requests and successful checks.

:::table +header
* * Phase
  * Reference lookup
  * Receive / observe
* * Absent / Pending
  * None / bound reference
  * Install or repair / refuse
* * Active
  * Bound reference
  * Replay / confirm
* * Released
  * Bound reference
  * Refuse / refuse
:::

:::theorem "receipt-handoff-retry" (parent := "protocols") (uses := "receipt-retention-phase, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.delivered_iff, Hydra.Protocol.ReceiptHandoff.Retention.repair, Hydra.Protocol.ReceiptHandoff.Retention.after_release")
Projected exchange acceptance requires the same subject and any supplied reference, leaving cuts before and after installation identical to the caller. Observation preserves state and returns the current tag, while release is irreversible along every trace and precludes positive decisions on fresh calls and retries (excluding rollback and forks at the registry).
:::

## When does delivery require an upload?

The {bpref "named-delivery-session"}[sender] observes a pinned reference or, without one, probes first and publishes only on request. A valid `Install` for the provisioned order can reach the {bpref "named-sender-delivery"}[receiver’s transfer action] on a local miss without a preceding `Probe`.

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedDelivery "Replay of one successful unpinned sender attempt. The probe returns .need, the publisher returns and the receiver confirms installation. The publisher can be a local callback. Its return alone says nothing about the receiving store."}

:::theorem "named-delivery-session" (parent := "protocols") (uses := "authority-call-exchange, receipt-handoff-retry") (lean := "Hydra.Protocol.NamedDelivery.exchange_iff, Hydra.Protocol.NamedDelivery.perform_iff, Hydra.Protocol.NamedDelivery.handoff")
Every typed acknowledgment in a prepared session fixes directory, worker key and destination from the root and closure metadata. The controller returns confirmation or refusal along the projected calls (with a `IsMonadHom` interpreter translating whole attempts), where probe confirmation and pinned observation require an active binding, installation can complete absent/pending bindings, and release markers prevent confirmation and reinstallation.
:::

## Observing a selection together
%%%
tag := "joint-observation-protocol"
%%%

Two {bpref "receipt-handoff-retry"}[single handoffs] can succeed under the same label at disjoint times. The joint request asks for one certificate covering the whole selection at one observation.

:::definition "joint-observation-session" (parent := "protocols") (uses := "authority-call-session") (lean := "Hydra.Protocol.JointObservation.exchange")
Global request–reply choreography for observing an entire registered output selection at a single receiving-store view.
:::
:::theorem "joint-observation-exchange" (parent := "protocols") (uses := "joint-observation-session, authority-call-exchange, placement-caller-session") (lean := "Hydra.Protocol.JointObservation.delivered_iff, Hydra.Protocol.JointObservation.caller_iff, Hydra.Protocol.JointObservation.exchange_iff")
Endpoint termination with caller acceptance holds iff both traces carry the retained request and permitted reply in order and the caller accepts the certificate.
:::
{choreography_sequence HydraDocs.ChoreographyDiagramData.jointObservation "One joint exchange. Here the recipient requires the whole selection at one cited receiving observation. The arrows omit the recipient’s evidence checks."}
# Progress
%%%
tag := "protocol-progress"
%%%
Trace inclusion constrains visible behavior; progress quantifies over maximal executions under stated transport and fairness assumptions ([Lynch and Tuttle](https://groups.csail.mit.edu/tds/i-o-automata.html)).
:::definition "progress-exchange" (parent := "protocols") (lean := "Hydra.Protocol.Progress.exchange")
Two-initial-state request–reply transition system witnessing trace equivalence with and without request deadlock.
:::
:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (uses := "progress-exchange") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock")
Two initial states admit identical finite traces, yet one replies to every request while the other can deadlock before replying.
:::

The {bpref "scheduler-progress"}[scheduler progress theorem] connects eligibility and capacity to service for outstanding work.
