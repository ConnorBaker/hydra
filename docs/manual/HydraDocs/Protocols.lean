import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraDeliveryLaws.Protocol.NamedDelivery
import HydraAdmissionLaws.LiveAdmission
import Cslib.Languages.Mech.Choreography.Basic
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
import HydraSystemLaws.Worker.ExecutionAuthority.CompletionHandoff
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryLaws.ReconciliationTrace
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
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
import HydraWebGatewayLaws.Jobsets.NotificationRecovery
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

A *choreography* specifies communication among roles. *Endpoint projection* derives each role’s program. A *local session* specifies legal transitions and their evidence for one participant. Hydra also defines sessions directly.

The {ref "protocol-guide"}[matrix] distinguishes projected endpoints, local sessions and checks on adapter calls. The {ref "lean-grpc-endpoints"}[deployed RPCs] cover selected exchanges. Matching a trace alone cannot establish delivery or commitment.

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

* *Trace.* Sequence diagrams show selected communications. The {bpref "named-delivery-session"}[sender] orders three separate calls on one installation path. The {bpref "projected-dialogue"}[range and upload projections] assume a shared transcript. Acceptance also requires the application’s payload checks.
* *State.* Phase diagrams omit state arguments and guards. {bpref "placement-upload-session"}[Finish] requires every input row. A {bpref "worker-scoped-trace"}[route projection] assumes aligned routing and a legal global trace.
* *Effect.* A transport acknowledgment can leave commitment uncertain. Adapters must correlate calls, replies and recovered state across interruptions. {ref "protocol-progress"}[Progress] requires separate service assumptions.

# Choreography model

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Prefix, Cslib.Languages.Mech.Choreography, Hydra.Protocol.Dialogue.exchange, Hydra.Protocol.Dialogue.network, Hydra.Protocol.AuthorityCall.exchange, Hydra.Protocol.AuthorityCall.serviceLts, Hydra.Protocol.AuthorityCall.endpointLts, Hydra.Protocol.AuthorityCall.caller, Hydra.Protocol.AuthorityCall.network")
CSLib Mech specifies local computations, messages and branch selections in one global program.
:::

The pinned module lacks asynchronous communication and recursive procedure semantics. CSLib also supplies labelled transition systems and trace equivalence. The Mech paper proves projection for its model. Nyarlathotep treats asynchronous projection and nondeterministic choice.
[CSLib Mech](https://api.cslib.io/docs/Cslib/Languages/Mech/Choreography/Basic.html) [CSLib TraceEq](https://api.cslib.io/docs/Cslib/Foundations/Semantics/LTS/TraceEq.html) [Mech](https://arxiv.org/html/2607.15174v1) [Nyarlathotep](https://arxiv.org/html/2611.24649v1)

:::theorem "projected-dialogue" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Dialogue.endpoint_projection, Hydra.Protocol.Dialogue.trace, Hydra.Protocol.Dialogue.residual, Hydra.Protocol.Dialogue.completed_trace")
Project one finite transcript of messages and senders onto both roles. From arbitrary stores, the synchronous network can deliver the whole transcript in order and terminate.

Every finite run delivers a prefix and leaves both programs at the remaining suffix. A prefix may end between request and reply. Joint termination requires exactly the prescribed communications.
:::

Even an invalid transcript admits this exchange. Receive stores a value without comparing it. {bpref "evaluation-report-before-start-reply"}[Different endpoint transcripts] can therefore disagree on the expected value.

## What survives a lost reply?

:::theorem "authority-call-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.service_trace, Hydra.Protocol.AuthorityCall.service_completed_trace, Hydra.Protocol.AuthorityCall.exchange_trace, Hydra.Protocol.AuthorityCall.completed_trace")
For any initial service cell, each permitted reply admits a terminating synchronous exchange. Every terminating exchange sends the original request and a permitted reply citing it. The client retains the reply and the service retains the request.

A deterministic operation and fixed authority state determine the reply. The service cell cannot attest commitment of the successor state.
:::

:::theorem "unary-caller-projection" (parent := "protocols") (uses := "authority-call-exchange, snapshot-placement-service") (lean := "Hydra.Protocol.AuthorityCall.projected_iff, Hydra.Protocol.AuthorityCall.no_second_request, Hydra.Protocol.AuthorityCall.answered_iff, Hydra.Protocol.AuthorityCall.acceptsBy_sound_iff")
Fix the request and reply relation. Project each terminating synchronous exchange to the submission and returned payload. These traces are exactly the accepted traces of the local caller using that relation, where the projected service admits only the single retained request (`no_second_request`), the caller accepts a single reply (`answered_iff`), and checking by key is sound iff equal keys imply identical permitted reply sets (`acceptsBy_sound_iff`). The submission still identifies the request even though the response event omits it.
:::

The {bpref "placement-caller-session"}[caller diagram] has the same phases for either check. The type enforces the chosen relation. A matching exchange shows what is possible. The adapter must still justify which call produced the reply.

:::theorem "authority-call-retry" (parent := "protocols") (lean := "Hydra.Protocol.AuthorityCall.trace_projection, Hydra.Protocol.AuthorityCall.cut_hides_application, Hydra.Protocol.AuthorityCall.recovered_reply_trace, Hydra.Protocol.AuthorityCall.delivered_at")
The caller retains the request across a cut. Hiding applications and permitted authority changes during disconnection projects every finite network trace to a legal caller trace. Cuts before and after application look identical. After recovery, a state-preserving retry can deliver its own reply. Agreement with the lost reply needs a replay law.

From a ready or uncertain connection, each delivered answer and final state result from applying the request to some reachable state. Reachability allows finitely many applications of that same request and permitted authority changes. It does not identify which calls took effect.
:::

## Changing an executor route

A fixed deployment can supply routes directly. For a mutable {bpref "executor-directory"}[directory], a worker or an operator could act as registrar. The registrar submits the directory identity, executor role, expected revision and proposed change. The directory checks the caller’s policy before invoking its provider.

{choreography_sequence HydraDocs.ChoreographyDiagramData.executorRegistration "One executor route change and its Boolean reply"}

:::theorem "executor-registration" (parent := "protocols") (uses := "executor-directory, unary-caller-projection, authority-call-retry") (lean := "Hydra.Protocol.ExecutorRegistration.applied_iff, Hydra.Protocol.ExecutorRegistration.projected_success_iff, Hydra.Protocol.ExecutorRegistration.submit_projected, Hydra.Protocol.ExecutorRegistration.retry_after_commit")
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

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "standing-policy-reconciliation") (lean := "Hydra.Jobset.Command, Hydra.Protocol.JobsetGateway.Reply, Hydra.Protocol.JobsetGateway.Phase, Hydra.Protocol.JobsetGateway.Message, Hydra.Protocol.JobsetGateway.Event, Hydra.Protocol.JobsetGateway.caller, Hydra.Protocol.JobsetGateway.exchange, Hydra.Protocol.JobsetGateway.endpointLts")
* *List* returns the configured jobsets, possibly none.
* *Operations* returns a jobset listing, configured roles and any reported limits, usage and scheduler worker routes. Capacity and usage can be sampled separately from the listing.
* *Steps* reports the latest visible run per configured jobset. A registration alone supplies no build list. A missing activity trace differs from an observed empty trace.
* *Read* distinguishes an unknown jobset, a jobset with no run and a latest run. Evaluation and build outcomes are separate.
* *Catalog* asks for visible invocations across jobsets. Each page identifies its evidence source. Scheduled rows can disclose a winning grant with its reservation state. A continuation fixes the scope and excludes the previous boundary.
* *History* lists retained run handles for the project and jobset. A known jobset can have an empty history.
* *History page* asks for a bounded list of handles. A continuation carries the last run number seen and the original upper handle. The gateway distinguishes an unknown jobset, an expired continuation and a page.
* *Job page* selects an ordered list of name segments within one jobset. Each run keeps its own selected outputs, even when the current configuration differs.
* *Run* looks up one invocation by project, jobset, epoch and run number. A later invocation can change the latest detail without changing this key.
* *Log* requests optional diagnostics for one run, segmented job name and output. A step also specifies its position and expected subject. A missing log and an empty log are distinct.
* *Trigger* supplies a name, force flag and optional occurrence identity. Local acceptance starts or reuses an active run. Durable acceptance reports registration and replay status. Other results distinguish unknown or disabled jobsets, missing or conflicting identities and exhaustion.
* *Restart* supplies a scoped parent run handle, force flag and an occurrence identity. A checked durable reply carries a greater run number and a different epoch. Replay returns the same child handle. Scheduling and the parent’s retained obligations are separate from this exchange.
:::

{session_fsm Hydra.Protocol.JobsetGateway.Phase Hydra.Protocol.JobsetGateway.Message "Each gateway command starts a separate caller session. Operations and Steps can observe different runs."}

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.JobsetGateway.exchange_trace, Hydra.Protocol.JobsetGateway.exchange_inv, Hydra.Protocol.JobsetGateway.detail_matches, Hydra.Protocol.JobsetGateway.cut_ends")
For a command and observation satisfying the supplied relation, the projected CSLib endpoints can exchange both synchronously and terminate. A typed read fixes the project and jobset of every present detail; a delivered reply completes the two-event session, while a cut ends it after the request alone and can leave a trigger’s effect unknown.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jobsetHistory "For project p and jobset n, the caller selects a nonblank epoch and run number from the returned history. The second exchange can still report absence."}

The result type permits a durable replay for an anonymous trigger. The {bpref "http-gateway-dispatch"}[handler] checks the decoded command before returning a result.

:::theorem "jobset-gateway-checked-reply" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.checkedRead_observed_iff, Hydra.Protocol.JobsetGateway.checkedTrigger_registered_iff, Hydra.Protocol.JobsetGateway.checked_exchange, Hydra.Protocol.JobsetGateway.cut_excludes_checked_reply")
A present detail or history passes exactly when the project and jobset match. A present run must also match the requested nonblank epoch and run number. Present jobset details advertise the mounted log and restart handlers. Run details advertise log support. Restart eligibility and authorization require evidence about the selected run, and follow-up lookups of a restarted child (`JobsetGateway.lean`) must cite the original parent epoch and run number. The checker preserves a registered run and replay flag iff the trigger identity is nonempty after trimming ASCII whitespace. Mismatch yields unavailability. Explicit absence stays absent.

For a restart the checker also requires a valid parent and a distinct greater child handle. For every decoded command and service answer the projected endpoints can complete the checked exchange. A cut precludes later receipt in that local session.
:::

:::theorem "jobset-gateway-substitution" (parent := "jobset-gateway-protocol") (uses := "jobset-service-interface, jobset-gateway-checked-reply, jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.handle_outcome, Hydra.Protocol.JobsetGateway.callerTraces_subset_iff, Hydra.Protocol.JobsetGateway.replies_eq")
Fix one decoded command. Both caller sessions permit waiting and a cut without a reply. The replacement introduces no new finite caller trace exactly when each answer it can deliver occurs in a projected exchange for that command under the original reply relation. On an exception the shared handler tries to report the error and returns unavailability. Completed answers additionally correlate with their originating call positions (`Occurrence.session`).
:::

Force authorization and a {bpref "jobset-registration-protected-replay"}[retained submission] require separate evidence.

In the HTTP/1 gateway (`JobsetGateway.lean`, `Historical.lean`, `JobsetHttpResponse.lean`), the mounted callbacks parse origin-form targets, route trigger POSTs (202 JSON on durable registration, 400 on invalid JSON), historical run and detail GETs, v1 build/step log GETs, and `POST /api/v2/jobsets/attempt-logs` (enabled via `nix run .#hydra-direct-gateway -- --init-attempt-logs DATABASE > ARCHIVE.json` and `--serve-attempt-logs ARCHIVE.json CONFIG` for trusted loopback clients, with `GET /api/v2/jobsets/attempt-logs` reporting `enabled`), dispatching each pending head onto a per-connection task and channel and gating unsafe methods on outbox writes.

:::theorem "jobset-gateway-transport-refinement" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-substitution, http-gateway-dispatch, typed-gateway-registration, jobset-registration-protected-replay") (tags := "open-obligation")
*Open obligation.* Tie observed connection reads and the server’s machine state to the replayed head. Establish that the connection loop reaches dispatch with those events and the intended stream and channel. Verify task completion and successful channel delivery to the selected response event. Establish the machine and channel correspondence across buffered requests, arbitrary keep-alive reads and additional HTTP commands with their intended targets and methods. Relate each prepared body to its handler task, response channel, framing and writes on that connection, including peer closure. Establish what the caller actually receives. Link the trigger continuation to the completed stream and its scheduling. Establish authenticated routing, force authorization and the Perl caller’s association of each receipt with its original request. Preserve capabilities and the complete diagnostic key through delivery. For {bpref "http-gateway-dispatch"}[attempt discovery], pair the reply with the requesting step and preserve the ordered stream bindings. Establish delivery and reply order separately. A retry may answer first. Anonymous local retries can reuse an active run or start another. Durable retries require the same identity and exact submission. Show that replicas preserve each {bpref "typed-gateway-registration"}[run handle and its original selections] across recovery. A gRPC adapter needs its own correspondence.
:::

## Registering a trigger and retrying it

:::theorem "jobset-registration-service" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistration.Service.exchange_iff")
The command contains a scoped trigger, exact submission and candidate input binding. Every completed synchronous exchange leaves the command at the registry and its correlated reply at the caller.

For every initial message cell, delivery and the separately computed registry transition give four cases.

* *New trigger.* Successful allocation records the submission, current candidate and attempt. Allocation failure reports exhaustion.
* *Known trigger.* A changed submission conflicts. An exact submission replays the original run even if the candidate changed.

Only fresh acceptance changes the binding map.
:::

The reply cites the current candidate even on replay. Endpoint stores cannot establish durable commitment, allocation freshness or invocation order.

:::theorem "jobset-registration-protected-replay" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-retry") (lean := "Hydra.Protocol.JobsetRegistration.lost_reply_replayed, Hydra.Protocol.JobsetRegistration.Service.retry_after_cut")
After commitment and reply loss, retry through a replacement preserving the history recovers the original binding and attempt for the same scoped submission. Replay leaves the replacement history unchanged regardless of its resolver. The caller trace includes submission, cut, retry and receipt; without retention, a cut can yield a fresh attempt.
:::

## Reading a registry snapshot

:::theorem "jobset-registry-read-exchange" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, snapshot-placement-service, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.accepted_iff, Hydra.Protocol.JobsetRegistryRead.wrong_query, Hydra.Protocol.JobsetRegistryRead.exchange_trace, Hydra.Protocol.JobsetRegistryRead.lookup_retained")
A snapshot has distinct triggers and strictly increasing positive invocation numbers per scope (`Inventory`, `Lookup`, `Latest`, and `Page` at the effective ceiling, where the {bpref "native-registration-transfer"}[native adapter] retains the original request). The {bpref "placement-caller-session"}[caller session] accepts exactly the request followed by a reply pairing that command with its snapshot observation, where the query key must identify the entire query and appending registrations preserves lookups and earlier page cuts.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.registry "Independent registry calls. Replay cites the current candidate and returns the original binding. The read has its own snapshot."}

The {bpref "native-trigger-registry"}[gRPC reply] supplies authority, scope, result and entries. The original call supplies method, cursor and limit. These fields alone cannot establish completeness.

## What survives a change of writer?

:::theorem "protected-registration-read" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-protected-replay, jobset-registry-read-exchange, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistryRead.represents_iff, Hydra.Protocol.JobsetRegistryRead.perform_rows, Hydra.Protocol.JobsetRegistryRead.protected_registration_read, Hydra.Protocol.JobsetRegistration.Promotion.protected_replay")
A snapshot represents a writer’s scoped binding map iff every lookup agrees. Fresh acceptance appends one row; replay, conflict and exhaustion preserve all rows. Assume an empty-to-invoked or represented writer where the protected log covers the fresh acceptance. After any finite history of replication and promotion, an authorized applied snapshot serving that scope (even lagging) recovers the run by lookup, inventory and a one-row page after the previous last invocation, and a replacement representing the active writer replays the original submission unchanged despite a different candidate. Backfilling behind an existing invocation still misses cursor-based traversal past that invocation.
:::

# Submitting and observing a build
%%%
tag := "build-ingress-protocol"
%%%

:::group "build-ingress-exchanges"
Build ingress exchanges
:::

:::theorem "build-ingress-retry" (parent := "build-ingress-exchanges") (uses := "unary-caller-projection, authority-call-retry") (lean := "Hydra.Controller.BuildIngress.Session.submit_retry, Hydra.Controller.BuildIngress.Session.observe_retry, Hydra.Controller.BuildIngress.Session.owned_iff, Hydra.Controller.BuildIngress.Session.submit_answered")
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

:::theorem "report-delivery-refinement" (parent := "discovery-delivery") (uses := "ordered-report-projection, absence-requires-coverage, accepted-report-preservation") (lean := "Hydra.Evaluator.ReportDelivery.State.initial_project, Hydra.Evaluator.ReportDelivery.State.step_refines, Hydra.Evaluator.ReportDelivery.State.run_refines, Hydra.Evaluator.ReportDelivery.State.report_replay")
For one invocation, the empty receiver denotes the initial prefix. After any finite delivery history in any arrival order, projection equals the fold of visible offers and seals, preserving the first marker and keeping jobs visible across gaps while blocking absence until complete covered receipt. A late report may offer and seal in one step. Exact replay emits nothing and leaves the receiver unchanged.
:::

## Discovery session refinement

:::theorem "discovery-session-refinement" (parent := "protocols") (uses := "early-job-admission, accepted-report-prefix, causal-policy") (lean := "Hydra.CausalAdmission.Discovery.resume, Hydra.CausalAdmission.Discovery.suffix, Hydra.CausalAdmission.Discovery.dispatch_iff, Hydra.CausalAdmission.Discovery.no_second_dispatch")
Follow one protected evaluator journal from an empty inbox. Assume compatible positions, independent evidence for the terminal result and coverage, and a common order of policy changes and first assignments at one authority. Only pages matching the invocation, source and journal contribute reports or a marker. The receiver needs the marker and every declared position to seal. A cut preserves the inbox and shared authority. Reordering and retry with the same delivered events preserve final discovery. Earlier decisions can differ.

Every first dispatch identifies a delivered positive report, its source and a selected output. At the decision the worker must still be permitted, compatible and able to use the inputs. The same transaction installs the assignment and charges shared capacity within its limits. Across these contacts, which include no release, even a rival controller with a fresh operation cannot dispatch the generation a second time.
:::

:::proof "discovery-session-refinement" (uses := "report-delivery-refinement, report-inbox-exact-retention, causal-admission-safety")
Flatten the accepted pages of each prefix. {bpref "report-inbox-exact-retention"}[Exact retention] identifies the delivered ordinal behind each positive lookup. Apply {bpref "report-delivery-refinement"}[receiver refinement] from the actual checkpoint for a suffix. At a grant, replace the followed invocation’s report map with this projection and apply {bpref "causal-admission-safety"}[first admission] to the current ledger. Each successful attempt adds a hold. Policy changes preserve holds and may revoke eligibility.

In the checked example another invocation with the same inputs cannot authorize the job. Position one from the right invocation suffices after a cut, even before position zero arrives. Adapters must establish page authenticity, journal and checkpoint continuity across replacement, current policy and shared transactions. Worker execution and scheduling progress need separate evidence.
:::

{ref "admission-interface"}[Admission] may precede staging. Execution needs each input when consumed, through prior staging, realization on demand or remote reads. A closure requirement needs evidence in the worker’s reading context. Policy may accept a cached result.

# Starting a configured evaluator
%%%
tag := "evaluation-start-protocol"
%%%

:::group "evaluation-start-protocol"
Evaluation start and replay
:::

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationStart.Request, Hydra.Protocol.EvaluationStart.Reply, Hydra.Protocol.EvaluationStart.Phase, Hydra.Protocol.EvaluationStart.Message, Hydra.Protocol.EvaluationStart.caller, Hydra.Protocol.EvaluationStart.exchange, Hydra.Protocol.EvaluationStart.endpointLts, Hydra.Protocol.AsyncEvaluationStart.transport, Hydra.Protocol.EvaluationPrelaunch.network")
Start fixes the attempt, invocation and configured profile. Optional fields constrain the binding and identify the operation.

* Admission reports a new or existing exact journal binding.
* Refusal identifies an unknown profile, failed precondition or occupied attempt with another binding.
* Unavailability or a cut permits exact retry. Commitment remains unknown.
:::

{session_fsm Hydra.Protocol.EvaluationStart.Phase Hydra.Protocol.EvaluationStart.Message "Evaluation start phases generated from the Lean message constructors"}

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, configuration-edit-composition") (lean := "Hydra.Protocol.EvaluationStart.recorded_journal_binding, Hydra.Protocol.EvaluationStart.refusal_preserves_attempt, Hydra.Protocol.EvaluationStart.replay_after_cut_with, Hydra.Protocol.EvaluationStart.exchange_trace")
A fresh begin records the result of applying the journal’s binding function to the configured profile bytes and optional operation, and both projected endpoints complete the synchronous exchange; an existing reply observes that prior binding, while refusal preserves the attempt even for an unknown profile. An inventory edit before Start preserves acceptance iff the selected profile still supplies the expected binding; after a cut, an attributed retry replays `existing` when the journal retains the matching token and profile. A cursor for the confirmed attempt and derived binding accepts only pages citing both.
:::

:::theorem "async-evaluation-start-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.project_trace, Hydra.Protocol.AsyncEvaluationStart.retired_call_never_confirms, Hydra.Protocol.AsyncEvaluationStart.confirmation_records_expected_binding, Hydra.Protocol.AsyncEvaluationStart.discard_iff")
Finite asynchronous caller traces project to Start. Each retry keeps the request and changes the physical call identity. Confirmation requires the expected method, attempt, profile, token and authoritative evidence for the current call. A retired call identity or wrong token cannot confirm and permits silent discard without changing state.

Relabeling a retired reply cannot transfer evidence of a fresh admission to a retry. But if both calls observe one existing binding, relabeling yields the identical retry value. {bpref "evaluation-start-transport-refinement"}[Transport correspondence] must establish physical attribution.
:::

{session_fsm Hydra.Protocol.AsyncEvaluationStart.State Hydra.Protocol.AsyncEvaluationStart.Step "Start transport steps. A cut permits retry. An authoritative refusal ends the call. Discard leaves the current state intact."}

{bpref "durable-jobset-evaluator-adapter"}[Operation identity] must distinguish invocations sharing an attempt key. Allocation and encoding belong to the gateway adapter.

The {bpref "managed-start-recovery"}[original unary reply] omits the binding. Given faithful codecs and journal decisions, matching admission to its submission yields the projected exchange. A transport error leaves commitment unknown. A retained unseen begin yields replay on a matched successful retry. The {bpref "managed-start-recovery"}[authority-qualified method] also checks the binding and journal identity. {bpref "evaluation-start-transport-refinement"}[Delivery, order and journal continuity] remain external.

Prelaunch and replacement validate grant data using shared profile, token and terminal types. The evaluator must compare the full expected binding with its configured profile and executable.

## Preventing a delayed Start

An unused attempt can still admit an in-flight Start after grant replacement. Exclusion requires a decision at the producer admission authority.

:::definition "evaluation-prelaunch-session" (parent := "evaluation-start-protocol") (uses := "prelaunch-authority, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationPrelaunch.perform, Hydra.Protocol.EvaluationPrelaunch.Phase, Hydra.Protocol.EvaluationPrelaunch.Message, Hydra.Protocol.EvaluationPrelaunch.caller")
After authorization and profile validation, prelaunch binds and seals one unused attempt. The request fixes attempt, profile key, expected binding and token. Only creation or replay confirms exclusion. Occupation identifies an ordinary begin for this source. Conflict identifies an incompatible binding or outcome. A cut permits exact retry.
:::

{session_fsm Hydra.Protocol.EvaluationPrelaunch.Phase Hydra.Protocol.EvaluationPrelaunch.Message "Prelaunch caller phases generated from the Lean message constructors. The arrows omit the retained request."}

:::theorem "evaluation-prelaunch-race" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-retry, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationPrelaunch.project_trace, Hydra.Protocol.EvaluationPrelaunch.cut_race, Hydra.Protocol.EvaluationPrelaunch.confirmed_fences_start, Hydra.Protocol.EvaluationPrelaunch.exchange_trace")
Hiding authority steps projects every finite network trace to the caller session, and every answered trace admits synchronous endpoint termination. For an unused attempt, identical caller observations admit two outcomes: a cut before application permits a delayed Start to win (`occupied` on retry), whereas a cut after commit yields `replayed` and excludes all fresh launches for the attempt.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.prelaunch "One delivered prelaunch exchange generated from the CSLib choreography"}

{bpref "prelaunch-winner"}[A zero-report terminal] can follow an ordinary begin. A Start refusal can leave an attempt unused. Refusal before prelaunch arbitration supplies no exclusion. Deployment must serialize racing and delayed calls, correlate replies and preserve winners across replacement. An ordinary winner needs its own {bpref "evaluation-settlement-evidence"}[settlement evidence].

{bpref "durable-jobset-evaluator-adapter"}[Staging failure] after ordinary begin can produce `prelaunchRejected` before command launch. Exact Start replays that attempt. Retrying transfer requires a new attempt. Owner loss before sealing can leave the journal open.

## Replacing an interrupted evaluation

Start replay recovers a retained binding even after producer loss. Received reports keep their original attempt. {bpref "evaluation-prelaunch-session"}[Prelaunch] cannot exclude an ordinary winner.

A {bpref "evaluation-replacement-grant"}[new grant] overlaps the earlier charge. Capacity for only one evaluation can block replacement until the earlier producer has {bpref "evaluation-settlement-evidence"}[settlement evidence].

:::definition "evaluation-recovery-session" (parent := "evaluation-start-protocol") (uses := "evaluation-replacement-grant, reserved-grant-planner-session, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationRecovery.Plan, Hydra.Protocol.EvaluationRecovery.Profile, Hydra.Protocol.EvaluationRecovery.request, Hydra.Protocol.EvaluationRecovery.Observation, Hydra.Protocol.EvaluationRecovery.Phase, Hydra.Protocol.EvaluationRecovery.Message, Hydra.Protocol.EvaluationRecovery.session")
Replacement compares the designated assignment, preserves completion key, claimant and decoded demand, changes grant operation and checks the predecessor’s provisioned journal identity. Start uses the successor attempt and token at that authority.

The session covers one controller’s admission path and its finite prefixes. Refusals and concurrent callers are outside its scope.
:::

{session_fsm Hydra.Protocol.EvaluationRecovery.Phase Hydra.Protocol.EvaluationRecovery.Message "Recovery phases from the Lean message constructors. The diagram omits call numbers and evidence carried by each transition."}

:::theorem "evaluation-recovery-confirmation" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-session, reserved-grant-cut-replay, async-evaluation-start-projection") (lean := "Hydra.Protocol.EvaluationRecovery.project_trace, Hydra.Protocol.EvaluationRecovery.submission_requires_grant, Hydra.Protocol.EvaluationRecovery.confirmed_successor, Hydra.Protocol.EvaluationRecovery.wrong_authority")
Grant events project to a planner trace and Start events to an asynchronous successor trace, with each Start requiring a successor grant response and dispatch observation. Confirmation matches the successor, witnesses begin, preserves authority, profile name, binding and invocation, increases the attempt number, changes the token, and requires the validated authority identifier to match the planned journal identifier.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.recovery "Two separate CSLib exchanges on a recovery path without cuts. The controller acts first as planner, then as Start caller."}

Recovery orders grant before Start with an intervening dispatch check omitted here. Commits are independent.

{bpref "managed-start-recovery"}[Managed Start] can recover a retained begin after reply loss. Deployment must justify grant, dispatch, journal history per authority and physical reply attribution. Fresh attempts require allocator coordination. The successor needs its own history. {bpref "evaluation-replacement-reports"}[Committed reports] can retain their original citations on retry. Replacement supplies no terminal for an interrupted prefix.

## Scoped evaluator session

:::group "evaluation-shard-protocol"
Evaluation shard session
:::

:::definition "evaluation-shard-session" (parent := "evaluation-shard-protocol") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationShard.Assignment, Hydra.Protocol.EvaluationShard.Phase, Hydra.Protocol.EvaluationShard.Message, Hydra.Protocol.EvaluationShard.exchange")
A shard binds attempt, parent, exact input and scope. Begin and replay agree on assignment. The reader accepts attributed pages within scope.
:::

{session_fsm Hydra.Protocol.EvaluationShard.Phase Hydra.Protocol.EvaluationShard.Message "Evaluation shard phases generated from the Lean message constructors"}

The outer phases use the {bpref "evaluation-start-session"}[Start] and {bpref "remote-evaluation-page-session"}[page] sessions. Publication sends a scope claim to the parent.

:::theorem "evaluation-shard-publication" (parent := "evaluation-shard-protocol") (uses := "evaluation-shard-session, mech-syntax, scoped-shard-frontier, authority-call-retry") (lean := "Hydra.Protocol.EvaluationShard.Assignment.confirmed_binding, Hydra.Protocol.EvaluationShard.Path.publication, Hydra.Protocol.EvaluationShard.publication_trace, Hydra.Protocol.ShardDelegation.exact_receipt_after_cut")
Publication requires a journal drained at the cited successful terminal count and valid scope evidence; projected endpoints deliver the claim synchronously, while settlement cuts before and after commit yield identical caller traces and exact receipt replay when the operation record survives. Asynchronous delivery, durable settlement and replacement authority remain open.
:::

{session_fsm Hydra.Protocol.AuthorityCall.Phase Hydra.Protocol.AuthorityCall.Message "The shard settlement caller uses the shared authority session. After a cut, the caller cannot tell whether settlement took effect."}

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

:::definition "remote-evaluation-page-session" (parent := "remote-evaluation-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationPages.Cursor, Hydra.Protocol.EvaluationPages.Accepts, Hydra.Protocol.EvaluationPages.Phase, Hydra.Protocol.EvaluationPages.Message, Hydra.Protocol.EvaluationPages.Path, Hydra.Protocol.EvaluationPages.exchange, Hydra.Protocol.EvaluationPages.endpointLts, Hydra.Protocol.PagedReportDelivery.inbox, Hydra.Protocol.PagedReportDelivery.transport")
Pull requests a positive limit at the current position. Acceptance checks attempt, attributed source, position and consecutive reports within the limit. A repeated marker must agree with the first. The reader cannot advance beyond a known count or accept an empty page below it, even if the page omits the marker. Unknown attempt, offset ahead of prefix and retention expiry are distinct. Transport failure permits retry at the same cursor.
:::

{session_fsm Hydra.Protocol.EvaluationPages.Phase Hydra.Protocol.EvaluationPages.Message "Remote report reader phases generated from the Lean message constructors"}

:::theorem "bounded-page-delivery-refinement" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session, report-delivery-refinement") (lean := "Hydra.Protocol.EvaluationPages.Cursor.advance_cursor, Hydra.Protocol.EvaluationPages.exchange_trace, Hydra.Protocol.PagedReportDelivery.resource_retry_same_cursor, Hydra.Protocol.PagedReportDelivery.trace_refines_prefix")
Every finite path preserves attempt and source and advances the cursor by the number of accepted reports, while each pull–reply pair admits a synchronous exchange (with the reader checking attempt and source). For one bound producer, exhaustion retry preserves the cursor and halves the positive limit; accepted pages deliver ordered rows and a terminal on draining its count, refining the local inbox without establishing name coverage.
:::

A deadline or size failure at limit one can stop the reader. Progress needs responsive calls, readable retained pages and polling after idle pages. The producer can remain open without appending.

### Reading one report in byte ranges

:::theorem "ordered-range-session" (parent := "remote-evaluation-protocol") (uses := "placement-caller-session, bounded-page-delivery-refinement, projected-dialogue") (lean := "Hydra.Protocol.RangeSession.Rounds.at_position, Hydra.Protocol.RangeSession.page_exchange_iff, Hydra.Protocol.RangeSession.Complete.progress, Hydra.Protocol.RangeSession.crossed")
Fix optional authority, attempt, ordinal and positive byte limit. Each {bpref "placement-caller-session"}[accepted request–reply pair] starts at the combined length of all earlier payloads, echoing all identifiers and the offset. At report limit one, page acceptance is equivalent to both a legal page transition and a terminating projected exchange; with matching size and interior offsets, projecting both roles from one complete transcript pairs consecutive requests and replies through the final byte, whereas separate transcripts can disagree on authority.
:::

{session_sequence HydraDocs.RangeDiagramData.orderedRanges "One reader accepts two replies for the same report. The three-byte prefix determines the next offset. The arrows show the caller’s observations assuming delivery."}

A reader requesting one byte can accept the first byte of a two-byte report and stop. That exchange terminates with half the report unread.

The adapter must tie the {bpref "qualified-acknowledged-range"}[transcript] to actual calls and a common source and journal history.

{bpref "qualified-acknowledged-range"}[Chunked reads] keep the first terminal observation. A page seal implies all accepted ranges carried that count and outcome. Proving {bpref "qualified-acknowledged-range"}[journal sealing] requires matching the served snapshots. The adapter must also justify {bpref "grpc-evaluation-large-record-transport"}[bounded readability] and relate ordinary decoded pages to the bound journal.

A shard callback can fail after partial delivery but before cursor advance. Durable acceptance and recovery must cover this prefix. See {ref "verification"}[runtime checks].

## Revisiting an open evaluation

The {ref "evaluation-start-protocol"}[Start caller] and {ref "remote-evaluation-protocol"}[reader] observe different sessions. Either may receive the first reply. Later sweeps can resume at retained checkpoints.

:::definition "evaluation-sweep-sessions" (parent := "remote-evaluation-protocol") (uses := "async-evaluation-start-projection, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationSweeps.Plan, Hydra.Protocol.EvaluationSweeps.Plan.source, Hydra.Protocol.EvaluationSweeps.Plan.Aligned, Hydra.Protocol.EvaluationSweeps.State, Hydra.Protocol.EvaluationSweeps.Event, Hydra.Protocol.EvaluationSweeps.Step, Hydra.Protocol.EvaluationSweeps.sweeps")
Fix a Start request, expected and configured profile binding and token-to-binding function. Aligned checkpoints identify the same attempt and journal binding. Equal bindings can hide distinct tokens. Sweeps interleave Start replies and cuts, pending settlement and accepted reads. State records next session number, admission confirmation and cursor. Durable progress requires secured registrations.
:::

:::theorem "evaluation-report-before-start-reply" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, async-evaluation-start-projection, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationSweeps.retained, Hydra.Protocol.EvaluationSweeps.checkpoint, Hydra.Protocol.EvaluationSweeps.Causality.producer, Hydra.Protocol.EvaluationSweeps.Causality.early")
Finite aligned sweeps preserve attempt, attributed binding and retained marker across Start retries, unknown-attempt replies, and cuts, advancing the ordinal by accepted row counts. A reader can accept a first report before Start admission reaches the caller; a nonempty accepted page aligned with a protected first-use history and its marker implies an ordinary begin won, so later confirmation reports an existing attempt even across cuts.
:::

Delivery order cannot establish this prefix relation. Deployment must justify journal observations for the page and each physical call, report contents and retention. Common history requires {bpref "evaluation-start-transport-refinement"}[Start correspondence] and a durable {bpref "report-registration-checkpoint"}[registration checkpoint].

## Settling a reserved evaluation
%%%
tag := "evaluation-settlement-protocol"
%%%

:::group "evaluation-settlement-protocol"
Evaluation observations and reservation settlement
:::

:::definition "evaluation-settlement-session" (parent := "evaluation-settlement-protocol") (uses := "bounded-page-delivery-refinement, managed-worker-recovery-session") (lean := "Hydra.Protocol.EvaluationSettlement.Observation, Hydra.Protocol.EvaluationSettlement.session, Hydra.Protocol.EvaluationSettlement.reportEvents, Hydra.Protocol.EvaluationSettlement.reservationEvents")
For one consumed grant, interleave reader and reservation sessions. The reader observes a marker and delivery through its count. Command exit covers the supervised process. Transport uncertainty adds no authority evidence. Only the reservation session can retain whole-attempt evidence and release this grant.
:::

* The {ref "remote-evaluation-protocol"}[reader] keeps its transitions. {bpref "bounded-page-delivery-refinement"}[Bounded delivery] adds the terminal to the inbox on draining its count.
* The {bpref "managed-worker-recovery-traces"}[managed trace] projects to {ref "worker-control-protocol"}[worker phases]. Consumed permission starts `active`. Verified evidence gates `quiescent` and `settled`. Reattachment and busy replies preserve phase.

:::theorem "evaluation-settlement-evidence" (parent := "evaluation-settlement-protocol") (uses := "evaluation-settlement-session, managed-worker-recovery-traces") (lean := "Hydra.Protocol.EvaluationSettlement.project_trace, Hydra.Protocol.EvaluationSettlement.no_reservation_effect, Hydra.Protocol.EvaluationSettlement.release_requires_whole_attempt, Hydra.Protocol.EvaluationSettlement.reported_exit_can_leave_hold_busy")
Projection preserves both traces. Reports, command receipts and cuts alone leave the reservation unchanged. Even drained reports, successful exit and exact attachment permit a busy reply. Release requires retained whole-attempt evidence for the same grant, occurrence and epoch. Without it, queries and retries preserve the charge.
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

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "bounded-page-delivery-refinement, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch, Hydra.Protocol.ReportMaterialization.Phase, Hydra.Protocol.ReportMaterialization.Message, Hydra.Protocol.ReportMaterialization.Path, Hydra.Protocol.ReportMaterialization.Batch.session, Hydra.Protocol.ReportMaterialization.exchange, Hydra.Protocol.ReportMaterialization.endpointLts")
Each intent cites a positioned report and selection justification. Requests form a set. A receipt requires a generation recording the exact intent and can be observed repeatedly. Reply loss leaves commitment uncertain. Checkpointing requires each intent secured by registration or retained evidence reconstructing it exactly.
:::

{session_fsm Hydra.Protocol.ReportMaterialization.Phase Hydra.Protocol.ReportMaterialization.Message "Report registration phases generated from the Lean message constructors"}

:::theorem "report-registration-checkpoint" (parent := "report-registration-protocol") (uses := "report-registration-session, realization-registration-replay, mech-syntax") (lean := "Hydra.Protocol.ReportMaterialization.Path.checkpoint_recoverable, Hydra.Protocol.ReportMaterialization.no_checkpoint_of_unrecoverable, Hydra.Protocol.ReportMaterialization.lost_reply_then_replay, Hydra.Protocol.ReportMaterialization.Batch.exchange_trace")
Every finite path from initial state to checkpoint supplies a registration receipt or reconstruction evidence per selected intent, inducing a terminating synchronous choreography exchange (with lost replies silent); losing a reply without reconstruction blocks checkpointing until exact retry recovers the generation.
:::

Changing only the receipt intent can leave the projected consumer unchanged. Deployment must correlate receipt and request and justify the registry binding for the returned generation. An empty intent list passes even if the page introduces a selected job; {bpref "sqlite-report-admission"}[selector coverage] derives the list from the accepted prefix, page, rules and evidence function.

## Registering every occurrence in order
%%%
tag := "ordered-report-session"
%%%

One receipt can secure a repeated intent in the set session. Ordered registration also requires one callback return per occurrence.

:::definition "ordered-report-session" (parent := "report-registration-protocol") (uses := "report-registration-session") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.Prefix, Hydra.Protocol.ReportMaterialization.Ordered.Prefix.advance, Hydra.Protocol.ReportMaterialization.Ordered.State, Hydra.Protocol.ReportMaterialization.Ordered.Event, Hydra.Protocol.ReportMaterialization.Ordered.Move, Hydra.Protocol.ReportMaterialization.Ordered.session")
The consumer traverses a fixed list. Each occurrence requires a request, a receipt justifying the exact intent and key, and normal callback return. Reply loss, refusal or callback failure ends the pass. A receipt preceding callback failure remains secured in the set session. Retry starts another pass.
:::

{session_fsm Hydra.Protocol.ReportMaterialization.Ordered.State Hydra.Protocol.ReportMaterialization.Ordered.Move "One ordered pass. Arrows use the Lean Move constructor names. The diagram hides the selected list, keys and guard proofs."}

Both checkpoint transitions require report acceptance. `empty` skips notification. `guarded` requires successful notification.

:::theorem "ordered-report-checkpoint" (parent := "report-registration-protocol") (uses := "ordered-report-session, report-registration-checkpoint") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_iff, Hydra.Protocol.ReportMaterialization.Ordered.project_trace, Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace, Hydra.Protocol.ReportMaterialization.Ordered.duplicate_loss")
A trace from the initial state reaches the specified checkpoint iff page delivery precedes one request, receipt and callback return per occurrence in order, then one notification return for a nonempty list and finally the checkpoint; every finite ordered trace projects to the set session without reconstruction, and duplicate reply loss blocks only the interrupted ordered pass while permitting a fresh replay pass.
:::

## From rows and open pages to a checkpoint

:::theorem "ordered-runtime-retry" (parent := "report-registration-protocol") (uses := "ordered-report-checkpoint, ordered-registration-correspondence, selection-registration-interface") (lean := "Hydra.Controller.ReportMaterialization.Runtime.step_returns, Hydra.Controller.ReportMaterialization.Runtime.step_lost, Hydra.Controller.ReportMaterialization.Runtime.hidden_receipt, Hydra.Controller.ReportMaterialization.Runtime.model_retry")
`Core.registerRows` and `Core.step` advance through polling, classification and ordered receipt callbacks; on registration I/O error or notification failure after commit, the old checkpoint remains while any represented state preserving confirmed and committed pairs (justified against inventory prefix extension) admits exact model replay of the confirmed prefix and unanswered pair on retry (`ReportMaterialization.lean`).
:::

:::theorem "open-report-pass" (parent := "report-registration-protocol") (uses := "sqlite-report-admission, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.exact, Hydra.Controller.ReportMaterialization.Streaming.Run.receipt_iff, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_receipt")
Chain successful single-report steps from ordinal zero by checkpoint, under {bpref "sqlite-report-admission"}[relay and storage premises] and matching protection cuts covering the encoded source and prefix. Only a name’s first report contributes, with no intents for diagnostics; matching jobs preserve repeated selections in order with citations at their original ordinals, and restart from zero against an extending registry inventory recovers the exact original keys (`PositiveDiscovery.lean`).
:::

:::theorem "open-report-membership" (parent := "report-registration-protocol") (uses := "open-report-pass, qualified-acknowledged-range, absence-requires-coverage") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.positive, Hydra.Controller.ReportMaterialization.Streaming.crossed, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_membership, Hydra.Controller.ReportMaterialization.Streaming.Run.unseen")
Apply an {bpref "qualified-acknowledged-range"}[unmarked relay] to the next protected row of an open pass. A decodable row from another attempt or source at that ordinal returns a remote error before registration. For a first positive answer at an unseen name, require the actual step and notification gate to succeed. The new checkpoint remains open, cites the original line and establishes membership under the original input. Every output selected by the supplied rules has a receipt in this page and a successful callback. The producer may have sealed by the time the callback returns.

For replay from zero, require both passes’ serving snapshots to extend one protected payload cut long enough to cover the source and cited ordinal. The last applied page of the first pass establishes agreement with that cut through the cited row. Replay recovers membership, the same line and the same accepted report exactly when it passes that ordinal. A name missing from the decoded prefix remains unknown even if the table is finished with a producer outcome alone.
:::

## Replaying the named queue’s journal

:::theorem "named-report-visit" (parent := "report-registration-protocol") (uses := "ordered-runtime-retry") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified.exact, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.checked_iff_perm")
Normal return for a grant requires enrollment checks (exact permutation of distinct authority/profile-filtered selection pairs) followed by descriptor and assignment checks, polling, restoration of journal answers below the frontier, ordered positive registrations and checkpoint append. Request order agrees with independent prefix replay given prior membership agreement; authenticate polling and lookup separately (`named-sqlite-replay`).
:::

# Advisory placement exchange
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (lean := "Hydra.Protocol.RequestReply.Phase, Hydra.Protocol.RequestReply.Message, Hydra.Protocol.RequestReply.caller, Hydra.Protocol.Placement.caller, Hydra.Protocol.Placement.Service.network, Hydra.Protocol.Placement.Scope.caller, Hydra.Protocol.Placement.Upload.Session.caller, Hydra.Protocol.Placement.Upload.Global.service, Hydra.Protocol.Placement.Upload.Global.exchange")
A session fixes a request and a reply relation. For placement the request is a snapshot and the reply proposes a plan.

A new exchange may use any request.
:::

:::table +header
* * Caller observation
  * Consequence
* * Decline
  * No planner call
* * Transport cut
  * No observed reply
* * Unsuccessful status or invalid reply
  * No accepted plan
* * Accepted plan
  * Satisfies the relation for this snapshot
:::

{session_fsm Hydra.Protocol.RequestReply.Phase Hydra.Protocol.RequestReply.Message "The request and reply session used for a placement call or a single range read"}

## Checking a proposal against its snapshot

:::theorem "snapshot-placement-service" (parent := "placement-protocol") (uses := "placement-caller-session, snapshot-placement-validation, authority-call-exchange") (lean := "Hydra.Protocol.RequestReply.accepted_trace, Hydra.Protocol.Placement.accepted_in_model, Hydra.Protocol.Placement.Service.exchange_iff, Hydra.Protocol.Placement.Service.firstFit_iff")
Caller acceptance is equivalent to the two-event trace submitting the snapshot and receiving a plan validated against its offers and held charges. Delivery from every initial planner cell is possible iff the producer admits it and validation succeeds, with reference delivery coinciding with `Snapshot.plan`. Snapshot IDs alone cannot identify the offers or producer.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.placement "One completed placement exchange. The snapshot includes the supplied offers and held charges. Individual upload calls are omitted."}

Transport must correlate the answer with the full snapshot. Producers may be partial or nondeterministic. Neither progress nor optimality follows.

## Correlating a load observation

:::theorem "scoped-load-exchange" (parent := "placement-protocol") (uses := "snapshot-placement-service, validated-placement-candidates") (lean := "Hydra.Protocol.Placement.Scope.check_iff_trace, Hydra.Protocol.Placement.Scope.accepted_unique, Hydra.Protocol.Placement.Scope.changed_trace, Hydra.Protocol.Placement.Scope.unchanged_of_mismatch")
The caller retains offers and local grant calls. Its check returns the payload exactly when the caller admits the two-event trace for that request and reply. The reply must echo the entire request tag.

* The tag contains nonblank authority, ledger and capacity pool names and a 32-byte challenge.
* One echo cannot match distinct tags. A mismatch preserves the first plan under every comparison policy.
* A different plan requires an accepted trace and a `changed` comparison on that payload.
:::

The {bpref "queue-recording-forecast"}[adapter] needs a fresh challenge on every comparison. Identical snapshots can refer to different grant calls. Authentication, current demand and live trace correspondence require separate evidence. The {bpref "snapshot-placement-validation"}[grant decision] checks actual availability.

## Uploading a snapshot in pages

:::theorem "placement-upload-session" (parent := "placement-protocol") (uses := "placement-snapshot-interface, snapshot-placement-service, projected-dialogue") (lean := "Hydra.Protocol.Placement.Upload.assemble_exact, Hydra.Protocol.Placement.Upload.Session.project, Hydra.Protocol.Placement.Upload.Session.accepted, Hydra.Protocol.Placement.Upload.Global.exchange_trace")
Every finite upload projects to a caller trace, assembling pages into the exact header, resources and ordered request list; Begin exposes the snapshot, Append and Read advance ordered prefixes, and Finish requires all declared requests before returning a validated plan. Both roles terminate synchronously on any finite service path from ready, while Release carries only the handle and provides no deletion guarantee across independent listener histories (`PlacementUpload.lean`).
:::

{session_fsm Hydra.Protocol.Placement.Upload.Session.Phase Hydra.Protocol.Placement.Upload.Session.Message "A successful placement upload as seen by the caller. Append and Read advance their respective prefixes within a phase. Release is an attempt."}

Finish requires all requests. Zero declared selections skip Read. Release needs no acknowledgement. The {bpref "placement-upload-page-origins"}[service] may expire idle inputs or results. Active planning survives the idle check.

In the native gRPC upload client (`PlacementUpload.lean`), transport/status failures or local packing-size refusals after Begin preserve the acknowledged Append prefix and attempt Release, while server-side Release removes only the matching listener allocation (`NOT_FOUND` on a replacement or already-removed upload).

:::theorem "grpc-placement-session-refinement" (parent := "placement-protocol") (uses := "placement-upload-page-origins, native-grpc-endpoints, snapshot-placement-service, placement-upload-session") (tags := "open-obligation")
*Open obligation.* Supply independent {bpref "placement-upload-page-origins"}[listener and connection evidence] for each unary call to its {bpref "placement-upload-page-origins"}[registered handler] and establish {bpref "placement-upload-page-origins"}[codec fidelity]. For Plan, match the incoming stream and the {bpref "placement-upload-page-origins"}[server callback] to the caller’s actual exchange. Verify the {bpref "placement-upload-page-origins"}[reply budget comparison] for independently configured peers or supply a tighter bound for the actual batches. Beyond {bpref "placement-upload-page-origins"}[unary framing], account for malformed application messages and server exceptions. The {bpref "placement-upload-page-origins"}[native upload caller] catches transport exceptions. Its Release attempt supplies no receipt.

* The {bpref "placement-upload-page-origins"}[whole input trace] associates Begin and every ordered Append with the registration that served the delivered Finish. Establish the actual connection attribution, delivered receipts and mutex order used by that trace. The {bpref "placement-upload-page-origins"}[receiving refusals] require the live entry at that visit. Check both layers of header and page decoding. A valid handle can identify another session with the same snapshot ID and count.

* Supply the {bpref "placement-upload-page-origins"}[matched history] across connections. The {bpref "placement-upload-page-origins"}[optional Finish retry] fixes the configured route. Establish which listener handled each delivered attempt. Establish the same table and generation, actual mutex order, call identities and codec fidelity for the original or retried Finish and every accepted Read. Equal bytes alone do not identify a call. The {bpref "placement-upload-page-origins"}[first-fit result] depends on this evidence even when the returned plan passes the caller’s checks.

* Without that history, {bpref "placement-upload-page-origins"}[recovery] still needs independent evidence for a zero count. A false zero hides nonempty advice. Copies may arrive after Release. To establish {bpref "placement-upload-page-origins"}[removal], pair the cleanup attempt with a successful handler on the same generation. For a delayed Release, establish the selected registration, reservation order and correspondence to committed allocations.

* The {bpref "remote-queue-placement"}[queue caller] bounds owned connections by the invocation deadline. Serialize calls on each {bpref "native-grpc-endpoints"}[reused connection]. For each {bpref "placement-upload-page-origins"}[checked stream allocation and decoded reply], establish the connection history and match the stream to the listener’s handler visit before attributing the reply. Distinguish local size refusals from service replies and attribute any caller retries separately.

The {bpref "reserved-grant-planner-session"}[grant exchange] separately checks eligibility, assignment and capacity.
:::

# Planner reservation and grant
%%%
tag := "reservation-grant-protocol"
%%%

:::group "reservation-grant-protocol"
Reservation and grant session
:::

:::definition "reserved-grant-planner-session" (parent := "reservation-grant-protocol") (uses := "atomic-reservation-and-grant") (lean := "Hydra.Protocol.ReservationGrant.Phase, Hydra.Protocol.ReservationGrant.Message, Hydra.Protocol.ReservationGrant.planner, Hydra.Protocol.ReservationGrant.exchange, Hydra.Protocol.ReservationGrant.endpointLts, Hydra.Protocol.CompletionRecovery.endpointLts")
A proposal fixes generation, operation, expected assignment, claimant and placement. Reservation refusal leaves the comparison unrecorded. A cut leaves its effect uncertain. Both permit an exact retry. An observed grant result ends the session.

Settling the caller’s proposal journal requires the recorded comparison receipt. Releasing capacity separately requires evidence that use ended. Conflict and claimant mismatch signal recovery errors.
:::

{session_fsm Hydra.Protocol.ReservationGrant.Phase Hydra.Protocol.ReservationGrant.Message "Planner reservation and grant phases generated from the Lean message constructors"}

:::theorem "reserved-grant-cut-replay" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, atomic-reservation-and-grant, mech-syntax, unit-reserved-completion-store") (lean := "Hydra.Protocol.ReservationGrant.trace_preserves_proposal, Hydra.Protocol.ReservationGrant.replay_after_cut, Hydra.Protocol.ReservationGrant.exchange_trace, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
Every phase and event retains the proposal, and any valid reply admits a terminating synchronous endpoint exchange. If the authority retains the comparison across a cut, an exact retry returns the recorded receipt without changing authority state, while a proposal-indexed runtime `Run` tracks reservation refusals and uncertain calls across retries.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.reservationGrant "The controller acts as planner. It sends one proposal and receives the grant authority’s result for that proposal. The local session above shows uncertainty and exact retry."}

A pending proposal permits receipt lookup and local settlement. One saved run permits repeated retries. Adapters must relate concurrent replies and promotions to one advancing history. Process recovery requires the proposal and authority scope specified by the {bpref "grant-proposal-journal-interface"}[journal contract].

# Completion and worker sessions

:::definition "completion-exchange" (parent := "protocols") (uses := "mech-syntax, sequential-completion-history") (lean := "Hydra.Protocol.CompletionRecovery.exchange, Hydra.Protocol.CompletionRecovery.endpoints")
The caller reads one generation directly or after an advisory wake-up. Projection gives local programs for caller, authority and optional notifier.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionOnDemand "Completion read initiated by the caller"}

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionAfterWake "Completion read after an advisory wake-up"}

:::definition "completion-waiter" (parent := "protocols") (uses := "persistence-contract, notification-contract") (lean := "Hydra.Protocol.CompletionRecovery.Exposed, Hydra.Protocol.CompletionRecovery.Waiter, Hydra.Protocol.CompletionRecovery.Waiter.Received, Hydra.Protocol.CompletionRecovery.Waiter.Correlated, Hydra.Protocol.CompletionRecovery.Waiter.Reconciles, Hydra.Protocol.CompletionRecovery.Waiter.Responsive")
A commit receipt, agreeing replay receipt or terminal read exposes a decision. The waiter tracks one generation.

* Coverage requires a finite history containing the exposure, read and reply for each answered read begun strictly after exposure.
* Timers and hints can trigger reads. Responsiveness requires a definitive reply in finite time for each read submitted while connected. It leaves the value unspecified.
:::

:::theorem "recover-committed-completion" (parent := "protocols") (uses := "completion-waiter, completion-exchange, persistent-terminal-visibility, completion-preserves-decisions") (lean := "Hydra.Protocol.CompletionRecovery.readTrace, Hydra.Protocol.CompletionRecovery.recovered_read, Hydra.Protocol.CompletionRecovery.recovered_conflict, Hydra.Protocol.CompletionRecovery.Waiter.eventual")
*Safety.* Both projected networks admit complete synchronous reads returning the history’s answer; in a covered linearizable history, every answered authoritative read begun strictly after exposure returns the decision, and a later conflicting retry returns conflict without mutating history.

*Progress.* Arbitrarily late timer opportunities, eventual continuous connectivity and responsiveness imply eventual receipt of the decision, even with zero or duplicate hints.
:::

:::proof "recover-committed-completion" (uses := "persistent-terminal-visibility, completion-preserves-decisions")
Response precedence puts the exposure before the later call. Preserve the decision up to that position and apply the sequential read or conflict law. Pick a timer opportunity after exposure and connectivity. Either a qualifying reply already arrived or the waiter submits a read and receives an answer. Terminal visibility fixes its value in both cases. An overlapping read may still return pending after a commit. A waiter relying solely on a missed wake-up can wait forever even with continuous connectivity and a responsive service. The model assumes the polling and service conditions and does not verify a running listener.
:::

## Which assignment can report completion?

:::definition "worker-completion-session" (parent := "protocols") (lean := "Hydra.Protocol.CompletionSession.Phase, Hydra.Protocol.CompletionSession.Message, Hydra.Protocol.CompletionSession.Path")
A local session issues one identity and accepts its matching terminal report. Messages index both phases. Identity can include generation and assignment. The enclosing protocol handles queries and exact retries.
:::

{session_fsm Hydra.Protocol.CompletionSession.Phase Hydra.Protocol.CompletionSession.Message "Worker completion session generated from the Lean phase and message constructors"}

Message indices constrain the {bpref "worker-completion-paths"}[assignment paths].

:::theorem "worker-completion-paths" (parent := "protocols") (uses := "worker-completion-session") (lean := "Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Protocol.CompletionSession.completion_keeps_identity, Hydra.Protocol.CompletionSession.completion_path, Hydra.Protocol.CompletionSession.terminal_has_no_path")
Completion requires issuing the reported identity. The two-step path exists, every intermediate phase retains that identity and the completed phase has no outgoing transition. Worker authentication and durable assignment ownership remain external.
:::

:::theorem "worker-report-replay" (parent := "protocols") (uses := "worker-native-completion, worker-completion-paths, guarded-completion-preserves-decisions, current-dispatch-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Report.pending_dispatch, Hydra.Agent.ExecutionAuthority.Worker.Report.superseded, Hydra.Agent.ExecutionAuthority.Worker.Report.retry, Hydra.Agent.ExecutionAuthority.Worker.Report.session")
Interpret each installed guard call in one legal history of recoverable grants and decisions. For ordinary proposals returning guard receipts, a higher assignment makes earlier assignments stale. After commitment, exact replays return `alreadyCommitted`, changed outcomes conflict, and wrong claimants or assignments are stale, leaving no pending dispatch or session transition. Distinct operations and descriptors may share guard identity; check the full handle separately.
:::

:::theorem "named-worker-completion-exchange" (parent := "protocols") (uses := "recover-committed-completion, worker-completion-paths, worker-report-replay, evidenced-completion-store, grant-receipt-replay, worker-native-completion, authority-handoff-history") (lean := "Hydra.Agent.ExecutionAuthority.CompletionExchange.paired, Hydra.Agent.ExecutionAuthority.CompletionExchange.committed, Hydra.Agent.ExecutionAuthority.CompletionExchange.hidden_commit, Hydra.Agent.ExecutionAuthority.CompletionExchange.recover_after_cut")
For ordinary worker outcomes, follow the original grant lookup and installed guard through one protected grant and decision history from empty (including evidenced success proposals across handoffs and takeovers). Assume authenticated pairing of each returned proposal with its named server invocation and place each actual ledger effect in that history.

The first commit requires that exact pending dispatch; a newer assignment makes the old report stale, while terminal retries preserve the ledger and original grant receipt. Even after a lost commit response, a covered continuation retains the terminal answer and returns it on an authoritative read under recurring lookup, dispatch and timer-poll opportunities.
:::

:::proof "named-worker-completion-exchange" (uses := "recover-committed-completion, named-authority-exchange, completion-waiter")
Invert the worker’s completion call and the projected named exchange. Recover the original issue from the receipt, then compare the assignment at the guard. Place a hidden commit at the server effect even without a client receipt. Extend that cut to the lookup and read and project the read to both endpoints. For progress, choose a retry after connectivity returns. A fresh timer poll suffices unless a post-cut reply has arrived already.

The same stale reply occurs while the replacement is pending and after it fails. An old receipt identifies neither the winner nor a live hold. Adapters must justify authentication, routing, the protected order of effects and coverage through writer changes. Bind supplies no evidence of launch, quiescence or release.
:::

Wire and ledger recovery fixtures (`NamedNativeResult.lean`, `WarmLedgerPostgres.lean`) check failed worker proposals, HTTP/2 half-close dispatcher pairing, recovered commit retries after client cuts or gRPC `UNAVAILABLE` errors, and unanswered PostgreSQL completion commits against the protected grant history.

:::theorem "completion-session-refinement" (parent := "protocols") (uses := "named-worker-completion-exchange, recover-committed-completion, worker-completion-paths, worker-report-replay, guarded-outcome-refinement, worker-native-completion") (tags := "open-obligation")
*Open obligation.* Establish authenticated pairing and one protected grant and result history for the deployed completion routes. Show that each replacement preserves the grant lookup, installed guard and read order, including unanswered effects and competing proposals. Establish dispatch readiness and response progress under the actual retry and service guarantees.
:::

# Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Command, Hydra.Protocol.WorkerControl.Evidence, Hydra.Protocol.WorkerControl.Step, Hydra.Protocol.WorkerControl.Trace, Hydra.Protocol.WorkerControl.session, Hydra.Protocol.WorkerControl.Exchange.exchange, Hydra.Protocol.WorkerControl.Exchange.network, Hydra.Protocol.NamedAuthority.network, Hydra.Protocol.WorkerControl.Managed.Stale.session")
The interpreter fixes one dispatch outside the phase and command indices. For one cache and confirmation premise, local traces coincide with CSLib multi-step transitions on the same commands and phase endpoints.

Observation and completion proposals preserve phase. Even conflicting proposals after settlement form a legal trace. The completion authority decides acceptance. Start from pending can remain pending or become active. Execution and delivery evidence distinguish those cases.
:::

{worker_control_fsm "Phase-changing commands of the typed worker execution session"}

The diagram covers every phase-changing `WorkerControl.Step`. Exact rebind, active Start replay and failed launch checks can leave phase unchanged. Each `[verified]` transition requires positive whole-attempt quiescence evidence.

From pending, Revoke can fence unused permission. A rival supervisor may already have claimed it while the cache still reports pending. Revoke can then leave it pending. Independent confirmation can establish quiescence.

:::definition "worker-pending-start" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.pendingStart")
Refusal can precede any claim or follow a competing claim. Positive Start includes launch authorization. Neither a cut nor unavailability locates the stopping point.
:::

:::theorem "worker-rebind-retry" (parent := "worker-control-protocol") (uses := "worker-pending-start, worker-start-replay, worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.trace_iff_mtr, Hydra.Protocol.WorkerControl.bind_iff, Hydra.Protocol.WorkerControl.pending_start_iff, Hydra.Protocol.WorkerControl.no_second_start")
Exact live rebind preserves phase, charge and the modeled `Phase.start` result. A recovered worker may lack the action. Preflight refusal leaves it pending and charged, and every finite local trace has an execution-model path with the same endpoints that never rearms Start after active execution or recorded retirement.
:::

The same commands (Bind, Observe, Start, Observe) admit two endpoints if their observations are omitted: pending allows retrying unused permission, while active allows recovering only the existing execution. The native SQLite fixture checks an unclaimed permission and hold after refusal, loses the retry reply, then checks one claimed launch, a conflicting claimant and disabled Start after settlement.

:::theorem "worker-control-live-without-quiescence" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.verified_settlement_trace, Hydra.Protocol.WorkerControl.live_without_quiescence")
Positive whole-attempt quiescence gates the verified settlement path from held dispatch through Bind, Start, observation, completion proposal and revocation. Without positive quiescence evidence, every finite typed trace from active or stopping remains potentially active and charged, including after logical completion, revocation or attempted settlement.
:::

## Which worker supplied the observation?

Two ledgers can issue the same dispatch handle. An earlier SQLite worker could revoke unused permission in A, cache quiescence, then follow a redirected database path to B. B’s route token passed. A’s cached answer released B’s hold while B’s action was blocked.

:::definition "worker-scoped-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Scoped.Origin, Hydra.Protocol.WorkerControl.Scoped.Route, Hydra.Protocol.WorkerControl.Scoped.Route.cache, Hydra.Protocol.WorkerControl.Scoped.Route.target, Hydra.Protocol.WorkerControl.Scoped.Delivery, Hydra.Protocol.WorkerControl.Scoped.Delivery.apply, Hydra.Protocol.WorkerControl.Scoped.State, Hydra.Protocol.WorkerControl.Scoped.session, Hydra.Protocol.WorkerControl.Scoped.Aligned")
An origin pairs ledger lineage with dispatch handle. Each interleaved step can update only its cache origin’s phase. Destination names the history using the observation or effect. A policy is aligned exactly when each accepted delivery has identical origin and destination. Multiple caches sharing an origin require a continuity argument.
:::

:::theorem "worker-scoped-trace" (parent := "worker-control-protocol") (uses := "worker-scoped-session, worker-control-live-without-quiescence") (lean := "Hydra.Protocol.WorkerControl.Scoped.project_trace, Hydra.Protocol.WorkerControl.Scoped.live_protected, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_no_false_release, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_stable")
Under alignment, filtering by destination yields a legal local trace reporting that origin’s actual model phases; an initially live origin without positive evidence remains charged, and a route-only policy is aligned iff no unattested state settles an active destination, which the cache-lineage guard enforces when substitution is excluded.
:::

The {bpref "grpc-worker-control"}[interpreter] must preserve cache origin, effect destination, trusted responder and a single writable history per lineage across restart. Route tokens are optional within a lineage. Copying an identity to independent writers breaks continuity.

:::theorem "worker-instance-check-exchange" (parent := "worker-control-protocol") (uses := "grpc-worker-control, unary-caller-projection") (lean := "Hydra.Agent.Grpc.RouteCheck.paired_iff, Hydra.Agent.Grpc.RouteCheck.changed_challenge, Hydra.Agent.Grpc.RouteCheck.instance_trace, Hydra.Agent.Grpc.RouteCheck.instance_observed")
A positive `WorkerRoute.Check` result yields the drawn challenge, exact unary exchange and monotonic reading before the deadline, pairing with the worker projection iff the worker pins the requested history, claimant and any expected instance and reads the exact active scope within the adapter’s size limit (`WorkerRouteCheck.lean`). Each retry needs a fresh challenge, and the channel and listener must be authenticated for their lifetime.
:::

## Exchanging commands with one worker

:::theorem "worker-control-exchange" (parent := "worker-control-protocol") (uses := "mech-syntax, worker-scoped-session, worker-pending-start") (lean := "Hydra.Protocol.WorkerControl.Exchange.endpoint_projection, Hydra.Protocol.WorkerControl.Exchange.sound, Hydra.Protocol.WorkerControl.Exchange.last_observation, Hydra.Protocol.WorkerControl.Exchange.incomplete")
Fix origin, initial phase, quiescence predicate and finite commands. Legal local traces admit terminating synchronous executions of the projected endpoints, and every terminating execution follows the local steps in order; different origins prevent completion, and until Start replies, identical labels permit pending or active at the worker while the controller records pending.
:::

The {bpref "grpc-worker-control"}[native reply body] carries dispatch, operation, reservation scope and status. It omits internal lineage and the phase pair.

* Only `FOUND` on Observe, Revoke or ConfirmQuiescence reports a phase.
* Every `COMPLETE` result echoes proposal evidence, even on rejection.
* A preliminary gRPC refusal can arrive as a status alone. It carries no dispatch, operation or scope to match.

The {bpref "controller-worker-trace-refinement"}[correspondence obligation] connects statuses, cuts and retries to one history.

## Applying the session to a named realization

Across journaled caches (`Caches.Shared`), at most one completed Start handler can report `started`, and a pending controller advance reads the current or recovered grant and checks the route before issuing Observe at the matched worker cache.

:::theorem "worker-advance-projection" (parent := "worker-control-protocol") (uses := "worker-control-port, grant-receipt, worker-scoped-trace, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.current_iff, Hydra.Controller.WorkerDispatch.recover_iff, Hydra.Controller.WorkerDispatch.Projected.advance_projection, Hydra.Agent.ExecutionAuthority.Caches.Shared.unique_start")
The {bpref "grpc-worker-control"}[controller] obtains a grant from current lookup or winning receipt recovery; when `Client.advance` returns a snapshot through a named ledger and scoped transport, the pre-Observe guard matches history, scope and claimant and projects to a phase-preserving Observe exchange at the worker cache (excluding active-then-pending at one origin).
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.workerObserve "One matched Observe at a single worker cache. Between the messages the worker reads its phase without changing it. The diagram shows only communications."}

An unconstrained relation allows stale observations. The adapter must establish delivery, payload and links to Start and completion. Phase can change before delivery. A cut may reveal none.

The {bpref "headless-named-realization-consumer"}[consumer] needs a trusted store and matching worker scope. Its descriptor binds resource demand and selected derivation and output.

:::table +header
* * Effect
  * Required evidence
* * Fresh launch
  * Current held assignment, matching charges and single-use claim. A recovered receipt alone is insufficient.
* * Logical success
  * Checked output. Execution may remain active.
* * Charge release
  * Fence unused permission or establish quiescence including delegated work.
* * Remove provisional Nix root
  * Check registry protection of the selected output.
:::

Revocation can leave work stopping with {bpref "worker-control-live-without-quiescence"}[all charges held]. A lost claim reply may leave a replacement unable to release them safely.

A cut during {bpref "nix-retention-registry"}[retention handoff] can leave both roots. Root ownership and execution settlement are independent.

The open {bpref "controller-worker-trace-refinement"}[native correspondence] must tie durable claim, cache observations, result and any release to one dispatch and execution occurrence. Phase transitions alone cannot establish physical join.

## Calling the reservation authority

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedAuthority "One delivered direct worker call. A refusal also completes both roles."}

:::theorem "named-authority-exchange" (parent := "worker-control-protocol") (uses := "authority-call-exchange, authority-call-retry, worker-settlement-quiescence") (lean := "Hydra.Protocol.NamedAuthority.exchange_iff, Hydra.Protocol.NamedAuthority.served_claim, Hydra.Protocol.NamedAuthority.served_resolve, Hydra.Protocol.NamedAuthority.lost_claim")
Every terminating projection delivers the exact history, scope, claimant and command with a matching reply, pairing answered claim, completion, release and instance-bound staged starts with the configured ledger scope and dispatch checks (while unused retirement and claim consumption exclude one another in one protected history, and consumption followed by reply loss yields `alreadyClaimed` on exact retry). An IO error or cut leaves commitment unknown and requires authenticated routing and fresh tokens across hosts.
:::

:::table +header
* * Observation
  * Bind result
* * Exact hit
  * Bound in existing phase without permission or current lookup
* * Miss, unrecorded and current
  * Pending
* * Miss, unrecorded and no longer current
  * Unavailable
* * Miss, unknown, claimed or retired after claim
  * Unavailable
* * Miss, retired unused
  * Quiescent
:::

Neither staging failure nor disconnection identifies permission state. The physical outcome after consumption may remain unknown.

The {bpref "headless-named-realization-consumer"}[authority adapter] checks the command and its {bpref "registered-worker-start"}[receipt]. A route-blind callback can pass local types, so deployment requires authenticated routing, fresh tokens and attribution on one protected history.

## Recovering a managed launch

:::definition "managed-worker-recovery-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Managed.Binding, Hydra.Protocol.WorkerControl.Managed.Quiescence.Exact, Hydra.Protocol.WorkerControl.Managed.Retained, Hydra.Protocol.WorkerControl.Managed.Label, Hydra.Protocol.WorkerControl.Managed.session")
Recovery starts with consumed permission. A replacement may attach to the recorded attempt and occurrence without changing claim or physical phase. Unconfirmed work stays charged. Evidence retention is independent of reply delivery, so a replacement can recover it after attachment loss.
:::

:::theorem "managed-worker-recovery-traces" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-rebind-retry") (lean := "Hydra.Protocol.WorkerControl.Managed.consumed_never_rearms, Hydra.Protocol.WorkerControl.Managed.settlement_requires_exact_evidence, Hydra.Protocol.WorkerControl.Managed.served_iff, Hydra.Protocol.WorkerControl.Managed.Stale.retire")
No finite recovery trace rearms Start (including from a stale pending cache after a rival consumes the claim). Release retains exact quiescence evidence for the attempt, occurrence, epoch, declared scope and closed launch boundary, and arbitrarily late attached confirmations and settlement attempts characterize eventual settlement under boundary and service progress.
:::

:::definition "cold-worker-result-observation" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Readback, Hydra.Protocol.WorkerControl.ColdResult.Terminal, Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe, Hydra.Protocol.WorkerControl.ColdResult.Readback.propose")
A replacement reads local attachment phase, managed claim and terminal boundary record. A joined result yields evidence only for matching dispatch, occurrence and selected work. Submitting that evidence proposes logical success to the guard.
:::

:::theorem "cold-worker-result-correspondence" (parent := "worker-control-protocol") (uses := "cold-worker-result-observation, managed-worker-recovery-traces") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.observed_success_iff, Hydra.Protocol.WorkerControl.ColdResult.Readback.quiescence_without_result, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_and_phase_cuts")
Successful observation returns interpreted evidence for the exact claim and work. Further projection preserves the local phase read and agrees with composing both interpretations before observation.

* A joined record without result permits quiescence without success.
* Historical evidence may coexist with an active local hold.
* Changed binding or selection rejects the record even at quiescence.
:::

*Open correspondence.* The {bpref "worker-execution-refinement"}[execution obligation] relates {bpref "grpc-worker-control"}[native] and {bpref "managed-worker-recovery"}[managed] replies to typed steps. Establish faithful {bpref "worker-retirement-calls"}[retirement reads] and whole-attempt quiescence. Account for cuts and lost replies. Link accepted proposals to the completion authority. The {bpref "managed-nix-lifetime"}[Nix adapter] supplies one result projection.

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

:::theorem "warm-pool-fleet-turn" (parent := "warm-pool-sessions") (uses := "warm-pool-session, warm-pool-pressure-evidence") (lean := "Hydra.Protocol.WarmPool.endpoint_projection, Hydra.Protocol.WarmPool.scaledDown_trace, Hydra.Protocol.WarmPool.activated_trace, Hydra.Protocol.WarmPool.Fleet.turn_result")
The scaler participates in every ledger or provider exchange, interleaving serial lane transcripts independently across the fleet. A `scaledDown` return closes the ledger against the observed grant count and updates the provider against its observed version; an `activated` return (on demand or verified pressure telemetry) observes a changed provider version, one desired replica and serving instance before reopening launches for that exact instance, while an IO error in a pressure check falls back cleanly to no signal.
:::

A provider ignoring writes but changing versions can pass these IO checks. Physical interpretation requires exclusive worker control, atomic exclusion of competing launches, version checks on stable identity and accurate readiness reflecting completed writes, including delayed writes and lost replies.

## Does an inspection establish readiness?

:::theorem "warm-pool-inspection-match" (parent := "warm-pool-sessions") (uses := "warm-pool-fleet-turn") (lean := "Hydra.Protocol.WarmPool.Inspection.matched_iff, Hydra.Protocol.WarmPool.Inspection.running_iff, Hydra.Protocol.WarmPool.Inspection.separate_cuts, Hydra.Protocol.WarmPool.Inspection.signal_iff")
A successful read projects to `inspect` then `inspected`, matching a gate iff one replica is desired and both observations name the same non-absent instance. Reconciliation returns `running` without idle sample iff the gate matches and the worker has effective baseline or charge, while pressure signals a rate iff inspection identifies that candidate and the last sample exceeds the watermark.
:::

An admitted Pod is absent from service. Later it serves with the gate closed. Combining the earlier gate with later service gives a match absent from both states.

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

:::definition "dispatch-reconciliation-session" (parent := "reconciliation-protocol") (uses := "recoverable-completion-store, worker-completion-session") (lean := "Hydra.Protocol.Reconciliation.Phase, Hydra.Protocol.Reconciliation.Message, Hydra.Protocol.Reconciliation.Path, Hydra.Protocol.Reconciliation.Cycle, Hydra.Protocol.Reconciliation.Cycle.exchange, Hydra.Protocol.Reconciliation.Cycle.endpoint, Hydra.Protocol.Reconciliation.endpointLts, Hydra.Protocol.Reconciliation.payloadChoreography")
The session binds each lookup to a listed generation and each worker report to its dispatch. Inventory, lookup and guarded resolution use separately supplied authority states. The synchronous choreography starts with a successful inventory and may stop there. The local session also admits read failure and uncertain resolution.
:::

{session_fsm Hydra.Protocol.Reconciliation.Phase Hydra.Protocol.Reconciliation.Message "Reconciliation phases generated from the Lean message constructors"}

:::theorem "dispatch-reconciliation-paths" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, current-dispatch-recovery") (lean := "Hydra.Protocol.Reconciliation.Cycle.listed_has_dispatch, Hydra.Protocol.Reconciliation.Cycle.sessionPath, Hydra.Protocol.Reconciliation.Cycle.exchangeTrace, Hydra.Completion.GrantRecovery.State.resolve_success_iff")
Each cycle requests keys first (each with a dispatch when listed); read failure or an absent dispatch ends the path, while worker messages preserve generation and assignment and resolution returns the exact decision (agreeing with the winning full dispatch in the grant history). Each synchronous branch from a successful inventory projects to terminating endpoints.
:::

## Correspondence with an observed sweep

:::definition "dispatch-reconciliation-observations" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, recoverable-generation-runner") (lean := "Hydra.Controller.ReconciliationTrace.Observation, Hydra.Controller.ReconciliationTrace.run, Hydra.Controller.ReconciliationTrace.normalizeScope, Hydra.Controller.ReconciliationTrace.normalize, Hydra.Controller.ReconciliationTrace.Recorded, Hydra.Controller.ReconciliationTrace.Witness")
The sweep records inventory, lookup and resolution calls and replies, callback entry and evidence acceptance. Generations may interleave. The scope check distinguishes empty success from failure. Per generation, the checker verifies order and arguments from the ready phase. Each message fixes the next phase and appended payloads.

* A callback can stop at assignment. The sweep retains worker and evidence errors.
* Accepted evidence supplies a success report for that assignment.
* Resolution returns a receipt or leaves the effect uncertain on I/O failure.
:::

:::theorem "dispatch-reconciliation-observed-trace" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-observations") (lean := "Hydra.Controller.ReconciliationTrace.Witness.path, Hydra.Controller.ReconciliationTrace.Recorded.submission, Hydra.Controller.ReconciliationTrace.Recorded.resolved, Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace")
Every witness begins with an inventory request. A lone commit receipt admits synchronous delivery but cannot witness a sweep. Submission fixes the key, claimant, assignment and outcome. Resolution appends that key’s receipt. Uncertainty retains the submission without a reply. The projected endpoints admit the recorded payloads in order and terminate along this trace.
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

:::theorem "replay-unacknowledged-delivery" (parent := "protocol-delivery-recovery") (uses := "notification-contract, recoverable-dispatch, delivery-record-refinement, notification-subscriber-recovery, notification-backend-refinement, exactly-once-recovery-counterexample") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.projections, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.recover, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.interrupted, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.service")
Start with a pending build decision. Preserve the scoped sender and subscriber inbox independently across replacement (with distinct publication keys so distinct publishers/events get separate admissions). Allow publications, inbox updates and sender submissions licensed by a successful gateway verification against a continuing inbox history, counting committed writes even when replies disappear (covering projection cuts before sender recording and sender acknowledgement errors).

* At every finite cut, the original binding remains pending or the sender holds the occurrence as receipt with matching inbox admission; complete inventory sweeps skip acknowledged rows and retry pending rows, while recurring connected visits to sender and inbox eventually settle every routed row (`check-notification-providers`).
:::

# Confirming retention at another store
%%%
tag := "receipt-handoff"
%%%

A receive request names a subject to retain. Supplying a receiving reference restricts the operation to observation.

{choreography_sequence HydraDocs.ChoreographyDiagramData.receiptHandoff "One projected exchange. Supplying a receiving reference requests observation only. The reply carries either an acknowledgment or a refusal."}

:::definition "receipt-retention-phase" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.Phase, Hydra.Protocol.ReceiptHandoff.Retention.history, Hydra.Protocol.ReceiptHandoff.Retention.attempt, Hydra.Protocol.ReceiptHandoff.Retention.Change, Hydra.Protocol.ReceiptHandoff.Retention.handle, Hydra.Protocol.ReceiptHandoff.Retention.session, Hydra.Protocol.ReceiptHandoff.exchange, Hydra.Protocol.JointObservation.exchange, Hydra.Protocol.Progress.exchange")
The session tracks one registry and one binding. Preparation fixes the subject and reference. Between attempts the registry may prepare, install, lose roots, repair or authorize release.

A positive answer requires a tag supplied by an independent successful store check for that attempt. Tag text alone cannot attest to the check. Refusal or a missing tag supplies no positive evidence.
:::

Each operation starts in the indicated phase. Receive and observe assume matching requests and successful checks.

:::table +header
* * Phase
  * Reference lookup
  * Receive / observe
* * Absent
  * None
  * Install / refuse
* * Pending
  * Bound reference
  * Complete or repair / refuse
* * Active
  * Bound reference
  * Replay / confirm
* * Released
  * Bound reference
  * Refuse / refuse
:::

:::theorem "receipt-handoff-retry" (parent := "protocols") (uses := "receipt-retention-phase, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.delivered_iff, Hydra.Protocol.ReceiptHandoff.install_cut, Hydra.Protocol.ReceiptHandoff.Retention.repair, Hydra.Protocol.ReceiptHandoff.Retention.after_release")
Projected exchange acceptance requires the same subject and any supplied reference, leaving cuts before and after installation identical to the caller. Observation preserves state and returns the current tag, while release is irreversible along every trace and precludes positive decisions on fresh calls and retries (excluding rollback and forks at the registry).
:::

## When does delivery require an upload?

The {bpref "named-delivery-session"}[sender] observes a pinned reference or, without one, probes first and publishes only on request. A valid `Install` for the provisioned order can reach the {bpref "named-sender-delivery"}[receiver’s transfer action] on a local miss without a preceding `Probe`.

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedDelivery "Replay of one successful unpinned sender attempt. The probe returns .need, the publisher returns and the receiver confirms installation. The publisher can be a local callback. Its return alone says nothing about the receiving store."}

:::theorem "named-delivery-session" (parent := "protocols") (uses := "authority-call-exchange, receipt-handoff-retry") (lean := "Hydra.Controller.NamedDelivery.Ack.valid, Hydra.Protocol.NamedDelivery.exchange_iff, Hydra.Protocol.NamedDelivery.perform_iff, Hydra.Protocol.NamedDelivery.handoff")
Every typed acknowledgment in a prepared session fixes directory, worker key and destination from the root and closure metadata. The controller returns confirmation or refusal along the projected calls (with a `IsMonadHom` interpreter translating whole attempts), where probe confirmation and pinned observation require an active binding, installation can complete absent/pending bindings, and release markers prevent confirmation and reinstallation.
:::

## Observing a selection together
%%%
tag := "joint-observation-protocol"
%%%

Two {bpref "receipt-handoff-retry"}[single handoffs] can succeed under the same label at disjoint times. The joint request asks for one certificate covering the whole selection at one observation.

:::theorem "joint-observation-exchange" (parent := "protocols") (uses := "authority-call-exchange, placement-caller-session") (lean := "Hydra.Protocol.JointObservation.delivered_iff, Hydra.Protocol.JointObservation.caller_iff, Hydra.Protocol.JointObservation.exchange_iff, Hydra.Protocol.JointObservation.covered")
Endpoint termination with caller acceptance holds exactly when both traces carry the retained request and corresponding reply in order, the service permits that reply and the caller accepts its certificate. Even an unrestricted service cannot bypass the checker. With an exact coverage check, accepted roots equal requested roots.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jointObservation "One joint exchange. Here the recipient requires the whole selection at one cited receiving observation. The arrows omit the recipient’s evidence checks."}

The {bpref "retained-selection-transfer"}[store checker] compares the selection and closure against one receiving view. Its origin and coherence require independent evidence. A stale certificate can pass after deletion. The exchange assumes successful communication and leaves progress open.

# Progress
%%%
tag := "protocol-progress"
%%%

Trace inclusion constrains visible behavior. Progress quantifies over maximal executions, including deadlock and divergence, under stated transport and fairness assumptions.
[Lynch and Tuttle, Input/Output Automata](https://groups.csail.mit.edu/tds/i-o-automata.html)

:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock")
Two initial states admit identical finite traces. In one, every request enables a reply. In the other, a request can deadlock before any reply.
:::

The {bpref "scheduler-progress"}[scheduler obligation] connects eligibility and capacity to service for outstanding work.
