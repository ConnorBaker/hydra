import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraDeliveryLaws.Protocol.NamedDelivery
import HydraAdmissionLaws.ReservationGrantTrace
import Cslib.Languages.Mech.Choreography.Basic
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
import HydraSystemLaws.Worker.ExecutionAuthority.CompletionHandoff
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Completion
import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraWorkerLaws.ExecutionAuthority.Report
import HydraWorkerRpcLaws.Grpc.RouteCheck
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.CompletionRecovery
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Unavailable
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraNotificationsLaws.Notifications.Subscribers.Recovery
import HydraRegistryLaws.ReconciliationTrace
import HydraQueueLaws.Registry.ReportMaterialization.History
import HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import HydraQueueLaws.Registry.ReportMaterialization.Inventory
import HydraQueueLaws.Registry.ReportMaterialization.LostReply
import HydraQueueLaws.Registry.ReportMaterialization.Resumed
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraQueueSQLiteLaws.ReportMaterialization.Streaming.Pass
import HydraQueueSQLiteLaws.ReportMaterialization.Streaming.Replay
import HydraAdmission.ReservationGrantTrace
import HydraWorker.WorkerDispatch
import HydraQueueLaws.WorkerDispatch.Projected
import HydraQueueRpcLaws.BuildIngress
import HydraSemantics.TwoStageLedger
import HydraTransportLaws.Grpc.Routes
import HydraIngestion.ReportDelivery
import HydraIngestion.ReportStream
import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import HydraSessions.AuthorityCall
import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
import HydraSessions.AuthorityCall.Projection
import HydraSessions.AuthorityCall.Unary
import HydraEvaluationLaws.Execution.CausalAdmission.Discovery
import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
import HydraCompletionLaws.Execution.Protocol.CompletionRecovery.Persistence
import HydraAuthoritySession.Execution.Protocol.CompletionSession
import HydraAuthorityLaws.Execution.SuccessfulDispatch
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
import HydraEvaluationLaws.Protocol.EvaluationSweeps.Causality
import HydraSessions.JointObservation
import HydraJobsetSession.Protocol.JobsetGateway
import HydraJobsetLaws.Protocol.JobsetGateway.Handler
import HydraJobsetLaws.Protocol.JobsetGateway.Occurrence
import HydraJobsetSession.Protocol.JobsetGateway.Service
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.Endpoint
import HydraWebGatewayLaws.Http.AttemptLogs
import HydraWebGatewayLaws.Http.Connection
import HydraWebGatewayLaws.Http.Pipeline
import HydraWebGatewayLaws.Http.Response
import HydraWebGatewayLaws.Http.Historical
import HydraWebGatewayLaws.Jobsets.NotificationRecovery
import HydraRegistryLaws.Protocol.JobsetRegistration
import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import HydraRegistryLaws.Protocol.JobsetRegistration.Service
import HydraRegistryLaws.Protocol.JobsetRegistryRead
import HydraRegistryLaws.Protocol.JobsetRegistryRead.Projection
import HydraRegistryLaws.Protocol.JobsetRegistryRead.Registration
import HydraWorkerLaws.Protocol.NamedAuthority
import HydraPlacementRpcLaws.Grpc.Upload.Cleanup
import HydraPlacementRpcLaws.Grpc.Upload.Trace
import HydraWorkerLaws.Protocol.NamedAuthority.Rebind
import HydraWorkerLaws.Protocol.NamedAuthority.Unused
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraDeliveryLaws.NamedDelivery.Confirmation
import HydraDeliverySession.Protocol.NamedDelivery
import HydraEvaluationSession.Protocol.PagedReportDelivery
import HydraPlacementSession.Protocol.Placement
import HydraPlacementLaws.Protocol.Placement.Scope
import HydraPlacementSession.Protocol.Placement.Service
import HydraPlacementSession.Protocol.PlacementUpload
import HydraPlacementLaws.Protocol.PlacementUpload.Global
import HydraPlacementLaws.Protocol.PlacementUpload.Session
import HydraPlacementRpcLaws.Grpc.Upload.Session
import HydraSessions.Progress
import HydraEvaluationSession.Protocol.RangeSession
import HydraEvaluationSession.Protocol.RangeSession.Global
import HydraRegistryLaws.Protocol.ReportMaterialization
import HydraRegistryLaws.Protocol.ReportMaterialization.Ordered
import HydraSessions.ReceiptHandoff
import HydraSessions.ReceiptHandoff.Retention
import HydraSessions.RequestReply
import HydraAuthoritySession.Protocol.ReservationGrant
import HydraEvaluationLaws.Protocol.ShardDelegation
import HydraElasticityLaws.WarmPool.PressureTrace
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
import HydraEvaluationLaws.Protocol.EvaluationStartEdit
import VersoBlueprint
import VersoManual
import HydraDirectoryLaws.Protocol.ExecutorRegistration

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
  * {bpref "jobset-history-follow-up"}[Follow a handle] to a {bpref "jobset-gateway-run-lookup"}[checked reply]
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
  * Reopening matches the {bpref "warm-pool-activation"}[reported instance]
  * Trusted provider and {bpref "named-instance-claim"}[instance claim]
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
  * {bpref "joint-capture-transfer"}[Coherent receiving view]
:::

## Reading a proof and its diagram

* *Trace.* Sequence diagrams show selected communications. The {bpref "named-delivery-session"}[sender] orders three separate calls on one installation path. The {bpref "projected-dialogue"}[range and upload projections] assume a shared transcript. Acceptance also requires the application’s payload checks.
* *State.* Phase diagrams omit state arguments and guards. {bpref "placement-upload-session"}[Finish] requires every input row. A {bpref "worker-scoped-trace"}[route projection] assumes aligned routing and a legal global trace.
* *Effect.* A transport acknowledgment can leave commitment uncertain. Adapters must correlate calls, replies and recovered state across interruptions. {ref "protocol-progress"}[Progress] requires separate service assumptions.

# Choreography model

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Prefix, Cslib.Languages.Mech.Choreography")
CSLib Mech specifies local computations, messages and branch selections in one global program.
:::

The pinned module lacks asynchronous communication and recursive procedure semantics. CSLib also supplies labelled transition systems and trace equivalence. The Mech paper proves projection for its model. Nyarlathotep treats asynchronous projection and nondeterministic choice.
[CSLib Mech](https://api.cslib.io/docs/Cslib/Languages/Mech/Choreography/Basic.html) [CSLib TraceEq](https://api.cslib.io/docs/Cslib/Foundations/Semantics/LTS/TraceEq.html) [Mech](https://arxiv.org/html/2607.15174v1) [Nyarlathotep](https://arxiv.org/html/2611.24649v1)

:::theorem "projected-dialogue" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Dialogue.exchange, Hydra.Protocol.Dialogue.project, Hydra.Protocol.Dialogue.endpoint, Hydra.Protocol.Dialogue.endpoint_projection, Hydra.Protocol.Dialogue.network, Hydra.Protocol.Dialogue.trace, Hydra.Protocol.Dialogue.residual, Hydra.Protocol.Dialogue.completed_trace")
Project one finite transcript of messages and senders onto both roles. From arbitrary stores, the synchronous network can deliver the whole transcript in order and terminate.

Every finite run delivers a prefix and leaves both programs at the remaining suffix. A prefix may end between request and reply. Joint termination requires exactly the prescribed communications.
:::

Even an invalid transcript admits this exchange. Receive stores a value without comparing it. {bpref "projected-range-session"}[Different endpoint transcripts] can therefore disagree on the expected value.

## What survives a lost reply?

:::theorem "authority-call-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.exchange, Hydra.Protocol.AuthorityCall.endpoints, Hydra.Protocol.AuthorityCall.serviceLts, Hydra.Protocol.AuthorityCall.service_trace, Hydra.Protocol.AuthorityCall.service_completed_trace, Hydra.Protocol.AuthorityCall.endpointLts, Hydra.Protocol.AuthorityCall.exchange_trace, Hydra.Protocol.AuthorityCall.completed_trace")
For any initial service cell, each permitted reply admits a terminating synchronous exchange. Every terminating exchange sends the original request and a permitted reply citing it. The client retains the reply and the service retains the request.

A deterministic operation and fixed authority state determine the reply. The service cell cannot attest commitment of the successor state.
:::

:::theorem "unary-request-session" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.AuthorityCall.afterRequest, Hydra.Protocol.AuthorityCall.no_second_request, Hydra.Protocol.AuthorityCall.request_trace_iff, Hydra.Protocol.AuthorityCall.Received, Hydra.Protocol.AuthorityCall.received_iff, Hydra.Protocol.AuthorityCall.receive?, Hydra.Protocol.AuthorityCall.receive_none_iff")
The projected service reaches its reply phase on a sequence of requests exactly when the sequence contains the retained request alone. A second request has no transition there, even if identical. Receiving does not require a possible reply.

The receiver checks the whole input and returns the request with a proof of that trace. Retrying after a cut starts a separate exchange.
:::

:::theorem "unary-reply-session" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.AuthorityCall.Answered, Hydra.Protocol.AuthorityCall.answered_iff")
After the request, the projected roles terminate with a particular answer at the caller exactly when the reply list contains that answer alone and the service relation permits it. Even an identical second reply violates the exchange.
:::

:::theorem "unary-caller-projection" (parent := "protocols") (uses := "authority-call-exchange, accepted-placement-exchange") (lean := "Hydra.Protocol.AuthorityCall.callerEvent, Hydra.Protocol.AuthorityCall.Projected, Hydra.Protocol.AuthorityCall.projected_iff")
Fix the request and reply relation. Project each terminating synchronous exchange to the submission and returned payload. These traces are exactly the accepted traces of the local caller using that relation. The submission still identifies the request even though the response event omits it.
:::

:::theorem "unary-reply-key" (parent := "protocols") (uses := "unary-caller-projection, observation-key-soundness") (lean := "Hydra.Protocol.AuthorityCall.AcceptsBy, Hydra.Protocol.AuthorityCall.acceptsBy_sound_iff")
Suppose the caller accepts any reply permitted for some request with the same key. Every accepted trace has a terminating exchange for the submitted request exactly when equal keys imply identical sets of permitted replies.
:::

The {bpref "placement-caller-session"}[caller diagram] has the same phases for either check. The type enforces the chosen relation. A matching exchange shows what is possible. The adapter must still justify which call produced the reply.

:::theorem "authority-call-retry" (parent := "protocols") (lean := "Hydra.Protocol.AuthorityCall.caller, Hydra.Protocol.AuthorityCall.network, Hydra.Protocol.AuthorityCall.trace_projection, Hydra.Protocol.AuthorityCall.cut_hides_application, Hydra.Protocol.AuthorityCall.recovered_reply_trace, Hydra.Protocol.AuthorityCall.delivered_at")
The caller retains the request across a cut. Hiding applications and permitted authority changes during disconnection projects every finite network trace to a legal caller trace. Cuts before and after application look identical. After recovery, a state-preserving retry can deliver its own reply. Agreement with the lost reply needs a replay law.

From a ready or uncertain connection, each delivered answer and final state result from applying the request to some reachable state. Reachability allows finitely many applications of that same request and permitted authority changes. It does not identify which calls took effect.
:::

## Changing an executor route

A fixed deployment can supply routes directly. For a mutable {bpref "executor-directory"}[directory], a worker or an operator could act as registrar. The registrar submits the directory identity, executor role, expected revision and proposed change. The directory checks the caller’s policy before invoking its provider.

{choreography_sequence HydraDocs.ChoreographyDiagramData.executorRegistration "One executor route change and its Boolean reply"}

:::theorem "executor-registration" (parent := "protocols") (uses := "executor-directory, unary-caller-projection, authority-call-retry") (lean := "Hydra.Protocol.ExecutorRegistration.Request, Hydra.Protocol.ExecutorRegistration.submit, Hydra.Protocol.ExecutorRegistration.perform, Hydra.Protocol.ExecutorRegistration.applied_iff, Hydra.Protocol.ExecutorRegistration.projected_success_iff, Hydra.Protocol.ExecutorRegistration.submit_projected, Hydra.Protocol.ExecutorRegistration.Advance, Hydra.Protocol.ExecutorRegistration.retry_after_commit")
At a fixed snapshot, the projected caller can observe success exactly when policy permits the request, identity and role revision match, and any drain or withdrawal targets an existing entry. Registration may add or replace a route. The IO result has this interpretation if the provider answers according to the snapshot comparison.

If the change commits and its reply is lost, every answered retry of the same request returns false while replacements preserve identity and the role’s revision never decreases.
:::

:::theorem "executor-registration-effect" (parent := "protocols") (uses := "executor-registration, executor-directory-observation") (lean := "Hydra.Protocol.ExecutorRegistration.Agrees, Hydra.Protocol.ExecutorRegistration.AtomicAt, Hydra.Protocol.ExecutorRegistration.AtomicAt.of_role, Hydra.Protocol.ExecutorRegistration.submit_effect, Hydra.Protocol.ExecutorRegistration.readback_iff, Hydra.Protocol.ExecutorRegistration.submit_read")
To interpret a submitted change, identify the provider states immediately before and after its comparison. The provider must preserve the directory identity and accept exactly when the identity and revision match and the change applies. Check the resulting entry and revision for that role. Other roles must stay unchanged and rejection must preserve every entry and revision.

Success installs the change and consumes one revision. A later successful read in the same history satisfies the {bpref "executor-directory-observation"}[observation law] for that role. The directory identity must match. At the new revision, the read must show the exact installed entry or its removal. At a higher revision, the law places no restriction on the entry. This check alone cannot establish the full history.
:::

For example, absence at revisions 2 and 3 passes the observation check. After withdrawal at revision 2, only registration can consume the next revision, so revision 3 must contain an entry.

:::theorem "executor-registration-retry" (parent := "protocols") (uses := "executor-registration-effect, authority-call-retry") (lean := "Hydra.Protocol.ExecutorRegistration.Retried, Hydra.Protocol.ExecutorRegistration.submit_retry, Hydra.Protocol.ExecutorRegistration.drain_ambiguous")
Suppose the first submission succeeds at the server. With the same policy, both comparisons checked as above and the revision preserved or increased in the same directory, a completed exact retry returns false and changes nothing. These results admit a caller trace with a cut before delivery of the first reply.

For an occupied role, allow both a drain and a withdrawal at the current revision. The caller hears the same failed drain retry if the drain committed before the cut or if the cut came first and a competing withdrawal won. Both outcomes have the same revision. Only the drain retains the route.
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

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "jobset-trigger-coalescing") (lean := "Hydra.Jobset.Command, Hydra.Protocol.JobsetGateway.Reply, Hydra.Protocol.JobsetGateway.Phase, Hydra.Protocol.JobsetGateway.Message, Hydra.Protocol.JobsetGateway.Event, Hydra.Protocol.JobsetGateway.caller")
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

:::theorem "jobset-gateway-replies" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session") (lean := "Hydra.Protocol.JobsetGateway.detail_matches, Hydra.Protocol.JobsetGateway.response_trace, Hydra.Protocol.JobsetGateway.cut_trace, Hydra.Protocol.JobsetGateway.cut_ends")
A typed read fixes the project and jobset of every present detail. The adapter must verify both. A delivered reply, including unavailability, completes the two-event session. A cut ends it after the request alone. Either failure can leave a trigger’s effect unknown.
:::

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.JobsetGateway.Role, Hydra.Protocol.JobsetGateway.Value, Hydra.Protocol.JobsetGateway.Observes, Hydra.Protocol.JobsetGateway.exchange, Hydra.Protocol.JobsetGateway.endpoints, Hydra.Protocol.JobsetGateway.exchange_trace, Hydra.Protocol.JobsetGateway.endpointLts, Hydra.Protocol.JobsetGateway.exchange_inv")
For a command and observation satisfying the supplied relation, the projected CSLib endpoints can exchange both synchronously and terminate. In every trace of two communications the caller sends the initial command, the gateway sends a permitted result for that command and both roles finish. The caller stores the result and its local session admits the same exchange.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jobsetHistory "For project p and jobset n, the caller selects a nonblank epoch and run number from the returned history. The second exchange can still report absence."}

The result type permits a durable replay for an anonymous trigger. The {bpref "jobset-gateway-endpoint"}[handler] checks the decoded command before returning a result.

:::theorem "jobset-gateway-checked-reply" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-replies, jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.ServiceReply, Hydra.Protocol.JobsetGateway.DetailCapabilities, Hydra.Protocol.JobsetGateway.detailCapabilities, Hydra.Protocol.JobsetGateway.checkReply, Hydra.Protocol.JobsetGateway.checkedRead, Hydra.Protocol.JobsetGateway.checkedRead_observed_iff, Hydra.Protocol.JobsetGateway.checkedHistory, Hydra.Protocol.JobsetGateway.checkedRun, Hydra.Protocol.JobsetGateway.checkedTrigger, Hydra.Protocol.JobsetGateway.checkedTrigger_registered_iff, Hydra.Protocol.JobsetGateway.checkedRestart, Hydra.Protocol.JobsetGateway.admissible, Hydra.Protocol.JobsetGateway.checked_exchange, Hydra.Protocol.JobsetGateway.cut_excludes_checked_reply")
A present detail or history passes exactly when the project and jobset match. A present run must also match the requested nonblank epoch and run number. Present jobset details advertise the mounted log and restart handlers. Run details advertise log support. Restart eligibility and authorization require evidence about the selected run. The checker preserves a registered run and replay flag iff the trigger identity is nonempty after trimming ASCII whitespace. Mismatch yields unavailability. Explicit absence stays absent.

For a restart the checker also requires a valid parent and a distinct greater child handle. For every decoded command and service answer the projected endpoints can complete the checked exchange. A cut precludes later receipt in that local session.
:::

:::theorem "jobset-restart-child" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-checked-reply") (lean := "Hydra.Protocol.JobsetGateway.RestartAcceptance, Hydra.Protocol.JobsetGateway.restartAcceptance?, Hydra.Protocol.JobsetGateway.RestartAcceptance.Child, Hydra.Protocol.JobsetGateway.RestartAcceptance.readChild, Hydra.Protocol.JobsetGateway.RestartAcceptance.readChild_exact, Hydra.Protocol.JobsetGateway.RestartAcceptance.readChild_iff")
An ordinary run lookup permits a root with no parent. To follow a restart, retain its checked registration at the original project, jobset, token and parent request. For a fresh or replayed acceptance, the follow-up exposes a present detail exactly when its project, jobset, child epoch and run number match and it cites the original parent epoch and run number. It preserves the supplied detail and log capability. An absent child remains absent. A missing parent on a present child fails the check.

The two calls can observe different service states. This check relates their values. The provider must establish the retained relationship and the client must use the acceptance when checking the later answer.
:::

:::proof "jobset-restart-child"
The registration check implies a valid parent, a greater child number and a distinct nonblank child epoch. These facts satisfy the ordinary run checker for an exact match. The follow-up then compares the entire parent handle. In `lean-tests/gateways/JobsetGateway.lean`, child 9 in epoch 457 cannot replace child 9 in epoch 456 even when both cite parent 7 in epoch 123.
:::

:::theorem "jobset-gateway-substitution" (parent := "jobset-gateway-protocol") (uses := "jobset-service-interface, jobset-gateway-checked-reply, jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.invoke, Hydra.Protocol.JobsetGateway.handle, Hydra.Protocol.JobsetGateway.handle_outcome, Hydra.Protocol.JobsetGateway.callerTraces, Hydra.Protocol.JobsetGateway.callerTraces_subset_iff, Hydra.Protocol.JobsetGateway.replies, Hydra.Protocol.JobsetGateway.replies_eq")
Fix one decoded command. Both caller sessions permit waiting and a cut without a reply. The replacement introduces no new finite caller trace exactly when each answer it can deliver occurs in a projected exchange for that command under the original reply relation.

The shared handler checks the service answer. On an exception it tries to report the error and returns unavailability even if reporting also returns an IO error. At a fixed service and initial IO state, changing the reporter preserves the reply when we hide the final state.
:::

:::theorem "jobset-gateway-occurrence" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-substitution, jobset-gateway-exchange") (lean := "Hydra.Protocol.JobsetGateway.Occurrence.Answer, Hydra.Protocol.JobsetGateway.Occurrence.project, Hydra.Protocol.JobsetGateway.Occurrence.project_iff, Hydra.Protocol.JobsetGateway.Occurrence.session")
A completed answer carries its call position together with the result for the command at that position. Given an independently attributed arrival, the caller sees the answer exactly at its originating position. Other calls remain waiting even when the commands and answers coincide. The completed projection has the corresponding caller and gateway session trace. A retry has a separate call position.
:::

Force authorization and a {bpref "jobset-registration-protected-replay"}[retained submission] require separate evidence.

:::theorem "jobset-trigger-http-session" (parent := "jobset-gateway-protocol") (uses := "http-gateway-dispatch, jobset-gateway-substitution, jobset-gateway-replies") (lean := "Hydra.Web.Http.Trigger.decode, Hydra.Web.Http.Trigger.reply, Hydra.Web.Http.Trigger.submit, Hydra.Web.Http.Observation.submit_rejected, Hydra.Web.Http.Observation.submit_registered_iff, Hydra.Web.Http.Observation.registration_session_iff")
Fix the service and initial IO state after routing an ordinary trigger POST, accepting its media type and reading the body. A decoding error returns the decoder’s 400 response before dispatch.

The adapter constructs the durable 202 JSON object for a run and replay flag exactly when the body decodes to a force flag and explicit trigger ID and the checked handler returns that registration for the routed jobset. The handler and adapter agree on the final IO state. Hiding that state gives the corresponding caller trace. A cut remains possible. A local acceptance of that run number cannot answer this invocation.
:::

The response omits the jobset, trigger ID and force flag. The loopback test in `JobsetGateway.lean` obtains the same registration response for different commands. The {ref "check-native-publication-providers"}[paired Perl fixture] records the client’s actual request and reply together for each fresh submission and replay.

The same loopback fixture holds the first trigger handler open while a retry completes on another HTTP/1.1 connection. A chunked POST with percent-encoded path segments and a fixed-length POST with reordered JSON reach the test service twice with the same project, jobset, force flag and trigger ID. Each client checks its own status, media type and exact response body. The replay arrives before the fresh response. The test service assigns the replay flags by call order, so this checks transport pairing and leaves durable registration to the registry.

:::theorem "jobset-history-http-body" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-run-lookup, jobset-gateway-endpoint, http-gateway-dispatch") (lean := "Hydra.Web.Http.Observation.handleRequest, Hydra.Web.Http.Observation.direct_lift, Hydra.Web.Http.Observation.routed_history, Hydra.Web.Http.Observation.historical_body_iff")
Fix the server’s parsed GET request, an origin-form target whose decoded segments select a historical run, and the initial IO state. The installed callback returns the status and compact JSON from the routed lookup as a full UTF-8 body. For a decimal run segment, status 200 with given bytes is equivalent to a canonical decoded run number, a nonblank epoch and a checked service answer for that project, jobset, epoch and number with exactly those encoded bytes, including the log capability when enabled. The dispatch result supplies the {bpref "http-gateway-dispatch"}[projected exchange].

The direct lift of the completed IO read preserves the default lift’s result or error and IO state for any cancellation context. It builds the body in the handler task without queuing a continuation for the read result. This leaves the timing of a race with connection closure unspecified.
:::

The persistent loopback test in `JobsetGateway.lean` reuses run 7 across epochs. The client splits a percent escape across writes. One HTTP/1.1 connection reads percent-encoded epoch 71 and requests percent-encoded epoch 72. While that lookup waits, another connection receives epoch 73. The test closes the first client before releasing the lookup. On the surviving connection it accepts a changed selection array from the test provider for the same epoch 73 handle, checks rejection of a stale epoch reply and a noncanonical run number, then receives epoch 74. It compares the service calls, status, media type, byte length and complete bodies. Closing a client does not establish when the server notices the close.

:::theorem "jobset-command-http-body" (parent := "jobset-gateway-protocol") (uses := "jobset-trigger-http-session, jobset-history-http-body, jobset-gateway-exchange, http-gateway-dispatch") (lean := "Hydra.Web.Http.Trigger.respond, Hydra.Web.Http.detailReply, Hydra.Web.Http.Observation.routed_trigger, Hydra.Web.Http.Observation.trigger_body, Hydra.Web.Http.Observation.registered_body, Hydra.Web.Http.Observation.routed_detail, Hydra.Web.Http.Observation.detail_body_iff")
Fix the parsed origin-form path and method. For an ordinary trigger POST with an accepted JSON media type, the installed callback reads that request’s body and passes its bytes to the continuation for the selected project and jobset. Given the completed body and IO state at resumption, each submission result determines the status and compact UTF-8 bytes. A durable registration prepares the 202 receipt and admits both the {bpref "jobset-trigger-http-session"}[reply and cut traces]. The bytes alone cannot identify the command.

For a jobset detail GET, the checked dispatch determines both the prepared HTTP response and the {bpref "jobset-gateway-exchange"}[projected exchange]. The callback prepares a 200 response with given bytes exactly when the service returns a detail for those names and the bytes encode it with the serving gateway’s log and restart capabilities. Each invocation has its own initial IO state.
:::

The loopback fixture in `JobsetGateway.lean` closes a client before releasing its trigger handler. In `JobsetGateway.pl` the Perl web helper retries the command with spaces and reserved characters in the route. Calling the helper directly bypasses the browser controller’s UUID check and exercises a trigger ID with surrounding spaces. The test service records both calls and assigns the replay flag by arrival. The helper checks the replay and two changing details, observes absence under another project and rejects GET and POST redirects with status 307. The fixture checks the actual calls reaching the gateway.

:::theorem "jobset-log-http-body" (parent := "jobset-gateway-protocol") (uses := "jobset-log-exchange, jobset-history-http-body") (lean := "Hydra.Web.Http.Historical.logKey?, Hydra.Web.Http.logReply, Hydra.Web.Http.Observation.log_key_exact, Hydra.Web.Http.Observation.log_invalid, Hydra.Web.Http.Observation.routed_log, Hydra.Web.Http.Observation.log_body_iff, Hydra.Web.Http.Observation.log_rejected")
For a parsed v1 build or step log GET, the installed callback preserves the project, jobset, epoch, canonical run number and selection. A step also retains its ordinal and subject. Token checks compare parsed JSON values. An invalid log key prepares a 400 response.

For a valid key, the {bpref "jobset-log-exchange"}[projected exchange] and prepared body use the same checked dispatch. The callback prepares 200 with given bytes exactly when the mounted reader returns a matching derivation log on that key and its compact JSON encodes those bytes. A reply for another epoch or step, or a reply claiming a physical attempt, prepares 500 even for the same derivation. The reader still needs evidence for the derivation it selects. The result ends at body preparation.
:::

:::theorem "jobset-attempt-http-body" (parent := "jobset-gateway-protocol") (uses := "direct-attempt-logs, authority-call-exchange, jobset-log-http-body") (lean := "Hydra.Jobset.AttemptLogs.observe, Hydra.Web.Http.Attempt.capability, Hydra.Web.Http.Attempt.routed, Hydra.Web.Http.Attempt.submit_iff, Hydra.Web.Http.Attempt.success, Hydra.Web.Http.Attempt.exchange")
Run `nix run .#hydra-direct-gateway -- --init-attempt-logs DATABASE > ARCHIVE.json` once in a private directory with an absolute database path. The wrapper supplies SQLite, Iets and Nix. Use `--record-attempt-logs ARCHIVE.json CONFIG` to keep reads on the CLI. Only `--serve-attempt-logs ARCHIVE.json CONFIG` also opens the archive to loopback HTTP clients. Use it only where every such client can be trusted with the archive, including logs of earlier runs. The normal site launcher keeps the reader disabled.

`GET /api/v2/jobsets/attempt-logs` reports `enabled`. To read one observation, POST the complete JSON object chosen from `--attempt-bindings` to the same path as `application/json`. Use the CLI for bindings larger than the listener’s 4096-byte request budget. A valid request gets 501 on a disabled mount, 404 for a missing binding or payload, and 500 for a failed lookup or inconsistent reply. There is no implicit newest attempt. The v1 derivation reader remains independent.

The installed callback reads the request stream. Given the completed body and a decoded binding, a 200 result requires that exact binding and observation from the mounted port, including the step, derivation, attempt and stream. Each observation determines the prepared response and permits a correlated caller session and projected exchange. The proof leaves storage integrity, authorization, stream completion and socket delivery open.
:::

:::theorem "jobset-history-http-ingress" (parent := "jobset-gateway-protocol") (uses := "jobset-history-http-body, jobset-gateway-endpoint") (lean := "Hydra.Web.Http.Observation.Ingress.Reads, Hydra.Web.Http.Observation.Ingress.receive, Hydra.Web.Http.Observation.Ingress.receive_iff, Hydra.Web.Http.Observation.Ingress.matchesHistory, Hydra.Web.Http.Observation.Ingress.historyHead, Hydra.Web.Http.Observation.Ingress.history_body")
Replay the supplied chunks from a fresh HTTP/1 receiving machine with the gateway’s limits. Before each chunk the only event must be a request for more data. The last step must consume all buffered bytes, emit one request head and ask for an answer. The check requires an origin-form GET with no query, the expected decoded project, jobset and nonblank epoch, and the canonical decoded run number.

Use that head in the installed callback. For every body stream, extension set and cancellation context, a prepared 200 response with given bytes is equivalent to the checked service call and its projected exchange with exactly those UTF-8 bytes, including the log capability. The caller role stores the same typed answer. A request body can still be outstanding.
:::

:::proof "jobset-history-http-ingress"
Induct over the chunks using the standard library’s HTTP/1 step and feed operations. Decode the path segments and apply the historical handler theorem. Project the dispatch from the same initial service state to the caller and gateway roles. The checks in `Historical.lean` split a percent escape, change the method and epoch, and reject a leading zero, malformed escape, incomplete head and buffered second request.
:::

:::theorem "jobset-http-pending-dispatch" (parent := "jobset-gateway-protocol") (uses := "jobset-history-http-ingress") (lean := "Hydra.Web.Http.Observation.Ingress.pending_event, Hydra.Web.Http.Observation.Ingress.dispatch_pending, Hydra.Web.Http.Observation.Ingress.dispatch_idle")
When the HTTP/1 server processes exactly `endHeaders` followed by `needAnswer`, it marks that head pending and keeps the connection’s request stream and response channel. These are the final events in the {bpref "jobset-history-http-ingress"}[checked head trace].

With a pending head, the dispatch action starts the installed gateway callback as a task with that head, the retained stream, the supplied extensions and the cancellation context. It chains the result to a send on the retained channel, records the running task and clears the pending head. Without a pending head the action returns the unchanged state.
:::

:::theorem "jobset-http-serial-get" (parent := "jobset-gateway-protocol") (uses := "jobset-http-pending-dispatch, jobset-command-http-body, jobset-gateway-occurrence") (lean := "Hydra.Web.Http.Observation.Serial.receive, Hydra.Web.Http.Observation.Serial.received, Hydra.Web.Http.Observation.Serial.schedule, Hydra.Web.Http.Observation.Serial.Capture, Hydra.Web.Http.Observation.Serial.emit, Hydra.Web.Http.Observation.Serial.check, Hydra.Web.Http.Observation.Serial.checked, Hydra.Web.Http.Observation.Serial.detail, Hydra.Web.Http.Observation.Serial.invalidRun")
On one serial HTTP/1 connection, replay the recorded query-free GET head. The final step gives the pending callback with its request stream and response channel when the supplied server state contains the resulting HTTP machine. Given the captured callback result, call position and date, the frame check compares a fresh nonempty JSON response with both the completed socket writes and the caller’s reads.

For a jobset detail request, the recorded handler result identifies the service call and its projected session at that position. A historical run request with a noncanonical decimal number returns a bad request without invoking the service. The check relies on faithful callback positions, transport recordings and one outstanding request. Pipelining, task completion, channel delivery and lost replies require separate evidence.

The first four requests in the `JobsetGateway.lean` serial fixture include two byte-identical absence bodies, a refused noncanonical run number and a successful UTF-8 detail. The replay distinguishes the callback positions.
:::

:::theorem "jobset-http-serial-attempt-bindings" (parent := "jobset-gateway-protocol") (uses := "jobset-http-serial-get, jobset-attempt-discovery") (lean := "Hydra.Web.Http.Observation.Serial.schedule, Hydra.Web.Http.Observation.Serial.attemptBindings")
The scheduling theorem applies to the mount that supplies an attempt reader. For a completed callback on a replayed request, a 200 reply requires the mounted reader's result for the decoded step. The observed state, ordered bindings and compact response bytes come from that invocation. The same result appears in the caller session and global exchange. The frame check compares completed writes and caller reads at the recorded position.

The fixture requests two steps for the same derivation, repeats an empty result, then requests the same run number in a different epoch. The reader returns the selected step's two bindings in order. Swapping a captured occurrence or supplying the prepared reply for another step fails the check. The proof assumes faithful capture of the callback and its evaluation state. Task and channel delivery and attribution on overlapping requests remain open.
:::

:::theorem "jobset-http-selected-response" (parent := "jobset-gateway-protocol") (uses := "jobset-http-serial-get") (lean := "Hydra.Web.Http.Observation.Serial.waiting, Hydra.Web.Http.Observation.Serial.responsePoll, Hydra.Web.Http.Observation.Serial.responseFrame, Hydra.Web.Http.Observation.Serial.endInput, Hydra.Web.Http.Observation.Serial.endOutput, Hydra.Web.Http.Observation.Serial.finalStep")
With a running task, no request body to pull, no response stream and no message sent, the HTTP/1 loop polls the retained response channel without polling the socket or timer. Cancellation remains possible. Assume the loop selects that task’s successful final response on a live machine, observes the fixed size and fresh chunk immediately and refreshes the date successfully before applying the head and before stepping the writer.

When {bpref "jobset-http-serial-get"}[frame replay] succeeds from the machine dated at head application with the second date at emission, the loop clears the running handler, retains the channel and produces the replay’s first output. Processing the request body close with successful stream termination preserves the response stream. A separate selected response EOF with the body closed clears that stream. If the last date refresh preserves the date, the next writer step supplies the rest of the frame and the replayed successor.

The loopback fixture in `JobsetHttpResponse.lean` gates the first outbox write after the installed callback has returned and its full body has been consumed. It replays the caller’s single GET and compares the first attempted headers with the writer output. An injected failure before forwarding gives the caller EOF without bytes. Interrupting the second write before forwarding or after full receipt leaves the same headers confirmed to the outbox. The caller receives just the headers in the first case and the entire frame in the second. The uninterrupted control confirms both writes. Each failure reaches the handler once. These observations distinguish underlying TCP writes, transport returns and caller reads.
:::

:::theorem "jobset-http-buffered-head" (parent := "jobset-gateway-protocol") (uses := "jobset-http-selected-response, jobset-http-pending-dispatch") (lean := "Hydra.Web.Http.Observation.Pipeline.installed, Hydra.Web.Http.Observation.Pipeline.gate, Hydra.Web.Http.Observation.Pipeline.safe, Hydra.Web.Http.Observation.Pipeline.unsafeHead, Hydra.Web.Http.Observation.Pipeline.reset, Hydra.Web.Http.Observation.Pipeline.buffered, Hydra.Web.Http.Observation.Pipeline.pair")
Suppose replay on one input produces a first request head with buffered bytes, a successful first response frame and a second head from the successor without another feed. After response EOF, processing the next-request event with successful stream termination and allocation installs the new request stream and response channel. It abandons a running handler and preserves the pending head and input demand.

The installed loop pushes each step’s output before processing its events and dispatching a pending request. After a successful push it checks the entire event batch. For exactly a head and a demand for an answer, a method classified safe by HTTP proceeds without another write wait. An unsafe method requires a successful outbox wait. A false result reports the write failure and exits the loop before processing that batch. This classification concerns the method, independently of application effects.

The `JobsetHttpResponse.lean` fixture records both requests in one loopback read. A second GET invokes its service while the first headers are held, even when that write later fails and the caller receives nothing. A trigger POST at the same position enters with the entire first frame confirmed in the successful control. With a failed first write the fixture observes no second callback or trigger through connection cleanup. The two absence bodies agree, so the fixture checks the heads, service calls and write history at callback entry separately. These cases assume the replayed machine states and selected responses correspond to the running loop. Outbox success alone gives no caller receipt.
:::

:::theorem "jobset-gateway-transport-refinement" (parent := "jobset-gateway-protocol") (uses := "jobset-command-http-body, jobset-history-http-ingress, jobset-http-pending-dispatch, jobset-http-serial-get, jobset-http-selected-response, jobset-http-buffered-head, jobset-http-serial-attempt-bindings, jobset-trigger-http-session, jobset-gateway-substitution, jobset-gateway-endpoint, jobset-status-replacement, jobset-gateway-run-lookup, jobset-history-follow-up, jobset-history-page, jobset-job-page-exchange, jobset-catalog-exchange, jobset-log-exchange, jobset-log-http-body, jobset-attempt-http-body, jobset-history-lookup, jobset-registration-protected-replay, jobset-attempt-discovery") (tags := "open-obligation")
*Open obligation.* Tie observed connection reads and the server’s machine state to the {bpref "jobset-history-http-ingress"}[replayed head]. Establish that the connection loop reaches {bpref "jobset-http-pending-dispatch"}[dispatch] with those events and the intended stream and channel. Verify task completion and successful channel delivery to the {bpref "jobset-http-selected-response"}[selected response event]. Establish the machine and channel correspondence across {bpref "jobset-http-buffered-head"}[buffered requests], arbitrary keep-alive reads and additional HTTP commands with their intended targets and methods. Relate each {bpref "jobset-history-http-body"}[prepared body] to its handler task, response channel, framing and writes on that connection, including peer closure. Establish what the caller actually receives. Link the {bpref "jobset-command-http-body"}[trigger continuation] to the completed stream and its scheduling. Establish authenticated routing, force authorization and the Perl caller’s association of each receipt with its original request. Preserve capabilities and the complete diagnostic key through delivery. For {bpref "jobset-attempt-discovery"}[attempt discovery], pair the reply with the requesting step and preserve the ordered stream bindings. Establish delivery and reply order separately. A retry may answer first. Anonymous local retries can reuse an active run or start another. Durable retries require the same identity and exact submission. Show that replicas preserve each {bpref "jobset-history-lookup"}[run handle and its original selections] across recovery. A gRPC adapter needs its own correspondence.
:::

## Registering a trigger and retrying it

:::theorem "jobset-registration-service" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistration.Service.Command, Hydra.Protocol.JobsetRegistration.Service.State, Hydra.Protocol.JobsetRegistration.Service.perform, Hydra.Protocol.JobsetRegistration.Service.Outcome, Hydra.Protocol.JobsetRegistration.Service.Delivered, Hydra.Protocol.JobsetRegistration.Service.exchange_iff")
The command contains a scoped trigger, exact submission and candidate input binding. Every completed synchronous exchange leaves the command at the registry and its correlated reply at the caller.

For every initial message cell, delivery and the separately computed registry transition give four cases.

* *New trigger.* Successful allocation records the submission, current candidate and attempt. Allocation failure reports exhaustion.
* *Known trigger.* A changed submission conflicts. An exact submission replays the original run even if the candidate changed.

Only fresh acceptance changes the binding map.
:::

The reply cites the current candidate even on replay. Endpoint stores cannot establish durable commitment, allocation freshness or invocation order.

:::theorem "jobset-registration-protected-replay" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-retry") (lean := "Hydra.Protocol.JobsetRegistration.Authority.perform, Hydra.Protocol.JobsetRegistration.Preserves, Hydra.Protocol.JobsetRegistration.lost_reply_replayed")
After commitment and reply loss, retry through a replacement preserving the history recovers the original binding and attempt for the same scoped submission. Replay leaves the replacement history unchanged regardless of its resolver. The caller trace includes submission, cut, retry and receipt.
:::

:::theorem "jobset-registration-retry" (parent := "jobset-gateway-protocol") (uses := "authority-call-retry, jobset-registration-service") (lean := "Hydra.Protocol.JobsetRegistration.Service.retry_after_cut, Hydra.Protocol.JobsetRegistration.Service.forgotten_registration")
Fix a command and an existing run. Every permitted change during disconnection must retain that scoped entry. From ready or uncertain, any finite trace ending in delivery preserves the run. The original submission replays it. A different submission conflicts. The final registry admits that projected reply without changing state.

A separate trace may propose another binding. Without retention, a committed call followed by a cut and exact retry can yield a fresh attempt. The cut alone cannot establish commitment.
:::

## Reading a registry snapshot

:::theorem "jobset-registry-read-exchange" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, accepted-placement-exchange, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.Command, Hydra.Protocol.JobsetRegistryRead.Reply, Hydra.Protocol.JobsetRegistryRead.read, Hydra.Protocol.JobsetRegistryRead.Snapshot, Hydra.Protocol.JobsetRegistryRead.observe, Hydra.Protocol.JobsetRegistryRead.Accepts, Hydra.Protocol.JobsetRegistryRead.accepted_iff, Hydra.Protocol.JobsetRegistryRead.wrong_query, Hydra.Protocol.JobsetRegistryRead.exchange_trace")
A snapshot has distinct triggers and strictly increasing positive invocation numbers per scope.

* *Inventory* lists every receipt once in any order.
* *Lookup* returns the scoped trigger’s run if present.
* *Latest* returns the last registration in invocation order if any.
* *Page* returns the first receipts strictly after the cursor at the effective row limit, or the entire suffix if shorter. The {bpref "native-registry-page"}[native adapter] retains the original request when applying its ceiling.

The {bpref "accepted-placement-exchange"}[caller session] accepts exactly the request followed by a reply pairing that command with its snapshot observation. Equal data for another query fails. The projected endpoints admit this synchronous exchange.
:::

:::theorem "registry-query-key" (parent := "jobset-gateway-protocol") (uses := "jobset-registry-read-exchange, unary-reply-key") (lean := "Hydra.Protocol.JobsetRegistryRead.endpointLts_eq, Hydra.Protocol.JobsetRegistryRead.query_key_iff, Hydra.Protocol.JobsetRegistryRead.misattributed_reply")
At a fixed snapshot the registry endpoint computes precisely the caller’s attributed replies. Checking against any query with the same key is sound exactly when the key identifies the entire query. A collision admits the other query’s reply locally even though the submitted query has no such exchange.
:::

Two scopes can both have empty inventories. The rows alone cannot identify the scope. The caller may retain attribution locally without requiring a wire echo.

:::theorem "jobset-registry-read-agreement" (parent := "jobset-gateway-protocol") (uses := "jobset-registry-read-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.lookup_iff, Hydra.Protocol.JobsetRegistryRead.lookup_retained, Hydra.Protocol.JobsetRegistryRead.page_at_cut, Hydra.Protocol.JobsetRegistryRead.skipped_first")
Lookup finds a run iff inventory pairs it with the trigger. Appending registrations preserves successful lookups. For a fixed cursor and limit, filtering a later page at the earlier latest invocation, inclusive, recovers the earlier page whenever that cutoff exists.

With two receipts and limit one, the second is valid after the first invocation. Returning it after cursor zero skips the first receipt despite satisfying the size and cursor checks.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.registry "Independent registry calls. Replay cites the current candidate and returns the original binding. The read has its own snapshot."}

The {bpref "native-trigger-registry"}[gRPC reply] supplies authority, scope, result and entries. The original call supplies method, cursor and limit. These fields alone cannot establish completeness.

## What survives a change of writer?

:::theorem "protected-registration-read" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-protected-replay, jobset-registry-read-agreement, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistryRead.Represents, Hydra.Protocol.JobsetRegistryRead.represents_iff, Hydra.Protocol.JobsetRegistryRead.record, Hydra.Protocol.JobsetRegistryRead.perform_rows, Hydra.Protocol.JobsetRegistryRead.cursor, Hydra.Protocol.JobsetRegistryRead.next_after_prefix, Hydra.Protocol.JobsetRegistryRead.protected_registration_read, Hydra.Protocol.JobsetRegistryRead.backfill_behind_cursor")
A snapshot represents a writer’s scoped binding map iff every lookup agrees. Fresh acceptance appends one row. Replay, conflict and exhaustion preserve all rows. The map alone determines no order.

Assume the initial rows represent the writer and the protected log begins with those rows followed by a fresh acceptance. After any finite history of replication and promotion, let an authorized applied snapshot serve that scope and a replacement represent its active history. The snapshot may lag.

Lookup and inventory recover the run. A one-row page after the previous last invocation (zero initially) returns it. The caller can lose the reply, retry and recover the same binding by replay.

Inserting invocation 2 behind invocation 3 preserves existing bindings and the latest row. Lookup finds 2 but traversal after 3 misses it.
:::

:::theorem "invoked-registration-history" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-service, protected-registration-read") (lean := "Hydra.Protocol.JobsetRegistration.Promotion.Commit, Hydra.Protocol.JobsetRegistration.Promotion.Commit.origin, Hydra.Protocol.JobsetRegistration.Promotion.Step, Hydra.Protocol.JobsetRegistration.Promotion.history, Hydra.Protocol.JobsetRegistration.Promotion.Cut, Hydra.Protocol.JobsetRegistration.Promotion.Cut.origin, Hydra.Protocol.JobsetRegistration.Promotion.snapshot, Hydra.Protocol.JobsetRegistration.Promotion.Commit.protectedState, Hydra.Protocol.JobsetRegistration.Promotion.Commit.protected_steps, Hydra.Protocol.JobsetRegistration.Promotion.protected_replay, Hydra.Protocol.JobsetRegistration.Promotion.uninvoked_suffix")
Start with an empty writer per scope. Each append requires an issued command accepted at the active epoch against the current rows, with a new positive invocation above all previous ones. Promotion requires a higher epoch and a replica prefix covering the protected rows. An unprotected suffix may disappear.

Each served prefix has increasing invocations and unique triggers. Even unprotected rows require an issued command with matching scope, trigger, submission and original candidate, related to the allocated attempt. No reply is required. One prefix per scope gives an inventory in registration order without requiring simultaneous reads.

Protect the full prefix immediately after appending, in a separate step. At every subsequent serving cut, lookup and a one-row page after the old cursor recover that run. A replacement representing the active writer can replay the original submission unchanged despite a different candidate.

Retaining the old log and adding an invented row can satisfy the general promotion guard. Requiring a replica prefix excludes that row when no issued command accounts for its attempt.
:::

# Submitting and observing a build
%%%
tag := "build-ingress-protocol"
%%%

:::group "build-ingress-exchanges"
Build ingress exchanges
:::

:::theorem "build-ingress-retry" (parent := "build-ingress-exchanges") (uses := "unary-caller-projection, authority-call-retry") (lean := "Hydra.Controller.BuildIngress.Session.Submission, Hydra.Controller.BuildIngress.Session.Query, Hydra.Controller.BuildIngress.Session.submitted, Hydra.Controller.BuildIngress.Session.observed, Hydra.Controller.BuildIngress.Session.Retried, Hydra.Controller.BuildIngress.Session.submit_retry, Hydra.Controller.BuildIngress.Session.observe_retry")
Submit and Observe have independent request and reply sessions. After one interrupted attempt, the caller repeats the original request. Each accepted retry projects to the final request and reply exchange. A Submit reply echoes the full request. Observe can start with just a submission identity. It checks the echoed query and requires an expected key for a mismatch. A registered reply agrees with any supplied key. Absence describes the current read.
:::

:::theorem "build-ingress-attempt" (parent := "build-ingress-exchanges") (uses := "build-ingress-retry") (lean := "Hydra.Controller.BuildIngress.Session.Owned, Hydra.Controller.BuildIngress.Session.owned_iff")
A retry keeps the logical request and can choose a new attempt identifier. The projected endpoints accept a single reply exactly when its identifier matches this attempt and the underlying request and reply satisfy the original exchange. Identifying one physical invocation also requires the identifiers to distinguish attempts.
:::

:::theorem "local-build-ingress-replay" (parent := "build-ingress-exchanges") (lean := "Hydra.Controller.BuildIngress.replay_registered_iff")
An accepted replay returns the original key exactly when the immutable build agrees.
:::

:::theorem "build-ingress-receipt-recovery" (parent := "build-ingress-exchanges") (uses := "build-ingress-retry, unary-reply-session, local-build-ingress-replay") (lean := "Hydra.Controller.BuildIngress.Session.Recovers, Hydra.Controller.BuildIngress.Session.retry_recovers_iff, Hydra.Controller.BuildIngress.Session.missing_path")
After a cut, a registered observation recovers the receipt for the saved submission exactly when the echoed query and original scoped identity agree, the optional expected key agrees, and replaying the full saved build against the returned binding gives that key. A reply with the same identity and key can pass the Observe checks while dropping a requested output path. Recovering the original receipt requires that path in the returned build.
:::

:::theorem "build-ingress-invocation" (parent := "build-ingress-exchanges") (uses := "build-ingress-retry, unary-reply-session") (lean := "Hydra.Controller.BuildIngress.Invoked, Hydra.Controller.BuildIngress.Session.SubmittedAt, Hydra.Controller.BuildIngress.Session.ObservedAt, Hydra.Controller.BuildIngress.Session.submit_answered")
For a configured scope, the answer relation pairs the caller’s accepted reply with the application invocation that produced its result. A successful scoped Submit invocation with an exact echo gives a projected answer, including a refusal. A paired Observe answer must also satisfy the caller’s acceptance predicate.
:::

See {ref "build-ingress-implementation"}[the native adapter] for evidence tying these exchanges to its configured service.

# Discovery and early dispatch

:::definition "early-dispatch-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Discovery.admitBeforeFinish")
The workflow permits dispatch of a reported job before the evaluator selects successful termination.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.discovery "Early dispatch sequence generated from the CSLib choreography"}

:::theorem "early-dispatch-endpoints" (parent := "protocols") (uses := "early-dispatch-exchange") (lean := "Hydra.Protocol.Discovery.project, Hydra.Protocol.Discovery.endpoints_programs")
Projection covers the straight-line communications and selection shown above. The scheduler forwards the received job before accepting the evaluator’s terminal selection.
:::

:::theorem "early-dispatch-trace" (parent := "protocols") (uses := "early-dispatch-endpoints") (lean := "Hydra.Protocol.Discovery.admitBeforeFinish_completeTrace, Hydra.Protocol.Discovery.admitBeforeFinish_tracePrefix, Hydra.Protocol.Discovery.endpointLts")
From arbitrary local stores, synchronous endpoints admit the complete trace shown. Every finite trace is a prefix. The worker retains the job at termination. Delivery labels establish neither worker execution nor evaluator process exit.
:::

Admission requires policy eligibility. A lack of capacity can delay dispatch past evaluation’s end.

## Reordered report delivery

:::group "discovery-delivery"
Discovery report delivery
:::

The {ref "evaluation-interface"}[invocation] scopes positions, evidence and the terminal marker across reconnections. A fresh run has its own sequence even for identical inputs. {bpref "evaluation-reuse"}[Admissibility] governs reuse across invocations.

:::definition "ordered-report-projection" (parent := "discovery-delivery") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.ReportStream.EndMarker, Hydra.Evaluator.ReportStream.Reports, Hydra.Evaluator.ReportStream.Reports.project, Hydra.Evaluator.ReportStream.Reports.complete_iff")
A receiver indexes compatible reports by position. It exposes each accepted report immediately. An end marker supplies a terminal observation, an exclusive position bound and optional coverage. The prefix seals exactly when the marker is present and positions match its declared range.
:::

:::theorem "ordered-report-observations" (parent := "discovery-delivery") (uses := "ordered-report-projection, absence-requires-coverage") (lean := "Hydra.Evaluator.ReportStream.Reports.project_eq_of_positions, Hydra.Evaluator.ReportStream.Reports.lookup_present_of_received, Hydra.Evaluator.ReportStream.Reports.lookup_absent_iff, Hydra.Evaluator.ReportStream.Reports.lookup_not_absent_of_gap, Hydra.Evaluator.ReportStream.Reports.lookup_not_absent_of_out_of_range, Hydra.Evaluator.ReportStream.Reports.receive_replay, Hydra.Evaluator.ReportStream.Reports.project_after_complete")
For a fixed source and marker, equal observations by position yield equal projections in any arrival order. Exact replay preserves the inbox. Jobs remain visible across gaps. After completion, further deliveries under the same marker preserve the prefix. Absence requires complete receipt, coverage and no answer for the name. Gaps and out-of-range positions block absence.
:::

The receiver must retain the first marker and enforce its bound. The adapter must establish provenance, stable positions, bound correctness and coverage.

:::theorem "report-delivery-refinement" (parent := "discovery-delivery") (uses := "ordered-report-observations, accepted-report-preservation") (lean := "Hydra.Evaluator.ReportDelivery.State.initial_project, Hydra.Evaluator.ReportDelivery.State.step_refines, Hydra.Evaluator.ReportDelivery.State.run_refines, Hydra.Evaluator.ReportDelivery.State.report_replay, Hydra.Evaluator.ReportDelivery.State.marker_replay, Hydra.Evaluator.ReportDelivery.State.run_retains_marker, Hydra.Evaluator.ReportDelivery.State.offer_then_seal")
For one invocation, the empty receiver denotes the initial prefix. After any finite delivery history, projection equals the fold of visible offers and seals. A late report may offer and seal in one step. Exact replay emits nothing and leaves the receiver unchanged. The first marker persists.
:::

:::theorem "early-marker-with-report-gap" (parent := "discovery-delivery") (uses := "report-delivery-refinement") (lean := "Hydra.Evaluator.ReportDelivery.State.reordered_delivery_example")
Position 1, the marker and a replay of position 1 establish presence for that job. A different covered name remains unknown until position 0 fills the gap without answering it.
:::

## Discovery session refinement

:::theorem "discovery-session-refinement" (parent := "protocols") (uses := "early-job-admission, accepted-report-prefix, causal-policy") (lean := "Hydra.CausalAdmission.Discovery.Producer, Hydra.CausalAdmission.Discovery.Contact, Hydra.CausalAdmission.Discovery.accepted, Hydra.CausalAdmission.Discovery.step, Hydra.CausalAdmission.Discovery.run, Hydra.CausalAdmission.Discovery.resume, Hydra.CausalAdmission.Discovery.receive, Hydra.CausalAdmission.Discovery.suffix, Hydra.CausalAdmission.Discovery.replay, Hydra.CausalAdmission.Discovery.terminal, Hydra.CausalAdmission.Discovery.dispatch_iff, Hydra.CausalAdmission.Discovery.dispatch, Hydra.CausalAdmission.Discovery.revoked, Hydra.CausalAdmission.Discovery.no_second_dispatch, Hydra.CausalAdmission.Discovery.Example.early_dispatch")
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

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationStart.Request, Hydra.Protocol.EvaluationStart.Reply, Hydra.Protocol.EvaluationStart.Phase, Hydra.Protocol.EvaluationStart.Message, Hydra.Protocol.EvaluationStart.caller")
Start fixes the attempt, invocation and configured profile. Optional fields constrain the binding and identify the operation.

* Admission reports a new or existing exact journal binding.
* Refusal identifies an unknown profile, failed precondition or occupied attempt with another binding.
* Unavailability or a cut permits exact retry. Commitment remains unknown.
:::

{session_fsm Hydra.Protocol.EvaluationStart.Phase Hydra.Protocol.EvaluationStart.Message "Evaluation start phases generated from the Lean message constructors"}

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session") (lean := "Hydra.Protocol.EvaluationStart.observesWith, Hydra.Protocol.EvaluationStart.recorded_journal_binding, Hydra.Protocol.EvaluationStart.expected_journal_binding_recorded, Hydra.Protocol.EvaluationStart.trace_keeps_request")
A fresh begin records the result of applying the journal’s binding function to the configured profile bytes and optional operation. An existing reply observes that same prior result. A supplied precondition fixes the profile bytes. All submissions retain one request. Distinguishing operations requires a binding function that separates their tokens. Launch, progress and outcome need separate evidence.
:::

:::theorem "evaluation-start-refusal" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationStart.refusal_preserves_attempt, Hydra.Protocol.AsyncEvaluationStart.refusal_preserves_attempt")
Refusal preserves the attempt binding even for an unknown profile. Projection requires authoritative evidence for this call. Status alone can leave the effect unknown.
:::

:::theorem "evaluation-start-profile-edit" (parent := "evaluation-start-protocol") (uses := "configuration-edit-composition, evaluation-start-binding, evaluation-start-refusal") (lean := "Hydra.Protocol.EvaluationStart.change_commutes_iff, Hydra.Protocol.EvaluationStart.changed_profile_replies")
Fix an accepted Start with an expected binding, including its attempt, operation, reply and journal transition. Moving an inventory replacement before this transition preserves acceptance exactly when the selected profile still supplies the expected binding.

A different binding under the same key rules out even an `existing` reply. The only confirmed reply is a binding mismatch that preserves the attempt’s entry. Unavailability leaves the effect unknown.
:::

:::theorem "evaluation-start-cut-replay" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationStart.replay_after_cut_with, Hydra.Protocol.EvaluationStart.replay_after_cut")
After a call and cut, exact retry can report `existing` when the profile still matches and the journal retains the result of the same binding function. For an attributed retry this includes the operation token. The plain replay theorem uses the profile bytes alone and ignores any token. The cut identifies no winning call.

In {bpref "detached-managed-evaluator-capture"}[managed capture] only a fresh committed begin authorizes the independent owner to launch. Deployment must serialize contenders on one protected attempt row, attribute appends to the winner and exclude relaunch on replay, even if the supervisor loses the reply.
:::

:::theorem "evaluation-start-exchange" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationStart.exchange, Hydra.Protocol.EvaluationStart.endpoints, Hydra.Protocol.EvaluationStart.exchange_trace, Hydra.Protocol.EvaluationStart.endpointLts")
For a supported response, both projected endpoints can terminate synchronously with the caller retaining the reply to the received request. Cuts and retries belong to the caller session.
:::

:::theorem "evaluation-start-page-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationStart.report_page_matches_journal_binding")
A cursor for the confirmed attempt and derived binding accepts only pages citing both, even across connections. Availability, retention and termination remain separate observations.
:::

:::theorem "async-evaluation-start-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.project_trace, Hydra.Protocol.AsyncEvaluationStart.retired_call_never_confirms, Hydra.Protocol.AsyncEvaluationStart.trace_confirmation_matches, Hydra.Protocol.AsyncEvaluationStart.relabelled_admission_never_confirms, Hydra.Protocol.AsyncEvaluationStart.coincident_replay, Hydra.Protocol.AsyncEvaluationStart.transport")
Finite asynchronous caller traces project to Start. Each retry keeps the request and changes the physical call identity. Confirmation requires the expected method, attempt, profile, token and authoritative evidence for the current call. A retired call identity cannot confirm.

Relabeling a retired reply cannot transfer evidence of a fresh admission to a retry. But if both calls observe one existing binding, relabeling yields the identical retry value. {bpref "evaluation-start-transport-refinement"}[Transport correspondence] must establish physical attribution.
:::

{session_fsm Hydra.Protocol.AsyncEvaluationStart.State Hydra.Protocol.AsyncEvaluationStart.Step "Start transport steps. A cut permits retry. An authoritative refusal ends the call. Discard leaves the current state intact."}

:::theorem "async-start-discard" (parent := "evaluation-start-protocol") (uses := "async-evaluation-start-projection") (lean := "Hydra.Protocol.AsyncEvaluationStart.State, Hydra.Protocol.AsyncEvaluationStart.Step, Hydra.Protocol.AsyncEvaluationStart.TransportEvent.visible, Hydra.Protocol.AsyncEvaluationStart.discard_iff, Hydra.Protocol.AsyncEvaluationStart.wrong_method_discards")
Every phase admits a discard. An admission envelope marked `readPage` is one example. A matching Start admission with evidence for the pending call cannot be discarded. Discarding any other envelope preserves the exact state, including a pending call’s identity. The logical trace omits that step.
:::

:::theorem "start-operation-correlation" (parent := "evaluation-start-protocol") (uses := "async-evaluation-start-projection, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.wrong_operation_discards, Hydra.Protocol.AsyncEvaluationStart.confirmation_records_expected_binding")
A wrong token alone prevents confirmation and permits discard. Authoritative evidence for a matching admission establishes the journal’s result for the expected profile and retained token. Recovering both from that result requires {bpref "attributed-evaluation-binding-injective"}[injectivity for valid tokens].
:::

{bpref "durable-evaluation-operation-attribution"}[Operation identity] must distinguish invocations sharing an attempt key. Allocation and encoding belong to the gateway adapter.

The {bpref "legacy-start-trace"}[original unary reply] omits the binding. Given faithful codecs and journal decisions, matching admission to its submission yields the projected exchange. A transport error leaves commitment unknown. A retained unseen begin yields replay on a matched successful retry. The {bpref "authority-start-trace"}[authority-qualified method] also checks the binding and journal identity. {bpref "evaluation-start-transport-refinement"}[Delivery, order and journal continuity] remain external.

Prelaunch and replacement validate grant data using shared profile, token and terminal types. The evaluator must compare the full expected binding with its configured profile and executable.

## Preventing a delayed Start

An unused attempt can still admit an in-flight Start after grant replacement. Exclusion requires a decision at the producer admission authority.

:::definition "evaluation-prelaunch-session" (parent := "evaluation-start-protocol") (uses := "prelaunch-authority, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationPrelaunch.perform, Hydra.Protocol.EvaluationPrelaunch.Phase, Hydra.Protocol.EvaluationPrelaunch.Message, Hydra.Protocol.EvaluationPrelaunch.caller")
After authorization and profile validation, prelaunch binds and seals one unused attempt. The request fixes attempt, profile key, expected binding and token. Only creation or replay confirms exclusion. Occupation identifies an ordinary begin for this source. Conflict identifies an incompatible binding or outcome. A cut permits exact retry.
:::

{session_fsm Hydra.Protocol.EvaluationPrelaunch.Phase Hydra.Protocol.EvaluationPrelaunch.Message "Prelaunch caller phases generated from the Lean message constructors. The arrows omit the retained request."}

:::theorem "evaluation-prelaunch-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-retry") (lean := "Hydra.Protocol.EvaluationPrelaunch.Preserves, Hydra.Protocol.EvaluationPrelaunch.network, Hydra.Protocol.EvaluationPrelaunch.phase, Hydra.Protocol.EvaluationPrelaunch.project_trace")
Hiding authority steps projects every finite network trace to the caller session. Calls serialize. Intervening writes while disconnected may fill unused attempts and must preserve winners.
:::

:::theorem "evaluation-prelaunch-race" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-projection, prelaunch-winner, prelaunch-request-identity") (lean := "Hydra.Protocol.EvaluationPrelaunch.cut_race, Hydra.Protocol.EvaluationPrelaunch.lost_reply_replayed, Hydra.Protocol.EvaluationPrelaunch.excluded_iff_stopped, Hydra.Protocol.EvaluationPrelaunch.confirmed_fences_start, Hydra.Protocol.EvaluationPrelaunch.confirmed_unique")
For an unused attempt, identical caller observations admit two outcomes.

* A cut before application permits a delayed matching Start to win. Retry reports `occupied`.
* A cut after prelaunch commits yields `replayed` on exact retry if the winner persists. The retry makes no change.

From ready to answered, exclusion holds iff the final history records the requested prelaunch winner, source and outcome. Preserving winners forces matching begin to replay, excludes all fresh launches for the attempt and makes any two validated exclusion requests confirming that attempt identical.
:::

:::theorem "evaluation-prelaunch-exchange" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-exchange") (lean := "Hydra.Protocol.EvaluationPrelaunch.exchange_trace")
Every answered trace from ready admits a prior history where application produces the delivered reply and actual final history. The projected endpoints there can terminate synchronously with the caller retaining the correlated reply.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.prelaunch "One delivered prelaunch exchange generated from the CSLib choreography"}

{bpref "prelaunch-omissions"}[A zero-report terminal] can follow an ordinary begin. A {bpref "evaluation-start-refusal"}[Start refusal] can leave an attempt unused. Refusal before prelaunch arbitration supplies no exclusion. Deployment must serialize racing and delayed calls, correlate replies and preserve winners across replacement. An ordinary winner needs its own {bpref "evaluation-settlement-evidence"}[settlement evidence].

{bpref "evaluator-input-staging"}[Staging failure] after ordinary begin can produce `prelaunchRejected` before command launch. Exact Start replays that attempt. Retrying transfer requires a new attempt. Owner loss before sealing can leave the journal open.

## Replacing an interrupted evaluation

{bpref "evaluation-start-cut-replay"}[Start replay] recovers a retained binding even after producer loss. Received reports keep their original attempt. {bpref "evaluation-prelaunch-session"}[Prelaunch] cannot exclude an ordinary winner.

A {bpref "evaluation-replacement-grant"}[new grant] overlaps the earlier charge. {bpref "evaluation-replacement-omissions"}[Capacity for only one evaluation] can block replacement until the earlier producer has {bpref "evaluation-settlement-evidence"}[settlement evidence].

:::definition "evaluation-recovery-session" (parent := "evaluation-start-protocol") (uses := "evaluation-replacement-grant, reserved-grant-planner-session, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationRecovery.Plan, Hydra.Protocol.EvaluationRecovery.Profile, Hydra.Protocol.EvaluationRecovery.request, Hydra.Protocol.EvaluationRecovery.Observation, Hydra.Protocol.EvaluationRecovery.Phase, Hydra.Protocol.EvaluationRecovery.Message, Hydra.Protocol.EvaluationRecovery.session")
Replacement compares the designated assignment, preserves completion key, claimant and decoded demand, changes grant operation and checks the predecessor’s provisioned journal identity. Start uses the successor attempt and token at that authority.

The session covers one controller’s admission path and its finite prefixes. Refusals and concurrent callers are outside its scope.
:::

{session_fsm Hydra.Protocol.EvaluationRecovery.Phase Hydra.Protocol.EvaluationRecovery.Message "Recovery phases from the Lean message constructors. The diagram omits call numbers and evidence carried by each transition."}

:::theorem "evaluation-recovery-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-session, reserved-grant-planner-trace, async-evaluation-start-projection") (lean := "Hydra.Protocol.EvaluationRecovery.Phase.planner, Hydra.Protocol.EvaluationRecovery.Phase.consumer, Hydra.Protocol.EvaluationRecovery.project_trace")
Grant events project to a planner trace, Start events to an asynchronous successor trace. Either can stop at a cut. Grant retries repeat the proposal. Start retries change only the call number. Discarding stale echoes leaves the current call pending.
:::

:::theorem "evaluation-recovery-handoff" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-projection") (lean := "Hydra.Protocol.EvaluationRecovery.submission_requires_grant")
From ready, each Start requires a successor grant response and a dispatch observation for the proposal, including on retry. The consumer can recover a receipt lost to the operator. Receipts can be historical and dispatch can change before begin.
:::

:::theorem "evaluation-recovery-confirmation" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-projection, start-operation-correlation") (lean := "Hydra.Protocol.EvaluationRecovery.confirmed_successor, Hydra.Protocol.EvaluationRecovery.recover_after_cuts")
Confirmation matches the successor and witnesses begin for this call. It preserves authority, profile name, binding and invocation, increases the attempt number and changes the token.

The session admits cuts on both first calls. After grant recovery and a dispatch check per Start, the controller can discard a late admission for call zero and confirm the existing binding on call one.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.recovery "Two separate CSLib exchanges on a recovery path without cuts. The controller acts first as planner, then as Start caller."}

Recovery orders {bpref "reserved-grant-exchange"}[grant] before {bpref "evaluation-start-exchange"}[Start] with an intervening dispatch check omitted here. Commits are independent.

:::theorem "evaluation-recovery-wrong-authority" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-confirmation") (lean := "Hydra.Protocol.EvaluationRecovery.confirmed_route, Hydra.Protocol.EvaluationRecovery.wrong_authority")
A validated identifier matching the confirmed authority must equal the planned journal identifier. Attribution to the physical responder requires trust.

Changing only the authority of an existing-binding echo preserves every other correlation check. Erasing authority admits this mismatch. Retaining it permits discard and excludes confirmation.
:::

{bpref "managed-start-recovery"}[Managed Start] can recover a retained begin after reply loss. Deployment must justify grant, dispatch, journal history per authority and physical reply attribution. {bpref "evaluation-attempt-freshness"}[Fresh attempts] require allocator coordination. The successor needs its own history. {bpref "evaluation-replacement-reports"}[Committed reports] can retain their original citations on retry. Replacement supplies no terminal for an interrupted prefix.

## Scoped evaluator session

:::group "evaluation-shard-protocol"
Evaluation shard session
:::

:::definition "evaluation-shard-session" (parent := "evaluation-shard-protocol") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationShard.Assignment, Hydra.Protocol.EvaluationShard.Assignment.confirmed_binding, Hydra.Protocol.EvaluationShard.Phase, Hydra.Protocol.EvaluationShard.Message")
A shard binds attempt, parent, exact input and scope. Begin and replay agree on assignment. The reader accepts attributed pages within scope.
:::

{session_fsm Hydra.Protocol.EvaluationShard.Phase Hydra.Protocol.EvaluationShard.Message "Evaluation shard phases generated from the Lean message constructors"}

The outer phases use the {bpref "evaluation-start-session"}[Start] and {bpref "remote-evaluation-page-session"}[page] sessions. Publication sends a scope claim to the parent.

:::theorem "evaluation-shard-publication" (parent := "evaluation-shard-protocol") (uses := "evaluation-shard-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationShard.Path.publication, Hydra.Protocol.EvaluationShard.Path.no_publication_before_count, Hydra.Protocol.EvaluationShard.Path.no_publication_on_failure, Hydra.Protocol.EvaluationShard.exchange, Hydra.Protocol.EvaluationShard.endpoints, Hydra.Protocol.EvaluationShard.publication_trace")
Publication requires a journal drained at the cited successful terminal count and valid scope evidence. Projected endpoints deliver the supplied claim synchronously. The parent only receives it. Asynchronous delivery, durable settlement and replacement authorization remain open.
:::

:::theorem "shard-settlement-receipt" (parent := "evaluation-shard-protocol") (uses := "scoped-shard-frontier, authority-call-exchange, authority-call-retry") (lean := "Hydra.Protocol.ShardDelegation.exact_receipt_after_cut, Hydra.Protocol.ShardDelegation.record_survives_commands")
Cuts before and after settlement can yield identical caller traces. Hiding authority steps preserves session typing. Retaining the operation record across recovery gives exact receipt replay without ledger change. The synchronous exchange leaves runtime correlation and replacement authority open.
:::

{session_fsm Hydra.Protocol.AuthorityCall.Phase Hydra.Protocol.AuthorityCall.Message "The shard settlement caller uses the shared authority session. After a cut, the caller cannot tell whether settlement took effect."}

### Report receipts across shard replacement

A {bpref "canonical-shard-report-citation"}[report] retains attribution and first receipt across replacement. Fresh commitment needs authority at its effect. The {bpref "shard-report-receipt-session"}[SQLite interpretation] admits {bpref "shard-report-replacement-cut"}[both cut outcomes]. {bpref "shard-positive-refinement"}[Combining jobs] requires compatible interpretations for one input. Candidate validation leaves parent seal commitment open.

## Resuming remote evaluation reports
%%%
tag := "remote-evaluation-protocol"
%%%

:::group "remote-evaluation-protocol"
Remote evaluation report pages
:::

The {bpref "durable-evaluation-journal"}[journal] serves bounded pages per attempt. An open page can be empty. A terminal count fixes the sequence extent even before the reader drains it. {bpref "absence-requires-coverage"}[Name absence] requires independent coverage.

:::definition "remote-evaluation-page-session" (parent := "remote-evaluation-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationPages.Cursor, Hydra.Protocol.EvaluationPages.Accepts, Hydra.Protocol.EvaluationPages.Phase, Hydra.Protocol.EvaluationPages.Message, Hydra.Protocol.EvaluationPages.Path")
Pull requests a positive limit at the current position. Acceptance checks attempt, attributed source, position and consecutive reports within the limit. A repeated marker must agree with the first. The reader cannot advance beyond a known count or accept an empty page below it, even if the page omits the marker. Unknown attempt, offset ahead of prefix and retention expiry are distinct. Transport failure permits retry at the same cursor.
:::

{session_fsm Hydra.Protocol.EvaluationPages.Phase Hydra.Protocol.EvaluationPages.Message "Remote report reader phases generated from the Lean message constructors"}

:::theorem "remote-evaluation-page-cursor" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationPages.Cursor.advance_cursor, Hydra.Protocol.EvaluationPages.Cursor.empty_running, Hydra.Protocol.EvaluationPages.Accepts.empty_drained, Hydra.Protocol.EvaluationPages.Path.preserves_cursor, Hydra.Protocol.EvaluationPages.Path.ended_drained")
Every finite path preserves attempt and source. The cursor advances by the number of reports. An accepted empty page either leaves the reader ready with no marker or reaches the known exclusive count. A cursor below the marker’s count permits another pull.
:::

:::theorem "remote-evaluation-page-exchange" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationPages.exchange, Hydra.Protocol.EvaluationPages.project, Hydra.Protocol.EvaluationPages.endpoints, Hydra.Protocol.EvaluationPages.exchange_trace, Hydra.Protocol.EvaluationPages.endpointLts")
The pull specifies the attempt, position and limit. For any supplied reply, the projected endpoints can terminate synchronously with the reader retaining that reply. Even a page for another attempt completes this exchange. The reader’s session rejects that page.
:::

The {bpref "grpc-evaluation-journal-page"}[native page reader] checks the attempt and starting ordinal. A page for the right attempt can still name another source. The consumer must compare it with the source in its cursor.

:::theorem "bounded-page-delivery-refinement" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-cursor, report-delivery-refinement") (lean := "Hydra.Protocol.PagedReportDelivery.resource_retry_same_cursor, Hydra.Protocol.PagedReportDelivery.resource_retries_wellFounded, Hydra.Protocol.PagedReportDelivery.page_deliveries_match_progress, Hydra.Protocol.PagedReportDelivery.trace_delivers, Hydra.Protocol.PagedReportDelivery.trace_refines_prefix, Hydra.Protocol.PagedReportDelivery.inbox, Hydra.Protocol.PagedReportDelivery.transport")
For one bound producer, exhaustion retry preserves the cursor and halves the positive limit, a well-founded measure. Finite reads simulate the local inbox with identical final state. Accepted pages deliver ordered rows and a terminal on draining its count, without name coverage. Pulls, retries and stops deliver nothing. Runtime agreement requires matching fresh rows, next ordinal and marker.
:::

A deadline or size failure at limit one can stop the reader. Progress needs responsive calls, readable retained pages and polling after idle pages. The producer can remain open without appending.

### Reading one report in byte ranges

:::theorem "ordered-range-session" (parent := "remote-evaluation-protocol") (uses := "accepted-placement-exchange, remote-evaluation-page-exchange") (lean := "Hydra.Protocol.RangeSession.Call, Hydra.Protocol.RangeSession.Reply, Hydra.Protocol.RangeSession.Matches, Hydra.Protocol.RangeSession.payload, Hydra.Protocol.RangeSession.Rounds, Hydra.Protocol.RangeSession.Rounds.at_position, Hydra.Protocol.RangeSession.Rounds.push, Hydra.Protocol.RangeSession.PageExchange, Hydra.Protocol.RangeSession.page_exchange, Hydra.Protocol.RangeSession.page_exchange_iff")
Fix optional authority, attempt, ordinal and positive byte limit. Each {bpref "placement-caller-session"}[accepted request–reply pair] starts at the combined length of all earlier payloads. Replies echo all identifiers and the offset. The offset cannot exceed reported size. Payload length equals the minimum of limit and remaining size. A matching next reply extends the session.

At report limit one, page acceptance is equivalent to both a legal page transition from the waiting reader and a terminating projected exchange delivering that page. The ordinal advances by zero or one. Range checks alone allow repeated empty replies at the end and cannot establish page acceptance.
:::

{session_sequence HydraDocs.RangeDiagramData.orderedRanges "One reader accepts two replies for the same report. The three-byte prefix determines the next offset. The arrows show the caller’s observations assuming delivery."}

A reader requesting one byte can accept the first byte of a two-byte report and stop. That exchange terminates with half the report unread.

:::theorem "projected-range-session" (parent := "remote-evaluation-protocol") (uses := "ordered-range-session, projected-dialogue") (lean := "Hydra.Protocol.RangeSession.Complete, Hydra.Protocol.RangeSession.Complete.progress, Hydra.Protocol.RangeSession.messages, Hydra.Protocol.RangeSession.Conversation, Hydra.Protocol.RangeSession.exchanges, Hydra.Protocol.RangeSession.Conversation.at_cut, Hydra.Protocol.RangeSession.crossed")
Assume a nonempty list of accepted replies satisfying a service relation on each pair. Require two more conditions for a complete transcript. Every advertised size must equal the concatenated payload length, and all offsets after the first must lie strictly below that length.

With both roles projected from one transcript, each terminating run pairs consecutive requests and replies at accumulated offsets, satisfying caller and service. Exactly the last reply reaches the end. A zero-byte reply is possible only as the sole reply for an empty report.

Project the reader and journal separately from two admissible transcripts with different authorities and the same one-byte chunk. With range checks as service relation, both can terminate even though the journal’s echo fails the reader’s check.
:::

The adapter must tie the {bpref "retained-report-conversation"}[transcript] to actual calls and a common source and journal history.

{bpref "retained-report-chunk-calls"}[Chunked reads] keep the first terminal observation. A page seal implies all accepted ranges carried that count and outcome. Proving {bpref "retained-report-seal"}[journal sealing] requires matching the served snapshots. The adapter must also justify {bpref "grpc-evaluation-large-record-transport"}[bounded readability] and relate ordinary decoded pages to the bound journal.

A shard callback can fail after partial delivery but before cursor advance. Durable acceptance and recovery must cover this prefix. See {ref "verification"}[runtime checks].

## Revisiting an open evaluation

The {ref "evaluation-start-protocol"}[Start caller] and {ref "remote-evaluation-protocol"}[reader] observe different sessions. Either may receive the first reply. Later sweeps can resume at retained checkpoints.

:::definition "evaluation-sweep-sessions" (parent := "remote-evaluation-protocol") (uses := "async-evaluation-start-projection, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationSweeps.Plan, Hydra.Protocol.EvaluationSweeps.Plan.source, Hydra.Protocol.EvaluationSweeps.Plan.Aligned, Hydra.Protocol.EvaluationSweeps.State, Hydra.Protocol.EvaluationSweeps.Event, Hydra.Protocol.EvaluationSweeps.Step, Hydra.Protocol.EvaluationSweeps.sweeps")
Fix a Start request, expected and configured profile binding and token-to-binding function. Aligned checkpoints identify the same attempt and journal binding. Equal bindings can hide distinct tokens. Sweeps interleave Start replies and cuts, pending settlement and accepted reads. State records next session number, admission confirmation and cursor. Durable progress requires secured registrations.
:::

:::theorem "evaluation-sweep-start-replay" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationSweeps.fresh_start, Hydra.Protocol.EvaluationSweeps.fresh_cut, Hydra.Protocol.EvaluationSweeps.retained, Hydra.Protocol.EvaluationSweeps.confirmed_replays, Hydra.Protocol.EvaluationSweeps.reject_start, Hydra.Protocol.EvaluationSweeps.admitted_pending_existing")
Each Start uses the original request, next session number and physical call zero within that session. Changing the expected binding fails. A cut advances the session number and preserves confirmation and cursor. Retention before later successful calls forces existing-attempt replies. Admission, pending settlement and replay can share one cursor.
:::

:::theorem "evaluation-sweep-page-retry" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, remote-evaluation-page-cursor") (lean := "Hydra.Protocol.EvaluationSweeps.Pull, Hydra.Protocol.EvaluationSweeps.unknown_session, Hydra.Protocol.EvaluationSweeps.cut_session, Hydra.Protocol.EvaluationSweeps.page_session, Hydra.Protocol.EvaluationSweeps.unknown_then_page")
Unknown attempt ends a pull as unavailable. A cut enables retry. Both preserve the checkpoint. After an unknown reply an undrained reader can accept a later page before Start confirmation and become ready or ended according to the new cursor.
:::

:::theorem "evaluation-sweep-checkpoint" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-page-retry, evaluation-sweep-start-replay") (lean := "Hydra.Protocol.EvaluationSweeps.checkpoint, Hydra.Protocol.EvaluationSweeps.reject_page")
From alignment, finite sweeps preserve attempt, attributed binding and retained marker. The next ordinal equals the initial ordinal plus all accepted row counts. Changing attempt, source or starting ordinal prevents acceptance.
:::

Common history requires {bpref "evaluation-start-transport-refinement"}[Start correspondence] and a durable {bpref "report-registration-checkpoint"}[registration checkpoint]. Pending observations are unbounded. Launch eligibility, physical settlement and eventual service need separate evidence.

### Can a report arrive before the Start reply?

:::theorem "evaluation-report-before-start-reply" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-checkpoint, async-evaluation-start-projection, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationSweeps.Causality.Log, Hydra.Protocol.EvaluationSweeps.Causality.source, Hydra.Protocol.EvaluationSweeps.Causality.AtCut, Hydra.Protocol.EvaluationSweeps.Causality.observations, Hydra.Protocol.EvaluationSweeps.Causality.producer, Hydra.Protocol.EvaluationSweeps.Causality.later_confirmation, Hydra.Protocol.EvaluationSweeps.Causality.early")
A reader can accept a first report before Start admission reaches the caller. The delayed reply for the original unused attempt can report fresh admission. After reply loss, retry observing the retained binding reports an existing attempt.

A nonempty accepted page aligned with a protected first-use history and its marker implies an ordinary begin won. Prelaunch would seal at zero. If that history precedes or equals the history *before the confirmed call’s begin*, any finite asynchronous Start trace using those observations confirms an existing attempt, even across cuts.
:::

Delivery order cannot establish this prefix relation. Deployment must justify journal observations for the page and each physical call, report contents and retention.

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

:::theorem "evaluation-settlement-evidence" (parent := "evaluation-settlement-protocol") (uses := "evaluation-settlement-session, managed-worker-recovery-traces") (lean := "Hydra.Protocol.EvaluationSettlement.project_trace, Hydra.Protocol.EvaluationSettlement.no_reservation_effect, Hydra.Protocol.EvaluationSettlement.release_requires_whole_attempt, Hydra.Protocol.EvaluationSettlement.holds_without_whole_attempt, Hydra.Protocol.EvaluationSettlement.reported_exit_can_leave_hold_busy")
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

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "remote-evaluation-page-session, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch, Hydra.Protocol.ReportMaterialization.Phase, Hydra.Protocol.ReportMaterialization.Message, Hydra.Protocol.ReportMaterialization.Path")
Each intent cites a positioned report and selection justification. Requests form a set. A receipt requires a generation recording the exact intent and can be observed repeatedly. Reply loss leaves commitment uncertain. Checkpointing requires each intent secured by registration or retained evidence reconstructing it exactly.
:::

{session_fsm Hydra.Protocol.ReportMaterialization.Phase Hydra.Protocol.ReportMaterialization.Message "Report registration phases generated from the Lean message constructors"}

:::theorem "report-registration-checkpoint" (parent := "report-registration-protocol") (uses := "report-registration-session") (lean := "Hydra.Protocol.ReportMaterialization.Path.checkpoint_recoverable, Hydra.Protocol.ReportMaterialization.no_checkpoint_of_unrecoverable")
Every finite path from initial state to checkpoint supplies one of these witnesses per selected intent. Missing both for even one intent makes checkpointing unreachable.
:::

:::theorem "report-registration-lost-reply" (parent := "report-registration-protocol") (uses := "report-registration-session, realization-registration-replay") (lean := "Hydra.Protocol.ReportMaterialization.lost_reply_then_replay")
With one recorded intent and no reconstruction evidence, losing the reply blocks checkpointing. Exact retry preserves registry state and recovers the same generation. Observing that receipt enables checkpointing.
:::

:::theorem "report-registration-exchange" (parent := "report-registration-protocol") (uses := "report-registration-checkpoint, mech-syntax") (lean := "Hydra.Protocol.ReportMaterialization.Batch.session, Hydra.Protocol.ReportMaterialization.Message.payload, Hydra.Protocol.ReportMaterialization.exchange, Hydra.Protocol.ReportMaterialization.project, Hydra.Protocol.ReportMaterialization.Batch.exchange_trace, Hydra.Protocol.ReportMaterialization.endpointLts")
Every finite initial-to-checkpoint trace induces a choreography whose projections can terminate synchronously with the same ordered communications. Page and next cursor come from the batch. Lost replies and reconstruction evidence contribute no communication label.
:::

Changing only the receipt intent can leave the projected consumer unchanged. Deployment must correlate receipt and request and justify the registry binding for the returned generation.

An empty intent list passes even if the page introduces a selected job. {bpref "named-report-selection-coverage"}[Selector coverage] derives the list from the accepted prefix, page, rules and evidence function. A matching output qualifies on a positive first report even with unknown path. An initial error prevents later positives for that name from qualifying. A {bpref "report-receipt-checkpoint-counterexample"}[later conflict] still invalidates the page.

The Lean materializer returns cursor and table after observing all required receipts. Retry can start at the previous state or reconstruct it from retained pages with identical selection and evidence. Draining a sealed attempt closes the table without proving name coverage.

{ref "verification"}[Runtime checks] recover original keys by replay after in-memory reply loss and preserve accepted reports on late producer failure.

Deployment must preserve bindings and reconstruction evidence across the specified failures and relate actual exchanges to the session.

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

:::theorem "ordered-report-checkpoint" (parent := "report-registration-protocol") (uses := "ordered-report-session") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.round, Hydra.Protocol.ReportMaterialization.Ordered.success, Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_iff")
A trace from the initial state reaches the specified checkpoint iff page delivery precedes one request, receipt and callback return per occurrence in order, then one notification return for a nonempty list and finally the checkpoint. Every pair must satisfy the registration relation and the report guard must hold.
:::

:::theorem "ordered-registration-projection" (parent := "report-registration-protocol") (uses := "ordered-report-checkpoint, report-registration-exchange") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.Prefix.seen, Hydra.Protocol.ReportMaterialization.Ordered.State.erase, Hydra.Protocol.ReportMaterialization.Ordered.labels, Hydra.Protocol.ReportMaterialization.Ordered.simulates, Hydra.Protocol.ReportMaterialization.Ordered.project_trace, Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_labels, Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace")
Every finite ordered trace projects to the set session without reconstruction. Lost replies become silent. Refusals and callback outcomes disappear. On success the four projected endpoints can terminate synchronously after the page, ordered request and receipt pairs and checkpoint.
:::

:::theorem "ordered-report-duplicate-loss" (parent := "report-registration-protocol") (uses := "ordered-registration-projection") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.duplicate_loss")
{bpref "repeated-registration-loss"}[Lose the second reply] for two copies of one intent after the first callback returns. With a justified key and accepted report the set projection can checkpoint. No extension of this ordered pass can. A fresh pass can succeed using the key twice.
:::

Refusals need no registry witness. Positive replies require evidence. {bpref "ordered-registration-pass"}[Key stability] depends on the registry. Partial callback effects and safe repetition remain open.

## From report rows to a checkpoint

:::theorem "ordered-runtime-rows" (parent := "report-registration-protocol") (uses := "ordered-report-session") (lean := "Hydra.Controller.ReportMaterialization.Runtime.requests, Hydra.Controller.ReportMaterialization.Runtime.appendRow, Hydra.Controller.ReportMaterialization.Runtime.Rounds, Hydra.Controller.ReportMaterialization.Runtime.registerRows_returns")
If `Core.registerRows` returns `.ok (table, pairs)`, classification from the prior table yields `table` and selection yields exactly the intents in `pairs`. IO threads a positive registration reply and normal receipt callback return per pair in order. Duplicate intents require two rounds even for one key.
:::

:::theorem "ordered-runtime-page" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, ordered-report-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Runtime.step_returns, Hydra.Controller.ReportMaterialization.Core.notify, Hydra.Controller.ReportMaterialization.Runtime.notify_result, Hydra.Controller.ReportMaterialization.Runtime.ordered_checkpoint")
If `Core.step` returns `.ok page`, polling the previous cursor supplied the rows and proposed cursor. The proposed table equals classification finished with any terminal outcome from that cursor.

Given the registration relation for every pair, the step and `Core.notify` admit an ordered trace guarded by equality of proposed and polled cursors. Empty selection skips notification. Otherwise checkpointing requires normal notification return. An exception ends at `pageFailed` with the error and old checkpoint despite all receipt callbacks returning.
:::

## Losing a reply during registration

:::theorem "ordered-runtime-lost-reply" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Unanswered, Hydra.Controller.ReportMaterialization.Runtime.registerRows_lost, Hydra.Controller.ReportMaterialization.Runtime.step_lost, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.ordered, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.retry")
If `Core.step` returns `.error (.registrationIO n cause)`, polling succeeded and classification reached ordinal `n`. Positive replies and normal receipt callbacks cover prior selections and a prefix on this row. The next registration raised `cause` on this row’s attempt and ordinal. Later conflicts remain possible.

Assume a represented registry after polling. Each positive reply and normal callback must preserve earlier bindings and record the pair in a represented registry. For any remaining selections and guard the trace ends at request and `lost`. No extension checkpoints. Failure may precede transmission.

A represented state just before failure suffices for model replay of the confirmed prefix. At any allocation limit, any state retaining its bindings permits unchanged replay including the unanswered intent and key iff it already records that pair, possibly from an earlier occurrence.
:::

Selecting one output twice can give identical errors and registry keys on first or second reply loss. Only the second loss follows a successful callback. Replaying both can invoke it twice more.

:::theorem "ordered-runtime-resumed" (parent := "report-registration-protocol") (uses := "ordered-runtime-lost-reply, ordered-runtime-page") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Unanswered.request_prefix, Hydra.Controller.ReportMaterialization.Runtime.Keeps.binding_at_entry, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.resumed")
Assume successful `Core.step` from the interrupted checkpoint, fixed interpretation, job observation, selector and evidence, and identical fresh rows through the interrupted row. Later rows and terminal may differ. Both passes satisfy registry representation and preservation. Each state represented just before failure has a binding-preserving counterpart after the new poll.

Retry repeats confirmed pairs and callbacks in order, then the unanswered intent and remaining selections on its row. Reader, registry, callback and poll limit can change.

In such a post-poll model the unanswered origin was either free or bound to the exact returned pair. The final model records it. At every limit the post-poll model admits unchanged replay of the confirmed prefix, including the next pair iff already bound there.
:::

Reply loss on row two of three permits a successful one-row retry that misses the request. Repeating two rows reaches it despite a possible conflict on row three. Page notification can still fail.

Preservation starts before the failed call. A binding created during it may disappear. Another client may register the intent during a repeated callback. Recovery identifies no writer.

:::theorem "ordered-runtime-hidden-receipt" (parent := "report-registration-protocol") (uses := "ordered-runtime-resumed") (lean := "Hydra.Controller.ReportMaterialization.Runtime.history, Hydra.Controller.ReportMaterialization.Runtime.history_keeps, Hydra.Controller.ReportMaterialization.Runtime.hidden_receipt, Hydra.Controller.ReportMaterialization.Runtime.reflects_of_history, Hydra.Controller.ReportMaterialization.Runtime.replay_hidden")
Finite reference histories preserve bindings across clients and allocation limits. This justifies the callback law if every positive reply and normal callback links the represented states before the call and at callback return by such a history containing a successful registration of that pair.

Under {bpref "ordered-runtime-resumed"}[resumption] fix a key. From each represented state before the unanswered call, require a reference history to a state represented after repolling, containing successful registration of the unanswered intent with that key. On retry, the first pair after the confirmed prefix is exactly that intent and key.
:::

Another client’s replay can supply this success. The {ref "verification"}[SQLite fork test] preserves confirmed receipts and last request number but changes the unanswered key. {bpref "report-materialization-runtime"}[Database correspondence] must establish history across failures.

## Reconstructing work from the inventory

The {bpref "selection-registration-interface"}[inventory] lists each binding once regardless of replay. The check uses increasing request order supplied by {bpref "sql-realization-registry"}[SQL adapters]. The generic interface leaves order unspecified.

:::theorem "ordered-runtime-inventory" (parent := "report-registration-protocol") (uses := "selection-registration-interface, ordered-runtime-hidden-receipt") (lean := "Hydra.Controller.ReportMaterialization.Inventory.check, Hydra.Controller.ReportMaterialization.Inventory.check_valid, Hydra.Controller.ReportMaterialization.Inventory.check_exact, Hydra.Controller.ReportMaterialization.Inventory.continues, Hydra.Controller.ReportMaterialization.Inventory.continues_history, Hydra.Controller.ReportMaterialization.Inventory.explains_receipt, Hydra.Controller.ReportMaterialization.Inventory.confirm, Hydra.Controller.ReportMaterialization.Inventory.confirm_result")
For an inclusive range, `check` replays from empty with fresh origins and exact allocated keys. Success implies unique origins and keys. Next request equals first plus row count, at most one beyond the upper bound. Model membership coincides with row membership including ordinal and evidence.

`continues` checks both inventories under identical bounds and requires exact prefix extension. Success gives a registration history for the suffix between the models. Any later pair permits unchanged replay there.

If `confirm` returns `some rows`, `observe` returned those rows. They extend the supplied inventory and contain the requested pair, yielding a possible history ending with that receipt.
:::

:::theorem "ordered-runtime-observations" (parent := "report-registration-protocol") (uses := "ordered-runtime-inventory, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Inventory.Observed, Hydra.Controller.ReportMaterialization.Inventory.reflects_of_observations")
Relate inventories to IO states by reconstruction. For every positive reply and normal receipt callback, require each associated pre-call inventory to have a counterpart at callback return satisfying `continues` and containing the returned pair. Then the callback law holds, including on repeats.
:::

{bpref "report-materialization-runtime"}[Correspondence] must justify initial and intervening observations. Later confirmation cannot establish visibility at callback return.

Endpoints can hide temporary substitution. Replace request 3’s `out` with `other`, restore `out` and append `debug` at 4. Endpoint comparison passes. Either comparison with the intervening inventory fails.

## Retrying after a notification failure

:::theorem "ordered-runtime-retry" (parent := "report-registration-protocol") (uses := "ordered-runtime-page, ordered-registration-retry") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Keeps, Hydra.Controller.ReportMaterialization.Runtime.Reflects, Hydra.Controller.ReportMaterialization.Runtime.Rounds.retained, Hydra.Controller.ReportMaterialization.Runtime.model_retry, Hydra.Controller.ReportMaterialization.Runtime.interrupted")
Assume `Core.step` succeeds, page notification fails and polling left a represented registry. Each positive reply and normal receipt callback preserves prior bindings and records the exact returned pair in a represented registry.

The old checkpoint remains and at least one registration occurred. Some represented state before notification suffices for unchanged model replay of the full ordered list in every state preserving its bindings, even at allocation limit zero.

A second successful step from the same checkpoint returns identical ordered pairs including repeats if fresh rows, interpretation, job observation, selector and evidence agree. Require the same callback law and, for every state represented before notification, a binding-preserving counterpart after repolling. Reader, limit, registry, callback and representation can change. No second notification is required.
:::

A replacement losing a binding may issue another key or reuse the original number. `lean-tests/control/ReportMaterialization.lean` checks keys, retained bindings and allocation cursor separately. The checkpoint alone cannot recover prior bindings.

A notification can append to a log and throw. Exact receipt replay then permits a duplicate log entry. {bpref "report-materialization-runtime"}[Recovery] must account for durable effects.

## Selecting work on an open page

:::theorem "ordered-runtime-selection" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, selection-from-open-prefix") (lean := "Hydra.Controller.ReportMaterialization.Runtime.requests_iff")
Fix named rules and evidence. From an open table classified successfully through the current Iets row, intent membership on that row is equivalent to all three conditions.

* The name occurs neither in the initial table nor in prior rows.
* The row reports a job with a matching requested output.
* The intent cites attempt, name, output and ordinal, with evidence from the job and original input observation.

Selection needs no later row, seal or resolved path. {bpref "ordered-runtime-rows"}[Row processing] determines order and multiplicity.
:::

:::theorem "open-report-pass" (parent := "report-registration-protocol") (uses := "open-report-materialization, ordered-runtime-page, selection-from-open-prefix") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run, Hydra.Controller.ReportMaterialization.Streaming.firstRow, Hydra.Controller.ReportMaterialization.Streaming.intents, Hydra.Controller.ReportMaterialization.Streaming.rebuild, Hydra.Controller.ReportMaterialization.Streaming.Exact, Hydra.Controller.ReportMaterialization.Streaming.Run.exact, Hydra.Controller.ReportMaterialization.Streaming.Exact.first_callback, Hydra.Controller.ReportMaterialization.Streaming.Run.replay, Hydra.Controller.ReportMaterialization.Streaming.Run.applied, Hydra.Controller.ReportMaterialization.Streaming.changed_prefix")
Chain successful single-report steps from ordinal zero by checkpoint, under {bpref "open-report-materialization"}[relay and storage premises]. Each protection cut covers the encoded source and entire prefix including the new row. Fix attempt, source, encoding, journal predicate, optional authority, rules and evidence. Require successful notification for nonempty batches and skip it otherwise.

The cursor contains exactly the decoded reports and the table equals classification from zero. Only a name’s first report contributes, with no intents for diagnostics. Matching jobs preserve repeated selections in order with evidence at the original ordinal. Each returned pair has a positive call and normal callback, without counting distinct effects. Equal bytes give equal checkpoints and ordered intents across readers, registries and callbacks. Keys need registry evidence.

For one matching output, duplicate reports cite ordinal zero once. Replacing the first with another name’s diagnostic moves the citation to one despite unchanged length and last report. On a nonempty pass the first range of the last pull witnesses an open snapshot covering the prefix. Sealing may precede notification return.
:::

IO order holds within pages. Intervening actions and {bpref "report-materialization-runtime"}[persistent consumer correspondence] remain open.

:::theorem "open-report-citation" (parent := "report-registration-protocol") (uses := "open-report-pass, iets-positive-discovery-refinement, retained-report-chunk-reader") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.receipt_iff")
In a completed {bpref "open-report-pass"}[open pass], the item appears with some registered key and a successful receipt callback exactly when the checkpoint confirms that the name’s first report is positive at the cited ordinal, the job belongs to the original input observation, the rules select that output and the evidence matches. The output path can still be unknown.
:::

:::theorem "open-report-replay" (parent := "report-registration-protocol") (uses := "open-report-citation, ordered-runtime-inventory, protected-authority-promotion-history") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.replay_citation, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_receipt, Hydra.Controller.ReportMaterialization.Streaming.independent_registries")
Restart an {bpref "open-report-pass"}[open pass] from zero with the same attempt, input, encoding, rules and evidence function. Fix a positive citation. Every matching open snapshot allowed on replay that reaches its ordinal must come from an authority protecting the encoded input and original report bytes through that row. The new checkpoint confirms the same job and original line exactly when the cursor passes the ordinal.

For an item registered in the first pass, require the second registration inventory to extend the first by a checked prefix comparison under the same bounds. Include the original receipt in the first inventory and all replay receipts for this item in the second. Replay returns the item exactly when the cursor passes that row, always with the original key. Callbacks can repeat. Independent registries can assign different keys to identical evidence.
:::

In `lean-tests/control/PositiveDiscovery.lean` a wrong authority echo, attempt, ordinal or repeated offset prevents reconstruction. With valid ranges the callback can return before notification fails. The old checkpoint then has no citation. Replay recovers the same key and a compatible repeat leaves the first citation intact.

:::theorem "open-report-membership" (parent := "report-registration-protocol") (uses := "open-report-replay, qualified-acknowledged-range, absence-requires-coverage") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run.positive, Hydra.Controller.ReportMaterialization.Streaming.crossed, Hydra.Controller.ReportMaterialization.Streaming.Run.replay_membership, Hydra.Controller.ReportMaterialization.Streaming.Run.unseen")
Apply an {bpref "qualified-acknowledged-range"}[unmarked relay] to the next protected row of an open pass. A decodable row from another attempt or source at that ordinal returns a remote error before registration. For a first positive answer at an unseen name, require the actual step and notification gate to succeed. The new checkpoint remains open, cites the original line and establishes membership under the original input. Every output selected by the supplied rules has a receipt in this page and a successful callback. The producer may have sealed by the time the callback returns.

For replay from zero, require both passes’ serving snapshots to extend one protected payload cut long enough to cover the source and cited ordinal. The last applied page of the first pass establishes agreement with that cut through the cited row. Replay recovers membership, the same line and the same accepted report exactly when it passes that ordinal. A name missing from the decoded prefix remains unknown even if the table is finished with a producer outcome alone.
:::

Use the same trusted input observation and the rules assigned to this producer’s authority and profile. The selector checks the name and output. In `PositiveDiscovery.lean`, a changed invocation, attempt number or binding stops before registration. A constant source encoding permits two different trigger provenances for the same job and line.

## Replaying the named queue’s journal

:::theorem "named-report-visit" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, selection-from-open-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.Checked, Hydra.Controller.NamedEvaluationMaterialization.Visit.Observed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended, Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified, Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified.exact, Hydra.Controller.NamedEvaluationMaterialization.Visit.demand, Hydra.Controller.NamedEvaluationMaterialization.Visit.due, Hydra.Controller.NamedEvaluationMaterialization.Visit.due_congr, Hydra.Controller.NamedEvaluationMaterialization.Visit.due_append, Hydra.Controller.NamedEvaluationMaterialization.Visit.Confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.parent, Hydra.Controller.NamedEvaluationMaterialization.Visit.rekey, Hydra.Controller.NamedEvaluationMaterialization.Visit.build, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Confirmed.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.false_prior")
Normal return for a grant requires enrollment checks with rules filtered by decoded authority and profile. Scheduled bindings require selections. Legacy bindings without selections or placement skip comparison.

* No matching rule leads to a separate finish call.
* Otherwise descriptor and retained assignment checks precede polling. Unknown attempt or empty unmarked page permits idle return. A marker alone takes the append path.

Before append, the worker restores journal answers below the observed frontier. Each due first-occurrence output receives a positive registration reply in order after producer validation, with evidence, ordinal, name and output under the parent request and generation. Append receives that frontier and exactly the polled rows and marker.

Request order agrees with independent prefix replay given prior membership agreement for selectable names on this page. Splitting preserves order with remembered names, stable ordinals and policy. At frontier one an invented answer at zero passes the bound yet suppresses a request.
:::

:::theorem "named-report-enrollment" (parent := "report-registration-protocol") (uses := "named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.SelectionRead, Hydra.Controller.NamedEvaluationMaterialization.Visit.checked_iff_perm")
Suppose the report round opened successfully. Filter that policy by evaluator authority and profile. Suppose the invocation lookup returns an enrollment with an explicit, decodable selections array. The enrollment check succeeds exactly when the requested pairs of segmented name and output are a permutation of the filtered pairs. It leaves the IO state returned by that lookup unchanged.

Opening validates distinct rule identities. Once authority and profile are fixed, the remaining pairs are distinct. Matching the length and finding every configured pair therefore suffices. Without distinctness, two rules for the same pair could pass against one copy and an unrelated pair.
:::

The configured order still determines the order of output requests. The check alone establishes neither the producer’s authority nor agreement on placements. The branch without a selections field lies outside this equivalence.

Authenticate polling and lookup separately. Positive replies alone cannot prove durable registration or frontier advance. Interrupted append permits committed receipts with old or new cursor. Inventory scan progress implies no particular grant progressed.

The {bpref "named-sqlite-replay"}[SQLite lookup] needs evidence that the returned first answers cover the requested names.

# Advisory placement exchange
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (lean := "Hydra.Protocol.RequestReply.Phase, Hydra.Protocol.RequestReply.Message, Hydra.Protocol.RequestReply.caller")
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

:::theorem "accepted-placement-exchange" (parent := "placement-protocol") (uses := "placement-caller-session") (lean := "Hydra.Protocol.RequestReply.request_step, Hydra.Protocol.RequestReply.response_step, Hydra.Protocol.RequestReply.accepted_trace, Hydra.Protocol.RequestReply.response_trace")
Acceptance is equivalent to the two-event CSLib trace that submits the retained request and accepts a related reply.
:::

## Checking a proposal against its snapshot

:::theorem "snapshot-placement-exchange" (parent := "placement-protocol") (uses := "accepted-placement-exchange, snapshot-placement-validation") (lean := "Hydra.Protocol.Placement.caller, Hydra.Protocol.Placement.accepted_in_model, Hydra.Protocol.Placement.plan_trace")
Snapshot validation defines acceptance. Every accepted plan satisfies the placement contract for the submitted offers and held charges. Every successful reference plan admits an accepted trace. Snapshot IDs alone cannot identify those inputs.
:::

:::theorem "snapshot-placement-service" (parent := "placement-protocol") (uses := "snapshot-placement-exchange, authority-call-exchange") (lean := "Hydra.Protocol.Placement.Service.Producer, Hydra.Protocol.Placement.Service.initial, Hydra.Protocol.Placement.Service.network, Hydra.Protocol.Placement.Service.labels, Hydra.Protocol.Placement.Service.completed_trace, Hydra.Protocol.Placement.Service.Delivered, Hydra.Protocol.Placement.Service.exchange_iff, Hydra.Protocol.Placement.Service.caller_trace, Hydra.Protocol.Placement.Service.firstFit, Hydra.Protocol.Placement.Service.firstFit_iff, Hydra.Protocol.Placement.Service.admissible_omission")
A terminating synchronous exchange consists of one snapshot and its answer. The planner retains the snapshot, the caller the answer.

Delivery from every initial planner cell is possible exactly when the producer admits it for this snapshot and validation succeeds. Delivery implies caller acceptance.

Reference delivery is equivalent to `Snapshot.plan` returning that plan. If it selects any request, the caller can still accept an empty plan from another producer. Acceptance cannot identify the producer.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.placement "One completed placement exchange. The snapshot includes the supplied offers and held charges. Individual upload calls are omitted."}

Transport must correlate the answer with the full snapshot. Producers may be partial or nondeterministic. Neither progress nor optimality follows.

## Correlating a load observation

:::theorem "scoped-load-exchange" (parent := "placement-protocol") (uses := "accepted-placement-exchange, phase-advice-effect") (lean := "Hydra.Protocol.Placement.Scope.caller, Hydra.Protocol.Placement.Scope.advise, Hydra.Protocol.Placement.Scope.check_iff_trace, Hydra.Protocol.Placement.Scope.accepted_unique, Hydra.Protocol.Placement.Scope.changed_trace, Hydra.Protocol.Placement.Scope.unchanged_of_mismatch")
The caller retains offers and local grant calls. Its check returns the payload exactly when the caller admits the two-event trace for that request and reply. The reply must echo the entire request tag.

* The tag contains nonblank authority, ledger and capacity pool names and a 32-byte challenge.
* One echo cannot match distinct tags. A mismatch preserves the first plan under every comparison policy.
* A different plan requires an accepted trace and a `changed` comparison on that payload.
:::

The {bpref "scoped-load-observation"}[adapter] needs a fresh challenge on every comparison. Identical snapshots can refer to different grant calls. Authentication, current demand and live trace correspondence require separate evidence. The {bpref "stale-placement-race"}[grant decision] checks actual availability.

## Uploading a snapshot in pages

:::theorem "placement-upload-preserves-snapshot" (parent := "placement-protocol") (uses := "placement-snapshot-interface") (lean := "Hydra.Protocol.Placement.Upload.assemble_exact, Hydra.Protocol.Placement.Upload.assemble_position")
Completion requires the declared request count. Assembly preserves header identity, resources and request order. Repartitioning the same requests into positioned pages preserves the snapshot.
:::

:::theorem "placement-upload-session" (parent := "placement-protocol") (uses := "placement-upload-preserves-snapshot, snapshot-placement-exchange") (lean := "Hydra.Protocol.Placement.Upload.Session.Phase, Hydra.Protocol.Placement.Upload.Session.Message, Hydra.Protocol.Placement.Upload.Session.Event, Hydra.Protocol.Placement.Upload.Session.caller, Hydra.Protocol.Placement.Upload.Session.append_exact, Hydra.Protocol.Placement.Upload.Session.read_exact, Hydra.Protocol.Placement.Upload.Session.Phase.project, Hydra.Protocol.Placement.Upload.Session.Event.project, Hydra.Protocol.Placement.Upload.Session.project, Hydra.Protocol.Placement.Upload.Session.accepted, Hydra.Protocol.Placement.Upload.Session.history, Hydra.Protocol.Placement.Upload.Session.history_trace, Hydra.Protocol.Placement.Upload.Session.history_order")
Every finite upload projects to a caller trace. Begin exposes the snapshot. Append and Read preserve the handle and snapshot ID and extend their respective prefixes in order by nonempty pages. Read respects the count from Finish. Hiding Append, Finish and Read leaves the outer call pending until validation.

A complete trace projects to the request and a valid plan. In a completed upload history, concatenating the Append pages recovers the exact request list in order. Conversely, nonempty ordered pages assembling the snapshot and reconstructing a validated plan admit completion when the plan ID matches and its selection count equals the declared count, bounded by the request count.
:::

{session_fsm Hydra.Protocol.Placement.Upload.Session.Phase Hydra.Protocol.Placement.Upload.Session.Message "A successful placement upload as seen by the caller. Append and Read advance their respective prefixes within a phase. Release is an attempt."}

Finish requires all requests. Zero declared selections skip Read. Release needs no acknowledgement. The {bpref "placement-upload-lifetime"}[service] may expire idle inputs or results. Active planning survives the idle check.

:::theorem "projected-upload-session" (parent := "placement-protocol") (uses := "placement-upload-session, projected-dialogue, snapshot-placement-service") (lean := "Hydra.Protocol.Placement.Upload.Global.Supplies, Hydra.Protocol.Placement.Upload.Global.service, Hydra.Protocol.Placement.Upload.Global.Agrees, Hydra.Protocol.Placement.Upload.Global.project, Hydra.Protocol.Placement.Upload.Global.lift_trace, Hydra.Protocol.Placement.Upload.Global.completed_iff, Hydra.Protocol.Placement.Upload.Global.mixed_impossible, Hydra.Protocol.Placement.Upload.Global.messages, Hydra.Protocol.Placement.Upload.Global.exchange, Hydra.Protocol.Placement.Upload.Global.Projects, Hydra.Protocol.Placement.Upload.Global.exchange_trace")
The service fixes a producer relation and one retained plan. Finish requires a valid producer result with matching ID and count. Each Read returns its exact slice, keeping the caller’s selections a prefix of that plan.

Every service path from ready induces a caller path. Agreement with the retained plan at the end of a caller path suffices for the converse. A complete caller path admits some retained plan exactly when the {bpref "snapshot-placement-service"}[single exchange] can deliver the final plan. Authentic pages may still combine into an inadmissible plan.

Both roles can terminate on the projection of any such finite service path from ready, even an unfinished upload. Each Begin, Append, Finish or Read contributes one request and reply. Interrupting a longer transcript there leaves its suffix programs. Release guarantees no communication.
:::

## Where the native upload proof stops

The {bpref "native-placement-upload"}[upload client] checks the combined plan against the original snapshot. A matching position alone cannot establish which plan supplied a page.

:::theorem "placement-upload-caller-interruption" (parent := "placement-protocol") (uses := "placement-upload-client, placement-caller-session") (lean := "Hydra.Scheduler.Grpc.Upload.Read.Interrupted, Hydra.Scheduler.Grpc.Upload.Read.Stopped, Hydra.Scheduler.Grpc.Upload.Read.readPlan_interrupted, Hydra.Scheduler.Grpc.Upload.Client.AppendStopped, Hydra.Scheduler.Grpc.Upload.Client.ExchangeStopped, Hydra.Scheduler.Grpc.Upload.Client.Interruption, Hydra.Scheduler.Grpc.Upload.Client.run_interrupted, Hydra.Scheduler.Grpc.Upload.Client.planBefore_interrupted")
When `planBefore` returns a transport or status failure, there is a failed Begin, Append, Finish or Read in the caller trace. After a checked Begin, the client preserves the accepted prefix and attempts Release. A returned Release error leaves the original cause intact. The outer placement caller projects the request followed by its cut or rejection.
:::

:::theorem "placement-upload-local-size-refusal" (parent := "placement-protocol") (uses := "placement-upload-caller-interruption, projected-upload-session, placement-upload-control-budget") (lean := "Hydra.Scheduler.Grpc.Unary.unaryPayloadBefore_invalidRequest, Hydra.Scheduler.Grpc.Upload.Client.run_callError, Hydra.Protocol.Placement.Upload.Session.appends, Hydra.Protocol.Placement.Upload.Session.append_trace, Hydra.Scheduler.Grpc.Upload.Client.planBefore_invalidRequest")
For `planBefore` with valid input, a local size refusal can arise from the Finish preflight, an oversized encoded unary request, or packing after a checked Begin. Packing refusal preserves the exact acknowledged Append prefix and the caller session is still sending. The next row exceeds the packing calculation at its current offset. The caller attempts Release for the same handle.

Before the preflight checks, a 36-byte limit on an empty upload allowed Begin and blocked Finish and Release locally. The server retained the upload. Cleanup attempts give no deletion evidence.
:::

:::theorem "placement-release-ownership" (parent := "placement-protocol") (uses := "placement-upload-cleanup, placement-upload-allocation") (lean := "Hydra.Scheduler.Grpc.Upload.Server.Removed.release_reserved, Hydra.Scheduler.Grpc.Upload.Server.release_unallocated, Hydra.Scheduler.Grpc.Upload.Server.release_current, Hydra.Scheduler.Grpc.Upload.Server.Removed.release_reallocated")
Identify the listener for each Release and supply its serialized table history. Send one request within the byte limit that decodes to the original handle. On a replacement listener with no successful allocation of that handle since registration, Release commits the idle sweep and returns an empty body with `NOT_FOUND`. The same status follows a successful {bpref "placement-upload-cleanup"}[removal] without reallocation on the original listener.

Release carries only the handle. Within one registration, match each successful allocation to a distinct event in the {bpref "placement-upload-allocation"}[reservation history]. Even if a new upload has the same header, a delayed Release for the removed entry cannot target it. The ordinary idle sweep can still expire it. A different registration has a separate history. If it holds the same handle in a receiving or finished entry after the sweep, Release can erase that entry.

The loopback test in `lean-tests/compute/PlacementUpload.lean` releases a completed upload and opens the same snapshot again. A delayed Release, Read and Finish for the old handle fail. The new upload accepts its first page. The test also checks a refused allocation, repeated suffix bytes and exhaustion. A separate table test bypasses issuance and reuses an erased handle. The delayed Release then erases the replacement and repeats its predecessor’s acknowledgement.
:::

:::theorem "grpc-placement-session-refinement" (parent := "placement-protocol") (uses := "paired-unary-placement, paired-placement-refusal, native-placement-routes, native-plan-callback, placement-call-origin, placement-owned-reply, placement-channel-reply, placement-upload-begin, placement-upload-edit-receipts, placement-upload-finish-fields, placement-upload-finish-receipt, placement-upload-receiving-refusal, placement-upload-reconnect, placement-upload-finish-retry, placement-upload-association, placement-upload-page-origins, placement-upload-first-fit, placement-upload-cleanup, placement-upload-release-attempt, placement-release-ownership, placement-upload-read-receipt, placement-upload-read-budget, unary-reused-connection, snapshot-placement-service, unary-placement-client, placement-upload-handler, placement-upload-recovery, placement-upload-table, placement-upload-input, placement-upload-caller-interruption, placement-upload-encoded-pages") (tags := "open-obligation")
*Open obligation.* Supply independent {bpref "placement-call-origin"}[listener and connection evidence] for each unary call to its {bpref "native-placement-routes"}[registered handler] and establish {bpref "paired-unary-placement"}[codec fidelity]. For Plan, match the incoming stream and the {bpref "native-plan-callback"}[server callback] to the caller’s actual exchange. Verify the {bpref "placement-upload-encoded-pages"}[reply budget comparison] for independently configured peers or supply a tighter bound for the actual batches. Beyond {bpref "placement-owned-reply"}[unary framing], account for malformed application messages and server exceptions. The {bpref "placement-upload-cleanup"}[native upload caller] catches transport exceptions. Its Release attempt supplies no receipt.

* The {bpref "placement-upload-page-origins"}[whole input trace] associates Begin and every ordered Append with the registration that served the delivered Finish. Establish the actual connection attribution, delivered receipts and mutex order used by that trace. The {bpref "placement-upload-receiving-refusal"}[receiving refusals] require the live entry at that visit. Check both layers of header and page decoding. A valid handle can identify another session with the same snapshot ID and count.

* Supply the {bpref "placement-upload-reconnect"}[matched history] across connections. The {bpref "placement-upload-finish-retry"}[optional Finish retry] fixes the configured route. Establish which listener handled each delivered attempt. Establish the same table and generation, actual mutex order, call identities and codec fidelity for the original or retried Finish and every accepted Read. Equal bytes alone do not identify a call. The {bpref "placement-upload-first-fit"}[first-fit result] depends on this evidence even when the returned plan passes the caller’s checks.

* Without that history, {bpref "placement-upload-recovery"}[recovery] still needs independent evidence for a zero count. A false zero hides nonempty advice. Copies may arrive after Release. To establish {bpref "placement-upload-cleanup"}[removal], pair the cleanup attempt with a successful handler on the same generation. For a {bpref "placement-release-ownership"}[delayed Release], establish the selected registration, reservation order and correspondence to committed allocations.

* The {bpref "remote-queue-placement"}[queue caller] bounds owned connections by the invocation deadline. Serialize calls on each {bpref "unary-reused-connection"}[reused connection]. For each {bpref "placement-channel-reply"}[checked stream allocation and decoded reply], establish the connection history and match the stream to the listener’s handler visit before attributing the reply. Distinguish local size refusals from service replies and attribute any caller retries separately.

The {bpref "reserved-grant-planner-session"}[grant exchange] separately checks eligibility, assignment and capacity.
:::

# Planner reservation and grant
%%%
tag := "reservation-grant-protocol"
%%%

:::group "reservation-grant-protocol"
Reservation and grant session
:::

:::definition "reserved-grant-planner-session" (parent := "reservation-grant-protocol") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.Protocol.ReservationGrant.Phase, Hydra.Protocol.ReservationGrant.Message, Hydra.Protocol.ReservationGrant.planner")
A proposal fixes generation, operation, expected assignment, claimant and placement. Reservation refusal leaves the comparison unrecorded. A cut leaves its effect uncertain. Both permit an exact retry. An observed grant result ends the session.

Settling the caller’s proposal journal requires the recorded comparison receipt. Releasing capacity separately requires evidence that use ended. Conflict and claimant mismatch signal recovery errors.
:::

{session_fsm Hydra.Protocol.ReservationGrant.Phase Hydra.Protocol.ReservationGrant.Message "Planner reservation and grant phases generated from the Lean message constructors"}

:::theorem "reserved-grant-planner-trace" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session") (lean := "Hydra.Protocol.ReservationGrant.trace_preserves_proposal, Hydra.Protocol.ReservationGrant.trace_events_keep_proposal, Hydra.Protocol.ReservationGrant.answered_observed")
Every phase and event retains the proposal. Reaching answered from ready establishes the supplied observation relation for that proposal and result.
:::

:::theorem "reserved-grant-cut-replay" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, atomic-reservation-and-grant") (lean := "Hydra.Protocol.ReservationGrant.observes, Hydra.Protocol.ReservationGrant.replay_after_cut")
If the authority retains the comparison across a cut, an exact retry returns the recorded receipt without changing authority state. The trace distinguishes initial call, uncertainty, retry and answer.
:::

:::theorem "reserved-grant-exchange" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, mech-syntax") (lean := "Hydra.Protocol.ReservationGrant.exchange, Hydra.Protocol.ReservationGrant.endpoints, Hydra.Protocol.ReservationGrant.exchange_trace, Hydra.Protocol.ReservationGrant.endpointLts")
For any valid reply the projected CSLib endpoints admit a terminating synchronous call. The received proposal constrains the answer retained by the planner.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.reservationGrant "The controller acts as planner. It sends one proposal and receives the grant authority’s result for that proposal. The local session above shows uncertainty and exact retry."}

:::theorem "reserved-grant-runtime-trace" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, unit-reserved-completion-store") (lean := "Hydra.Controller.ReservationGrantTrace.Run, Hydra.Controller.ReservationGrantTrace.run, Hydra.Controller.ReservationGrantTrace.Run.retry, Hydra.Controller.ReservationGrantTrace.Run.retries, Hydra.Controller.ReservationGrantTrace.Run.result, Hydra.Controller.ReservationGrantTrace.Run.events, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
A proposal-indexed `Run` records the latest result or I/O error. Its ordered retry history distinguishes reservation refusals from uncertain calls and preserves each earlier I/O error. Retry after refusal or error reuses its proposal and authority handle. The local trace requires an observation witness per reply. Cuts need none and leave commitment time unknown.
:::

A {bpref "prepared-grant-recovery"}[pending proposal] permits receipt lookup and local settlement. One saved run permits repeated retries. Adapters must relate concurrent replies and promotions to one advancing history. Process recovery requires the proposal and authority scope specified by the {bpref "grant-proposal-journal-interface"}[journal contract].

# Completion and worker sessions

:::definition "completion-exchange" (parent := "protocols") (uses := "mech-syntax, sequential-completion-history") (lean := "Hydra.Protocol.CompletionRecovery.exchange, Hydra.Protocol.CompletionRecovery.endpoints")
The caller reads one generation directly or after an advisory wake-up. Projection gives local programs for caller, authority and optional notifier.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionOnDemand "Completion read initiated by the caller"}

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionAfterWake "Completion read after an advisory wake-up"}

:::theorem "completion-read-trace" (parent := "protocols") (uses := "completion-exchange") (lean := "Hydra.Protocol.CompletionRecovery.readTrace, Hydra.Protocol.CompletionRecovery.committedReadTracesAgree, Hydra.Protocol.CompletionRecovery.endpointLts")
Both projected networks admit complete synchronous traces returning the history’s answer for the submitted generation. A later history preserving decisions admits an independent read of the same committed result, irrespective of wake-ups.
:::

Commands, asynchronous calls and polls can implement these reads given the same history guarantees. Wake-ups affect timing. Missed wake-ups require eventual reconciliation and a responsive authority.

:::definition "completion-waiter" (parent := "protocols") (uses := "persistence-contract, notification-contract") (lean := "Hydra.Protocol.CompletionRecovery.Exposed, Hydra.Protocol.CompletionRecovery.Waiter, Hydra.Protocol.CompletionRecovery.Waiter.Received, Hydra.Protocol.CompletionRecovery.Waiter.Correlated, Hydra.Protocol.CompletionRecovery.Waiter.Reconciles, Hydra.Protocol.CompletionRecovery.Waiter.Responsive")
A commit receipt, agreeing replay receipt or terminal read exposes a decision. The waiter tracks one generation.

* Coverage requires a finite history containing the exposure, read and reply for each answered read begun strictly after exposure.
* Timers and hints can trigger reads. Responsiveness requires a definitive reply in finite time for each read submitted while connected. It leaves the value unspecified.
:::

:::theorem "recover-committed-completion" (parent := "protocols") (uses := "completion-waiter, completion-read-trace, persistent-terminal-visibility, completion-preserves-decisions") (lean := "Hydra.Protocol.CompletionRecovery.recovered_read, Hydra.Protocol.CompletionRecovery.recovered_conflict, Hydra.Protocol.CompletionRecovery.retained_retry, Hydra.Protocol.CompletionRecovery.Waiter.eventual, Hydra.Protocol.CompletionRecovery.overlapping_poll, Hydra.Protocol.CompletionRecovery.no_timer")
*Safety.* In a covered linearizable history, each answered authoritative read of that generation begun strictly after exposure returns the decision. At its position in a legal order, both projected networks admit that answer. A later conflicting retry preserves history wherever it occurs in a legal order, even after reply loss. If answered it returns conflict.

*Progress.* After exposure, start a read at each position with a timer opportunity or any hints until a post-exposure read returns a terminal answer. Arbitrarily late timer opportunities, eventual continuous connectivity and responsiveness imply eventual receipt of the decision, even with zero or duplicate hints. The value argument uses only terminal visibility and read correlation.
:::

:::proof "recover-committed-completion" (uses := "persistent-terminal-visibility, completion-read-trace, completion-preserves-decisions")
Response precedence puts the exposure before the later call. Preserve the decision up to that position and apply the sequential read or conflict law. Pick a timer opportunity after exposure and connectivity. Either a qualifying reply already arrived or the waiter submits a read and receives an answer. Terminal visibility fixes its value in both cases. An overlapping read may still return pending after a commit. A waiter relying solely on a missed wake-up can wait forever even with continuous connectivity and a responsive service. The model assumes the polling and service conditions and does not verify a running listener.
:::

## Which assignment can report completion?

:::definition "worker-completion-session" (parent := "protocols") (lean := "Hydra.Protocol.CompletionSession.Phase, Hydra.Protocol.CompletionSession.Message, Hydra.Protocol.CompletionSession.Path")
A local session issues one identity and accepts its matching terminal report. Messages index both phases. Identity can include generation and assignment. The enclosing protocol handles queries and exact retries.
:::

{session_fsm Hydra.Protocol.CompletionSession.Phase Hydra.Protocol.CompletionSession.Message "Worker completion session generated from the Lean phase and message constructors"}

Message indices constrain the {bpref "worker-completion-paths"}[assignment paths].

:::theorem "worker-completion-paths" (parent := "protocols") (uses := "worker-completion-session") (lean := "Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Protocol.CompletionSession.completion_keeps_identity, Hydra.Protocol.CompletionSession.completion_path, Hydra.Protocol.CompletionSession.completion_path_middle, Hydra.Protocol.CompletionSession.terminal_has_no_path")
Completion requires issuing the reported identity. The two-step path exists, every intermediate phase retains that identity and the completed phase has no outgoing transition. Worker authentication and durable assignment ownership remain external.
:::

:::theorem "worker-report-replay" (parent := "protocols") (uses := "worker-guarded-completion, worker-completion-paths, guarded-completion-preserves-decisions, current-dispatch-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Report, Hydra.Agent.ExecutionAuthority.Worker.Report.identity, Hydra.Agent.ExecutionAuthority.Worker.Report.pending_dispatch, Hydra.Agent.ExecutionAuthority.Worker.Report.superseded, Hydra.Agent.ExecutionAuthority.Worker.Report.retry, Hydra.Agent.ExecutionAuthority.Worker.Report.session, Hydra.Agent.ExecutionAuthority.Worker.Report.other_work")
Interpret each installed guard call in one legal history of recoverable grants and decisions. For ordinary proposals returning guard receipts, a higher assignment makes earlier assignments stale.

After commitment, later proposals for the generation preserve grant and decision state.

* The guard returns `alreadyCommitted` exactly when the report is legal for the original pending dispatch and agrees on generation, claimant, assignment and outcome.
* Changing only the outcome gives conflict.
* Changing claimant or assignment gives stale.

The decision stays readable. No pending dispatch or session transition remains.

Distinct operations and descriptors may share guard identity. Check the full handle separately. Authentication and the effects of lost replies remain external.
:::

:::theorem "evidenced-worker-session" (parent := "protocols") (uses := "worker-report-replay, evidenced-completion-store, grant-receipt-replay") (lean := "Hydra.Agent.ExecutionAuthority.CompletionHistory.completed, Hydra.Agent.ExecutionAuthority.CompletionHistory.confirmed, Hydra.Agent.ExecutionAuthority.CompletionHistory.Explains, Hydra.Agent.ExecutionAuthority.CompletionHistory.worker_session, Hydra.Agent.ExecutionAuthority.CompletionHistory.different_history")
Assume one history explains the observed dispatch, the worker’s guarded success proposal and a later read, in that order. A commit or agreeing guard replay fixes the full dispatch in the terminal session, including operation and descriptor. The read returns the exact evidence bytes. An identical retry confirms without changing the model.

Two histories can reuse generation, claimant and assignment for different work. The guard can then succeed for the wrong dispatch even when the bytes agree. The adapter must justify the common history and the evidence policy.
:::

:::theorem "evidenced-session-handoff" (parent := "protocols") (uses := "evidenced-worker-session, authority-handoff-history") (lean := "Hydra.Agent.ExecutionAuthority.CompletionHistory.served_after_handoff, Hydra.Agent.ExecutionAuthority.CompletionHistory.uncovered_resolution")
Protect the pending dispatch. An admitted writer, possibly a successor, appends an entry whose projected state matches a guarded success that commits or confirms the same bytes. Require a protected cut covering that entry. Interpret each entry through the later authorized snapshot by zero or more legal decision steps.

The later snapshot recovers the exact dispatch and evidence. Retrying the guard there confirms without changing the decision state. Epochs cannot decrease. After an advance the earlier epoch lacks admission at the later cut. These observations require the adapter to justify the projections and admission checks. They imply neither current availability nor physical retention.

An admitted writer can commit locally while draining. If closure protects only the earlier pending checkpoint, a successor can still serve pending while refusing the old epoch.
:::

:::theorem "recovered-evidenced-session" (parent := "protocols") (uses := "evidenced-worker-session, recovered-worker-report") (lean := "Hydra.Agent.ExecutionAuthority.CompletionHistory.recovered_session, Hydra.Agent.ExecutionAuthority.CompletionHistory.same_receipt_after_takeover")
Suppose the grant lookup reflects a reachable cut. Place the worker’s installed guard and a later read after that lookup in the same evidenced history. If the worker proposes success on the recovered handle and the guard commits or confirms it, the terminal session retains that handle and the read returns those bytes. Both grant and decision replay unchanged. This covers recovery after a hidden commit with no pending dispatch.

A successor can commit identical bytes while the original grant receipt remains visible. The original guard retry then returns `stale`. An agreeing retry establishes neither the identity of the first writer nor the validity of its evidence.
:::

:::theorem "named-worker-completion-exchange" (parent := "protocols") (uses := "completion-read-trace, worker-completion-paths, worker-report-replay, evidenced-worker-session, recovered-evidenced-session, worker-report-authority-cut") (lean := "Hydra.Agent.ExecutionAuthority.CompletionExchange.paired, Hydra.Agent.ExecutionAuthority.CompletionExchange.committed, Hydra.Agent.ExecutionAuthority.CompletionExchange.no_new_decision, Hydra.Agent.ExecutionAuthority.CompletionExchange.hidden_commit, Hydra.Agent.ExecutionAuthority.CompletionExchange.recover_after_cut, Hydra.Agent.ExecutionAuthority.CompletionExchange.Timeline, Hydra.Agent.ExecutionAuthority.CompletionExchange.ReadsFrom, Hydra.Agent.ExecutionAuthority.CompletionExchange.eventual_response, Hydra.Agent.ExecutionAuthority.CompletionExchange.ResponsiveVisit, Hydra.Agent.ExecutionAuthority.CompletionExchange.eventual_dispatch, Hydra.Agent.ExecutionAuthority.CompletionExchange.eventual_grant, Hydra.Agent.ExecutionAuthority.CompletionExchange.stale_before_and_after")
For ordinary worker outcomes, follow the original grant lookup and installed guard through one protected grant and decision history from empty. Assume authenticated pairing of each returned proposal with its named server invocation. Place each actual ledger effect, including its receipt and successor state, in that history. The server must observe its configured history and scope and a claimed or retired claimed entry for the full dispatch.

The first commit requires that exact pending dispatch. A newer assignment makes the old report stale. Otherwise a terminal assignment confirms agreement or returns conflict. These retries preserve the ledger and the original grant remains recoverable. Even when a commit response is lost, a covered continuation retains the terminal answer and returns it on an authoritative read, with or without a wake. After takeover, recovery can return the original handle alongside a successor’s decision.

Progress has three separate conditions.

* Recurring lookups in the same advancing history recover a protected grant receipt under eventual connectivity and responsive service.
* For a continuously pending and held assignment, retry current dispatch through a live controller. Assume the held-filtered lookup reflects the authority and the controller completes a typed advance on a returned grant. The client sends Bind for that exact handle and receives a binding reply, which may refuse attachment.
* A reader polls on timers or hints until a post-cut terminal reply arrives. With fair timers, eventual connectivity and responsive reads, the reader obtains the terminal answer despite missed or repeated hints. Each definitive reply must reflect a point within that poll’s interval in one advancing history.
:::

:::proof "named-worker-completion-exchange" (uses := "recover-committed-completion, reconciliation-winner, recovered-worker-report, named-authority-exchange, completion-waiter")
Invert the worker’s completion call and the projected named exchange. Recover the original issue from the receipt, then compare the assignment at the guard. Place a hidden commit at the server effect even without a client receipt. Extend that cut to the lookup and read and project the read to both endpoints. For progress, choose a retry after connectivity returns. A fresh timer poll suffices unless a post-cut reply has arrived already.

The same stale reply occurs while the replacement is pending and after it fails. An old receipt identifies neither the winner nor a live hold. Adapters must justify authentication, routing, the protected order of effects and coverage through writer changes. Bind supplies no evidence of launch, quiescence or release.
:::

:::theorem "failed-worker-proposal" (parent := "protocols") (uses := "worker-completion-paths") (lean := "Hydra.Agent.ExecutionAuthority.Worker.complete_attempt, Hydra.Agent.ExecutionAuthority.Worker.ordinary_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.managed_uses_execution, Hydra.Agent.ExecutionAuthority.Worker.managed_uses_execution_at, Hydra.Agent.NamedAuthority.openWorker_uses_execution, Hydra.Agent.ExecutionAuthority.CompletionExchange.failed_proposal")
A worker proposal carrying an error still identifies a local reply, its classification and the failed guard call. Ordinary and managed ledger openings keep the supplied guard. A managed opening with a guard per dispatch keeps that choice for each handle. With the named guard installed, the worker called Resolve on the exact route, handle and decision. Either the call returned the same error or the worker rejected a reply with the wrong constructor. Neither case admits a delivered answer in the client session.
:::

:::proof "failed-worker-proposal" (uses := "named-authority-exchange")
Invert observation, classification and the conversion of the guard result into a proposal. Substitute the installed guard and inspect both exits of the named call. Delivery requires a normal return with an accepted reply constructor.

The direct SQLite fixture cuts one call before submission and drops a replacement’s committed reply on a second connection. Both workers report an error. For the same proposed success the original retry is stale and the replacement confirms. Changing the decision conflicts. Each connection recovers the other grant, while changing just the replacement descriptor conflicts. The fixture also substitutes a verification reply for a resolution.

Attributing a hidden commit still needs the server effect in {bpref "named-worker-completion-exchange"}[one protected history]. The managed server checks its own journal. The direct server proof does not establish that check.
:::

:::theorem "worker-guarded-reply-session" (parent := "protocols") (uses := "worker-control-start-retry, worker-native-completion, evidenced-worker-session, worker-completion-paths, unary-reply-observation") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.GuardAnswer, Hydra.Controller.WorkerDispatch.Client.Completion.GuardAnswer.unique, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.guarded_session")
Pair a scoped Complete reply with the installed worker listener in exact or named mode. Suppose its initial read returns pending and the caller receives a commit or confirmation. Identify the guard installed for this dispatch. Place the dispatch lookup, that guard call and a later authoritative read in one protected history.

The listener captured a native receipt for the submitted evidence. Both endpoints finish one exchange with the guard’s exact result. The terminal session retains the full dispatch and the later read returns the receipt bytes. Resolving those bytes again confirms without changing the model. A concurrent commit can explain confirmation after a pending read.
:::

:::proof "worker-guarded-reply-session"
Invert the paired call and exclude historical replay using the pending read. The worker’s capture supplies the guard arguments. Interpret the installed call between lookup and read, then project the winning dispatch and the checked exchange.

The same call cannot explain a different result or assignment. The wire fixture rejects a crossed assignment but accepts a fabricated replay code with the original echo. Authentication, invocation pairing and the protected order of effects remain adapter obligations.
:::

:::theorem "worker-completion-dispatch" (parent := "protocols") (uses := "grpc-method-lookup, unary-request-cardinality, worker-native-completion") (lean := "Hydra.Transport.Grpc.Routes.requestPath, Hydra.Transport.Grpc.Routes.callback, Hydra.Controller.WorkerDispatch.Client.Completion.Listener.Mounted, Hydra.Controller.WorkerDispatch.Client.Completion.Listener.direct, Hydra.Controller.WorkerDispatch.Client.Completion.Listener.warm, Hydra.Controller.WorkerDispatch.Client.Completion.Listener.Mounted.callback")
At client half-close, take a successful buffered HTTP/2 callback on the final Control path with no prior response headers and the exact OK trailers. The direct evidenced table retains exact Control with or without footprint probes. The managed warm table retains named Control after adding an instance-aware route check and admission readback.

The dispatcher decodes exactly one message, runs the registered Control interpreter’s wrapper and encodes its response in that order. Identify the successful underlying client call for this invocation. Matching the decoded request and returned payload gives the pairing used for a masked commit or a delivered retry. The transport must still establish that association and preserve both payloads.
:::

:::proof "worker-completion-dispatch"
Follow the last path header through the pinned dispatcher. Invert the actual decode, handler and encode actions. A successful singleton handler excludes an empty or multiple-message batch. The observed client return fixes the result at those caller boundaries.

The SQLite fixture mounts the managed method table with an inert admission port. A loopback peer duplicates the complete message at half-close. The dispatcher returns invalid argument without entering the route check. The decision stays pending and the original dispatch remains runnable. A single message reaches the guard once, and a cold worker confirms the masked commit. A separate route challenge for a different worker instance fails before reading the route. The configured instance succeeds with one read.
:::

:::theorem "worker-recovered-commit-retry" (parent := "protocols") (uses := "worker-completion-dispatch, worker-guarded-reply-session, recovered-evidenced-session") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.Paired.recovered_retry, Hydra.Controller.WorkerDispatch.Client.Completion.classify_retry, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.masked_commit, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.interrupted_retry")
Recover a grant by its original proposal. Suppose the scoped listener emits a checked commit for this dispatch, even if the caller loses the reply. Pair a later, delivered Complete for the same generation with a listener under the same reservation pin and activation. Place the lookup, installed guard and later read in order in one reachable history.

The terminal session retains the recovered dispatch and the guard’s exact bytes. A replacement that reads the grant receipt at that cut recovers the same grant. The retry ends at the terminal read even if the cache or descriptor policy changes. If the original encoding reads back, a different dispatch receives unknown. A recognized receipt confirms matching evidence and conflicts with changed evidence. An unrecognized receipt yields unknown.

For a cut after the underlying call returns, pair that successful invocation with the original listener. Require the recorder to retain that response and a separate client check to recognize its commit. Throwing after recording produces the same unobserved error as throwing before submission. Given a delivered retry of the identical handle and evidence under the same scope, the caller trace contains the first call, a cut, a retry and just the retry’s answer. The monitor’s commit stays outside this trace.
:::

:::proof "worker-recovered-commit-retry"
Invert the original callback. A historical read cannot emit a fresh commit. Follow the captured receipt into the installed guard, preserve the grant record through resolution and classify the paired exchange at the later read. Two successful decodings must agree on the entire handle and result.

The named SQLite fixture first interrupts before submission and checks that the dispatch remains pending. It then records the HTTP/2 response, raises the same error and checks the recorded commit. Reopening the ledger recovers the grant with no runnable dispatch. A cold worker confirms, conflicts on a changed echo and refuses to recognize another demand. In the negative control an independent ledger has the same handle and activation. Its cold worker returns unknown. Substituting the completed ledger’s reader yields confirmation while the independent grant stays pending. The adapter must authenticate both invocations, preserve the order of attempts and bind the reader to the protected history.
:::

:::theorem "postgres-unanswered-completion" (parent := "protocols") (uses := "postgres-managed-supervisor-effects, evidenced-worker-session") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.InstalledGuard, Hydra.Controller.WarmPool.Postgres.Managed.Interrupted, Hydra.Controller.WarmPool.Postgres.Managed.BeforeResolve, Hydra.Controller.WarmPool.Postgres.Managed.Effects.freshDispatch, Hydra.Controller.WarmPool.Postgres.Managed.Effects.unanswered, Hydra.Controller.WarmPool.Postgres.Managed.CommittedCut, Hydra.Controller.WarmPool.Postgres.Managed.Effects.committed_unanswered, Hydra.Controller.WarmPool.Postgres.Managed.recovered_at_cut")
A fresh Start through the {bpref "postgres-managed-supervisor-effects"}[managed PostgreSQL supervisor] reads the exact dispatch before preflight. If Complete later proposes success for that handle but returns a guard error, either the permission read failed or found nothing, or the store resolution returned that error immediately after reading a permission.

In the resolution case, assume the writer places the observed dispatch, this unanswered resolution and the replacement supervisor’s read in order in one protected history, and establishes that this resolution committed. The replacement reads the exact success bytes. The terminal session carries the full original dispatch. At this cut an identical resolution replays and any different success conflicts, both without mutation. A replacement reading the retained grant receipt for the original request at this cut recovers that grant, including its operation and descriptor.
:::

:::proof "postgres-unanswered-completion"
Follow the classifier’s final state into the installed guard. A permission read alone cannot establish a commit. Apply the {bpref "evidenced-worker-session"}[ordered history result] to the actual store call and invert the terminal projection to identify the retained request.

The `managed-interrupted` case of `WarmLedgerPostgres.lean` raises the same error before submitting the resolution and after PostgreSQL returns `committed`. Independent readers recover the grant at both points, reject a changed descriptor and observe pending then terminal. Only the first dispatch is still runnable. The charge and original instance persist. Appending one byte to the success reference conflicts and exact retry confirms. A replacement actor reads the original bytes and settles the joined occurrence. This fixture supplies the action and drops a transaction result inside the adapter. Wire pairing, process loss and writer promotion remain separate obligations.
:::

:::theorem "worker-unavailable-completion" (parent := "protocols") (uses := "worker-completion-dispatch, worker-recovered-commit-retry") (lean := "Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.peer, Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.before, Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.after, Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.unobserved, Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable.recovered")
An HTTP/2 peer can return the same gRPC `UNAVAILABLE` status before dispatch and after recording a successful Control callback. For the later case, identify the mounted handler and final path. Require OK trailers on the original response and match the decoded request and encoded commit at that callback. The worker’s emission then survives as evidence even though the peer returns only the failure.

For a Complete request that round trips, the actual returned unavailable status gives the client an unobserved outcome. It cannot be paired with that successful worker invocation. Under the {bpref "worker-recovered-commit-retry"}[protected lookup, guard and read order], a replacement reading the same grant receipt recovers the same grant. A separately paired and delivered retry of the same handle and evidence supplies the caller trace’s only answer.
:::

:::proof "worker-unavailable-completion"
Invert the peer and the installed half-close dispatcher. Pairing the returned failure with the intercepted callback would equate two different status codes. Apply recovery to the worker’s emission independently of the outer response and project the retry after the caller’s interruption.

The `NamedNativeResult.lean` loopback fixture uses a fresh connection for each interruption. Both calls return the same unavailable status and diagnostic with no payload. An independent SQLite reader sees a pending runnable grant before forwarding. After forwarding, a separate monitor checks the retained commit, and reopening the ledger recovers the grant and the exact Nix artifact without a runnable dispatch. A cold worker confirms the original evidence and conflicts on changed evidence.
:::

:::theorem "completion-session-refinement" (parent := "protocols") (uses := "postgres-unanswered-completion, worker-unavailable-completion, worker-recovered-commit-retry, failed-worker-proposal, named-worker-completion-exchange, completion-read-trace, worker-completion-paths, worker-report-replay, evidenced-worker-session, recovered-evidenced-session, guarded-outcome-refinement, assignment-grant-recovery, worker-report-authority-cut, recover-committed-completion, reconciliation-winner") (tags := "open-obligation")
*Open obligation.* Establish authenticated pairing and one protected grant and result history for the deployed completion routes. Show that each replacement preserves the grant lookup, installed guard and read order, including unanswered effects and competing proposals. Establish dispatch readiness and response progress under the actual retry and service guarantees.
:::

# Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Command, Hydra.Protocol.WorkerControl.Evidence, Hydra.Protocol.WorkerControl.Step, Hydra.Protocol.WorkerControl.Trace, Hydra.Protocol.WorkerControl.trace_iff_mtr, Hydra.Protocol.WorkerControl.session")
The interpreter fixes one dispatch outside the phase and command indices. For one cache and confirmation premise, local traces coincide with CSLib multi-step transitions on the same commands and phase endpoints.

Observation and completion proposals preserve phase. Even conflicting proposals after settlement form a legal trace. The completion authority decides acceptance. Start from pending can remain pending or become active. Execution and delivery evidence distinguish those cases.
:::

{worker_control_fsm "Phase-changing commands of the typed worker execution session"}

The diagram covers every phase-changing `WorkerControl.Step`. Exact rebind, active Start replay and failed launch checks can leave phase unchanged. Each `[verified]` transition requires positive whole-attempt quiescence evidence.

From pending, Revoke can fence unused permission. A rival supervisor may already have claimed it while the cache still reports pending. Revoke can then leave it pending. Independent confirmation can establish quiescence.

:::definition "worker-pending-start" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.pendingStart")
Refusal can precede any claim or follow a competing claim. Positive Start includes launch authorization. Neither a cut nor unavailability locates the stopping point.
:::

:::theorem "worker-rebind-retry" (parent := "worker-control-protocol") (uses := "worker-pending-start, worker-start-replay") (lean := "Hydra.Protocol.WorkerControl.bind_iff, Hydra.Protocol.WorkerControl.rebind_stutters, Hydra.Protocol.WorkerControl.pending_start_iff, Hydra.Protocol.WorkerControl.refusal_preserves_permission, Hydra.Protocol.WorkerControl.advance_outcomes, Hydra.Protocol.WorkerControl.retry_and_defer")
Exact live rebind preserves phase, charge and the modeled `Phase.start` result. A recovered worker may lack the action. Preflight refusal leaves it pending and charged. A later sweep can recover, launch once and observe active work. Managed retirement may await a separate boundary observation.
:::

The same commands (Bind, Observe, Start, Observe) admit two endpoints if their observations are omitted.

* Pending — retry may exercise unused permission.
* Active — retry may recover only the existing execution.

The native SQLite fixture checks an unclaimed permission and hold after refusal, loses the retry reply, then checks one claimed launch, a conflicting claimant and disabled Start after settlement.

:::theorem "worker-trace-no-rearm" (parent := "worker-control-protocol") (uses := "worker-rebind-retry, worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Trace.effects, Hydra.Protocol.WorkerControl.no_second_start, Hydra.Protocol.WorkerControl.retired_stays_disabled")
Every finite local trace has an execution-model path with the same endpoints. This is reachability only. A witness can insert Start before confirmation for a claim consumed elsewhere. Active execution excludes another fresh start. Recorded retirement disables Start across rebind and settlement. Deferred revocation needs evidence of retirement.
:::

All commands must concern one execution. A stale pending cache cannot certify unused permission. A managed worker’s joined failure belongs to logical completion and causes no phase transition here.

:::theorem "worker-control-verified-settlement" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.verified_settlement_trace")
Positive whole-attempt quiescence permits a trace from held dispatch through Bind, Start, exact replay, observation, completion proposal and revocation to settlement. Confirmation precedes release.
:::

:::theorem "worker-control-live-without-quiescence" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.live_without_quiescence")
From active or stopping, every finite typed trace without positive quiescence evidence remains potentially active and charged, including after logical completion, revocation or attempted settlement.
:::

## Which worker supplied the observation?

Two ledgers can issue the same dispatch handle. An earlier SQLite worker could revoke unused permission in A, cache quiescence, then follow a redirected database path to B. B’s route token passed. A’s cached answer released B’s hold while B’s action was blocked.

:::definition "worker-scoped-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Scoped.Origin, Hydra.Protocol.WorkerControl.Scoped.Route, Hydra.Protocol.WorkerControl.Scoped.Route.cache, Hydra.Protocol.WorkerControl.Scoped.Route.target, Hydra.Protocol.WorkerControl.Scoped.Delivery, Hydra.Protocol.WorkerControl.Scoped.Delivery.apply, Hydra.Protocol.WorkerControl.Scoped.State, Hydra.Protocol.WorkerControl.Scoped.session, Hydra.Protocol.WorkerControl.Scoped.Aligned")
An origin pairs ledger lineage with dispatch handle. Each interleaved step can update only its cache origin’s phase. Destination names the history using the observation or effect. A policy is aligned exactly when each accepted delivery has identical origin and destination. Multiple caches sharing an origin require a continuity argument.
:::

:::theorem "worker-scoped-trace" (parent := "worker-control-protocol") (uses := "worker-scoped-session, worker-control-live-without-quiescence") (lean := "Hydra.Protocol.WorkerControl.Scoped.Delivery.commandFor, Hydra.Protocol.WorkerControl.Scoped.project_trace, Hydra.Protocol.WorkerControl.Scoped.observed_at_target, Hydra.Protocol.WorkerControl.Scoped.live_protected, Hydra.Protocol.WorkerControl.Scoped.no_live_release")
Under alignment, filtering by destination yields a legal local trace reporting that origin’s actual model phases. An initially live origin without positive evidence remains live and charged. No settlement targeting it succeeds even with evidence elsewhere.
:::

:::theorem "worker-scope-substitution" (parent := "worker-control-protocol") (uses := "worker-scoped-trace") (lean := "Hydra.Protocol.WorkerControl.Scoped.substituted_release, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_no_false_release")
A route-only policy is aligned exactly when no state without positive attestations permits settlement from quiescent to settled directed at an active destination.

Any accepted mismatch suffices. Bind and Revoke at A reach quiescence. Bind and Start at B reach active. Settlement directed at B advances only A’s cache. B stays active. Actual charge deletion lies outside the phase model.
:::

:::theorem "worker-route-validation" (parent := "worker-control-protocol") (uses := "worker-scope-substitution") (lean := "Hydra.Protocol.WorkerControl.Scoped.Route.correlated, Hydra.Protocol.WorkerControl.Scoped.Route.permitted, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_stable, Hydra.Protocol.WorkerControl.Scoped.origin_exact, Hydra.Protocol.WorkerControl.Scoped.cache_substitution, Hydra.Protocol.WorkerControl.Scoped.effect_substitution")
The guard compares the pinned cache lineage with the ledger read for this call. A policy enforcing the guard is aligned exactly when every accepted command targets the observed lineage. With continuity, activation also ensures matching token and claimant. Before activation the guard requires an empty token and skips the claimant check.

Substitution before the read fails the cache comparison even if token and claimant match. Substitution afterwards can pass the guard and misdirect settlement.
:::

The {bpref "worker-ledger-continuity"}[interpreter] must preserve cache origin, effect destination, trusted responder and a single writable history per lineage across restart. Route tokens are optional within a lineage. Copying an identity to independent writers breaks continuity.

:::theorem "worker-route-check-exchange" (parent := "worker-control-protocol") (uses := "worker-route-response, unary-caller-projection") (lean := "Hydra.Agent.Grpc.RouteCheck.Answers, Hydra.Agent.Grpc.RouteCheck.accepted_unique, Hydra.Agent.Grpc.RouteCheck.projected_read, Hydra.Agent.Grpc.RouteCheck.matching_read, Hydra.Agent.Grpc.RouteCheck.stale_echo, Hydra.Agent.Grpc.RouteCheck.client_trace, Hydra.Agent.Grpc.RouteCheck.paired_iff, Hydra.Agent.Grpc.RouteCheck.changed_challenge")
A positive client result yields the drawn challenge, its exact unary exchange and a monotonic reading before the deadline. That caller trace pairs with the worker projection exactly when the worker pins the requested history and claimant, reads the exact active scope, and the encoded request fits the adapter’s limit. The same receipt cannot pass for a different encoded challenge.

Replay the identical request and receipt. The local check still passes when a worker with the same claimant and cache pin reads another history or always fails to read. Neither worker can supply the projected success.
:::

Each retry needs a fresh challenge that changes the request bytes. Codec fidelity, attribution to this invocation and timely delivery remain deployment obligations. The read grants no permission to launch and supplies no guarantee about the next call.

:::theorem "worker-instance-check-exchange" (parent := "worker-control-protocol") (uses := "worker-route-check-exchange") (lean := "Hydra.Agent.Grpc.RouteCheck.instanceRequest, Hydra.Agent.Grpc.RouteCheck.instanceCheck, Hydra.Agent.Grpc.RouteCheck.instanceCheck_bound, Hydra.Agent.Grpc.RouteCheck.handleInstance, Hydra.Agent.Grpc.RouteCheck.registerInstance, Hydra.Agent.Grpc.RouteCheck.clientInstance, Hydra.Agent.Grpc.RouteCheck.InstanceAnswers, Hydra.Agent.Grpc.RouteCheck.instance_trace, Hydra.Agent.Grpc.RouteCheck.instance_observed")
An instance-aware listener also accepts the ordinary {bpref "worker-route-check-exchange"}[route check]. For the extended form of `WorkerRoute.Check`, the caller includes the expected instance in the verification request. A positive result supplies the exact extended echo before the deadline and a canonical request whose ordinary part decodes to the requested route. An older listener cannot supply this success.

Pair the caller’s events with the successful service projection of the instance-aware handler. The handler’s bound instance equals the requested instance and its route authority read the requested history and active scope under the matching cache pin and claimant. The listener checks the complete encoding before removing the instance field. `WorkerRouteCheck.lean` exercises the 128-byte instance and maximum claimant together, then rejects a different instance before the authority read.

An untrusted peer could simply echo the challenge. Protect the channel, authenticate the listener and bind its identity to the actual provider instance for its lifetime. The observation concerns this call only.
:::

## Exchanging commands with one worker

:::theorem "worker-control-exchange" (parent := "worker-control-protocol") (uses := "mech-syntax, worker-scoped-session") (lean := "Hydra.Protocol.WorkerControl.Exchange.Value, Hydra.Protocol.WorkerControl.Exchange.exchange, Hydra.Protocol.WorkerControl.Exchange.project, Hydra.Protocol.WorkerControl.Exchange.endpoints, Hydra.Protocol.WorkerControl.Exchange.endpoint_projection, Hydra.Protocol.WorkerControl.Exchange.network, Hydra.Protocol.WorkerControl.Exchange.labels, Hydra.Protocol.WorkerControl.Exchange.reports, Hydra.Protocol.WorkerControl.Exchange.completed, Hydra.Protocol.WorkerControl.Exchange.initial, Hydra.Protocol.WorkerControl.Exchange.realizes, Hydra.Protocol.WorkerControl.Exchange.sound, Hydra.Protocol.WorkerControl.Exchange.last_observation")
Fix origin, initial phase, quiescence predicate and finite commands. Legal local traces admit terminating synchronous executions of the projected endpoints. Conversely, every such execution ending with both programs empty follows the local steps in order.

Each reply echoes origin and command and records both phases. The next step starts in the resulting phase. After a nonempty exchange both roles retain the last observation.
:::

:::theorem "worker-control-interruption" (parent := "worker-control-protocol") (uses := "worker-control-exchange, worker-pending-start") (lean := "Hydra.Protocol.WorkerControl.Exchange.wrong_origin, Hydra.Protocol.WorkerControl.Exchange.discontinuity, Hydra.Protocol.WorkerControl.Exchange.incomplete")
Different origins prevent completion of any nonempty exchange. Matching origins alone do not compose steps. Start can reach active from pending. Settlement can succeed from quiescent. Without positive evidence the pair cannot settle from pending.

Through the Start request and local step, identical labels permit pending or active at the worker. Until the reply the controller records pending in both cases.
:::

The {bpref "grpc-worker-control"}[native reply body] carries dispatch, operation, reservation scope and status. It omits internal lineage and the phase pair.

* Only `FOUND` on Observe, Revoke or ConfirmQuiescence reports a phase.
* Every `COMPLETE` result echoes proposal evidence, even on rejection.
* A preliminary gRPC refusal can arrive as a status alone. It carries no dispatch, operation or scope to match.

The {bpref "controller-worker-trace-refinement"}[correspondence obligation] connects statuses, cuts and retries to one history.

## From worker handlers to the local session

The core separates action return from quiescence. A direct Nix adapter may use successful return only if the action joins all delegated work.

:::theorem "worker-cache-traces" (parent := "worker-control-protocol") (uses := "worker-cache-start, worker-control-exchange") (lean := "Hydra.Agent.ExecutionAuthority.Caches.Action, Hydra.Agent.ExecutionAuthority.Caches.Event.Ran, Hydra.Agent.ExecutionAuthority.Caches.Event.step, Hydra.Agent.ExecutionAuthority.Caches.Continuous, Hydra.Agent.ExecutionAuthority.Caches.log, Hydra.Agent.ExecutionAuthority.Caches.projection, Hydra.Agent.ExecutionAuthority.Caches.Continuous.take, Hydra.Agent.ExecutionAuthority.Caches.Event.handoff, Hydra.Agent.ExecutionAuthority.Caches.unanswered")
For one journaled cache and dispatch origin, record successful Bind, Start on cache hit and Observe with a phase, including handlers whose replies were lost. Allow a restored initial phase. Each handler must start in its predecessor’s final phase.

The synchronous endpoints admit that sequence with the same phases. Ordering and delivery flags are external. Adjacent IO states need no linkage.

A fresh Start with a lost reply acquired the claim and handed off the action. If it comes first, no subsequent continuous prefix re-enables fresh Start. Interruptions inside handlers require a separate account of durable effects.
:::

:::theorem "worker-cache-uncertain-start" (parent := "worker-control-protocol") (uses := "worker-cache-traces, worker-cache-start") (lean := "Hydra.Agent.ExecutionAuthority.Caches.retry_projection, Hydra.Agent.ExecutionAuthority.Caches.unanswered_retries, Hydra.Agent.ExecutionAuthority.Caches.restored_retries, Hydra.Agent.ExecutionAuthority.Caches.uncertain_start")
Follow one continuous cache after a completed pending Start whose reply is unavailable to the caller. Allow only observations and exact cached rebinds until a later phase observation. Active identifies a completed handoff. Pending identifies local unavailability and leaves the shared claim open. With retained task presence at each locked retry, an active retry reports existing. A restored active entry without its original task may report unavailable.
:::

:::theorem "worker-shared-start" (parent := "worker-control-protocol") (uses := "worker-cache-traces") (lean := "Hydra.Agent.ExecutionAuthority.Caches.consumed, Hydra.Agent.ExecutionAuthority.Caches.Shared, Hydra.Agent.ExecutionAuthority.Caches.Shared.excludes, Hydra.Agent.ExecutionAuthority.Caches.Shared.unique_start, Hydra.Agent.ExecutionAuthority.Caches.Shared.stale_pending")
Across caches at one origin, require one journal history, distinct positions for distinct invocations and persistent consumption through retirement. Every completed `started` handoff must change unrecorded permission to claimed at its position.

At most one completed handler can report `started`, even with concurrent pending caches and lost replies. From any position showing consumption, including by an unanswered call, fresh Start is impossible. A completed Start still reading pending returns `unavailable`. The adapter must justify journal order and call positions. Cached phases need no global continuity.
:::

## Applying the session to a named realization

:::theorem "worker-dispatch-observation" (parent := "worker-control-protocol") (uses := "worker-control-port, read-only-grant-receipt") (lean := "Hydra.Controller.WorkerDispatch.Grant, Hydra.Controller.WorkerDispatch.Grant.handle, Hydra.Controller.WorkerDispatch.current_iff, Hydra.Controller.WorkerDispatch.recover_iff")
The {bpref "controller-worker-dispatch"}[controller] obtains a grant exactly under these conditions at matching Lean IO boundaries.

* Current lookup — the store returns a dispatch and the handle pairs it with the requested generation.

* Recovery — the store reports a recorded win for the original generation, operation and request. The handle combines its assignment with the original operation, claimant, descriptor and generation.
:::

:::theorem "worker-advance-projection" (parent := "worker-control-protocol") (uses := "worker-advance-observation, worker-cache-observation, worker-route-validation, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.Projected.NamedClient, Hydra.Controller.WorkerDispatch.Projected.named_client, Hydra.Controller.WorkerDispatch.Projected.observed_scope, Hydra.Controller.WorkerDispatch.Projected.Matched, Hydra.Controller.WorkerDispatch.Projected.advance_projection, Hydra.Controller.WorkerDispatch.Projected.overlapping_observations")
When `Client.advance` returns a snapshot through a named ledger and scoped transport, the check before the final Observe reads the expected history and submitted valid scope.

Relate each successful Observe returning this snapshot to a worker call at corresponding IO boundaries for the same handle and phase. Require the activated guard to admit that call for the intended history. Then pinned lineage, activation and allowed claimant match history, scope and grant claimant. The locked cache read pairs handle and phase. The endpoints admit one phase-preserving Observe there.

Every phase admits a singleton exchange. Yet active followed by pending at one origin is impossible in an aligned session, even with intervening commands. Individually valid replies from two caches may fail to compose.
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

A cut during {bpref "named-output-handover"}[retention handoff] can leave both roots. Root ownership and execution settlement are independent.

The open {bpref "controller-worker-trace-refinement"}[native correspondence] must tie durable claim, cache observations, result and any release to one dispatch and execution occurrence. Phase transitions alone cannot establish physical join.

## Calling the reservation authority

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedAuthority "One delivered direct worker call. A refusal also completes both roles."}

:::theorem "named-authority-exchange" (parent := "worker-control-protocol") (uses := "authority-call-exchange, authority-call-retry") (lean := "Hydra.Protocol.NamedAuthority.Request, Hydra.Agent.NamedAuthority.Command.accepts, Hydra.Protocol.NamedAuthority.network, Hydra.Protocol.NamedAuthority.Delivered, Hydra.Protocol.NamedAuthority.completed_trace, Hydra.Protocol.NamedAuthority.exchange_iff, Hydra.Protocol.NamedAuthority.error_cut, Hydra.Protocol.NamedAuthority.claim_iff")
Every terminating projection delivers the exact history, scope, claimant and command with a matching reply. From any initial service cell, delivery is possible exactly when the supplied typed call returns that reply at the specified IO boundaries and its constructor matches the command.

The journal returns a claim outcome exactly when that exchange delivers it for the same route and dispatch, including the configured instance for bound claims. Refusal answers the call. An IO error excludes a completed reply at that input. A waiting caller can observe a cut. The error cannot locate commitment or establish a physical disconnect.
:::

:::theorem "named-authority-served-claim" (parent := "worker-control-protocol") (uses := "named-authority-exchange") (lean := "Hydra.Protocol.NamedAuthority.served_claim")
An answered claim matches the capacity service route, direct journal scope and dispatch claimant. The service observed the expected history and scope. In the resulting IO state the direct journal returned the outcome for that dispatch through ordinary claim or `claimAt` with the submitted instance.
:::

:::theorem "named-authority-served-completion" (parent := "worker-control-protocol") (uses := "named-authority-exchange") (lean := "Hydra.Protocol.NamedAuthority.served_resolve")
A completion reply from `serve` requires matching route, scope and claimant, followed by a journal read for the full dispatch. That read must observe a live or retired claim. The ledger then receives the submitted decision for the same key, claimant and assignment.
:::

:::theorem "named-authority-served-release" (parent := "worker-control-protocol") (uses := "named-authority-exchange") (lean := "Hydra.Protocol.NamedAuthority.served_release")
A release reply from `serve` performs the same checks, also allowing an unused retirement. The ledger receives the key and assignment immediately after the journal observation. Whole-attempt quiescence and release replay law require separate evidence.
:::

A fake ledger reported fresh release twice for one dispatch. The service completed both typed exchanges. The ledger must implement the replay law.

:::theorem "named-worker-settlement-release" (parent := "worker-control-protocol") (uses := "named-authority-exchange, named-authority-served-release, worker-settlement-quiescence") (lean := "Hydra.Protocol.NamedAuthority.UsesRelease, Hydra.Protocol.NamedAuthority.openWorker_uses_release, Hydra.Protocol.NamedAuthority.UsesRelease.withLaunchCheck, Hydra.Protocol.NamedAuthority.SettlementWrite, Hydra.Protocol.NamedAuthority.SettlementWrite.quiescent, Hydra.Protocol.NamedAuthority.settle_cases, Hydra.Protocol.NamedAuthority.settle_release, Hydra.Protocol.NamedAuthority.settle_cached")
A `settled true` reply from a direct worker using named authority follows a verified quiescent cache read and delivery of release for that exact dispatch. The worker writes the settled record before unlocking. A verified hit on a settled record suffices for `settled false`. On a quiescent hit the worker records settlement even when the authority replies `release false`.

The cache is local to the worker process. Replay across replacement requires evidence from the ledger. Physical quiescence requires evidence for the worker's quiescent state.
:::

:::theorem "unused-retirement-history" (parent := "worker-control-protocol") (uses := "named-authority-served-release, worker-settlement-quiescence, worker-shared-start") (lean := "Hydra.Protocol.NamedAuthority.Unused.excludes_earlier, Hydra.Protocol.NamedAuthority.Unused.RetainsUnused, Hydra.Protocol.NamedAuthority.Unused.recorded_iff, Hydra.Protocol.NamedAuthority.Unused.settlement_excludes_claim, Hydra.Protocol.NamedAuthority.Unused.settlement_excludes_start, Hydra.Protocol.NamedAuthority.Unused.pending_unavailable, Hydra.Protocol.NamedAuthority.Unused.release_cases, Hydra.Protocol.NamedAuthority.Unused.split_history, Hydra.Protocol.NamedAuthority.Unused.forgotten_claim")
In one protected history of a dispatch, retained consumption and retained unused retirement exclude one another. A correlated Start that reports a fresh launch requires consumption in that history. A cached pending worker with a retired-unused dispatch can only return unavailable. A named worker release is classified by the journal read preceding it.

A split history can admit the same dispatch on one side and retire it unused on the other. Forgetting an earlier claim can also make used work look unused. Observing an absent launch row or a release Boolean gives insufficient evidence.
:::

:::theorem "named-instance-claim" (parent := "worker-control-protocol") (uses := "named-authority-served-claim, named-worker-claim-source, worker-cache-start") (lean := "Hydra.Protocol.NamedAuthority.start_claim, Hydra.Protocol.NamedAuthority.blind_claim")
Opening a direct worker fixes its claim source. Installing a launch check preserves it. Start returning `started` implies delivery of `acquired` for that source, route and dispatch at the handoff’s claim boundaries, including the instance for bound workers.

Distinct instances yield distinct commands. A constant `acquired` callback still makes either journal report success.
:::

Start witnesses local submission. Across hosts, authenticate the caller, link this invocation to the configured service and compare the instance binding in the transaction granting fresh permission.

:::theorem "named-replacement-bind" (parent := "worker-control-protocol") (uses := "named-instance-claim, named-authority-exchange, worker-cache-start") (lean := "Hydra.Protocol.NamedAuthority.Uncached, Hydra.Protocol.NamedAuthority.bind_uncached, Hydra.Protocol.NamedAuthority.Cached, Hydra.Protocol.NamedAuthority.bind_cached")
Fix a direct worker with journal and dispatch guard on one route. After successful verification under lock, Bind checks the cache by request, generation and assignment.

A rival can consume permission between the two reads while dispatch remains current. Pending therefore still requires a fresh claim for launch.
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

:::theorem "named-staged-start" (parent := "worker-control-protocol") (uses := "named-instance-claim, worker-prelaunch-check, nix-advertised-staging-trace, nix-advertised-staging-closure") (lean := "Hydra.Protocol.NamedAuthority.Staged, Hydra.Protocol.NamedAuthority.staged_start, Hydra.Protocol.NamedAuthority.Staged.at_target")
Fix an instance-bound direct Nix worker with the named launch check and a reservation selecting a dynamic scope with a direct cache. A `started` reply requires, in order,

1. positive `current` for the dispatch,
2. staging the selected derivation from the configured cache into the scope’s origin and checking launch there,
3. finding the handle pending again,
4. `acquired` for that dispatch and instance, then task submission.

With identical origin and target selectors, the receipt names the target and reported derivation. Origin inspection passes the configured system check. The missing score against the advertised table is zero. A coherent interpretation of the received table gives a usable addressed closure at that observation.
:::

The instance gate applies at claim. Deployment supplies authenticated routing, Nix trust, publisher attribution, physical store identity, retention through use and faithful selection resolution. Submission alone cannot prove successful realization, measure bytes fetched or exclude other fetches.

### Retrying a launch claim after reply loss

:::theorem "named-authority-lost-claim" (parent := "worker-control-protocol") (uses := "named-authority-exchange, authority-call-retry") (lean := "Hydra.Protocol.NamedAuthority.claimOnce, Hydra.Protocol.NamedAuthority.lost_claim")
For one held permission, fixed claim source and unchanged gate, consumption followed by reply loss yields `alreadyClaimed` on exact retry. The journal reports the prior claim. Replaying `acquired` would incorrectly present the consumed permission as available again.
:::

The {bpref "named-authority-handler"}[authority adapter] checks the command and its {bpref "named-authority-receipt"}[receipt]. An unavailable response can follow consumption.

A route-blind callback can return a matching constructor. The {bpref "controller-worker-trace-refinement"}[deployment obligation] requires authenticated routing, fresh tokens and attribution of each receipt to the call on one protected history. Bytes alone cannot establish execution or persistence.

## Recovering a managed launch

:::definition "managed-worker-recovery-session" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-replacement-settlement") (lean := "Hydra.Protocol.WorkerControl.Managed.Binding, Hydra.Protocol.WorkerControl.Managed.Quiescence.Exact, Hydra.Protocol.WorkerControl.Managed.Retained, Hydra.Protocol.WorkerControl.Managed.Label, Hydra.Protocol.WorkerControl.Managed.session")
Recovery starts with consumed permission. A replacement may attach to the recorded attempt and occurrence without changing claim or physical phase. Unconfirmed work stays charged. Evidence retention is independent of reply delivery, so a replacement can recover it after attachment loss.
:::

:::theorem "managed-worker-recovery-traces" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.Managed.attachment_preserves_execution, Hydra.Protocol.WorkerControl.Managed.consumed_never_rearms, Hydra.Protocol.WorkerControl.Managed.settlement_requires_exact_evidence, Hydra.Protocol.WorkerControl.Managed.settlement_accounts_for_occurrences, Hydra.Protocol.WorkerControl.Managed.recover_committed_quiescence, Hydra.Protocol.WorkerControl.Managed.project_trace")
No finite recovery trace rearms Start. Release retains exact quiescence evidence for the attempt, occurrence, epoch, declared scope and closed launch boundary. Faithful inventory and complete scope exclude outstanding work and permissions. One trace settles after evidence commits and attachment is lost. Erasing attachment changes projects to physical phases.
:::

:::theorem "managed-settlement-progress" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-traces") (lean := "Hydra.Protocol.WorkerControl.Managed.Served, Hydra.Protocol.WorkerControl.Managed.Served.settles, Hydra.Protocol.WorkerControl.Managed.served_iff, Hydra.Protocol.WorkerControl.Managed.missed_attachment")
Start an infinite managed session with one consumed claim and no attachment. If the claim stayed consumed forever, require arbitrarily late attached visits to record or confirm quiescence. Eventually an attached confirmation could no longer return unavailable. This requires progress at the physical boundary as well as service. If the same quiescence evidence waited forever, require arbitrarily late settlement attempts while attached.

These conditions characterize eventual settlement in the session. Exactly one transition reports a fresh release and every later state retains the same exact evidence. The deployment must establish the service conditions, faithful inventory, coverage and closure for the actual occurrence.

After recording valid evidence, a supervisor can repeatedly confirm, lose its attachment before settlement, receive an unknown response and bind again. Confirmations and settlement attempts recur, yet the hold remains charged.
:::

:::theorem "worker-pending-retirement" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-trace-no-rearm") (lean := "Hydra.Protocol.WorkerControl.Managed.Stale.phase, Hydra.Protocol.WorkerControl.Managed.Stale.Step, Hydra.Protocol.WorkerControl.Managed.Stale.session, Hydra.Protocol.WorkerControl.Managed.Stale.Step.project, Hydra.Protocol.WorkerControl.Managed.Stale.project_trace, Hydra.Protocol.WorkerControl.Managed.Stale.no_launch, Hydra.Protocol.WorkerControl.Managed.Stale.exact_or_pending, Hydra.Protocol.WorkerControl.Managed.Stale.retire, Hydra.Protocol.WorkerControl.Managed.Stale.phase_only_ablation")
After another worker consumes the claim, Start from stale pending preserves retained state. Every finite session still shows pending or retains exact whole-attempt evidence. Commands project to a local trace. One trace refuses Start, reports pending on Revoke, learns evidence on confirmation and retains it at settlement.

Ignoring the shared claim permits two spurious paths after deferred Revoke. Start reaches active, or another Revoke and settlement release the hold without confirmation.
:::

:::definition "cold-worker-result-observation" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Readback, Hydra.Protocol.WorkerControl.ColdResult.Terminal, Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe, Hydra.Protocol.WorkerControl.ColdResult.Readback.propose")
A replacement reads local attachment phase, managed claim and terminal boundary record. A joined result yields evidence only for matching dispatch, occurrence and selected work. Submitting that evidence proposes logical success to the guard.
:::

:::theorem "cold-worker-result-correspondence" (parent := "worker-control-protocol") (uses := "cold-worker-result-observation, managed-worker-recovery-traces") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.observed_success_iff, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe_bind, Hydra.Protocol.WorkerControl.ColdResult.Readback.quiescence_without_result, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_and_phase_cuts")
Successful observation returns interpreted evidence for the exact claim and work. Further projection preserves the local phase read and agrees with composing both interpretations before observation.

* A joined record without result permits quiescence without success.
* Historical evidence may coexist with an active local hold.
* Changed binding or selection rejects the record even at quiescence.
:::

*Open correspondence.* The {bpref "worker-execution-refinement"}[execution obligation] relates {bpref "grpc-worker-control"}[native] and {bpref "managed-worker-recovery"}[managed] replies to typed steps. Establish faithful {bpref "worker-retirement-observation"}[retirement reads] and whole-attempt quiescence. Account for cuts and lost replies. Link accepted proposals to the completion authority. The {bpref "managed-nix-cold-result-interpretation"}[Nix adapter] supplies one result projection.

# Resizing a named worker
%%%
tag := "worker-scaling-protocol"
%%%

:::group "warm-pool-sessions"
Worker pool sessions
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.contractWorker "Worker 7 has no charge. Grant count 3 guards closure and provider version v5 guards the write. The local clock read is hidden."}

:::theorem "warm-pool-projection" (parent := "warm-pool-sessions") (uses := "mech-syntax") (lean := "Hydra.Protocol.WarmPool.Message, Hydra.Protocol.WarmPool.exchange, Hydra.Protocol.WarmPool.project, Hydra.Protocol.WarmPool.endpoint, Hydra.Protocol.WarmPool.endpoint_projection, Hydra.Protocol.WarmPool.network, Hydra.Protocol.WarmPool.trace, Hydra.Protocol.WarmPool.residual, Hydra.Protocol.WarmPool.completed_trace")
The scaler participates in every ledger or provider exchange. Each synchronous run consumes a prefix of the projected list and leaves the suffix programs. Every list admits termination from arbitrary local stores. Termination consumes the entire list.
:::

:::theorem "warm-pool-contraction" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.contraction, Hydra.Protocol.WarmPool.scaledDown_trace, Hydra.Protocol.WarmPool.refused_close")
A `scaledDown` return threads one claimant’s IO states through demand read, local clock, provider read and two accepted comparisons.

* The ledger closes against the observed grant count.
* The provider accepts zero desired replicas against its observed version.

Projection alone permits a refused close followed by an acknowledged write. With those same reads and refusal, reconciliation cannot return `scaledDown`.
:::

A write may acknowledge an existing zero. Reply loss can hide a successful write even if the next read shows zero. Neither proves process exit. A closed gate still permits grants and renewed demand.

{choreography_sequence HydraDocs.ChoreographyDiagramData.activateWorker "A fourth grant needs worker 7. The scaler requests one replica, observes a changed version with instance B ready and reopens launches for B."}

:::theorem "warm-pool-activation" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.activation, Hydra.Protocol.WarmPool.activated_trace, Hydra.Protocol.WarmPool.wrong_instance")
An `activated` return requires a warm request or a charge for that turn. After the conditional write, the provider reports one desired replica, a serving instance and a changed version. The ledger reopens for exactly that claimant and instance. Version change permits the same instance.

Reopening for a different instance still permits projection termination but contradicts the second read required for activation.
:::

:::theorem "warm-pressure-activation" (parent := "warm-pool-sessions") (uses := "warm-pool-pressure-evidence, warm-pool-activation") (lean := "Hydra.Controller.WarmPool.Sampled, Hydra.Controller.WarmPool.prewarmed_trace, Hydra.Controller.WarmPool.stale_ready")
Fix a standby outside the warm floor with zero observed charges. Feed the pressure check result and returned IO state to reconciliation. An `activated` return implies the check read the configured pair, observed the source claimant and sampled UTC in order. The interval ended after startup. Pair and source satisfy the pressure rule.

The standby gets the conditional write, changed version, one desired replica, serving instance and matching reopen. For a closed standby, acknowledged write and identical ready versions yield `warming` even under pressure.
:::

Projection starts after local telemetry reads. A source charge need not span the interval. Population CPU cannot identify the consuming job. The operator binds meter to source and protects clock, file and per-rule watermark.

## Interleaving scaling decisions

:::theorem "warm-pool-lane-projection" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-lanes") (lean := "Hydra.Protocol.WarmPool.Fleet.inLane, Hydra.Protocol.WarmPool.Fleet.parallel, Hydra.Protocol.WarmPool.Fleet.initial, Hydra.Protocol.WarmPool.Fleet.run_iff, Hydra.Protocol.WarmPool.Fleet.lane_prefix, Hydra.Protocol.WarmPool.Fleet.complete_iff, Hydra.Protocol.WarmPool.Fleet.crossed_closes")
Each serial lane has an ordered transcript. Lane tags record the observing task in the model only.

An interleaving follows the projected networks exactly when each lane’s subsequence follows its own network. Each prefix leaves the corresponding suffix programs. All roles can finish exactly when each lane receives its entire transcript in order.

For close requests on claimants 19 and 20, replies carry only a Boolean. Swapping the lane receiving success preserves untagged messages but breaks projection.
:::

:::theorem "warm-pool-fleet-turn" (parent := "warm-pool-sessions") (uses := "warm-pool-lane-projection, warm-pool-activation, warm-pool-contraction") (lean := "Hydra.Controller.WarmPool.Fleet.turn, Hydra.Protocol.WarmPool.Fleet.turn_result, Hydra.Protocol.WarmPool.Fleet.Alone, Hydra.Protocol.WarmPool.Fleet.activation_alone")
A returned turn preserves the worker descriptor and propagates the pressure watermark, retaining the previous value without a rule. It exposes reconciliation for the effective worker. A returned reconciliation error discards idle evidence.

Activation uses the second provider read’s instance. Its projection can finish while all other lanes remain at their initial programs.

Assume correct attribution and order per lane. Pressure may read another lane’s source before reconciliation. Projection implies no ledger independence, timing bound or runtime schedule.
:::

A provider ignoring writes but changing versions can pass these IO checks. Physical interpretation requires exclusive worker control, atomic exclusion of competing launches, version checks on stable identity and accurate readiness reflecting completed writes, including delayed writes and lost replies.

:::theorem "warm-pool-pressure-failure" (parent := "warm-pool-sessions") (uses := "warm-pool-fleet-turn, warm-pool-pressure-grace") (lean := "Hydra.Protocol.WarmPool.Fleet.turn_check_error")
If a configured pressure check throws an IO error, the turn behaves exactly like one with no signal and the previous watermark, starting after the check’s effects. Reconciliation still observes the worker’s own demand. Ledger and replica errors remain visible.

The standard `checkPressure` already catches meter and source observation errors. An alternate check can throw directly. Without the handler in `Fleet.turn`, that exception skips reconciliation. In `lean-tests/control/BaselineRelay.lean` a charged standby still requests a replica after the exception. A second turn with an unavailable ledger returns the ledger error.

A blocked check can still stall its lane. The {bpref "warm-pool-correspondence"}[provider] and {bpref "recording-forecast-correspondence"}[forecast] obligations remain open.
:::

## Does an inspection establish readiness?

:::theorem "warm-pool-inspection-match" (parent := "warm-pool-sessions") (uses := "warm-pool-inspection, warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.Inspection.matched_iff, Hydra.Protocol.WarmPool.Inspection.observed_iff, Hydra.Protocol.WarmPool.Inspection.unavailable_iff, Hydra.Protocol.WarmPool.Inspection.provider_trace, Hydra.Protocol.WarmPool.Inspection.running_iff, Hydra.Protocol.WarmPool.Inspection.separate_cuts, Hydra.Protocol.WarmPool.Inspection.signal_iff")
A successful read projects to `inspect` then `inspected`. Errors yield no view. The ledger observation is independent. A gate matches exactly when one replica is desired and both observations name the same instance. Two absent identities never match.

With identical worker, demand and view and a successful clock read, reconciliation returns `running` without idle sample exactly when the gate matches and the worker has effective baseline or charge.

Fix rule, worker, source charge, pair and time. Pressure signals a rate exactly when inspection identifies that candidate and the last sample exceeds the watermark. Startup cutoff is separate.
:::

An admitted Pod is absent from service. Later it serves with the gate closed. Combining the earlier gate with later service gives a match absent from both states.

## Polling the latest baseline

{choreography_sequence HydraDocs.ChoreographyDiagramData.baselinePoll "One successful poll. A new challenge can return the same interval as an earlier poll."}

A {bpref "baseline-paired-poll"}[poll] must correspond to a read by the intended producer. The {bpref "baseline-relay-replay"}[relay file and pressure rule] independently guard against repeated intervals.

# Dispatch reconciliation
%%%
tag := "dispatch-reconciliation-protocol"
%%%

:::group "reconciliation-protocol"
Inventory and per-generation reconciliation
:::

The {bpref "current-grant-discovery-interface"}[inventory] lists eligible generations in scope at one committed state. Empty means none were eligible then. A read error leaves eligibility unknown.

The {bpref "recoverable-completion-store"}[dispatch lookup] may find a replacement assignment or no dispatch. An exact grant retry by the original claimant returns the {bpref "grant-receipt-replay"}[committed receipt] without changing the {bpref "current-dispatch-keys"}[current inventory].

:::definition "dispatch-reconciliation-session" (parent := "reconciliation-protocol") (uses := "current-grant-discovery-interface, recoverable-completion-store, worker-completion-session") (lean := "Hydra.Protocol.Reconciliation.Phase, Hydra.Protocol.Reconciliation.Message, Hydra.Protocol.Reconciliation.Path, Hydra.Protocol.Reconciliation.Cycle, Hydra.Protocol.Reconciliation.Cycle.exchange, Hydra.Protocol.Reconciliation.Cycle.endpoint, Hydra.Protocol.Reconciliation.endpointLts, Hydra.Protocol.Reconciliation.payloadChoreography")
The session binds each lookup to a listed generation and each worker report to its dispatch. Inventory, lookup and guarded resolution use separately supplied authority states. The synchronous choreography starts with a successful inventory and may stop there. The local session also admits read failure and uncertain resolution.
:::

{session_fsm Hydra.Protocol.Reconciliation.Phase Hydra.Protocol.Reconciliation.Message "Reconciliation phases generated from the Lean message constructors"}

:::theorem "dispatch-reconciliation-paths" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session") (lean := "Hydra.Protocol.Reconciliation.Cycle.listed_has_dispatch, Hydra.Protocol.Reconciliation.Cycle.sessionPath, Hydra.Protocol.Reconciliation.ready_requests_keys, Hydra.Protocol.Reconciliation.read_failure_stops, Hydra.Protocol.Reconciliation.Cycle.endpoint_projection, Hydra.Protocol.Reconciliation.Cycle.exchangeTrace")
Each cycle requests keys first. Each key had a dispatch when listed. Read failure or an absent dispatch ends the path. Otherwise the worker messages preserve generation and assignment. Resolution returns the exact decision, including a stale assignment or a prior commitment.

Each synchronous branch from a successful inventory gives a typed path. The projected roles admit its finite trace and terminate along it.
:::

:::theorem "reconciliation-winner" (parent := "reconciliation-protocol") (uses := "current-dispatch-recovery, grant-receipt-replay, successful-dispatch-history") (lean := "Hydra.Completion.GrantRecovery.State.resolve_success_iff, Hydra.Completion.GrantRecovery.State.forked_dispatch")
Read a pending dispatch. After any finite sequence of steps in that grant history, propose success for the same generation, claimant and assignment. The guard returns `committed` or `alreadyCommitted` exactly when the resulting state names the full dispatch as winner, including the operation and work descriptor omitted from the proposal.

Two branches can reuse even the operation, claimant and assignment for different work. A proposal based on the first branch can commit the second branch’s descriptor.
:::

## Correspondence with an observed sweep

:::definition "dispatch-reconciliation-observations" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, bounded-dispatch-reconciliation") (lean := "Hydra.Controller.ReconciliationTrace.Observation, Hydra.Controller.ReconciliationTrace.run, Hydra.Controller.ReconciliationTrace.normalizeScope, Hydra.Controller.ReconciliationTrace.normalize, Hydra.Controller.ReconciliationTrace.Recorded, Hydra.Controller.ReconciliationTrace.Witness")
The sweep records inventory, lookup and resolution calls and replies, callback entry and evidence acceptance. Generations may interleave. The scope check distinguishes empty success from failure. Per generation, the checker verifies order and arguments from the ready phase. Each message fixes the next phase and appended payloads.

* A callback can stop at assignment. The sweep retains worker and evidence errors.
* Accepted evidence supplies a success report for that assignment.
* Resolution returns a receipt or leaves the effect uncertain on I/O failure.
:::

:::theorem "dispatch-reconciliation-observed-trace" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-observations") (lean := "Hydra.Controller.ReconciliationTrace.Witness.path, Hydra.Controller.ReconciliationTrace.Witness.starts, Hydra.Controller.ReconciliationTrace.Recorded.submission, Hydra.Controller.ReconciliationTrace.Recorded.resolved, Hydra.Controller.ReconciliationTrace.Recorded.uncertain, Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace, Hydra.Protocol.Reconciliation.payloadsExchangeTrace")
Every witness begins with an inventory request. A lone commit receipt admits synchronous delivery but cannot witness a sweep. Submission fixes the key, claimant, assignment and outcome. Resolution appends that key’s receipt. Uncertainty retains the submission without a reply. The projected endpoints admit the recorded payloads in order and terminate along this trace.
:::

The {ref "verification"}[bounded sweep fixture] checks stale and committed receipts, missing dispatch and empty inventory.

The deployment identifies the authority, authorized claimants and evidence policy. Asynchronous effects must fit {bpref "completion-session-refinement"}[one advancing authority history]. Writer promotion must {bpref "database-failover-refinement"}[preserve that history].

# Replay and delivery recovery

:::group "protocol-delivery-recovery"
Protocol delivery and replay
:::

Delivery tracks acknowledgments by occurrence. Wake-ups are advisory. A {bpref "standing-delivery-recovery"}[service window] can expire with delivery pending. Interrupting shared work requires authority and a fresh check of {bpref "standing-execution-races"}[remaining demand].

:::theorem "delivery-record-refinement" (parent := "protocol-delivery-recovery") (uses := "dispatch-obligation") (lean := "Hydra.Semantics.TwoStageLedger.Journal.recover, Hydra.Semantics.TwoStageLedger.Journal.recover_record, Hydra.Semantics.TwoStageLedger.Journal.recover_acknowledge, Hydra.Semantics.TwoStageLedger.Journal.recover_applyChanges")
Recovery preserves acknowledgments. Pending occurrences equal recorded occurrences minus acknowledged occurrences. Recovery commutes with recording, acknowledgment and every finite sequence of these operations.
:::

Acknowledging an unrecorded occurrence leaves the acknowledgment set unchanged. Early acknowledgments require buffering or retry. Per-occurrence success discharges only covered occurrences. An atomic batch requires acknowledgment of the whole batch.

:::theorem "notification-projection-cut" (parent := "protocol-delivery-recovery") (uses := "notification-subscriber-recovery, notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Subscribers.project, Hydra.Controller.Notifications.Subscribers.projection_cut, Hydra.Controller.Notifications.Subscribers.reproject")
A terminal decision is owed to a subscriber whose sender slot is absent. Model one projection step, allowing interruption before recording. Assume any supplied payload agrees with the authoritative decision. A returned sweep with complete, unique inventory from that cut attempts this subscriber exactly once if the record committed and skips it otherwise, for any hints. The attempt uses the authoritative payload and the selected inbox adapter. A lookup change can still prevent contact.

After an initial record and any modeled updates, recording the authoritative payload under the same key replays exactly when the first payload agreed. Otherwise it conflicts. Establish source agreement separately. Matching publisher identifiers alone cannot rule out divergent histories. An empty pending inventory can coexist with an unrecorded subscriber, so recovery needs another opportunity to project retained decisions.
:::

:::theorem "notification-acknowledgement-error" (parent := "protocol-delivery-recovery") (uses := "notification-subscriber-recovery, notification-inbox-replay") (lean := "Hydra.Controller.Notifications.Subscribers.acknowledgement_error_iff, Hydra.Controller.Notifications.Subscribers.repeated_sweeps_without_acknowledgement")
After a pending lookup, inbox admission or replay and a matching read, the subscriber exchange permits acceptance. The attempt returns an I/O error exactly when the sender’s acknowledgment does, with the same error and final state.

In a single-row example, the inbox replays a verified deposit and the sender’s acknowledgment always fails before commit. Every hint list yields the same row error and leaves the sender’s obligation pending.
:::

:::theorem "notification-publisher-identity" (parent := "protocol-delivery-recovery") (uses := "notification-subscriber-recovery") (lean := "Hydra.Controller.Notifications.Subscribers.second_admission, Hydra.Controller.Notifications.Subscribers.independent_admissions_iff, Hydra.Controller.Notifications.Subscribers.paired_admissions")
Fix one subscriber and payload. Record two publications consecutively in a shared inbox with both keys initially absent. The second deposit replays the first exactly when the keys agree. Distinct publications always get separate admissions exactly when the key function is injective on publication identities. With `Nat.pair` as the key, distinct pairs of publisher and local event therefore get separate admissions.
:::

Preserve the publishing authority and local event across replacement and retry. The {ref "check-notification-inbox"}[SQLite fixture] shows how a local event alone can merge two publications.

:::theorem "replay-unacknowledged-delivery" (parent := "protocol-delivery-recovery") (uses := "notification-contract, recoverable-dispatch, delivery-record-refinement, notification-publisher-identity, notification-replay-remaining, build-decision-replacement, build-decision-service, build-decision-writers, build-decision-sender-continuity, build-decision-inbox-conflict, exactly-once-recovery-counterexample") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Cut, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Step, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Path, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.projections, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Admitted, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.recover, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.retained_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.rollback, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Position, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.position, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.interrupted, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.lost, Hydra.Controller.Notifications.Inbox.confirmation_error, Hydra.Controller.Notifications.Inbox.processing_independent, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.confirmation_retry, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.Available, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.service, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.replay, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.recurring")
Start with a pending build decision. Preserve the scoped sender and subscriber inbox independently across replacement. Each journal keeps the first binding and any accepted receipt for each key. Allow publications, inbox updates and sender submissions licensed by a successful gateway verification against a continuing inbox history. This condition constrains admissible writes without reconstructing each writer’s callback. Count committed writes even when replies disappear.

* At every finite cut the original binding remains pending or the sender holds the occurrence itself as receipt and the inbox retains the matching admission. Given faithful reads in order, the retention check succeeds exactly for that receipt at the sender read and the original publisher, subscriber and destination.
* Assume each returned gateway sweep reads a complete inventory without duplicates at one cut. Locate the attempt for each pending row after any preceding rows and errors. A peer can acknowledge between inventory and recheck. A deposit error stops the attempt before sender submission. With no intervening writes, the same pending sender state permits both a missing and a committed deposit. Retry records if the slot stayed empty and replays if admission survived. After a confirmed deposit, the same sender error permits a cut before acknowledgement and one after commit. The next complete inventory retries the still pending row or skips the acknowledged one. Rolling back only the inbox can destroy the admission while the sender still skips the row.
* For a correctly routed row, assume that if it remains pending, eligible visits recur where the sender recheck answers and, if still pending, a compatible inbox answers the deposit and read and the sender answers the submission. Require those calls to agree with the two journal histories in order between successive inventories. The recheck sees a peer’s receipt or the attempt records or replays an acknowledgement. Eventually every subsequent inventory skips the row and its admission survives.

A fresh deposit can succeed and its confirming lookup fail. The row reports that read error before sender submission. If the admission survives and the replacement still inventories the row as pending, a joint opportunity finds a peer receipt or replays the deposit and obtains the sender’s acknowledgement. Any consumer receipt present at restart survives. In a single-attempt comparison the same accepted exchange and sender result occur with or without such a receipt. Submitting the consumer receipt distinguishes a first write from a replay. The {ref "check-notification-providers"}[paired journal fixture] loses the lookup reply, records the consumer receipt and checks recovery across all four SQLite and PostgreSQL pairings.

Eligibility comes from the assignment policy. Reassignment transfers no receipt and leaves the original debt pending until acknowledged. The service law makes no progress guarantee for a permanently ineligible row. The effect here is durable inbox admission. {bpref "exactly-once-recovery-counterexample"}[External processing] needs its own recovery evidence. The {bpref "notification-backend-refinement"}[SQL adapter proof] requires the deployment to protect both histories and restrict writers. A {bpref "build-decision-sender-continuity"}[copied sender] can share the pin while diverging from the original.
:::

# Confirming retention at another store
%%%
tag := "receipt-handoff"
%%%

A receive request names a subject to retain. Supplying a receiving reference restricts the operation to observation.

:::theorem "receipt-handoff-session" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.ReceiptHandoff.Request, Hydra.Protocol.ReceiptHandoff.Ack, Hydra.Protocol.ReceiptHandoff.Accepts, Hydra.Protocol.ReceiptHandoff.Message, Hydra.Protocol.ReceiptHandoff.exchange, Hydra.Protocol.ReceiptHandoff.endpoints, Hydra.Protocol.ReceiptHandoff.delivered_iff, Hydra.Protocol.ReceiptHandoff.caller_iff")
Some receiving state permits a completed projected exchange with a given acknowledgment exactly when the typed caller accepts it. Acceptance requires the same subject and any supplied reference. This leaves the actual receiver’s state open.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.receiptHandoff "One projected exchange. Supplying a receiving reference requests observation only. The reply carries either an acknowledgment or a refusal."}

:::theorem "receipt-handoff-retry" (parent := "protocols") (uses := "receipt-handoff-session, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.perform, Hydra.Protocol.ReceiptHandoff.install_cut, Hydra.Protocol.ReceiptHandoff.retained_retry, Hydra.Protocol.ReceiptHandoff.observe_read_only, Hydra.Protocol.ReceiptHandoff.observe_iff, Hydra.Protocol.ReceiptHandoff.replaced, Hydra.Protocol.ReceiptHandoff.stale")
A cut before installation and one after it look identical to the caller. A retry can recover the same reference and current tag if the binding survives. Replacement can defeat recovery.

Observation preserves state and returns the current tag exactly for the active subject and reference. An old tag can still pass the caller’s checks.
:::

A {bpref "named-receipt-handoff"}[successful Lean call] witnesses a possible exchange. Deployment must identify the authority, correlate the reply and establish how long the roots survive collection.

:::definition "receipt-retention-phase" (parent := "protocols") (uses := "receipt-handoff-session") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.Phase, Hydra.Protocol.ReceiptHandoff.Retention.history, Hydra.Protocol.ReceiptHandoff.Retention.attempt, Hydra.Protocol.ReceiptHandoff.Retention.Change, Hydra.Protocol.ReceiptHandoff.Retention.handle, Hydra.Protocol.ReceiptHandoff.Retention.session")
The {bpref "receipt-handoff-retry"}[session] tracks one registry and one binding. Preparation fixes the subject and reference. Between attempts the registry may prepare, install, lose roots, repair or authorize release.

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

:::theorem "receipt-retention-retry" (parent := "protocols") (uses := "receipt-retention-phase, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.observe_iff, Hydra.Protocol.ReceiptHandoff.Retention.repair, Hydra.Protocol.ReceiptHandoff.Retention.projected, Hydra.Protocol.ReceiptHandoff.Retention.answered, Hydra.Protocol.ReceiptHandoff.Retention.closed, Hydra.Protocol.ReceiptHandoff.Retention.after_release, Hydra.Protocol.ReceiptHandoff.Retention.distinguish, Hydra.Protocol.ReceiptHandoff.Retention.lost_reply, Hydra.Protocol.ReceiptHandoff.Retention.rollback")
The three observations distinguish all four phases. Every positive answer projects to the caller session and implies an active binding at decision time. After a lost installation reply, root loss permits repair under the same reference. Release is irreversible along every trace, even before initial installation. It precludes positive decisions on fresh calls and retries.

An earlier acknowledgment may still match after release. The model leaves delayed delivery open. Rolling back to pending would permit repair. The registry must exclude rollback and forks. The {bpref "named-receipt-active-retry"}[adapter checks] use separate reads and imply neither atomic receive nor permission to release the source.
:::

## When does delivery require an upload?

The {bpref "named-delivery-session"}[sender] observes a pinned reference or, without one, probes first and publishes only on request. A valid `Install` for the provisioned order can reach the {bpref "named-receiver-verified-transfer"}[receiver’s transfer action] on a local miss without a preceding `Probe`.

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedDelivery "Replay of one successful unpinned sender attempt. The probe returns .need, the publisher returns and the receiver confirms installation. The publisher can be a local callback. Its return alone says nothing about the receiving store."}

:::theorem "named-delivery-confirmation" (parent := "protocols") (uses := "receipt-handoff-session") (lean := "Hydra.Controller.NamedDelivery.Ack.valid, Hydra.Controller.NamedDelivery.Ack.pinned, Hydra.Controller.NamedDelivery.confirmed")
Every typed acknowledgment in a prepared session has a canonical reference fixing directory, worker-derived key and destination derived from the worker reference. The report matches root, complete closure metadata and any pinned receiving reference.
:::

:::theorem "named-delivery-session" (parent := "protocols") (uses := "authority-call-exchange, named-delivery-confirmation") (lean := "Hydra.Protocol.NamedDelivery.Exchange, Hydra.Protocol.NamedDelivery.exchange_iff, Hydra.Protocol.NamedDelivery.Conversation, Hydra.Protocol.NamedDelivery.perform_iff, Hydra.Protocol.NamedDelivery.perform_error_iff, Hydra.Protocol.NamedDelivery.Routed, Hydra.Protocol.NamedDelivery.send_origin, Hydra.Protocol.NamedDelivery.delivered, Hydra.Protocol.NamedDelivery.refused_probe, Hydra.Protocol.NamedDelivery.retry_hit")
The controller returns confirmation or refusal exactly along the corresponding projected calls. Reports require a prepared session for the original order and any pinned reference. Typed receiving replies must echo the order, challenge and action.

A checked refusal completes the session with `none`. Probe refusal ends the attempt even if publication and installation could succeed. An exceptional return preserves the error and final state of the failed callback. With a known reference only observation can fail. Otherwise the probe can fail, a request for publication can lead to a failed upload, or installation can fail after the publisher returns successfully. An installation error leaves installation uncertain. A confirming retry probe succeeds independently of the publisher.
:::

A retry can trigger another upload. The law covers direct controller calls and leaves callback effects open.

:::theorem "named-delivery-effect-translation" (parent := "protocols") (uses := "named-delivery-session") (lean := "Hydra.Protocol.NamedDelivery.map_perform, Hydra.Protocol.NamedDelivery.map_perform_iff")
A CSLib `IsMonadHom` interpreter translates a whole attempt by translating the phase-indexed sends and the publication callback. The proof uses preservation of `pure` and `bind`. For an IO interpretation, returning a given answer between two world tokens is equivalent to the corresponding conversation of those mapped callbacks.
:::

The {bpref "named-delivery-handler"}[receiver adapter] checks the request. A matching {bpref "named-delivery-echo"}[reply] still needs evidence of the receiver’s observation.

:::theorem "named-delivery-retention" (parent := "protocols") (uses := "named-delivery-session, receipt-retention-retry") (lean := "Hydra.Protocol.NamedDelivery.lookup, Hydra.Protocol.NamedDelivery.receiving_iff, Hydra.Protocol.NamedDelivery.handoff")
For a protected order and fresh check, both probe confirmation and pinned observation require an active binding. A probe takes its reference from the reply. Installation can also complete absent and pending bindings. A release marker prevents confirmation and reinstallation. Earlier replies can arrive later.

Positive decisions project to the unary handoff and accepting caller. The deployment must establish the binding, lookup and fresh check independently of the matching message.
:::

## Observing a selection together
%%%
tag := "joint-observation-protocol"
%%%

Two {bpref "receipt-handoff-session"}[single handoffs] can succeed under the same label at disjoint times. The joint request asks for one certificate covering the whole selection at one observation.

:::theorem "joint-observation-exchange" (parent := "protocols") (uses := "authority-call-exchange, accepted-placement-exchange") (lean := "Hydra.Protocol.JointObservation.exchange, Hydra.Protocol.JointObservation.endpoints, Hydra.Protocol.JointObservation.Accepts, Hydra.Protocol.JointObservation.Message, Hydra.Protocol.JointObservation.Delivered, Hydra.Protocol.JointObservation.delivered_iff, Hydra.Protocol.JointObservation.caller_iff, Hydra.Protocol.JointObservation.exchange_iff, Hydra.Protocol.JointObservation.covered")
Endpoint termination with caller acceptance holds exactly when both traces carry the retained request and corresponding reply in order, the service permits that reply and the caller accepts its certificate. Even an unrestricted service cannot bypass the checker. With an exact coverage check, accepted roots equal requested roots.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jointObservation "One joint exchange. Here the recipient requires the whole selection at one cited receiving observation. The arrows omit the recipient’s evidence checks."}

The {bpref "joint-capture-transfer"}[store checker] compares the selection and closure against one receiving view. Its origin and coherence require independent evidence. A stale certificate can pass after deletion. The exchange assumes successful communication and leaves progress open.

# Progress
%%%
tag := "protocol-progress"
%%%

Trace inclusion constrains visible behavior. Progress quantifies over maximal executions, including deadlock and divergence, under stated transport and fairness assumptions.
[Lynch and Tuttle, Input/Output Automata](https://groups.csail.mit.edu/tds/i-o-automata.html)

:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock, Hydra.Protocol.Progress.exchange")
Two initial states admit identical finite traces. In one, every request enables a reply. In the other, a request can deadlock before any reply.
:::

The {bpref "scheduler-progress"}[scheduler obligation] connects eligibility and capacity to service for outstanding work.
