import HydraWorkerSession.Protocol.WorkerControl.Joint
import HydraDeliveryLaws.Protocol.NamedDelivery
import HydraAdmissionLaws.LiveAdmission
import Cslib.Languages.Mech.Choreography.Basic
import HydraWorkerLaws.ExecutionAuthority.Caches
import HydraWorkerLaws.ExecutionAuthority.CompletionExchange
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryLaws.ReconciliationTrace
import HydraRegistryLaws.GrantRecoveryTrace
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
import HydraWebLocal.Http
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

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Protocols and sessions" =>
%%%
tag := "protocols"
file := "Protocols"
%%%

A *choreography* specifies communication among roles; *endpoint projection* derives each role’s program; a *local session* specifies legal transitions and evidence for one participant. Matching a trace alone cannot establish delivery or commitment.

# Choreography model
%%%
tag := "protocol-guide"
%%%

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Choreography, Hydra.Protocol.Dialogue.exchange, Hydra.Protocol.Discovery.admitBeforeFinish, Hydra.Protocol.WarmPool.exchange, Hydra.Protocol.Reconciliation.Cycle.exchange")
CSLib Mech specifies local computations, messages, and branch selections in one global program (lacking asynchronous communication and recursive procedures).
:::

:::theorem "projected-dialogue" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Sessions.Transcript.Routing.projects, Hydra.Sessions.Transcript.Spec.residual, Hydra.Sessions.Transcript.Spec.completed_trace")
For one script with distinct peers for each message, the projected endpoints can deliver the prescribed transcript in order from arbitrary stores. When a common participant mediates every message, each run consumes a prefix and leaves the projected suffix, and joint termination requires the whole trace. In a two-party dialogue the client is such a participant. Delivery does not validate a script or correlate endpoints projected from different scripts.
:::

:::definition "authority-call-session" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.exchange, Hydra.Protocol.AuthorityCall.caller, Hydra.Protocol.AuthorityCall.network, Hydra.Protocol.AuthorityCall.Exchange, Hydra.Protocol.AuthorityCall.Delivered, Hydra.Protocol.Progress.exchange, Hydra.Protocol.ReservationGrant.retryable, Hydra.Protocol.CompletionRecovery.exchange")
One request-indexed choreography handles both command-specific and uniform replies. The caller retains the request on every event. Its policy decides separately whether a cut or a particular reply permits retry.
:::

:::theorem "authority-call-exchange" (parent := "protocols") (uses := "authority-call-session") (lean := "Hydra.Protocol.AuthorityCall.service_trace, Hydra.Protocol.AuthorityCall.projected_iff, Hydra.Sessions.RequestReplyChoreo.trace_iff, Hydra.Sessions.RequestReplyChoreo.request_trace_iff")
A unary exchange either has not started, has written the request into the server cell with a reply pending, or has also written an allowed reply into the client cell and terminated. For fixed initial endpoints and store, the trace fixes the entire residual network and store. Each permitted reply admits a terminating exchange from every prior service cell. With an injective request encoding, only the original singleton request reaches that pending configuration. Even an answer relation allowing no reply can reach it. For a uniform reply type, terminating exchanges project to exactly the traces accepted by the one-shot `RequestReply.caller`. Retry traces can span multiple exchanges.
:::

:::theorem "authority-call-retry" (parent := "protocols") (uses := "authority-call-exchange, authority-call-session") (lean := "Hydra.Protocol.AuthorityCall.trace_projection, Hydra.Protocol.AuthorityCall.trace_keeps_request, Hydra.Protocol.AuthorityCall.cut_hides_application, Hydra.Protocol.AuthorityCall.project_retry")
A network trace projects to a legal caller trace and every retry retains the original request. Cuts before and after application can have identical observations. Erasing retryable replies to cuts yields the simpler cut-only retry policy.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.executorRegistration "One executor route change and its Boolean reply"}

:::theorem "executor-registration" (parent := "protocols") (uses := "executor-directory, authority-call-retry") (lean := "Hydra.Protocol.ExecutorRegistration.applied_iff, Hydra.Protocol.ExecutorRegistration.projected_success_iff, Hydra.Protocol.ExecutorRegistration.retry_after_commit")
At a fixed snapshot, projected success holds iff policy permits the request, identity and role revision match, and drain/withdrawal targets an existing entry. After reply loss on a committed change, every answered retry returns false while identity holds and revisions never decrease.
:::

# Jobset gateway
%%%
tag := "jobset-gateway-protocol"
%%%

:::group "jobset-gateway-protocol"
Jobset gateway exchanges
:::

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "authority-call-session") (lean := "Hydra.Protocol.JobsetGateway.operation, Hydra.Protocol.JobsetGateway.callerTraces, Hydra.Protocol.JobsetGateway.retryable, Hydra.Protocol.JobsetGateway.admissible")
The decoded command selects the service action and its reply check at one authority. A mismatched key in a checked lookup reply means unavailability, not absence. This check does not establish the origin of data a provider uses to construct a reply. Trigger lookup requires a replay for a registration; a restart must register a later run with a distinct epoch.
:::

{session_table HydraDocs.SessionDiagramData.jobsetGatewayTable "Each gateway command starts a separate caller session. Operations and Steps can observe different runs."}

{choreography_sequence HydraDocs.ChoreographyDiagramData.jobsetHistory "For project p and jobset n, the caller selects a nonblank epoch and run number from the returned history. The second exchange can still report absence."}

:::theorem "jobset-gateway-replacement" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.cut_ends, Hydra.Protocol.AuthorityCall.traces_subset_iff")
A cut ends this invocation without a reply. At a fixed retry policy, a replacement adds no finite caller trace exactly when each of its answers is deliverable by the reference exchange.
:::

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-replacement, jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.exchange_inv, Hydra.Protocol.JobsetGateway.checked_exchange, Hydra.Web.Http.Observation.Serial.detail")
Checked replies project to terminating endpoints for the original command. Correlation checks retain project, jobset, epoch, run, and parent constraints.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.registry "Independent registry calls. Replay cites the current candidate and returns the original binding. The read has its own snapshot."}

:::theorem "jobset-registration-protected-replay" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-retry") (lean := "Hydra.Protocol.JobsetRegistration.Service.exchange_iff, Hydra.Protocol.JobsetRegistryRead.exchange_trace, Hydra.Protocol.JobsetRegistryRead.protected_registration_read")
Completed synchronous exchanges leave scoped trigger, submission, and candidate at the registry; after reply loss, retrying through a history-preserving replacement recovers the original binding and attempt regardless of candidate changes, while registry reads pair each query with its snapshot observation.
:::

# Submitting and observing a build
%%%
tag := "build-ingress-protocol"
%%%

:::group "build-ingress-exchanges"
Build ingress exchanges
:::

:::theorem "build-ingress-retry" (parent := "build-ingress-exchanges") (uses := "authority-call-retry") (lean := "Hydra.Controller.BuildIngress.Session.submit_retry, Hydra.Controller.BuildIngress.Session.observe_retry, Hydra.Controller.BuildIngress.Session.retry_recovers_iff")
After interruption, repeating the exact `Submit` or `Observe` request projects to its final request–reply exchange; a registered observation recovers the receipt iff echoed query, scoped identity, expected key, and replayed build all agree.
:::

# Discovery and early dispatch

{choreography_sequence HydraDocs.ChoreographyDiagramData.discovery "Early dispatch sequence generated from the CSLib choreography"}

:::theorem "early-dispatch-trace" (parent := "protocols") (lean := "Hydra.Protocol.Discovery.endpoints_programs, Hydra.Protocol.Discovery.admitBeforeFinish_completeTrace, Hydra.Protocol.Discovery.admitBeforeFinish_tracePrefix")
Projection covers the straight-line communications and selection above from arbitrary stores; every finite run is a prefix, establishing neither worker execution nor evaluator process exit.
:::

:::group "discovery-delivery"
Discovery report delivery
:::

:::theorem "report-delivery-refinement" (parent := "discovery-delivery") (uses := "absence-requires-coverage") (lean := "Hydra.Evaluator.ReportDelivery.State.step_refines, Hydra.Evaluator.ReportDelivery.State.run_refines, Hydra.CausalAdmission.Discovery.no_second_dispatch, Hydra.Evaluator.ReportDelivery.State.run_retains_marker")
At a fixed invocation, every finite delivery history projects to the fold of its visible offers and seals, preserving the first marker. Authenticity remains the adapter’s obligation. In a discovery session with one shared reservation and completion authority and no releases, a generation cannot receive a second first assignment. This constrains assignment, not physical execution.
:::

:::theorem "independent-discovery-authorities" (parent := "discovery-delivery") (uses := "report-delivery-refinement") (lean := "Hydra.CausalAdmission.Discovery.Example.independent_first")
Sharing the producer’s journal alone is insufficient. Give each controller a separate copy of the example’s initial authority and the same authenticated page. Each can issue the first assignment for the same generation, even to different workers. Neither needs a seal.
:::

:::theorem "inbox-offer-and-seal" (parent := "discovery-delivery") (uses := "report-inbox-name-projection, report-delivery-refinement") (lean := "Hydra.Evaluator.ReportStream.Reports.lookup_absent_iff, Hydra.Evaluator.ReportDelivery.State.offer_then_seal, Hydra.Evaluator.ReportDelivery.State.report_replay")
An exact replay emits nothing. With one missing position after a one-row marker, the fresh offer precedes the seal. Absence requires a complete interval, a missing name and covering scope. The executable control also checks a repeated answer at a new position: it may fill the last gap and seal without a second offer. A conflicting answer leaves that gap.
:::

# Starting a configured evaluator
%%%
tag := "evaluation-start-protocol"
%%%

:::group "evaluation-start-protocol"
Evaluation start and replay
:::

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "scoped-jobset-registration, authority-call-session") (lean := "Hydra.Protocol.EvaluationStart.retryable, Hydra.Protocol.AsyncEvaluationStart.dispatch, Hydra.Protocol.AsyncAuthorityCall.Dispatch.transport")
The exact Start request fixes the invocation, attempt, profile, expected binding and operation token. The transport correlates physical calls by identity, method and echoed fields.
:::

{session_table HydraDocs.SessionDiagramData.evaluationStartTable "A cut and an unavailable reply permit exact retry. An explicit refusal ends Start."}

{session_table HydraDocs.SessionDiagramData.asyncEvaluationStartTable "Start transport steps. A cut permits retry. An authoritative refusal ends the call. Discard leaves the current state intact."}

:::theorem "evaluation-start-correlation" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, configuration-edit-composition") (lean := "Hydra.Protocol.AsyncEvaluationStart.project_trace, Hydra.Protocol.AsyncAuthorityCall.discard_iff, Hydra.Protocol.AsyncAuthorityCall.retired_call_never_confirms, Hydra.Protocol.AsyncEvaluationStart.delayed_and_duplicate_reply")
Finite asynchronous traces project to Start. Retired physical calls cannot confirm a retry, and mismatched or delayed replies can be discarded without changing the caller state.
:::

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-correlation, evaluation-start-session, configuration-edit-composition") (lean := "Hydra.Protocol.EvaluationStart.recorded_journal_binding, Hydra.Protocol.EvaluationStart.refusal_preserves_attempt, Hydra.Protocol.EvaluationRecovery.confirmed_successor")
A fresh begin records the attributed profile binding; a refusal preserves the attempt. A confirmed successor retains the invocation and profile but has a higher attempt number and a distinct operation.
:::

{session_table HydraDocs.SessionDiagramData.evaluationPrelaunchTable "Prelaunch caller phases (omitting the retained request)"}

:::theorem "evaluation-prelaunch-race" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding, authority-call-retry, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationPrelaunch.lost_reply_replayed, Hydra.Protocol.EvaluationPrelaunch.cut_before_start_wins, Hydra.Protocol.EvaluationPrelaunch.confirmed_fences_start, Hydra.Protocol.EvaluationPrelaunch.exchange_trace")
Hiding authority steps projects every finite prelaunch network trace to the shared caller. Only a delivered answer entails a terminating synchronous exchange. If the cut precedes application and Start for the same source wins while disconnected, retry sees `occupied`. If the seal committed and survives recovery, retry sees `replayed`.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.prelaunch "One delivered prelaunch exchange generated from the CSLib choreography"}

{session_table HydraDocs.SessionDiagramData.evaluationRecoveryTable "Recovery phases (omitting call numbers and evidence carried by each transition)"}

{choreography_sequence HydraDocs.ChoreographyDiagramData.recovery "Two separate CSLib exchanges on a recovery path without cuts. The controller acts first as planner, then as Start caller."}

:::group "evaluation-shard-protocol"
Evaluation shard session
:::

:::definition "evaluation-shard-session" (parent := "evaluation-shard-protocol") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationShard.Assignment, Hydra.Protocol.EvaluationShard.Phase, Hydra.Protocol.EvaluationShard.exchange")
A shard binds attempt, parent, exact input, and scope; begin and replay agree on assignment, and the reader accepts attributed pages within scope.
:::

{session_table HydraDocs.SessionDiagramData.evaluationShardTable "Evaluation shard caller transitions"}

:::theorem "evaluation-shard-publication" (parent := "evaluation-shard-protocol") (uses := "evaluation-shard-session, mech-syntax, distributed-evaluator-refinement, authority-call-retry") (tags := "open-obligation") (lean := "Hydra.Protocol.EvaluationShard.Path.publication, Hydra.Protocol.EvaluationShard.publication_trace, Hydra.Protocol.ShardDelegation.exact_receipt_after_cut")
Publication requires a drained journal at the cited terminal count and valid scope evidence; settlement cuts before/after commit match at the caller and replay the exact receipt when retained. Asynchronous delivery, durable settlement and replacement authority remain open.
:::

{session_table HydraDocs.SessionDiagramData.authorityCallTable "The shard settlement caller uses the shared authority session. After a cut, the caller cannot tell whether settlement took effect."}

# Remote evaluation report pages
%%%
tag := "remote-evaluation-protocol"
%%%

:::group "remote-evaluation-protocol"
Remote evaluation report pages
:::

:::definition "remote-evaluation-page-session" (parent := "remote-evaluation-protocol") (uses := "scoped-jobset-registration") (lean := "Hydra.Protocol.EvaluationPages.Cursor, Hydra.Protocol.EvaluationPages.exchange, Hydra.Protocol.PagedReportDelivery.transport")
Bounded pull choreography and retry transport checking attempt, source, position, consecutive reports, and marker agreement while keeping unknown attempts, ahead cursors, and expired prefixes distinct.
:::

{session_table HydraDocs.SessionDiagramData.evaluationPagesTable "Remote report reader transitions"}

:::theorem "bounded-page-delivery-refinement" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session, report-delivery-refinement") (lean := "Hydra.Protocol.EvaluationPages.exchange_trace, Hydra.Protocol.EvaluationPages.page_exchange, Hydra.Protocol.PagedReportDelivery.trace_refines_prefix, Hydra.Protocol.EvaluationSettlement.release_requires_whole_attempt")
The network can deliver an arbitrary reply. An accepted page additionally has a typed response at the advanced cursor. Finite paths preserve attempt/source and advance by accepted report count; exhaustion retries hold the cursor fixed, halve the positive limit, and refine the local inbox without establishing name coverage.
:::

:::theorem "ordered-range-session" (parent := "remote-evaluation-protocol") (uses := "placement-caller-session, bounded-page-delivery-refinement, projected-dialogue") (lean := "Hydra.Protocol.RangeSession.page_exchange_iff, Hydra.Protocol.RangeSession.Complete.progress, Hydra.Protocol.RangeSession.crossed")
At report limit one, page acceptance equals both a legal page transition and a terminating projected exchange; matching transcripts pair consecutive byte ranges through the final byte, whereas separate transcripts can disagree on authority.
:::

{session_sequence HydraDocs.RangeDiagramData.orderedRanges "One reader accepts two replies for the same report. The three-byte prefix determines the next offset. The arrows show the caller’s observations assuming delivery."}

:::group "evaluation-settlement-protocol"
Evaluation observations and reservation settlement
:::

# Registering selected work before checkpointing
%%%
tag := "report-registration-protocol"
%%%

:::group "report-registration-protocol"
Evaluation-to-registration checkpoint
:::

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "bounded-page-delivery-refinement, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch.session, Hydra.Protocol.ReportMaterialization.exchange, Hydra.Protocol.ReportMaterialization.Ordered.session")
Set-based and ordered registration sessions requiring justified receipts or reconstruction evidence per selected intent before checkpointing.
:::

{session_table HydraDocs.SessionDiagramData.reportMaterializationTable "Report registration caller transitions"}

{session_table HydraDocs.SessionDiagramData.reportMaterializationOrderedTable "One ordered pass (omitting the selected list, keys and guard proofs)"}

:::theorem "report-registration-checkpoint" (parent := "report-registration-protocol") (uses := "report-registration-session, realization-registration-replay, mech-syntax") (lean := "Hydra.Protocol.ReportMaterialization.Batch.exchange_trace, Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace, Hydra.Controller.ReportMaterialization.Runtime.model_retry")
Reaching checkpoint requires ordered request/receipt/callback per occurrence (or reconstruction evidence in the set session), blocks on lost replies until exact retry recovers the generation, and projects to terminating synchronous endpoints.
:::

# Placement and reservation grants
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (lean := "Hydra.Protocol.RequestReply.caller, Hydra.Protocol.Placement.caller, Hydra.Protocol.Placement.Upload.Global.exchange")
Unary request–reply and paged upload sessions for snapshot placement advice.
:::

{session_table HydraDocs.SessionDiagramData.requestReplyTable "The request and reply session used for a placement call or a single range read"}

:::theorem "snapshot-placement-service" (parent := "placement-protocol") (uses := "placement-caller-session, snapshot-placement-validation, authority-call-retry") (lean := "Hydra.Protocol.Placement.Service.exchange_iff, Hydra.Protocol.Placement.Service.exists_maximumCardinality_iff, Hydra.Protocol.Placement.Upload.Global.exchange_trace, Hydra.Scheduler.Grpc.Upload.Refinement.read_delivers_retained")
A maximum-count exchange exists exactly when the snapshot accepts the empty plan. This existence theorem does not certify a particular solver response. Delivery from every planner cell equals producer admission plus snapshot validation; challenge-tagged load observations echo full nonblank scope and 32-byte tags, and finite uploads assemble ordered requests synchronously.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.placement "One completed placement exchange. The snapshot includes the supplied offers and held charges. Individual upload calls are omitted."}

{session_table HydraDocs.SessionDiagramData.placementUploadTable "A successful placement upload as seen by the caller. Append and Read advance their respective prefixes within a phase. Release is an attempt."}

:::group "reservation-grant-protocol"
Reservation and grant session
:::

{session_table HydraDocs.SessionDiagramData.reservationGrantTable "Planner reservation and grant transitions"}

:::theorem "reserved-grant-proposal" (parent := "reservation-grant-protocol") (uses := "atomic-reservation-and-grant, authority-call-retry") (lean := "Hydra.Controller.ReservationGrantTrace.Run.retains_proposal, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
Every submission, cut and response in a recorded run retains the same proposal. Given support for each returned response, the projected planner trace follows the reservation retry policy.
:::

:::theorem "reserved-grant-cut-replay" (parent := "reservation-grant-protocol") (uses := "reserved-grant-proposal, atomic-reservation-and-grant, authority-call-retry") (lean := "Hydra.Protocol.ReservationGrant.replay_after_cut, Hydra.Protocol.AuthorityCall.answered_observed, Hydra.Controller.GrantRecoveryTrace.retry")
An answered call requires a supported reply, which admits a synchronous exchange. A transport cut supplies no such evidence. When the comparison survives a cut, an exact retry returns its recorded receipt without changing the grant history.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.reservationGrant "The controller acts as planner. It sends one proposal and receives the grant authority’s result for that proposal. The local session above shows uncertainty and exact retry."}

# Completion and worker sessions

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionOnDemand "Completion read initiated by the caller"}
{choreography_sequence HydraDocs.ChoreographyDiagramData.completionAfterWake "Completion read after an advisory wake-up"}
{session_table HydraDocs.SessionDiagramData.completionSessionTable "Worker completion session transitions"}

:::theorem "recover-committed-completion" (parent := "protocols") (uses := "persistent-terminal-visibility, completion-preserves-decisions") (lean := "Hydra.Protocol.CompletionRecovery.recovered_read, Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Agent.ExecutionAuthority.CompletionExchange.paired")
Post-exposure reads return the decision and conflicting retries fail without mutation; completion requires the issued identity, and paired worker completion calls recover retries across cuts in the protected grant and decision history.
:::

# Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.session, Hydra.Protocol.WorkerControl.Exchange.exchange, Hydra.Protocol.WorkerControl.Scoped.session")
Per-dispatch command session, straight-line controller–worker choreography, and lineage-scoped route wrapper (origin vs destination).
:::

{worker_control_fsm "Phase-changing commands of the typed worker execution session"}

:::theorem "worker-control-exchange" (parent := "worker-control-protocol") (uses := "mech-syntax") (lean := "Hydra.Protocol.WorkerControl.Exchange.sound, Hydra.Protocol.WorkerControl.live_without_quiescence, Hydra.Controller.WorkerDispatch.Projected.advance_projection")
Terminating synchronous worker exchanges follow local steps in order (mismatched origins prevent completion); `Client.advance` projects to a phase-preserving Observe exchange, and positive `WorkerRoute.Check` results witness a fresh challenge and monotonic reading.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.workerObserve "One matched Observe at a single worker cache. Between the messages the worker reads its phase without changing it. The diagram shows only communications."}

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedAuthority "One delivered direct worker call. A refusal also completes both roles."}

:::theorem "named-authority-exchange" (parent := "worker-control-protocol") (uses := "authority-call-retry, worker-settlement-quiescence") (lean := "Hydra.Protocol.NamedAuthority.exchange_iff, Hydra.Protocol.NamedAuthority.served_claim, Hydra.Protocol.NamedAuthority.served_resolve")
A delivered answer is a normal return of this command at this route. A served claim uses the submitted claimant, matching history and scope, and the specified direct or instance-bound journal operation. A served resolution also reads a claimed or retired-claimed permission before submitting the outcome. A cut alone says nothing about commitment; the response type cannot authenticate a peer.
:::

:::theorem "managed-worker-recovery-traces" (parent := "worker-control-protocol") (uses := "worker-control-exchange") (lean := "Hydra.Protocol.WorkerControl.Managed.consumed_never_rearms, Hydra.Protocol.WorkerControl.Managed.settlement_requires_exact_evidence, Hydra.Protocol.WorkerControl.ColdResult.Readback.observed_success_iff")
No recovery trace rearms Start (even from stale caches); release requires exact quiescence evidence for attempt, occurrence, epoch, scope, and closed launch boundary, and cold readback yields evidence only for matching claim and work.
:::

# Resizing a named worker
%%%
tag := "worker-scaling-protocol"
%%%

:::group "warm-pool-sessions"
Worker pool sessions
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.contractWorker "Worker 7 has no charge. Grant count 3 guards closure and provider version v5 guards the write. The local clock read is hidden."}
{choreography_sequence HydraDocs.ChoreographyDiagramData.activateWorker "A fourth grant needs worker 7. The scaler requests one replica, observes a changed version with instance B ready and reopens launches for B."}

:::theorem "warm-pool-fleet-turn" (parent := "warm-pool-sessions") (uses := "mech-syntax") (lean := "Hydra.Sessions.Transcript.Routing.endpoint_projection, Hydra.Protocol.WarmPool.wrong_instance, Hydra.Protocol.WarmPool.Fleet.turn_result, Hydra.Protocol.WarmPool.Inspection.matched_iff")
Projection can also deliver a literal activation naming the wrong instance. The fleet model interleaves serial lane transcripts independently (`scaledDown` closes against grant count and provider version; `activated` checks version, desired replica, and serving instance before reopening); successful reads match a gate iff `desired = 1` and both name the same serving instance.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.baselinePoll "One successful poll. A new challenge can return the same interval as an earlier poll."}

# Dispatch reconciliation
%%%
tag := "dispatch-reconciliation-protocol"
%%%

:::group "reconciliation-protocol"
Inventory and per-generation reconciliation
:::

{session_table HydraDocs.SessionDiagramData.reconciliationTable "Reconciliation cycle transitions"}

:::theorem "dispatch-reconciliation-paths" (parent := "reconciliation-protocol") (uses := "grant-receipt-replay") (lean := "Hydra.Protocol.Reconciliation.Cycle.sessionPath, Hydra.Protocol.Reconciliation.Cycle.exchangeTrace, Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace, Hydra.Controller.ReconciliationTrace.Recorded.uncertain")
A cycle reads keys first. Its work branch preserves the generation and assignment on worker messages and derives the receipt from the supplied decision state, which can differ from the lookup state. Observed witnesses project to terminating endpoints in order. Losing the resolution reply leaves the transcript through submission, not evidence for or against a commit.
:::

# Replay, retention, and joint observation
%%%
tag := "receipt-handoff"
%%%

:::group "protocol-delivery-recovery"
Protocol delivery and replay
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.receiptHandoff "One projected exchange. Supplying a receiving reference requests observation only. The reply carries either an acknowledgment or a refusal."}

:::theorem "receipt-handoff-retry" (parent := "protocols") (uses := "authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.delivered_iff, Hydra.Protocol.ReceiptHandoff.install_cut, Hydra.Protocol.ReceiptHandoff.Retention.after_release")
Projected exchange acceptance requires the same subject and any supplied reference, leaving cuts before and after installation identical to the caller; release is irreversible along every trace and precludes positive decisions on fresh calls and retries.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedDelivery "Replay of one successful unpinned sender attempt. The probe returns .need, the publisher returns and the receiver confirms installation. The publisher can be a local callback. Its return alone says nothing about the receiving store."}

:::theorem "named-delivery-session" (parent := "protocols") (uses := "authority-call-retry, receipt-handoff-retry") (lean := "Hydra.Protocol.NamedDelivery.exchange_iff, Hydra.Protocol.NamedDelivery.perform_iff, Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery.recover")
Typed acknowledgments fix directory, worker key, and destination from root and closure metadata; probe confirmation and pinned observation require an active binding, installation completes absent/pending bindings, and release markers prevent confirmation and reinstallation.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jointObservation "One joint exchange. Here the recipient requires the whole selection at one cited receiving observation. The arrows omit the recipient’s evidence checks."}

:::theorem "joint-observation-exchange" (parent := "protocols") (uses := "authority-call-session, placement-caller-session") (lean := "Hydra.Protocol.JointObservation.delivered_iff, Hydra.Protocol.JointObservation.exchange_iff")
Endpoint termination with caller acceptance holds iff both traces carry the retained request and permitted reply in order and the caller accepts the certificate.
:::

:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock")
Two initial states admit identical finite traces, yet one replies to every request while the other can deadlock before replying; progress requires maximal executions under explicit fairness and transport assumptions.
:::
