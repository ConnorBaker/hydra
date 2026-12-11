import Cslib.Languages.Mech.Choreography.Basic
import Hydra.Controller.ReconciliationTrace
import Hydra.Controller.ReservationGrantTrace
import Hydra.Denotation.Delivery
import Hydra.Evaluator.ReportDelivery
import Hydra.Evaluator.ReportStream
import Hydra.Protocol.CompletionRecovery
import Hydra.Protocol.CompletionSession
import Hydra.Protocol.Discovery
import Hydra.Protocol.DiscoveryProjection
import Hydra.Protocol.EvaluationPages
import Hydra.Protocol.EvaluationStart
import Hydra.Protocol.JobsetGateway
import Hydra.Protocol.Placement
import Hydra.Protocol.Progress
import Hydra.Protocol.ReportMaterialization
import Hydra.Protocol.ReservationGrant
import Hydra.Protocol.WorkerControl
import HydraDocs.Diagrams.Render
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Protocols and sessions" =>
%%%
tag := "protocols"
%%%

A choreography describes communication across all roles. Endpoint projection gives each role a session that constrains its next send or receive and the state it reaches. A message can carry data such as a request generation or an assignment. The finite synchronous examples have checked traces. Connecting them to live asynchronous exchanges requires a model of repeated actions, message delivery, and failure recovery.

# Choreography model

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Prefix, Cslib.Languages.Mech.Choreography")
CSLib's Mech provides global syntax for participant-local computation, communication, and selection.
:::

The pinned CSLib module lists asynchronous communication and recursive procedure semantics among its limitations. CSLib also supplies general labelled transition systems and trace equivalence. The Mech paper establishes endpoint projection for its model, and the later Nyarlathotep calculus studies asynchronous endpoint projection and nondeterministic choices.
[CSLib Mech](https://api.cslib.io/docs/Cslib/Languages/Mech/Choreography/Basic.html) [CSLib TraceEq](https://api.cslib.io/docs/Cslib/Foundations/Semantics/LTS/TraceEq.html) [Mech](https://arxiv.org/html/2607.15174v1) [Nyarlathotep](https://arxiv.org/html/2611.24649v1)

# Discovery and early dispatch

:::definition "early-dispatch-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Discovery.admitBeforeFinish")
In one eligible path of the global workflow, the evaluator communicates a named job, the scheduler dispatches that job to a worker, and the evaluator then reports successful termination.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.discovery "Early dispatch sequence generated from the CSLib choreography"}

:::theorem "early-dispatch-endpoints" (parent := "protocols") (uses := "early-dispatch-exchange") (lean := "Hydra.Protocol.Discovery.project, Hydra.Protocol.Discovery.endpoints_programs")
Projection gives the evaluator a job send followed by a terminal selection. The scheduler receives the job, sends it to the worker, and then receives that selection. The worker receives the job. Projection covers the straight-line communication and selection constructs of this example.
:::

:::theorem "early-dispatch-trace" (parent := "protocols") (uses := "early-dispatch-endpoints") (lean := "Hydra.Protocol.Discovery.admitBeforeFinish_completeTrace, Hydra.Protocol.Discovery.admitBeforeFinish_tracePrefix")
For every initial store of participant-local values, the given synchronous endpoints admit a complete trace that delivers the evaluator's job to the scheduler and then to the worker before delivering the terminal selection. The worker retains the job value and the network ends in a terminal state. Every finite trace of those endpoints is a prefix of that same sequence. The labels describe the delivery of the job and terminal selection. Worker execution and evaluator process exit are separate runtime events.
:::

In a live workflow, an accepted job can be admitted as soon as its policy conditions hold, even while evaluation remains open. Evaluation can also finish before a dispatch, for example while capacity is unavailable.

## Reordered report delivery

:::group "discovery-delivery"
Discovery report delivery
:::

The receiver starts from the {ref "evaluation-interface"}[evaluation contract]. In the indexed representation, a producer invocation identifies the report sequence whose positions and terminal marker belong together. Resuming delivery over a new connection must preserve the original evaluation evidence and attribution of each report. A fresh producer run starts a distinct sequence even for the same effective inputs. Reusing evidence from an earlier evaluation is governed by the {bpref "evaluation-reuse"}[admissibility relation].

:::definition "ordered-report-projection" (parent := "discovery-delivery") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.ReportStream.EndMarker, Hydra.Evaluator.ReportStream.Reports, Hydra.Evaluator.ReportStream.Reports.project, Hydra.Evaluator.ReportStream.Reports.complete_iff")
One candidate remote receiver records compatible reports under positions within a single invocation. An end marker carries the terminal observation, an exclusive bound on report positions, and an optional coverage certificate. Projection exposes the accepted reports immediately. It seals the prefix when the marker is present and the received positions match its declared range.
:::

:::theorem "ordered-report-observations" (parent := "discovery-delivery") (uses := "ordered-report-projection, absence-requires-coverage") (lean := "Hydra.Evaluator.ReportStream.Reports.project_eq_of_positions, Hydra.Evaluator.ReportStream.Reports.lookup_present_of_received, Hydra.Evaluator.ReportStream.Reports.lookup_absent_iff, Hydra.Evaluator.ReportStream.Reports.lookup_not_absent_of_gap, Hydra.Evaluator.ReportStream.Reports.lookup_not_absent_of_out_of_range, Hydra.Evaluator.ReportStream.Reports.receive_replay, Hydra.Evaluator.ReportStream.Reports.project_after_complete")
At the same source and end marker, equal observations by position give the same projected prefix regardless of arrival order. A received job remains present when the marker or other reports are missing. Identical replay preserves the inbox. Once receipt is complete, further deliveries under the same marker preserve the projected prefix. Absence requires complete receipt, a missing answer for the name, and coverage of the name. A missing declared position or an out-of-range position prevents absence.
:::

An implementation of this receiver representation must establish invocation attribution, stable position and marker identity, a correct final bound, and valid coverage. It retains the end marker and uses its bound for later deliveries.

:::theorem "report-delivery-refinement" (parent := "discovery-delivery") (uses := "ordered-report-observations, accepted-report-preservation") (lean := "Hydra.Evaluator.ReportDelivery.State.initial_project, Hydra.Evaluator.ReportDelivery.State.step_refines, Hydra.Evaluator.ReportDelivery.State.run_refines, Hydra.Evaluator.ReportDelivery.State.report_replay")
For one invocation, the empty receiver denotes the initial prefix. Projecting the receiver after any finite history of report and marker deliveries agrees with folding its visible offers and seals through the prefix interface. A late delivery can offer an answer and then seal within the same step. An exact replay preserves the receiver and emits no action. The receiver keeps its first marker. The transport must establish that marker's provenance and coverage and bind each report to the same invocation.
:::

:::theorem "early-marker-with-report-gap" (parent := "discovery-delivery") (uses := "report-delivery-refinement") (lean := "Hydra.Evaluator.ReportDelivery.State.reordered_delivery_example")
In this history, position one arrives first, then the terminal marker, then a replay of position one. The received job is present and another covered name stays unknown. The missing position zero arrives last and makes absence observable for the covered name that still has no answer.
:::

## Starting a configured evaluator
%%%
tag := "evaluation-start-protocol"
%%%

:::group "evaluation-start-protocol"
Evaluation start and replay
:::

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationStart.Request, Hydra.Protocol.EvaluationStart.Reply, Hydra.Protocol.EvaluationStart.Phase, Hydra.Protocol.EvaluationStart.Message, Hydra.Protocol.EvaluationStart.caller")
The caller selects an immutable configured profile and supplies the invocation and attempt identity. It can require the configured binding to match an expected value. A reply can observe the first successful begin or an existing exact binding. A refusal distinguishes an unknown profile, a failed binding precondition, and an attempt already bound to different inputs. An unavailable reply and a transport cut each leave commitment uncertain. The caller can retry the exact request after either uncertainty.
:::

{session_fsm Hydra.Protocol.EvaluationStart.Phase Hydra.Protocol.EvaluationStart.Message "Evaluation start phases generated from the Lean message constructors"}

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session") (lean := "Hydra.Protocol.EvaluationStart.observes, Hydra.Protocol.EvaluationStart.recorded_binding, Hydra.Protocol.EvaluationStart.expected_binding_recorded, Hydra.Protocol.EvaluationStart.trace_keeps_request")
Given the supplied committed states, a first successful begin records the profile binding at the previously unbound attempt. An existing reply observes the same prior binding. Either accepted reply warrants the recorded binding and, when supplied, the exact expected binding. A failed binding precondition leaves the attempt unchanged. Every submission in a local trace retains the original request. Producer launch, liveness, and terminal outcome each require further observations.
:::

:::theorem "evaluation-start-cut-replay" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationStart.replay_after_cut")
If the exact binding is already recorded, the local session admits a call, a cut, an exact repeat, and a historical reply. This path needs the binding at the replay state. The cut by itself supplies no evidence about which call took effect.
:::

:::theorem "evaluation-start-exchange" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationStart.exchange, Hydra.Protocol.EvaluationStart.endpoints, Hydra.Protocol.EvaluationStart.exchange_trace")
Given a supported reply, the projected CSLib endpoints admit a synchronous trace that delivers the request and returns a reply for that received request. The caller retains the reply and both roles terminate. Retries and cuts belong to the separate caller session.
:::

:::theorem "evaluation-start-page-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationStart.report_page_matches_begin")
Take a reader cursor for the confirmed attempt and the binding from trusted profile configuration. A page accepted by that cursor cites the exact attempt and recorded binding. A reader can make this observation on a separate connection. Availability, retention, and termination remain observations of report delivery and the serving journal.
:::

:::theorem "evaluation-start-transport-refinement" (parent := "evaluation-start-protocol") (uses := "evaluation-start-exchange, evaluation-start-page-binding")
*Open correspondence.* Relate the {bpref "grpc-evaluation-start"}[native start service and client] to the begin relation. Establish the immutable binding for the configured key, authorization over the attempt, and correlation of a returned reply. A timeout or a locally generated failure status may leave the effect uncertain. Also relate the accepted report pages to the same journal binding across endpoints and failures.
:::

## Resuming remote evaluation reports
%%%
tag := "remote-evaluation-protocol"
%%%

:::group "remote-evaluation-protocol"
Remote evaluation report pages
:::

A reader can resume delivery from the {bpref "durable-evaluation-journal"}[evaluation journal] by requesting a bounded page for a specified attempt and starting position. A page may be empty while the attempt is open. A terminal marker can arrive before the reader has fetched every position in the declared count. The report count establishes the extent of that attempt's journaled sequence. An absence claim also needs independent {bpref "absence-requires-coverage"}[coverage evidence] for the name.

:::definition "remote-evaluation-page-session" (parent := "remote-evaluation-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationPages.Cursor, Hydra.Protocol.EvaluationPages.Accepts, Hydra.Protocol.EvaluationPages.Phase, Hydra.Protocol.EvaluationPages.Message, Hydra.Protocol.EvaluationPages.Path")
A pull requests a positive report limit at the reader's current position. An accepted page matches the attempt, attributed source, and starting position. Its reports have consecutive positions within the request limit. A repeated terminal marker agrees with the retained marker, and the page cannot advance past a known terminal count. The session distinguishes an unknown attempt, an offset ahead of the available prefix, and expiry by retention. A transport failure allows a retry from the same cursor.
:::

{session_fsm Hydra.Protocol.EvaluationPages.Phase Hydra.Protocol.EvaluationPages.Message "Remote report reader phases generated from the Lean message constructors"}

:::theorem "remote-evaluation-page-cursor" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationPages.Cursor.advance_cursor, Hydra.Protocol.EvaluationPages.Cursor.empty_running, Hydra.Protocol.EvaluationPages.Accepts.empty_drained, Hydra.Protocol.EvaluationPages.Path.preserves_cursor, Hydra.Protocol.EvaluationPages.Path.ended_drained")
A page advances the cursor by exactly the number of reports it carries. A finite session path preserves the attempt and source and never rewinds the cursor. An accepted empty page with no new or retained marker leaves the cursor ready for another pull. When the marker is known, an accepted empty page has reached its exclusive count. A marker received while the cursor is below that count leaves the reader ready to pull again.
:::

:::theorem "remote-evaluation-page-exchange" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationPages.exchange, Hydra.Protocol.EvaluationPages.project, Hydra.Protocol.EvaluationPages.endpoints, Hydra.Protocol.EvaluationPages.exchange_trace")
For one pull and a supplied journal reply, the projected CSLib endpoints admit a synchronous trace that delivers the exact attempt, position, and limit, then delivers the reply and stores it at the reader. Both endpoints terminate after these two communications. The typed session requires each accepted page to satisfy the outstanding request and represents a transport failure without a reply.
:::

A deployment must establish attempt attribution and retention, and relate actual native gRPC replies to the reader's accepted pages. Cursor recovery must account for which reports the reader has already accepted. Runtime fixtures are tracked in the {ref "verification"}[verification chapter].

## Registering selected work before checkpointing
%%%
tag := "report-registration-protocol"
%%%

:::group "report-registration-protocol"
Evaluation-to-registration checkpoint
:::

The first accepted binding for a name can justify a selection while evaluation is open if that binding is positive. Registration preserves its attempt, exact name, selection, and canonical report evidence. A {bpref "selection-registration-interface"}[registration receipt] identifies a completion generation. A grant remains subject to the current scheduling policy.

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "remote-evaluation-page-session, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch, Hydra.Protocol.ReportMaterialization.Phase, Hydra.Protocol.ReportMaterialization.Message, Hydra.Protocol.ReportMaterialization.Path")
For each intent selected from an accepted page, the batch supplies the cited report at its actual position and the caller's justification for that selection. A registration reply identifies the exact recorded intent. A lost reply leaves the effect of the request uncertain. Retained evidence that can reconstruct the exact intent also qualifies it for checkpointing. The checkpoint requires such evidence for every selected intent on the page.
:::

{session_fsm Hydra.Protocol.ReportMaterialization.Phase Hydra.Protocol.ReportMaterialization.Message "Report registration phases generated from the Lean message constructors"}

:::theorem "report-registration-checkpoint" (parent := "report-registration-protocol") (uses := "report-registration-session") (lean := "Hydra.Protocol.ReportMaterialization.Path.checkpoint_recoverable, Hydra.Protocol.ReportMaterialization.no_checkpoint_of_unrecoverable")
A finite local path from the initial phase to a checkpoint accounts for each selected intent by an exact recorded binding or retained reconstruction evidence. If a selected intent lacks both a recorded binding and retained evidence, the checkpoint is unreachable from that phase.
:::

:::theorem "report-registration-lost-reply" (parent := "report-registration-protocol") (uses := "report-registration-session, realization-registration-replay") (lean := "Hydra.Protocol.ReportMaterialization.lost_reply_then_replay")
Consider one intent already recorded at the authority, with no retained reconstruction evidence at the reader. Losing the reply leaves the reader without a checkpoint step. An exact retry returns the same generation and preserves the registry state. The reader can reach a checkpoint after it observes that receipt.
:::

:::theorem "report-registration-exchange" (parent := "report-registration-protocol") (uses := "report-registration-checkpoint, mech-syntax") (lean := "Hydra.Protocol.ReportMaterialization.Batch.session, Hydra.Protocol.ReportMaterialization.Message.payload, Hydra.Protocol.ReportMaterialization.exchange, Hydra.Protocol.ReportMaterialization.project, Hydra.Protocol.ReportMaterialization.Batch.exchange_trace")
Given a finite typed trace from the initial phase to a checkpoint, construct a choreography from its communicated payloads. The projected CSLib endpoints admit a synchronous run with the same communications in order, and all roles terminate. The communicated page and next cursor come from the batch. A lost reply or use of retained evidence is a local observation with no communication label.
:::

The Lean materializer returns its next cursor and report table after observing a receipt for each intent selected on the page. After an uncertain registration, a reader can retry from its previous state or reconstruct it by replaying retained pages. Replay needs the same selection and evidence for each canonical binding. Draining a sealed attempt closes the report table without adding coverage evidence.

A focused test records a binding at an in-memory authority, drops its reply, and replays the page to recover the original keys. Closing the table after a late producer failure preserves the accepted reports. See {ref "verification"}[runtime verification].

A deployment must establish that the authority preserves the recorded intents, that retained evidence survives the checkpoint's failure model, and that actual exchange histories satisfy the typed session.

## Discovery session refinement

:::theorem "discovery-session-refinement" (parent := "protocols") (uses := "early-job-admission, accepted-report-prefix, causal-policy")
*Open refinement.* Relate reports, terminal observations, and recovered endpoint state to the producer invocation and its evaluation evidence. Establish that the composition with admission and worker endpoints preserves the permitted discovery and dispatch observations across retries, reordering, and disconnections.
Each dispatch must cite membership and satisfy the policy at its decision point. Where controllers contend for capacity or assignment authority, connect a dispatch to the transition that consumes or transfers that authority. A progress proof needs eligibility, available realization workers, and fair scheduling.
:::

:::proof "discovery-session-refinement" (uses := "report-delivery-refinement")
*Proof plan.* Use the receiver refinement once the transport trace is interpreted as deliveries for one invocation. Justify the invocation and position identities, marker and coverage evidence, and preservation of receiver state through recovery. Connect the resulting offers to membership and admission. A separate progress argument needs the transport and scheduling assumptions.
:::

An executing worker needs access to each input when it consumes that input. A policy that requires a usable input closure also needs evidence of that closure in the worker's reading context. Staging before or after admission, realizing dependencies when needed, and reading from a remote store can each provide this access. A compatible cached result can satisfy work when the {ref "admission-interface"}[policy] accepts its evidence.

# Completion and worker sessions

:::definition "completion-exchange" (parent := "protocols") (uses := "mech-syntax, sequential-completion-history") (lean := "Hydra.Protocol.CompletionRecovery.exchange, Hydra.Protocol.CompletionRecovery.endpoints")
In this finite choreography, the caller can query the authority directly or after receiving an advisory wake-up. Both variants send the request generation and receive the authority's answer. Projection gives the caller, authority, and optional notifier their local programs.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionOnDemand "Completion read initiated by the caller"}

{choreography_sequence HydraDocs.ChoreographyDiagramData.completionAfterWake "Completion read after an advisory wake-up"}

:::theorem "completion-read-trace" (parent := "protocols") (uses := "completion-exchange") (lean := "Hydra.Protocol.CompletionRecovery.readTrace, Hydra.Protocol.CompletionRecovery.committedReadTracesAgree")
For either variant, the projected synchronous network admits a complete trace that returns the authoritative history's observation of the caller's actual request generation. If a later history preserves the earlier decisions, an independent read in the later history admits a trace returning the same committed result, regardless of whether the earlier trace included a wake-up.
:::

Commands, asynchronous calls, and polls can implement these read and recovery observations under the same history guarantees. An advisory wake-up can affect when a caller queries the authority. Progress after a missed wake-up requires eventual reconciliation and a responsive authority.

:::theorem "recover-committed-completion" (parent := "protocols") (uses := "persistence-contract, notification-contract, sequential-completion-history")
*Open refinement.* After a terminal commit is acknowledged or a terminal read exposes the decision, each subsequent authoritative read for that generation returns the observed decision, including after failures covered by the persistence contract. A conflicting retry leaves the committed outcome unchanged.
Eventual recovery requires a waiter that retries, eventual connectivity, and a responsive read with the required visibility. A missed or duplicate wake-up leaves these guarantees unchanged.
:::

:::proof "recover-committed-completion" (uses := "completion-preserves-decisions")
*Proof plan.* Use the preservation laws after relating recovery to a backend history that retains decisions exposed by authoritative operations and serves a read with the required visibility.
:::

:::definition "worker-completion-session" (parent := "protocols") (lean := "Hydra.Protocol.CompletionSession.Phase, Hydra.Protocol.CompletionSession.Message, Hydra.Protocol.CompletionSession.Path")
The local session for one assignment issues an identity and accepts a matching terminal report. A transition's message type carries its source and target phases. The identity can include the request generation and its assignment. Queries and identical retries observe the recorded phase in the surrounding protocol.
:::

{session_fsm Hydra.Protocol.CompletionSession.Phase Hydra.Protocol.CompletionSession.Message "Worker completion session generated from the Lean phase and message constructors"}

Each box represents a phase constructor. Each arrow comes from the source and target indices of a message constructor. The types carry the assignment identity and outcome, and the {bpref "worker-completion-paths"}[checked paths] establish which identities the messages can connect.

:::theorem "worker-completion-paths" (parent := "protocols") (uses := "worker-completion-session") (lean := "Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Protocol.CompletionSession.completion_keeps_identity, Hydra.Protocol.CompletionSession.completion_path, Hydra.Protocol.CompletionSession.completion_path_middle, Hydra.Protocol.CompletionSession.terminal_has_no_path")
The two-step path reaches completion after issuing the identity carried by the report. There is no direct transition from ready to completed, and every intermediate phase of a path to completion carries that same assignment. The completed phase has no outgoing transition path. Authenticating the worker and retaining authoritative assignment state are obligations of the surrounding protocol.
:::

:::theorem "completion-session-refinement" (parent := "protocols") (uses := "completion-read-trace, worker-completion-paths, guarded-outcome-refinement, assignment-grant-recovery")
*Open refinement.* Relate authenticated runtime calls and replies to the request and result history across disconnects, retries, conflicting reports, and replacement assignments. Account for correlation between each call and its interpreted identity and receipt. Establish that recovery can retrieve the original durable grant and terminal answer under the persistence, notification, and transport assumptions. Establish eventual dispatch and response separately under assumptions on the live services and retrying participants.
:::

:::proof "completion-session-refinement" (uses := "recover-committed-completion")
*Proof plan.* Relate the history returned after reconnection to the durable completion committed before the read. The history determines the terminal result.
:::

## Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Command, Hydra.Protocol.WorkerControl.Evidence, Hydra.Protocol.WorkerControl.Step, Hydra.Protocol.WorkerControl.Trace")
One exact held dispatch scopes this local session. Commands can bind, start, observe, propose completion, revoke, seek quiescence, or settle. An observation or a logical completion leaves the execution phase unchanged. A positive quiescence step carries evidence about the entire attempt from its execution boundary.
:::

:::theorem "worker-control-verified-settlement" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.verified_settlement_trace")
With an explicit positive quiescence observation for the fixed attempt, there is a trace from a held dispatch to settlement. It binds, starts, repeats the exact start, observes the action, handles logical completion, and revokes. The quiescence step precedes release of the hold.
:::

:::theorem "worker-control-live-without-quiescence" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.live_without_quiescence")
When the starting execution may still be active and no positive physical observation is available, every finite typed trace leaves it potentially active and charged. Logical completion, revocation, and a settlement command without that observation leave the hold charged.
:::

The {bpref "grpc-worker-control"}[native worker] shares these commands and evidence. The {bpref "worker-execution-refinement"}[execution correspondence] must relate observed gRPC replies and external work to the same execution identity, establish whole-attempt quiescence, and account for recovery after worker loss.

# Advisory placement exchange
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (uses := "placement-snapshot-interface") (lean := "Hydra.Protocol.Placement.Phase, Hydra.Protocol.Placement.Message, Hydra.Protocol.Placement.caller")
One logical placement invocation retains its complete snapshot through the exchange. The caller can decline the request before invoking the planner. After attempting the call, it can observe a transport cut, an unsuccessful call status, an invalid reply, or a plan accepted by the validator for that snapshot. A cut ends this exchange without an observed reply. The caller can start a fresh advisory exchange and choose which snapshot to submit.
:::

{session_fsm Hydra.Protocol.Placement.Phase Hydra.Protocol.Placement.Message "Placement caller phases generated from the Lean message constructors"}

:::theorem "accepted-placement-exchange" (parent := "placement-protocol") (uses := "placement-caller-session, snapshot-placement-validation") (lean := "Hydra.Protocol.Placement.accepted_trace, Hydra.Protocol.Placement.response_trace, Hydra.Protocol.Placement.plan_trace")
An accepted CSLib caller trace for one logical invocation has exactly two events. It records submission of the complete original snapshot and acceptance of a plan that passes validation against that snapshot. Every plan passing that check yields such a trace, including a successful result of the reference planner. A copied snapshot identifier alone cannot establish that its offers and held charges match the original observation.
:::

:::theorem "grpc-placement-session-refinement" (parent := "placement-protocol") (uses := "accepted-placement-exchange, grpc-snapshot-planner")
*Open correspondence.* Relate a native gRPC caller's preflight checks, request, transport result, status, and validated reply to this typed trace. The gRPC channel can produce an unsuccessful status locally and can make multiple transport attempts through retries or hedging. Interpret the result of the logical invocation and attribute an accepted reply to the snapshot that supplied its offers and baseline charges. Authority checks current eligibility, assignment, and capacity at the separate {bpref "reserved-grant-planner-session"}[reservation and grant exchange].
:::

# Planner reservation and grant
%%%
tag := "reservation-grant-protocol"
%%%

:::group "reservation-grant-protocol"
Reservation and grant session
:::

:::definition "reserved-grant-planner-session" (parent := "reservation-grant-protocol") (uses := "atomic-reservation-and-grant, ambiguous-grant-retry") (lean := "Hydra.Protocol.ReservationGrant.Phase, Hydra.Protocol.ReservationGrant.Message, Hydra.Protocol.ReservationGrant.planner")
The planner submits one proposal containing a generation, operation identity, expected assignment, claimant, and placement. A reservation refusal leaves the comparison unrecorded. A transport cut leaves its effect uncertain. The planner can retry either outcome with the same proposal. Observing a grant result ends this session. Settling a prepared proposal requires its recorded comparison receipt. A conflict or claimant mismatch reports a problem recovering that receipt.
:::

{session_fsm Hydra.Protocol.ReservationGrant.Phase Hydra.Protocol.ReservationGrant.Message "Planner reservation and grant phases generated from the Lean message constructors"}

:::theorem "reserved-grant-planner-trace" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session") (lean := "Hydra.Protocol.ReservationGrant.trace_preserves_proposal, Hydra.Protocol.ReservationGrant.trace_events_keep_proposal, Hydra.Protocol.ReservationGrant.answered_observed")
Every phase and event in a finite planner trace keeps the original proposal. A trace from ready to answered establishes the supplied observation relation for that exact proposal and result.
:::

:::theorem "reserved-grant-cut-replay" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, atomic-reservation-and-grant") (lean := "Hydra.Protocol.ReservationGrant.observes, Hydra.Protocol.ReservationGrant.replay_after_cut")
When the authority state retains the exact comparison across a cut, resubmitting the original proposal returns that recorded receipt and preserves the authority state. The typed trace distinguishes the first call, its uncertain result, the exact retry, and the answer.
:::

:::theorem "reserved-grant-exchange" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, mech-syntax") (lean := "Hydra.Protocol.ReservationGrant.exchange, Hydra.Protocol.ReservationGrant.endpoints, Hydra.Protocol.ReservationGrant.exchange_trace")
Given a valid reply, the projected CSLib endpoints admit a synchronous trace that delivers the proposal and returns an answer constrained by that received proposal. The planner retains the answer, and both roles terminate. This exchange covers one call with a reply.
:::

:::theorem "reserved-grant-runtime-trace" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, unit-reserved-completion-store") (lean := "Hydra.Controller.ReservationGrantTrace.run, Hydra.Controller.ReservationGrantTrace.Run.retry, Hydra.Controller.ReservationGrantTrace.Run.events, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
The wrapper sends the proposal through one bound authority handle and records the result or I/O error. When the caller retries after a refusal or uncertainty, it sends that same call. The resulting events form a typed local trace if the caller supplies the observation premise for each returned reply. A cut needs no reply witness and leaves the timing of any commitment unknown.
:::

Relating these replies to one advancing authoritative history under concurrent calls or writer promotion remains an adapter obligation. Recovery after planner process loss also needs access to the original proposal and authority scope. The {bpref "grant-proposal-journal-interface"}[proposal journal contract] specifies retention at that boundary.

# Dispatch reconciliation
%%%
tag := "dispatch-reconciliation-protocol"
%%%

:::group "reconciliation-protocol"
Inventory and per-generation reconciliation
:::

A reconciler that has lost its hints can read the {bpref "current-grant-discovery-interface"}[current-grant inventory]. The reply identifies eligible generations in its scope at one committed state. A successful empty inventory establishes that no generation in the scope was eligible at that state. A failed read supplies an error observation.

Each selected key is looked up through the {bpref "recoverable-completion-store"}[completion interface]. The lookup can observe a replacement assignment or a generation with no remaining dispatch. An exact retry of a committed grant by the original claimant retrieves the {bpref "grant-receipt-replay"}[historical receipt] and leaves the {bpref "current-dispatch-keys"}[current inventory] unchanged.

:::definition "dispatch-reconciliation-session" (parent := "reconciliation-protocol") (uses := "current-grant-discovery-interface, recoverable-completion-store, worker-completion-session") (lean := "Hydra.Protocol.Reconciliation.Phase, Hydra.Protocol.Reconciliation.Message, Hydra.Protocol.Reconciliation.Path, Hydra.Protocol.Reconciliation.Cycle, Hydra.Protocol.Reconciliation.Cycle.exchange, Hydra.Protocol.Reconciliation.Cycle.endpoint")
The local session correlates a selected generation with the inventory reply, then correlates its dispatch, worker report, and guarded resolution. An inventory or dispatch read can fail, and a failed resolution leaves its effect uncertain. The finite synchronous choreography uses separately supplied authority states at inventory, lookup, and resolution. A branch starts from a successful inventory read and can stop after receiving keys, receive an absent dispatch for a listed key, or submit a matching worker report and receive a decision receipt.
:::

{session_fsm Hydra.Protocol.Reconciliation.Phase Hydra.Protocol.Reconciliation.Message "Reconciliation phases generated from the Lean message constructors"}

:::theorem "dispatch-reconciliation-paths" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session") (lean := "Hydra.Protocol.Reconciliation.Cycle.listed_has_dispatch, Hydra.Protocol.Reconciliation.Cycle.sessionPath, Hydra.Protocol.Reconciliation.ready_requests_keys, Hydra.Protocol.Reconciliation.read_failure_stops, Hydra.Protocol.Reconciliation.Cycle.endpoint_projection, Hydra.Protocol.Reconciliation.Cycle.exchangeTrace")
A listed key had a dispatch at the inventory observation. Each permitted follow-up yields a typed path for the supplied lookup and decision states. A successful lookup with no dispatch ends at the no-dispatch phase. The work branch uses the same generation and assignment in its worker messages and carries the exact result of guarded resolution, including stale authority or an already committed result. A failed read stops the local path. A fresh cycle starts by requesting keys. Each role's endpoint is the projection of the finite choreography, and their synchronous composition admits the specified trace with all roles terminating.
:::

## Correspondence with an observed sweep

:::definition "dispatch-reconciliation-observations" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, bounded-dispatch-reconciliation") (lean := "Hydra.Controller.ReconciliationTrace.Observation, Hydra.Controller.ReconciliationTrace.run, Hydra.Controller.ReconciliationTrace.normalizeScope, Hydra.Controller.ReconciliationTrace.normalize, Hydra.Controller.ReconciliationTrace.Witness")
The instrumented sweep records inventory and dispatch calls and replies, entry to the work callback, evidence acceptance, and guarded resolution calls and replies. Observations for different generations can interleave. The scope checker distinguishes a successful inventory, including an empty reply, from a read failure. The per-key checker validates the observed order and correlation of the selected key, dispatch, and resolution arguments. On success the checker returns a typed path and phase, interpreting accepted evidence as the report step for that assignment. A callback that stops before evidence acceptance can leave an assigned prefix. The sweep result retains worker and evidence failures. A resolution reply retains the exact receipt. A resolution I/O error yields an uncertain phase.
:::

:::theorem "dispatch-reconciliation-observed-trace" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-observations") (lean := "Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace")
Project the choreography formed from the witness's observed payloads. The synchronous endpoints admit a finite trace with those labels in order and terminate. An attempted call appears as a request payload. An I/O error contributes no successful reply payload, and the local path carries the failure phase.
:::

The {ref "verification"}[verification chapter] describes the bounded sweep fixture and its checks for stale and committed receipts, a missing dispatch, and a successful empty inventory.

The deployment supplies the scoped authority and establishes who may act for a recorded claimant. A worker's evidence is accepted under the supplied policy. Relating the observed calls and their effects to one permitted advancing authoritative history across asynchronous executions remains a {bpref "completion-session-refinement"}[protocol obligation]. Preserving that history across writer promotion requires a {bpref "database-failover-refinement"}[separate refinement].

# Replay and delivery recovery

:::group "protocol-delivery-recovery"
Protocol delivery and replay
:::

A delivery protocol reconstructs pending obligations and associates acknowledgments with committed occurrences. An advisory wake-up can help a consumer decide when to look for pending work.

:::theorem "delivery-record-refinement" (parent := "protocol-delivery-recovery") (uses := "dispatch-obligation") (lean := "Hydra.Delivery.Journal.recover, Hydra.Delivery.Journal.recover_record, Hydra.Delivery.Journal.recover_acknowledge, Hydra.Delivery.Journal.recover_applyChanges")
Interpret occurrence and acknowledgment records as the explicit pending set of unacknowledged occurrences together with the acknowledgment records. Computing this interpretation after a record or acknowledgment operation agrees with applying the corresponding operation to the explicit representation. The equation extends to every finite sequence of those operations.
:::

Acknowledging an unrecorded occurrence leaves the journal's acknowledgment set unchanged. A protocol that receives an acknowledgment early can preserve it until the occurrence is visible or recover it by retry. Under a per-occurrence delivery contract, evidence of partial batch success can discharge each occurrence it covers. An atomic batch can discharge them together when its acknowledgment covers every occurrence.

:::theorem "replay-unacknowledged-delivery" (parent := "protocol-delivery-recovery") (uses := "notification-contract, recoverable-dispatch, delivery-record-refinement")
*Open refinement.* State which occurrence and acknowledgment records survive the covered failures. A claim can record a durable occurrence identity or commit durable information that determines it. Show that recovery returns the same outstanding occurrences and acknowledgments as the model, including when a crash occurs between applying the external effect and recording its acknowledgment.
The {bpref "exactly-once-recovery-counterexample"}[recovery counterexample] shows that a pending obligation is compatible with either an unapplied effect or an applied effect whose acknowledgment was lost. If the destination must apply each effect once, relate the retry key to its deduplication state and specify the failures that state survives.
Reassignment changes dispatch eligibility. Acknowledgments still need evidence of the corresponding effect. Progress applies to outstanding obligations that remain owed and eligible.
:::

# Jobset gateway
%%%
tag := "jobset-gateway-protocol"
%%%

:::group "jobset-gateway-protocol"
Jobset gateway exchanges
:::

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "jobset-trigger-coalescing") (lean := "Hydra.Jobset.Command, Hydra.Protocol.JobsetGateway.Reply, Hydra.Protocol.JobsetGateway.Phase, Hydra.Protocol.JobsetGateway.Message, Hydra.Protocol.JobsetGateway.caller")
One logical invocation lists jobsets, reads one named jobset, or submits a trigger for an exact name, force flag, and optional occurrence identity. A returned list can be empty. A read can observe an unknown jobset or a configured jobset with no latest run. The latest run carries the evaluator outcome separately from each build observation. A process-local acceptance identifies a new or reused active run. A durable registration identifies a stored occurrence or its exact replay. The common reply also distinguishes an unknown or disabled jobset, a required or conflicting occurrence identity, and exhaustion.
:::

{session_fsm Hydra.Protocol.JobsetGateway.Phase Hydra.Protocol.JobsetGateway.Message "Jobset gateway caller phases generated from the Lean message constructors"}

:::theorem "jobset-gateway-replies" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session") (lean := "Hydra.Protocol.JobsetGateway.detail_matches, Hydra.Protocol.JobsetGateway.response_trace, Hydra.Protocol.JobsetGateway.cut_trace, Hydra.Protocol.JobsetGateway.cut_ends")
A present jobset detail names the exact project and jobset requested. A delivered result, including an unavailability response, completes the two-event local exchange. A transport cut yields a request attempt with no observed reply and ends the local session. Either failure can leave the effect of a trigger uncertain.
:::

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.JobsetGateway.exchange, Hydra.Protocol.JobsetGateway.endpoints, Hydra.Protocol.JobsetGateway.exchange_trace")
Given a valid observation of the requested operation, the projected CSLib endpoints admit a complete synchronous trace. The gateway receives the command and sends the observation for that command. The caller retains the response, and both roles terminate.
:::

:::theorem "jobset-gateway-transport-refinement" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-replies, jobset-gateway-exchange")
*Open correspondence.* Relate commands and replies at the {bpref "jobset-web-gateway"}[HTTP gateway] to the typed exchange, including the caller's authorization for a forced trigger and the gateway's observation at the action. A gRPC adapter can carry the same observations once it establishes that correspondence. After a lost reply, an anonymous trigger can coalesce with an active run or start a new run. Recovery of a durable registration uses the original occurrence identity and exact request. Recovering run observations across service restart depends on the service's persistence contract.
:::

# Progress

Trace inclusion checks safety of visible interactions. A progress claim also accounts for maximal executions, including deadlock and divergence, under explicit transport and fairness assumptions.
[Lynch and Tuttle, Input/Output Automata](https://groups.csail.mit.edu/tds/i-o-automata.html)

:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock")
Two initial states of a labelled transition system have the same finite traces. Every request transition from one enables a reply. A request transition from the other can reach a terminal state without replying.
:::

The {bpref "scheduler-progress"}[scheduler progress obligation] connects those assumptions to eligibility, capacity, and service for outstanding work.
