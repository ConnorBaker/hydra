import Cslib.Languages.Mech.Choreography.Basic
import Hydra.Agent.ExecutionAuthority.Caches
import Hydra.Agent.ExecutionAuthority.Report
import Hydra.Agent.NamedAuthority.Grpc
import Hydra.Controller.NamedDelivery.Grpc
import Hydra.Controller.NamedEvaluationMaterialization.Prior
import Hydra.Controller.NamedEvaluationMaterialization.Visit
import Hydra.Controller.Planning.Baseline.Grpc.Exchange
import Hydra.Controller.ReconciliationTrace
import Hydra.Controller.ReportMaterialization.History
import Hydra.Controller.ReportMaterialization.Interrupted
import Hydra.Controller.ReportMaterialization.Inventory
import Hydra.Controller.ReportMaterialization.LostReply
import Hydra.Controller.ReportMaterialization.Resumed
import Hydra.Controller.ReportMaterialization.Runtime
import Hydra.Controller.ReportMaterialization.Streaming.Pass
import Hydra.Controller.ReservationGrantTrace
import Hydra.Controller.WorkerDispatch
import Hydra.Controller.WorkerDispatch.Projected
import Hydra.Denotation.Delivery
import Hydra.Evaluator.ReportDelivery
import Hydra.Evaluator.ReportStream
import Hydra.Protocol.AsyncEvaluationStart
import Hydra.Protocol.AuthorityCall
import Hydra.Protocol.CompletionRecovery
import Hydra.Protocol.CompletionRecovery.Persistence
import Hydra.Protocol.CompletionSession
import Hydra.Protocol.Dialogue
import Hydra.Protocol.Discovery
import Hydra.Protocol.DiscoveryProjection
import Hydra.Protocol.EvaluationPages
import Hydra.Protocol.EvaluationPrelaunch
import Hydra.Protocol.EvaluationRecovery
import Hydra.Protocol.EvaluationSettlement
import Hydra.Protocol.EvaluationShard
import Hydra.Protocol.EvaluationStart
import Hydra.Protocol.EvaluationSweeps
import Hydra.Protocol.EvaluationSweeps.Causality
import Hydra.Protocol.JointObservation
import Hydra.Protocol.JobsetGateway
import Hydra.Protocol.JobsetRegistration
import Hydra.Protocol.JobsetRegistration.Promotion
import Hydra.Protocol.JobsetRegistration.Service
import Hydra.Protocol.JobsetRegistryRead
import Hydra.Protocol.JobsetRegistryRead.Registration
import Hydra.Protocol.NamedAuthority
import Hydra.Protocol.NamedAuthority.Rebind
import Hydra.Protocol.NamedAuthority.Staging
import Hydra.Protocol.NamedDelivery
import Hydra.Protocol.PagedReportDelivery
import Hydra.Protocol.Placement
import Hydra.Protocol.Placement.Scope
import Hydra.Protocol.Placement.Service
import Hydra.Protocol.PlacementUpload
import Hydra.Protocol.PlacementUpload.Global
import Hydra.Protocol.PlacementUpload.Session
import Hydra.Protocol.Progress
import Hydra.Protocol.RangeSession
import Hydra.Protocol.RangeSession.Global
import Hydra.Protocol.ReportMaterialization
import Hydra.Protocol.ReportMaterialization.Ordered
import Hydra.Protocol.ReceiptHandoff
import Hydra.Protocol.ReceiptHandoff.Retention
import Hydra.Protocol.RequestReply
import Hydra.Protocol.ReservationGrant
import Hydra.Protocol.ShardDelegation
import Hydra.Controller.WarmPool.PressureTrace
import Hydra.Protocol.WarmPool
import Hydra.Protocol.WarmPool.Fleet
import Hydra.Protocol.WarmPool.Inspection
import Hydra.Protocol.WorkerControl
import Hydra.Protocol.WorkerControl.ColdResult
import Hydra.Protocol.WorkerControl.Exchange
import Hydra.Protocol.WorkerControl.Scoped
import Hydra.Scheduler.Grpc.Upload
import Hydra.Web.Http
import HydraDocs.Diagrams.RangeData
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

A build succeeded. Can a caller use both outputs now? A {bpref "worker-completion-session"}[completion session] checks which assignment a report answers. A {ref "receipt-handoff"}[receiving registry] can confirm one retained output. The {ref "joint-observation-protocol"}[joint check] requires both outputs in one receiving view. To use them now, establish that the view still applies.

A *choreography* describes communication across roles. *Endpoint projection* turns it into a program for each role. A *local session* describes the moves one participant can make and the evidence each move requires. Some sessions are specified directly.

Start with the {ref "protocol-guide"}[protocol questions]. For code paths, see {ref "component-guide"}[the component guide]. For commands and listeners, see {ref "lean-grpc-endpoints"}[the deployed endpoints].

# Which exchanges are checked?
%%%
tag := "protocol-guide"
%%%

:::table +header
* * Question
  * What Lean checks
  * What the deployment must supply
* * Did a {ref "jobset-gateway-protocol"}[trigger] commit before the reply was lost?
  * A cut leaves this uncertain. A {bpref "protected-registration-read"}[protected registration] survives replay.
  * The {bpref "native-trigger-registry-refinement"}[registry history] and authority serving each read.
* * Can a {ref "remote-evaluation-protocol"}[report] arrive before Start answers?
  * Yes. The {bpref "evaluation-report-before-start-reply"}[order of journal operations] determines what a retry can confirm.
  * A {bpref "retained-report-protected-history"}[common journal history] for the reads and calls.
* * When can a {ref "report-registration-protocol"}[reader checkpoint]?
  * The {bpref "ordered-report-checkpoint"}[ordered pass] accounts for every selected occurrence.
  * Correct selection and durable bindings across {bpref "ordered-runtime-retry"}[page retries].
* * Does a {ref "placement-protocol"}[plan] authorize launch?
  * No. A {bpref "snapshot-placement-service"}[valid proposal] supplies advice.
  * A separate {ref "reservation-grant-protocol"}[grant] and exclusive launch permission.
* * Which {ref "worker-control-protocol"}[worker] answered?
  * A {bpref "worker-advance-projection"}[matched observation] describes one cache.
  * A {bpref "controller-worker-trace-refinement"}[dispatch history] connecting calls across replacements.
* * Can a {ref "worker-scaling-protocol"}[standby] take work?
  * The {bpref "warm-pool-activation"}[activation trace] identifies an instance.
  * A trustworthy provider and a {bpref "named-instance-claim"}[claim for that instance].
* * Can two {ref "receipt-handoff"}[independent receipts] establish joint availability?
  * No. The {bpref "joint-observation-exchange"}[joint caller] checks one certificate for its selection.
  * Evidence that the {bpref "joint-capture-transfer"}[receiving view] is coherent and covers every root.
:::

## Reading a proof and its diagram

A synchronous trace can show how a call succeeds. To learn what *every* accepted reply guarantees, look for the caller’s acceptance rule and the assumptions on the service. For example, the {bpref "projected-dialogue"}[range and upload projections] start from one shared transcript. The applications separately check which transcripts are admissible.

Phase diagrams hide payloads and proofs. The {bpref "placement-upload-session"}[upload diagram] shows a Finish arrow, but the caller can take it only after sending every input row. Likewise, the {bpref "worker-scoped-trace"}[route projection] filters an already legal trace and requires aligned routing.

A transport acknowledgment can leave the effect uncertain. An implementation must relate its observations to the logical calls, including scope, order and recovery after interruption. The {ref "protocol-progress"}[progress question] asks whether a waiting caller will ever get an answer.

# Choreography model

:::group "protocols"
Choreography and endpoint sessions
:::

:::definition "mech-syntax" (parent := "protocols") (lean := "Cslib.Languages.Mech.Prefix, Cslib.Languages.Mech.Choreography")
CSLib's Mech provides global syntax for participant-local computation, communication, and selection.
:::

The pinned CSLib module lists asynchronous communication and recursive procedure semantics among its limitations. CSLib also supplies general labelled transition systems and trace equivalence. The Mech paper establishes endpoint projection for its model, and the later Nyarlathotep calculus studies asynchronous endpoint projection and nondeterministic choices.
[CSLib Mech](https://api.cslib.io/docs/Cslib/Languages/Mech/Choreography/Basic.html) [CSLib TraceEq](https://api.cslib.io/docs/Cslib/Foundations/Semantics/LTS/TraceEq.html) [Mech](https://arxiv.org/html/2607.15174v1) [Nyarlathotep](https://arxiv.org/html/2611.24649v1)

:::theorem "projected-dialogue" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.Dialogue.exchange, Hydra.Protocol.Dialogue.project, Hydra.Protocol.Dialogue.endpoint, Hydra.Protocol.Dialogue.endpoint_projection, Hydra.Protocol.Dialogue.network, Hydra.Protocol.Dialogue.trace, Hydra.Protocol.Dialogue.residual, Hydra.Protocol.Dialogue.completed_trace")
Fix a finite list of messages and the sender of each value. Project this same list onto the client and the service. From any initial stores, the synchronous network admits a terminating trace that communicates every message in order.

Every finite run communicates a prefix and leaves the two programs for the remaining suffix. The prefix can end between a request and its reply. If both programs terminate, the trace contains exactly the prescribed communications.
:::

Even an invalid transcript admits this literal exchange. A receive instruction stores a value without comparing it to the expected one. The {bpref "projected-range-session"}[range example] shows what happens when the two roles use different transcripts.

## What survives a lost reply?

:::theorem "authority-call-exchange" (parent := "protocols") (uses := "mech-syntax") (lean := "Hydra.Protocol.AuthorityCall.exchange, Hydra.Protocol.AuthorityCall.endpoints, Hydra.Protocol.AuthorityCall.serviceLts, Hydra.Protocol.AuthorityCall.service_trace, Hydra.Protocol.AuthorityCall.service_completed_trace, Hydra.Protocol.AuthorityCall.endpointLts, Hydra.Protocol.AuthorityCall.exchange_trace, Hydra.Protocol.AuthorityCall.completed_trace")
A service relation specifies which replies are possible for each request. For any initial service cell, each permitted reply admits a terminating synchronous exchange. Every terminating exchange sends the original request and a permitted reply citing that same request. The client retains the reply and the service retains the request.

Fixing an authority state and a deterministic operation fixes the reply. The service cell alone cannot establish that the authority committed the successor state.
:::

:::theorem "authority-call-retry" (parent := "protocols") (lean := "Hydra.Protocol.AuthorityCall.caller, Hydra.Protocol.AuthorityCall.network, Hydra.Protocol.AuthorityCall.trace_projection, Hydra.Protocol.AuthorityCall.cut_hides_application, Hydra.Protocol.AuthorityCall.recovered_reply_trace, Hydra.Protocol.AuthorityCall.delivered_at")
The retry model keeps the exact request across a cut. Hiding application and permitted authority changes during disconnection projects every finite network trace to a legal caller trace. Cutting before application and cutting after application expose the same call and cut. After a lost reply, a permitted recovery followed by a retry that leaves the recovered state unchanged can deliver the retry’s reply. Equality with the original reply requires additional evidence.

For every answer delivered from a ready or uncertain connection, some prior authority state computes both that answer and the actual final state. This prior state is reachable from the initial authority by a finite sequence of applications of the retained request and permitted authority changes. The sequence gives a reachability bound. It need not identify which calls took effect.
:::

# Jobset gateway
%%%
tag := "jobset-gateway-protocol"
%%%

:::group "jobset-gateway-protocol"
Jobset gateway exchanges
:::

A trigger crosses two boundaries. The gateway checks the shape of the answer. The registry must preserve the binding that justifies it. See the {ref "scheduled-cross-host-checks"}[lost HTTP reply test] for a retry across a gateway restart.

:::definition "jobset-gateway-session" (parent := "jobset-gateway-protocol") (uses := "jobset-trigger-coalescing") (lean := "Hydra.Jobset.Command, Hydra.Protocol.JobsetGateway.Reply, Hydra.Protocol.JobsetGateway.Phase, Hydra.Protocol.JobsetGateway.Message, Hydra.Protocol.JobsetGateway.caller")
One logical invocation lists jobsets, reads one named jobset, or submits a trigger for an exact name, force flag, and optional occurrence identity. A returned list can be empty. A read can observe an unknown jobset or a configured jobset with no latest run. The latest run carries the evaluator outcome separately from each build observation. The trigger result can report a process-local acceptance of a new or reused active run, or a durable registration with a replay flag. The common reply also distinguishes an unknown or disabled jobset, a required or conflicting occurrence identity, and exhaustion.
:::

{session_fsm Hydra.Protocol.JobsetGateway.Phase Hydra.Protocol.JobsetGateway.Message "Jobset gateway caller phases generated from the Lean message constructors"}

:::theorem "jobset-gateway-replies" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session") (lean := "Hydra.Protocol.JobsetGateway.detail_matches, Hydra.Protocol.JobsetGateway.response_trace, Hydra.Protocol.JobsetGateway.cut_trace, Hydra.Protocol.JobsetGateway.cut_ends")
A present detail in a typed read reply names the exact project and jobset requested. The adapter must establish those equalities for a detail returned by the service. A delivered result, including an unavailability response, completes the two-event local exchange. A transport cut yields a request attempt with no observed reply and ends the local session. Either failure can leave the effect of a trigger uncertain.
:::

:::theorem "jobset-gateway-exchange" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-session, mech-syntax") (lean := "Hydra.Protocol.JobsetGateway.Observes, Hydra.Protocol.JobsetGateway.exchange, Hydra.Protocol.JobsetGateway.endpoints, Hydra.Protocol.JobsetGateway.exchange_trace")
Given a command and response satisfying the supplied observation relation, the projected CSLib endpoints admit a complete synchronous trace. The gateway receives the command and sends the observation for that command. The caller retains the response, and both roles terminate.
:::

All triggers share the same result type. On its own it permits a response claiming a durable replay even for an anonymous trigger. The HTTP adapter checks the reply against the decoded command before serialization.

:::theorem "jobset-gateway-checked-reply" (parent := "jobset-gateway-protocol") (uses := "jobset-gateway-replies, jobset-gateway-exchange") (lean := "Hydra.Web.Http.dispatch, Hydra.Protocol.JobsetGateway.ServiceReply, Hydra.Protocol.JobsetGateway.checkReply, Hydra.Protocol.JobsetGateway.checkedRead, Hydra.Protocol.JobsetGateway.checkedRead_observed_iff, Hydra.Protocol.JobsetGateway.checkedTrigger, Hydra.Protocol.JobsetGateway.checkedTrigger_registered_iff, Hydra.Protocol.JobsetGateway.admissible, Hydra.Protocol.JobsetGateway.checked_exchange, Hydra.Protocol.JobsetGateway.cut_excludes_checked_reply")
The reply check preserves a returned detail exactly when both the project and jobset name match. It preserves a registration result with its run and replay flag exactly when the request carries an occurrence identity that remains nonempty after trimming ASCII whitespace. A mismatch yields unavailability. An absent detail remains an observed absence.

For every decoded command and service answer, the projected endpoints admit a terminating synchronous exchange of the command and its checked result under these restrictions. A caller that instead observes a cut cannot receive the checked reply later in the same local session.
:::

The check establishes no authority to force a trigger and supplies no record of the registration. The {bpref "jobset-registration-protected-replay"}[replay law] explains which retained submission can justify the result.

:::theorem "jobset-gateway-transport-refinement" (parent := "jobset-gateway-protocol") (uses := "http-gateway-dispatch, jobset-registration-protected-replay") (tags := "open-obligation")
*Open obligation.* Relate the HTTP request and response bytes to the {bpref "http-gateway-dispatch"}[decoded handler exchange] and justify the caller's authorization for a forced trigger. The handler proof establishes neither delivery nor reply order. A retry can reach its caller before the original reply. A gRPC adapter would need its own correspondence for the same observations. In the process-local service, retrying an anonymous trigger after a lost reply can coalesce with an active run or start a new run. The durable service requires a trigger identity. Recovery uses that same identity and exact request. Recovering run observations across service restart depends on the service's persistence contract.
:::

## Registering a trigger and retrying it

:::theorem "jobset-registration-service" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistration.Service.Command, Hydra.Protocol.JobsetRegistration.Service.State, Hydra.Protocol.JobsetRegistration.Service.perform, Hydra.Protocol.JobsetRegistration.Service.Outcome, Hydra.Protocol.JobsetRegistration.Service.Delivered, Hydra.Protocol.JobsetRegistration.Service.exchange_iff")
A registration command pairs the scoped trigger and exact submission with a candidate input binding. Every completed synchronous exchange sends this command and returns the reply for that command. The caller retains the correlated reply. The registry retains the command.

Delivery for every initial registry message cell, together with the successor state computed separately by the registration operation, characterizes exactly four outcomes. For a new trigger, successful allocation accepts the current candidate and records the submission, binding and attempt. If allocation fails, the registry reports exhaustion. For an existing trigger, a different submission conflicts. The original submission replays the recorded run even if the new candidate differs. Only fresh acceptance changes the binding map.
:::

The reply label includes the current candidate even when the run carries a different original binding. The endpoint stores alone establish neither a durable commit nor the freshness or order of allocated attempts.

:::theorem "jobset-registration-protected-replay" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, authority-call-retry") (lean := "Hydra.Protocol.JobsetRegistration.Authority.perform, Hydra.Protocol.JobsetRegistration.Preserves, Hydra.Protocol.JobsetRegistration.lost_reply_replayed")
A first registration commits an exact scoped submission, input binding, and attempt. A caller can lose that reply and retry through a replacement that preserves the committed history. The replay recovers the original run and leaves the replacement's retained history unchanged, independently of its current input resolver. The proof gives a CSLib trace of the caller's submission, cut, retry, and receipt, without choosing a wire representation.
:::

:::theorem "jobset-registration-retry" (parent := "jobset-gateway-protocol") (uses := "authority-call-retry, jobset-registration-service") (lean := "Hydra.Protocol.JobsetRegistration.Service.retry_after_cut, Hydra.Protocol.JobsetRegistration.Service.forgotten_registration")
Suppose the registry already holds a run for the scoped trigger. Require each permitted change during disconnection to retain that entry. Start ready to send or uncertain after a cut. For every finite trace ending in a delivered answer, the run remains recorded. The same submission returns the original run as a replay. A different submission returns a conflict. The projected endpoints at the final registry can deliver that answer and the registration operation leaves that registry unchanged.

Each trace fixes the whole command. A new trace can propose another input binding for the same trigger. Without retention, the first registration can commit before a cut and an exact retry can receive a fresh acceptance with a different attempt. A cut alone cannot establish whether the first registration committed.
:::

## Reading a registry snapshot

:::theorem "jobset-registry-read-exchange" (parent := "jobset-gateway-protocol") (uses := "scoped-jobset-registration, accepted-placement-exchange, authority-call-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.Command, Hydra.Protocol.JobsetRegistryRead.Reply, Hydra.Protocol.JobsetRegistryRead.read, Hydra.Protocol.JobsetRegistryRead.Snapshot, Hydra.Protocol.JobsetRegistryRead.observe, Hydra.Protocol.JobsetRegistryRead.Accepts, Hydra.Protocol.JobsetRegistryRead.accepted_iff, Hydra.Protocol.JobsetRegistryRead.wrong_query, Hydra.Protocol.JobsetRegistryRead.exchange_trace")
Each query selects one of four registry methods. Interpret the reply against a snapshot with distinct triggers and strictly increasing positive invocation numbers in each scope. Inventory lists every receipt once in any order. Lookup gives the requested trigger's run if present. Latest gives the last registration in invocation order if any. A page takes the first receipts strictly after the cursor up to the capped limit.

In the {bpref "accepted-placement-exchange"}[shared caller session], an accepted trace consists exactly of the request and the reply pairing that command with its observation in the snapshot. Even matching data for a different command cannot justify acceptance. The projected endpoints admit the corresponding synchronous exchange.
:::

:::theorem "jobset-registry-read-agreement" (parent := "jobset-gateway-protocol") (uses := "jobset-registry-read-exchange") (lean := "Hydra.Protocol.JobsetRegistryRead.lookup_iff, Hydra.Protocol.JobsetRegistryRead.lookup_retained, Hydra.Protocol.JobsetRegistryRead.page_at_cut, Hydra.Protocol.JobsetRegistryRead.skipped_first")
In a single snapshot, lookup returns a particular run exactly when inventory contains that trigger and run together. Suppose the later history in that scope extends the earlier one by appending registrations. A previously found run is unchanged. If the earlier latest read returned a receipt, its invocation supplies a cutoff. For the same cursor and limit, keeping just the entries at or below that cutoff in the later page recovers the exact earlier page.

Suppose a scope contains just two receipts. After the first invocation, a page of size one returns the second receipt. The second receipt also has a positive invocation and fits the one-row limit. The model rejects it as the page after cursor zero because it skips the first receipt.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.registry "Two separate registry calls in an illustrative order. Register supplies the current candidate. On replay the result carries the original binding. The read needs its own snapshot."}

The logical reply identifies the entire command. The {bpref "native-trigger-registry"}[gRPC reply] carries the registry authority, scope, result and entries. The original call identifies the method and supplies the cursor and limit for a page. Checking the cursor and count alone cannot establish completeness.

## What survives a change of writer?

:::theorem "protected-registration-read" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-protected-replay, jobset-registry-read-agreement, protected-authority-promotion-history") (lean := "Hydra.Protocol.JobsetRegistryRead.Represents, Hydra.Protocol.JobsetRegistryRead.represents_iff, Hydra.Protocol.JobsetRegistryRead.record, Hydra.Protocol.JobsetRegistryRead.perform_rows, Hydra.Protocol.JobsetRegistryRead.cursor, Hydra.Protocol.JobsetRegistryRead.next_after_prefix, Hydra.Protocol.JobsetRegistryRead.protected_registration_read, Hydra.Protocol.JobsetRegistryRead.backfill_behind_cursor")
A snapshot represents the writer's binding map in one scope exactly when every trigger lookup agrees. A fresh acceptance appends one row to the representation. Replay, conflict and exhaustion leave the rows unchanged. The map alone determines no order.

Suppose the initial rows represent the writer, which accepts a fresh trigger. Assume the protected log begins with those rows followed by the new registration. After any finite sequence of steps in the promotion model, take an applied snapshot permitted to serve that scope and a replacement writer representing its own active history. The snapshot can lag the writer.

Lookup and inventory recover the exact run. A one-row page after the old last invocation (zero for an empty history) returns that same registration. The replacement can replay it unchanged. The caller's trace can therefore include submission, loss of the reply, retry and receipt of the original binding.

Preserving bindings alone can lose a registration during traversal. Start with invocation 3 and insert a new trigger at invocation 2. Both snapshots are ordered and latest still returns 3. Lookup finds the new trigger, but the page after 3 is empty.
:::

:::theorem "invoked-registration-history" (parent := "jobset-gateway-protocol") (uses := "jobset-registration-service, protected-registration-read") (lean := "Hydra.Protocol.JobsetRegistration.Promotion.Commit, Hydra.Protocol.JobsetRegistration.Promotion.Commit.origin, Hydra.Protocol.JobsetRegistration.Promotion.Step, Hydra.Protocol.JobsetRegistration.Promotion.history, Hydra.Protocol.JobsetRegistration.Promotion.Cut, Hydra.Protocol.JobsetRegistration.Promotion.Cut.origin, Hydra.Protocol.JobsetRegistration.Promotion.snapshot, Hydra.Protocol.JobsetRegistration.Promotion.Commit.protectedState, Hydra.Protocol.JobsetRegistration.Promotion.Commit.protected_steps, Hydra.Protocol.JobsetRegistration.Promotion.protected_replay, Hydra.Protocol.JobsetRegistration.Promotion.uninvoked_suffix")
Start with an empty writer for one scope. An append requires an issued command accepted against the current rows at the active epoch. Its invocation number must be positive and greater than all earlier numbers in those rows. Promotion requires a higher epoch and a replica prefix of the old writer that covers the protected rows. An unprotected suffix can disappear.

Each served prefix has strictly increasing invocation numbers and unique triggers. Even beyond the protected prefix, each row comes from an issued command with that exact scope, trigger, submission and original candidate. The supplied relation also associates that command with the allocated attempt. The caller need never receive a reply. Choosing one such prefix per scope gives a registry snapshot with inventory in registration order. The choices need no common cut.

Protect the full prefix immediately after an append. These are separate steps. At any later serving cut along this history, lookup and a one-row page after the pre-append cursor recover the same run. A replacement service representing the active writer can deliver it on retry of the original submission, even with a different candidate. Replay leaves that service state unchanged.

Why require a replica prefix? A higher-epoch writer could retain the whole old log and add an invented row. The general protection check permits promotion and service of that log. If no matching command is associated with that attempt, no served prefix in this registration model contains the row.
:::

:::theorem "native-trigger-registry-refinement" (parent := "jobset-gateway-protocol") (uses := "native-trigger-registry, invoked-registration-history, registration-order-fork, jobset-recovery-no-skip") (tags := "open-obligation")
*Open obligation.* Relate the {bpref "native-registration-handler"}[registration handler] and the native reads to one committed history per scope. Identify the physical invocation preceding each append and justify its association with the backend attempt, even when the caller lost its reply. With {bpref "reserved-registration-history"}[reserved ranges], establish a common assignment and one committed allocation order across all scopes at each owner. The {bpref "registration-order-fork"}[two-call example] rules out using unrelated explanations at successive cuts. Justify serialization, fencing and protection before launch. Establish when the writer protects the ordered prefix and which applied snapshot supports each read after a route change. The model requires no common read snapshot across scopes. Show that a delayed reply, an unavailable authority or an oversized response supplies no conflicting observation or false empty page.
:::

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

## Discovery session refinement

:::theorem "discovery-session-refinement" (parent := "protocols") (uses := "early-job-admission, accepted-report-prefix, causal-policy") (tags := "open-obligation")
*Open obligation.* Relate reports, terminal observations, and recovered endpoint state to the producer invocation and its evaluation evidence. Establish that the composition with admission and worker endpoints preserves the permitted discovery and dispatch observations across retries, reordering, and disconnections.
Each dispatch must cite membership and satisfy the policy at its decision point. Where controllers contend for capacity or assignment authority, connect a dispatch to the transition that consumes or transfers that authority. A progress proof needs eligibility, available realization workers, and fair scheduling.
:::

:::proof "discovery-session-refinement" (uses := "report-delivery-refinement")
*Proof plan.* Use the receiver refinement once the transport trace is interpreted as deliveries for one invocation. Justify the invocation and position identities, marker and coverage evidence, and preservation of receiver state through recovery. Connect the resulting offers to membership and admission. A separate progress argument needs the transport and scheduling assumptions.
:::

An executing worker needs access to each input when it consumes that input. A policy that requires a usable input closure also needs evidence of that closure in the worker's reading context. Staging before or after admission, realizing dependencies when needed, and reading from a remote store can each provide this access. A compatible cached result can satisfy work when the {ref "admission-interface"}[policy] accepts its evidence.

# Starting a configured evaluator
%%%
tag := "evaluation-start-protocol"
%%%

:::group "evaluation-start-protocol"
Evaluation start and replay
:::

:::definition "evaluation-start-session" (parent := "evaluation-start-protocol") (uses := "durable-evaluation-journal") (lean := "Hydra.Protocol.EvaluationStart.Request, Hydra.Protocol.EvaluationStart.Reply, Hydra.Protocol.EvaluationStart.Phase, Hydra.Protocol.EvaluationStart.Message, Hydra.Protocol.EvaluationStart.caller")
The caller selects an immutable configured profile and supplies the invocation and attempt identity. It can require the configured binding to match an expected value and retain an operation token for attribution. A reply can observe the first successful begin or an existing exact journal binding. A refusal distinguishes an unknown profile, a failed binding precondition, and an attempt already bound to another operation or profile. An unavailable reply and a transport cut each leave commitment uncertain. The caller can retry the exact request after either uncertainty.
:::

{session_fsm Hydra.Protocol.EvaluationStart.Phase Hydra.Protocol.EvaluationStart.Message "Evaluation start phases generated from the Lean message constructors"}

:::theorem "evaluation-start-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session") (lean := "Hydra.Protocol.EvaluationStart.observesWith, Hydra.Protocol.EvaluationStart.recorded_journal_binding, Hydra.Protocol.EvaluationStart.expected_journal_binding_recorded, Hydra.Protocol.EvaluationStart.trace_keeps_request")
Given the supplied committed states, a first successful begin records the journal binding at the previously unbound attempt. An existing reply observes the same prior binding. The authority forms the binding from the configured profile and the retained operation token. A supplied expected binding constrains the profile before attribution. Every submission in a local trace retains the original request. Producer launch, liveness, and terminal outcome each require further observations.
:::

:::theorem "evaluation-start-refusal" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationStart.refusal_preserves_attempt, Hydra.Protocol.AsyncEvaluationStart.refusal_preserves_attempt")
A confirmed refusal leaves the requested attempt's journal binding unchanged, including when the profile is unknown. The transport model requires authoritative evidence for the exact call before projecting a refusal. A status without that evidence can leave the effect uncertain.
:::

:::theorem "evaluation-start-cut-replay" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationStart.replay_after_cut")
If the exact binding is already recorded, the local session admits a call, a cut, an exact repeat, and a historical reply. This path needs the binding at the replay state. The cut by itself supplies no evidence about which call took effect.

In {bpref "detached-managed-evaluator-capture"}[managed capture], the durable begin belongs to the independent capture owner. Only a fresh committed begin authorizes that owner to launch. A supervisor can lose the reply before or after the begin without changing this rule. The runtime correspondence must establish that competing owners compare the same protected attempt row, every append belongs to the winner, and a historical begin does not authorize another producer.
:::

:::theorem "evaluation-start-exchange" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationStart.exchange, Hydra.Protocol.EvaluationStart.endpoints, Hydra.Protocol.EvaluationStart.exchange_trace")
Given a supported reply, the projected CSLib endpoints admit a synchronous trace that delivers the request and returns a reply for that received request. The caller retains the reply and both roles terminate. Retries and cuts belong to the separate caller session.
:::

:::theorem "evaluation-start-page-binding" (parent := "evaluation-start-protocol") (uses := "evaluation-start-binding, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationStart.report_page_matches_journal_binding")
Take a reader cursor for the confirmed attempt and the journal binding formed from trusted profile configuration and the retained operation token. A page accepted by that cursor cites the exact attempt and recorded binding. A reader can make this observation on a separate connection. Availability, retention, and termination remain observations of report delivery and the serving journal.
:::

:::theorem "async-evaluation-start-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-start-session, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.project_trace, Hydra.Protocol.AsyncEvaluationStart.retired_call_never_confirms, Hydra.Protocol.AsyncEvaluationStart.trace_confirmation_matches, Hydra.Protocol.AsyncEvaluationStart.relabelled_admission_never_confirms, Hydra.Protocol.AsyncEvaluationStart.coincident_replay")
Every finite trace of the modeled asynchronous caller projects to the Start session. A retry gets a fresh physical call identity while retaining the logical request. Admission requires the expected method, echoed attempt, profile and operation token, and authoritative evidence for the current physical call. An envelope that retains a retired call identity cannot confirm.

When only the retired call has evidence of a fresh admission, changing its call number cannot confirm that admission on the retry. If both calls observe the same existing binding, changing the first reply’s call number produces exactly the retry’s reply value. The model cannot distinguish their physical origins. The {bpref "evaluation-start-transport-refinement"}[transport correspondence] must justify attribution to the current call.
:::

:::theorem "start-operation-correlation" (parent := "evaluation-start-protocol") (uses := "async-evaluation-start-projection, evaluation-start-binding") (lean := "Hydra.Protocol.AsyncEvaluationStart.wrong_operation_discards, Hydra.Protocol.AsyncEvaluationStart.confirmation_records_expected_binding")
Even with the same call identity, method, attempt, and profile, a response echoing another operation token can be discarded and cannot confirm. Given authoritative evidence for the matched admission, the journal records the expected profile bound to the retained token.
:::

The logical operation identity must distinguish the admitted invocation from any other invocation that could reuse its attempt key. The {bpref "durable-evaluation-operation-attribution"}[gateway adapter] chooses how to allocate and encode that identity.

On the {bpref "legacy-start-trace"}[original unary route], matching the response to the exact attributed submission matters because the reply omits the binding. With faithful codecs and journal decisions, a matched admission supplies a projected exchange. A transport error alone leaves the effect uncertain. If a successful begin went unobserved and the journal retained it, a matched successful retry reports replay. Establish delivery, order and authority separately for the {bpref "evaluation-start-transport-refinement"}[transport correspondence], including for `StartAtAuthority`.

Prelaunch and replacement share profile identity, operation tokens and terminal encoding with the evaluator adapters. Their protocol modules can validate retained grant data without importing a producer or staging inputs. For an attributed Start the serving evaluator must still check the full expected binding against its configured profile and executable.

## Preventing a delayed Start

A Start request can still be in flight when its grant is superseded. The evaluator can report an unused attempt just before that request arrives. To rule out a later launch, the caller needs a decision at the same authority that admits the producer.

:::definition "evaluation-prelaunch-session" (parent := "evaluation-start-protocol") (uses := "prelaunch-authority, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationPrelaunch.perform, Hydra.Protocol.EvaluationPrelaunch.Phase, Hydra.Protocol.EvaluationPrelaunch.Message, Hydra.Protocol.EvaluationPrelaunch.caller")
After authorization and profile validation, the caller asks the evaluator to bind and seal one unused attempt. The request fixes the attempt, profile key, expected binding and operation token. Only a created or replayed prelaunch decision confirms exclusion. An occupied reply means an ordinary begin already won for this source. A conflict indicates an incompatible binding or outcome. A cut leaves the caller uncertain and permits a retry of the exact request.
:::

{session_fsm Hydra.Protocol.EvaluationPrelaunch.Phase Hydra.Protocol.EvaluationPrelaunch.Message "Prelaunch caller phases generated from the Lean message constructors. The arrows omit the retained request."}

:::theorem "evaluation-prelaunch-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-retry") (lean := "Hydra.Protocol.EvaluationPrelaunch.Preserves, Hydra.Protocol.EvaluationPrelaunch.network, Hydra.Protocol.EvaluationPrelaunch.phase, Hydra.Protocol.EvaluationPrelaunch.project_trace")
Hiding the authority's internal actions from a finite network trace yields a legal trace of the caller session. The caller retains the same request across a cut. The network serializes each call and permits other writes only while disconnected. Such writes can fill unused attempts and must preserve existing winners.
:::

:::theorem "evaluation-prelaunch-race" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-projection, prelaunch-winner, prelaunch-request-identity") (lean := "Hydra.Protocol.EvaluationPrelaunch.cut_race, Hydra.Protocol.EvaluationPrelaunch.lost_reply_replayed, Hydra.Protocol.EvaluationPrelaunch.excluded_iff_stopped, Hydra.Protocol.EvaluationPrelaunch.confirmed_fences_start, Hydra.Protocol.EvaluationPrelaunch.confirmed_unique")
On an unused attempt, the same call and cut can lead to two different answers on retry. If the cut precedes application, a delayed matching Start can acquire launch permission during the disconnection. The retry then reports `occupied`. If prelaunch commits before the cut, an exact retry under a history preserving the winner reports `replayed` without another change.

For a trace from ready to answered, exclusion holds exactly when the final history records the prelaunch win for the requested attempt, source and outcome. If the recovered history preserves every winner, matching ordinary begin replays and no source can acquire launch permission for that attempt. Two validated requests that both confirm exclusion of that attempt must be identical when the second final history preserves the winners of the first.
:::

:::theorem "evaluation-prelaunch-exchange" (parent := "evaluation-start-protocol") (uses := "evaluation-prelaunch-session, authority-call-exchange") (lean := "Hydra.Protocol.EvaluationPrelaunch.exchange_trace")
Every network trace from ready to answered admits a prior history where applying the request yields the delivered reply and the actual final history. At that prior history the projected endpoints can deliver the request and its reply synchronously. The caller retains the correlated response and both roles terminate.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.prelaunch "One delivered prelaunch exchange generated from the CSLib choreography"}

The {bpref "prelaunch-omissions"}[zero-report counterexample] explains why reading a terminal cannot identify the winner. An ordinary producer can record the same marker after acquiring permission. An ordinary {bpref "evaluation-start-refusal"}[Start refusal] preserves the binding and can leave an unused attempt available. A prelaunch refusal before arbitration also supplies no exclusion receipt. A live adapter must justify the modeled ordering for racing calls and late deliveries, correlate each reply with its physical call and protect winners across replacement. If ordinary begin won, {bpref "evaluation-settlement-evidence"}[settlement] still needs evidence covering that producer.

For example, an evaluator can accept Start and then fail to {bpref "evaluator-input-staging"}[stage the input] before launching the evaluation command. A `prelaunchRejected` terminal from that path belongs to the ordinary begin. Repeating Start with the same binding observes the existing attempt. Retrying the transfer needs a fresh attempt. Losing the owner before it seals the failure can instead leave the journal open.

## Replacing an interrupted evaluation

Suppose a reader has received one report when the evaluator disappears. The report still cites the original attempt. A {bpref "evaluation-start-cut-replay"}[retry of Start] can recover that attempt's binding, even if the producer has stopped. The {bpref "evaluation-prelaunch-session"}[prelaunch decision] cannot exclude a producer whose ordinary begin already won.

A replacement asks for a {bpref "evaluation-replacement-grant"}[new grant] while the earlier charge is still held. If each evaluation needs the only available slot, the {bpref "evaluation-replacement-omissions"}[earlier charge can block replacement]. The earlier producer still needs its own {bpref "evaluation-settlement-evidence"}[settlement evidence].

:::definition "evaluation-recovery-session" (parent := "evaluation-start-protocol") (uses := "evaluation-replacement-grant, reserved-grant-planner-session, evaluation-start-session") (lean := "Hydra.Protocol.EvaluationRecovery.Plan, Hydra.Protocol.EvaluationRecovery.Profile, Hydra.Protocol.EvaluationRecovery.request, Hydra.Protocol.EvaluationRecovery.Observation, Hydra.Protocol.EvaluationRecovery.Phase, Hydra.Protocol.EvaluationRecovery.Message, Hydra.Protocol.EvaluationRecovery.session")
The operator proposes a replacement for the same completion key and claimant, comparing against the designated assignment. The plan requires equal decoded resource demands and a different grant operation. It checks the predecessor’s authority against the provisioned journal identifier. The consumer uses the successor's attempt and operation token to request Start at the designated journal authority.

The session orders the observations of one logical controller on the path to admission. It includes finite prefixes and leaves refusal branches and concurrent callers outside the model.
:::

{session_fsm Hydra.Protocol.EvaluationRecovery.Phase Hydra.Protocol.EvaluationRecovery.Message "Recovery phases from the Lean message constructors. The diagram omits call numbers and evidence carried by each transition."}

:::theorem "evaluation-recovery-projection" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-session, reserved-grant-planner-trace, async-evaluation-start-projection") (lean := "Hydra.Protocol.EvaluationRecovery.Phase.planner, Hydra.Protocol.EvaluationRecovery.Phase.consumer, Hydra.Protocol.EvaluationRecovery.project_trace")
Keeping only the grant events yields a planner trace. Keeping only the Start events yields an asynchronous caller trace for the successor. A trace can stop at either cut. A grant retry repeats the exact proposal. A Start retry uses a fresh physical call number for the same successor. A stale echo can be discarded while the current call remains pending.
:::

:::theorem "evaluation-recovery-handoff" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-projection") (lean := "Hydra.Protocol.EvaluationRecovery.submission_requires_grant")
For a trace from ready, every Start submission follows a grant response for the next assignment. Each submission, including a retry, also requires evidence that the consumer observed that assignment dispatched for this proposal. The recovering consumer may have obtained the receipt even when the operator lost the reply. The receipt alone can be historical. The dispatch can change again between the check and the journal begin.
:::

:::theorem "evaluation-recovery-confirmation" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-projection, start-operation-correlation") (lean := "Hydra.Protocol.EvaluationRecovery.confirmed_successor, Hydra.Protocol.EvaluationRecovery.recover_after_cuts")
Every confirmation matches the successor request and carries a begin observation for its call. The reply preserves the authority, profile name, binding and invocation. It names a higher attempt number and a different operation token.

Suppose the controller recovers the grant, observes the dispatch before each of two Start calls and learns on the second call that the binding exists. There is a trace with cuts on the first grant call and the first Start call. The controller discards a late admission for Start call zero while waiting for call one, then confirms the existing binding.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.recovery "Two separate CSLib exchanges on a recovery path without cuts. The controller acts first as planner, then as Start caller."}

The first two arrows come from the {bpref "reserved-grant-exchange"}[grant choreography] and the last two from the {bpref "evaluation-start-exchange"}[Start choreography]. The recovery session orders the calls. The figure omits the intervening dispatch check. The two exchanges share no atomic commit.

:::theorem "evaluation-recovery-wrong-authority" (parent := "evaluation-start-protocol") (uses := "evaluation-recovery-confirmation") (lean := "Hydra.Protocol.EvaluationRecovery.confirmed_route, Hydra.Protocol.EvaluationRecovery.wrong_authority")
If the authority in a confirmed echo equals a validated journal identifier, that identifier must be the one in the plan. Attributing the echo to the physical responder remains a trusted step.

Change only the logical authority in an echo of an existing binding. The call number, method, attempt, profile name, binding and operation token still agree. Erasing the authority makes this echo pass the remaining correlation checks. With the authority retained, the controller can discard the echo while waiting and no trace can confirm it.
:::

A {bpref "managed-start-recovery"}[matched managed Start] can witness this recovery when a lost reply conceals a successful begin and a later retry observes the retained binding. A deployment must justify each grant, dispatch and journal observation, preserve the mapping from authority to retained history and correlate replies with physical calls. {bpref "evaluation-attempt-freshness"}[Global attempt freshness] requires coordination across allocators. The successor needs its own attempt history. Under the {bpref "evaluation-replacement-reports"}[current assignment policy], retrying a committed report can still recover its original citation. A replacement grant supplies no terminal for an interrupted prefix.

## Scoped evaluator session

:::group "evaluation-shard-protocol"
Evaluation shard session
:::

:::definition "evaluation-shard-session" (parent := "evaluation-shard-protocol") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationShard.Assignment, Hydra.Protocol.EvaluationShard.Assignment.confirmed_binding, Hydra.Protocol.EvaluationShard.Phase, Hydra.Protocol.EvaluationShard.Message")
A shard binds an attempt to its parent, exact input, and assigned scope. Begin and replay confirm the same assignment. The reader accepts attributed pages within the scope.
:::

{session_fsm Hydra.Protocol.EvaluationShard.Phase Hydra.Protocol.EvaluationShard.Message "Evaluation shard phases generated from the Lean message constructors"}

The diagram shows the outer phases. The starting and reading phases use the {bpref "evaluation-start-session"}[start session] and {bpref "remote-evaluation-page-session"}[page session]. Publication here refers to sending a scope claim to the parent.

:::theorem "evaluation-shard-publication" (parent := "evaluation-shard-protocol") (uses := "evaluation-shard-session, mech-syntax") (lean := "Hydra.Protocol.EvaluationShard.Path.publication, Hydra.Protocol.EvaluationShard.Path.no_publication_before_count, Hydra.Protocol.EvaluationShard.Path.no_publication_on_failure, Hydra.Protocol.EvaluationShard.exchange, Hydra.Protocol.EvaluationShard.endpoints, Hydra.Protocol.EvaluationShard.publication_trace")
The session can publish a supplied scope claim when the exact journal is drained at the cited successful terminal count and the claim carries valid scope evidence. The projected synchronous endpoints deliver that claim to the parent. The publication path supplies the evidence. The parent program simply receives the value. Linking this exchange to asynchronous transport, durable settlement, and replacement authorization remains open.
:::

:::theorem "shard-settlement-receipt" (parent := "evaluation-shard-protocol") (uses := "scoped-shard-frontier, authority-call-exchange, authority-call-retry") (lean := "Hydra.Protocol.ShardDelegation.exact_receipt_after_cut, Hydra.Protocol.ShardDelegation.record_survives_commands")
Losing a settlement reply can expose the same local trace before or after the settlement takes effect. Hiding the authority's steps leaves a well-typed caller trace. If a recovered authority retains the operation record, retry returns the exact receipt without another ledger change. The CSLib exchange checks delivery of the modeled request and reply. Runtime channel correlation and replacement authority remain separate obligations.
:::

{session_fsm Hydra.Protocol.AuthorityCall.Phase Hydra.Protocol.AuthorityCall.Message "Shard settlement phases generated from the Lean session"}

### Report receipts across shard replacement

The logical exchange retains the {bpref "canonical-shard-report-citation"}[report's attribution and first receipt]. A retry after replacement can recover a receipt that already committed. A fresh report needs authority at its effect. The {bpref "shard-report-receipt-session"}[SQLite report interpretation] reuses the session above. Its {bpref "shard-report-replacement-cut"}[cut example] gives both first-commit and uncommitted recovery traces. Combining the {bpref "shard-positive-refinement"}[reported jobs] also requires compatible interpretations for one input. Checking a candidate parent result does not establish that the parent committed a seal.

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

:::theorem "bounded-page-delivery-refinement" (parent := "remote-evaluation-protocol") (uses := "remote-evaluation-page-cursor, report-delivery-refinement") (lean := "Hydra.Protocol.PagedReportDelivery.resource_retry_same_cursor, Hydra.Protocol.PagedReportDelivery.resource_retries_wellFounded, Hydra.Protocol.PagedReportDelivery.page_deliveries_match_progress, Hydra.Protocol.PagedReportDelivery.trace_delivers, Hydra.Protocol.PagedReportDelivery.trace_refines_prefix")
For one bound producer, a resource exhaustion retry keeps the exact cursor and halves the positive report limit. The limit is a well-founded measure on these retries. An accepted page contributes its ordered reports and supplies a terminal delivery when the reader drains the retained count. This marker carries no name-coverage evidence. The CSLib simulation projects every finite bounded read trace to a trace of the local report inbox with the same final inbox. Pulls, retries, and stops contribute no deliveries. The page projection agrees with the runtime progress observation when its fresh rows, next ordinal, and retained marker correspond.
:::

Finite trace refinement permits stopping on a deadline or a size failure at limit one. It does not require a read to reply or an open producer to append another report. Eventual delivery needs responsive calls, retained readable pages, and a caller that continues polling after idle pages.

### Reading one report in byte ranges

:::theorem "ordered-range-session" (parent := "remote-evaluation-protocol") (uses := "accepted-placement-exchange, remote-evaluation-page-exchange") (lean := "Hydra.Protocol.RangeSession.Call, Hydra.Protocol.RangeSession.Reply, Hydra.Protocol.RangeSession.Matches, Hydra.Protocol.RangeSession.payload, Hydra.Protocol.RangeSession.Rounds, Hydra.Protocol.RangeSession.Rounds.at_position, Hydra.Protocol.RangeSession.Rounds.push, Hydra.Protocol.RangeSession.PageExchange, Hydra.Protocol.RangeSession.page_exchange, Hydra.Protocol.RangeSession.page_exchange_iff")
Fix an optional authority, attempt, report ordinal and byte limit. In an ordered range session, each reply belongs to an accepted {bpref "placement-caller-session"}[caller trace]. Its request starts at the total length of all earlier replies’ payloads. The reply echoes the authority, attempt, ordinal and offset. The limit must be positive and the offset cannot exceed the size reported in that reply. The reader takes exactly the smaller of the limit and the remaining size. A matching reply at the next offset extends this list.

For a pull with a limit of one report, cursor acceptance of a page is equivalent to having both an indexed reply and a terminating projected exchange delivering that page. The reply updates the ordinal by the number of reports returned, which can be zero. The range checks alone cannot establish page acceptance. They even allow repeated empty replies at the end, so a reader needs a stopping rule.
:::

{session_sequence HydraDocs.RangeDiagramData.orderedRanges "One reader accepts two replies for the same report. The three-byte prefix determines the next offset. The arrows show the caller’s observations assuming delivery."}

The example uses a limit of three bytes and a reported size of five. Acceptance of these ranges alone does not establish a common journal history or a terminal outcome.

:::theorem "projected-range-session" (parent := "remote-evaluation-protocol") (uses := "ordered-range-session, projected-dialogue") (lean := "Hydra.Protocol.RangeSession.Complete, Hydra.Protocol.RangeSession.Complete.progress, Hydra.Protocol.RangeSession.messages, Hydra.Protocol.RangeSession.Conversation, Hydra.Protocol.RangeSession.exchanges, Hydra.Protocol.RangeSession.Conversation.at_cut, Hydra.Protocol.RangeSession.crossed")
Require a nonempty list of accepted replies. Each must advertise the total number of bytes in the concatenated payload. Every request after the first must start strictly below that total. Require a service relation on each request and reply as well.

Project the same transcript onto the reader and journal. In every terminating run, each request at the accumulated offset is immediately followed by its reply. That pair satisfies both caller acceptance and the service relation. A reply reaches the advertised end exactly when it is last. Only an empty report can have a zero-byte reply, and then it is the sole reply.

For two distinct authority values, the proof constructs a pair of transcripts sharing a one-byte chunk. Using the range checks as the service relation, each transcript is admissible in isolation. Pair the reader for the first with the journal for the second. Both programs can terminate even though the second authority’s echo fails the first reader’s check.
:::

The {bpref "retained-report-conversation"}[adapter] must relate the transcript to actual calls. Offset and length checks do not verify a shared source, seal or journal history.

For a report split across ranges, the {bpref "retained-report-chunk-calls"}[reader] keeps the terminal observation from the first range. If the page carries a seal, every accepted range carried that count and outcome. Agreement alone cannot establish that the journal sealed at that count. The adapter must relate the reads and any {bpref "retained-report-seal"}[seal evidence] to the served journal snapshots, then establish {bpref "grpc-evaluation-large-record-transport"}[readability within the promised bounds]. Ordinary page reads also need a correspondence between decoded replies and the bound journal.

For sharded materialization, a callback may fail after delivering some rows and before the reader advances its cursor. Durable report acceptance and recovery must account for that prefix. Runtime fixtures are tracked in the {ref "verification"}[verification chapter].

## Revisiting an open evaluation

A scheduler can revisit an open evaluation after hearing that it began. A reader can also receive its first page before the scheduler hears that reply. The two observations belong to different local sessions. The {ref "evaluation-start-protocol"}[Start diagram] and {ref "remote-evaluation-protocol"}[reader diagram] describe one session each. A later sweep can initiate a new session at a retained checkpoint.

:::definition "evaluation-sweep-sessions" (parent := "remote-evaluation-protocol") (uses := "async-evaluation-start-projection, remote-evaluation-page-session") (lean := "Hydra.Protocol.EvaluationSweeps.Plan, Hydra.Protocol.EvaluationSweeps.Plan.source, Hydra.Protocol.EvaluationSweeps.Plan.Aligned, Hydra.Protocol.EvaluationSweeps.State, Hydra.Protocol.EvaluationSweeps.Event, Hydra.Protocol.EvaluationSweeps.Step, Hydra.Protocol.EvaluationSweeps.sweeps")
Fix the Start request, its expected and configured profile binding, and the function that incorporates the operation token into the journal binding. An aligned checkpoint identifies the same attempt and journal binding. The binding function need not be injective, so equal sources alone cannot establish that two operation tokens coincide. A finite sweep trace interleaves Start replies and cuts, pending settlement observations and page reads. Its state tracks the next Start session number, whether admission has been confirmed, and the report cursor. A page step checks the reader’s acceptance conditions. To interpret it as a durable checkpoint, the adapter must establish that the required registrations have been secured.
:::

:::theorem "evaluation-sweep-start-replay" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, evaluation-start-binding") (lean := "Hydra.Protocol.EvaluationSweeps.fresh_start, Hydra.Protocol.EvaluationSweeps.fresh_cut, Hydra.Protocol.EvaluationSweeps.retained, Hydra.Protocol.EvaluationSweeps.confirmed_replays, Hydra.Protocol.EvaluationSweeps.reject_start, Hydra.Protocol.EvaluationSweeps.admitted_pending_existing")
Each Start observation uses the next session number and the original request. Within that session the checked asynchronous trace uses call zero. A cut advances the session number while preserving earlier confirmation and the report cursor. The session rejects a Start request with a different expected binding. If the journal retains the confirmed binding before each later successful Start, those replies must report an existing attempt. One trace admits the request, observes pending settlement and recovers the existing attempt at the same cursor.
:::

:::theorem "evaluation-sweep-page-retry" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-sessions, remote-evaluation-page-cursor") (lean := "Hydra.Protocol.EvaluationSweeps.Pull, Hydra.Protocol.EvaluationSweeps.unknown_session, Hydra.Protocol.EvaluationSweeps.cut_session, Hydra.Protocol.EvaluationSweeps.page_session, Hydra.Protocol.EvaluationSweeps.unknown_then_page")
An unknown attempt ends a pull in the unavailable phase. A cut reaches the retry phase. Both leave the checkpoint unchanged. From an undrained cursor a later pull can accept a matching page after the unknown reply, even without confirmation at the Start caller. Acceptance returns a ready or ended reader according to the advanced cursor.
:::

:::theorem "evaluation-sweep-checkpoint" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-page-retry, evaluation-sweep-start-replay") (lean := "Hydra.Protocol.EvaluationSweeps.checkpoint, Hydra.Protocol.EvaluationSweeps.reject_page")
From an aligned checkpoint every finite interleaving preserves the attempt, attributed journal binding and any retained terminal marker. The next ordinal equals the initial ordinal plus the total number of rows on accepted pages. A page for another attempt, another source or a different starting ordinal cannot follow that trace.
:::

The trace orders observations at the callers. Relating them to a common history of journal commits requires the {bpref "evaluation-start-transport-refinement"}[Start correspondence] and a durable interpretation of the {bpref "report-registration-checkpoint"}[registration checkpoint]. The model permits arbitrarily many pending observations. It leaves launch eligibility, physical settlement and eventual service to their respective authorities and progress assumptions.

### Can a report arrive before the Start reply?

:::theorem "evaluation-report-before-start-reply" (parent := "remote-evaluation-protocol") (uses := "evaluation-sweep-checkpoint, async-evaluation-start-projection, prelaunch-winner") (lean := "Hydra.Protocol.EvaluationSweeps.Causality.Log, Hydra.Protocol.EvaluationSweeps.Causality.source, Hydra.Protocol.EvaluationSweeps.Causality.AtCut, Hydra.Protocol.EvaluationSweeps.Causality.observations, Hydra.Protocol.EvaluationSweeps.Causality.producer, Hydra.Protocol.EvaluationSweeps.Causality.later_confirmation, Hydra.Protocol.EvaluationSweeps.Causality.early")
A reader can accept the first report while the journal is still open and before the Start caller receives its first admission. In the example, the original call sees an unused attempt. Its delayed reply can report a fresh admission. If the reply is lost instead, the retry sees the recorded binding and reports an existing attempt.

Suppose an aligned reader accepts a nonempty page whose binding and marker reflect a protected history of first-use decisions. An ordinary begin must have won, since prelaunch would have sealed the attempt with zero reports. In any finite asynchronous Start trace using the supplied journal observations, if that history is a prefix of the history *before the confirmed call’s begin*, the confirmation must report an existing attempt. This applies across transport cuts without waiting for a Start reply before reading reports.
:::

The example relates separate observations. Their delivery order alone cannot establish the prefix relation. The adapter must justify the journal cuts for the page and each physical call, the report contents and the retention of that history.

## Settling a reserved evaluation
%%%
tag := "evaluation-settlement-protocol"
%%%

:::group "evaluation-settlement-protocol"
Evaluation observations and reservation settlement
:::

:::definition "evaluation-settlement-session" (parent := "evaluation-settlement-protocol") (uses := "bounded-page-delivery-refinement, managed-worker-recovery-session") (lean := "Hydra.Protocol.EvaluationSettlement.Observation, Hydra.Protocol.EvaluationSettlement.session, Hydra.Protocol.EvaluationSettlement.reportEvents, Hydra.Protocol.EvaluationSettlement.reservationEvents")
For one consumed evaluator grant, interleave the existing report reader and reservation sessions. A report marker and delivery through its count belong to the report reader. An attributed command exit describes the process observed by the command supervisor. An unconfirmed transport outcome adds no authority evidence. Only the reservation session can retain whole-attempt evidence and release the exact grant.
:::

* {ref "remote-evaluation-protocol"}[Generated page-reader diagram]. The report projection keeps the original reader's transitions. For bounded reads, the {bpref "bounded-page-delivery-refinement"}[delivery proof] follows those observations into the report inbox, including the terminal marker when the cursor reaches its count.
* {ref "worker-control-protocol"}[Generated worker-phase diagram]. The reservation projection keeps the original grant's {bpref "managed-worker-recovery-traces"}[managed trace], which projects again to the diagram. This session starts with a consumed permission in `active`. The phase moves through `quiescent` to `settled` only after verified evidence. Reattachment and a busy settlement reply preserve the phase.

:::theorem "evaluation-settlement-evidence" (parent := "evaluation-settlement-protocol") (uses := "evaluation-settlement-session, managed-worker-recovery-traces") (lean := "Hydra.Protocol.EvaluationSettlement.project_trace, Hydra.Protocol.EvaluationSettlement.no_reservation_effect, Hydra.Protocol.EvaluationSettlement.release_requires_whole_attempt, Hydra.Protocol.EvaluationSettlement.holds_without_whole_attempt, Hydra.Protocol.EvaluationSettlement.reported_exit_can_leave_hold_busy")
The CSLib projections preserve both component traces. A prefix of reports, command receipts, and transport cuts preserves the whole reservation state. At the end of a report trace, even a confirmed successful command exit and an exact attachment can be followed by a busy settlement reply. A release requires retained evidence for the same grant, execution occurrence, and epoch. Without admissible whole-attempt evidence, a consumed grant stays charged through settlement queries and retries.
:::

The {bpref "managed-evaluator-execution-boundary"}[managed evaluator correspondence] must bind the original grant and assignment to the exact journal attempt, source, and protecting execution unit. The managed Iets journal can retain the command outcome even if no positive manager reply was confirmed. To use its joined observation for settlement, establish that the unit covers every occurrence charged to that grant and that its launch permission stays closed through delayed starts and authority replacement. Remote or daemon work outside the local evaluator's process boundary requires its own evidence.

# Registering selected work before checkpointing
%%%
tag := "report-registration-protocol"
%%%

:::group "report-registration-protocol"
Evaluation-to-registration checkpoint
:::

When the first accepted report for a name is positive, it can justify a selection while evaluation is open. Registration preserves its attempt, exact name, selection, and canonical report evidence. A {bpref "selection-registration-interface"}[registration receipt] identifies a completion generation. A grant remains subject to the current scheduling policy.

:::definition "report-registration-session" (parent := "report-registration-protocol") (uses := "remote-evaluation-page-session, selection-registration-interface") (lean := "Hydra.Protocol.ReportMaterialization.Batch, Hydra.Protocol.ReportMaterialization.Phase, Hydra.Protocol.ReportMaterialization.Message, Hydra.Protocol.ReportMaterialization.Path")
For each intent selected from an accepted page, the batch supplies the cited report at its actual position and the caller's justification for that selection. A receipt step requires evidence that the supplied generation records the requested intent. The session tracks requested intents as a set, so the same request can support repeated observations of a receipt. A lost reply leaves the effect of the request uncertain. Retained evidence that can reconstruct the exact intent also qualifies it for checkpointing. The checkpoint requires such evidence for every selected intent on the page.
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

The projection starts with the payloads of a valid trace. Changing the intent in a receipt alone can leave the projected consumer program unchanged. The receiving program relies on the supplied trace for the match. An adapter must correlate the reply with the request and establish that the returned generation really records that intent at the registry.

The session checks the intents it receives. An empty list would satisfy its receipt condition even on a page introducing a selected job. The {bpref "named-report-selection-coverage"}[configured selector proof] derives the required intents from the prior accepted prefix, the page, fixed rules and a fixed evidence function. When the first report for a name is positive, a matching output in that report qualifies even when its path is unknown. If the first report records an error, a later positive for that name cannot supply the required first binding. The {bpref "report-receipt-checkpoint-counterexample"}[conflicting report example] shows why the reader must also check every report before accepting the page.

The Lean materializer returns its next cursor and report table after observing a receipt for each intent selected on the page. After an uncertain registration, a reader can retry from its previous state or reconstruct it by replaying retained pages. Replay needs the same selection and evidence for each canonical binding. Draining a sealed attempt closes the report table without adding coverage evidence.

A focused test records a binding at an in-memory authority, drops its reply, and replays the page to recover the original keys. Closing the table after a late producer failure preserves the accepted reports. See {ref "verification"}[runtime verification].

A deployment must establish that the authority preserves the recorded intents, that retained evidence survives the checkpoint's failure model, and that actual exchange histories satisfy the typed session.

## Registering every occurrence in order
%%%
tag := "ordered-report-session"
%%%

If a selection occurs twice, one receipt can cover the intent in the set of selected work. A caller that expects two callback returns needs to distinguish the two occurrences.

:::definition "ordered-report-session" (parent := "report-registration-protocol") (uses := "report-registration-session") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.Prefix, Hydra.Protocol.ReportMaterialization.Ordered.Prefix.advance, Hydra.Protocol.ReportMaterialization.Ordered.State, Hydra.Protocol.ReportMaterialization.Ordered.Event, Hydra.Protocol.ReportMaterialization.Ordered.Move, Hydra.Protocol.ReportMaterialization.Ordered.session")
In this policy the consumer makes one pass over a fixed list. It requests the next intent, observes a receipt with evidence for the exact intent and key, then waits for the receipt callback to return before advancing. A lost reply, refusal or failed callback stops this pass. A receipt observed before a callback fails still counts as secured in the set session. Retrying starts a fresh pass.
:::

{session_fsm Hydra.Protocol.ReportMaterialization.Ordered.State Hydra.Protocol.ReportMaterialization.Ordered.Move "One ordered pass. Arrows use the Lean Move constructor names. The diagram hides the selected list, keys and guard proofs."}

The `receive` transition delivers the page. With no selections, `empty` checkpoints it directly. A nonempty list reaches `guarded` only after the page notification returns successfully. Both checkpoint transitions require the caller's report acceptance condition.

:::theorem "ordered-report-checkpoint" (parent := "report-registration-protocol") (uses := "ordered-report-session") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.round, Hydra.Protocol.ReportMaterialization.Ordered.success, Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_iff")
A trace from the initial state reaches a given checkpoint exactly when it has the following form and evidence. Page delivery precedes one request, receipt and callback return for each occurrence in order, including repeats. A nonempty list has one final notification return. The checkpoint comes last. Every returned pair satisfies the supplied registration relation and the report acceptance condition holds.
:::

:::theorem "ordered-registration-projection" (parent := "report-registration-protocol") (uses := "ordered-report-checkpoint, report-registration-exchange") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.Prefix.seen, Hydra.Protocol.ReportMaterialization.Ordered.State.erase, Hydra.Protocol.ReportMaterialization.Ordered.labels, Hydra.Protocol.ReportMaterialization.Ordered.simulates, Hydra.Protocol.ReportMaterialization.Ordered.project_trace, Hydra.Protocol.ReportMaterialization.Ordered.checkpoint_labels, Hydra.Protocol.ReportMaterialization.Ordered.exchange_trace")
Every finite ordered trace projects to a trace of the set session with retained reconstruction disabled. A lost reply maps to a silent step. Refusals and callback outcomes disappear. A successful pass projects to the page, all request and receipt pairs in order, and the next checkpoint. The four projected endpoints of the corresponding choreography admit a terminating synchronous run with those communications.
:::

:::theorem "ordered-report-duplicate-loss" (parent := "report-registration-protocol") (uses := "ordered-registration-projection") (lean := "Hydra.Protocol.ReportMaterialization.Ordered.duplicate_loss")
Projection works in one direction. Consider the {bpref "repeated-registration-loss"}[loss of the second reply] for two copies of one intent. Assume the first callback returned, the registration relation supplies the key and the report condition holds. The projected prefix admits a checkpoint in the set session, yet no extension of the original prefix can checkpoint in the ordered session. A fresh ordered trace can succeed with the same key twice.
:::

The consumer accepts a refusal without checking whether a particular registry could have issued it. The model assumes evidence for positive replies. Key stability depends on the registry, as in the {bpref "ordered-registration-pass"}[registration model]. It also leaves open what effects a callback can have before failing and whether repeating them is safe.

## From report rows to a checkpoint

:::theorem "ordered-runtime-rows" (parent := "report-registration-protocol") (uses := "ordered-report-session") (lean := "Hydra.Controller.ReportMaterialization.Runtime.requests, Hydra.Controller.ReportMaterialization.Runtime.appendRow, Hydra.Controller.ReportMaterialization.Runtime.Rounds, Hydra.Controller.ReportMaterialization.Runtime.registerRows_returns")
Suppose `Core.registerRows` returns `.ok (table, pairs)`. Starting from the prior table, the classifier and selector produce that table and exactly the list of intents obtained by dropping the keys from the returned pairs. The Lean IO computation threads its state through a positive registry reply followed by a normal receipt callback return for each pair, in order. Selecting the same intent twice gives two such rounds even when the registry returns the same key.
:::

:::theorem "ordered-runtime-page" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, ordered-report-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Runtime.step_returns, Hydra.Controller.ReportMaterialization.Core.notify, Hydra.Controller.ReportMaterialization.Runtime.notify_result, Hydra.Controller.ReportMaterialization.Runtime.ordered_checkpoint")
If `Core.step` returns `.ok page`, a successful poll from the previous cursor supplies both the rows for these rounds and the cursor in the proposed checkpoint. The proposed table is the classifier's result, finished with the terminal outcome if the returned cursor has one.

Assume every returned intent and key satisfies the caller's registration relation. The step followed by `Core.notify` admits an ordered session trace for the classifier's selection list. Its guard checks that the proposed cursor equals the polled cursor. With no registrations the page needs no notification. Otherwise the notification must return normally for the trace to checkpoint. If it throws, the trace stops at `pageFailed` and the caller receives the error and the previous checkpoint even though every receipt callback returned.
:::

## Losing a reply during registration

:::theorem "ordered-runtime-lost-reply" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Unanswered, Hydra.Controller.ReportMaterialization.Runtime.registerRows_lost, Hydra.Controller.ReportMaterialization.Runtime.step_lost, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.ordered, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.retry")
Suppose `Core.step` returns `.error (.registrationIO n cause)`. A successful poll supplied rows that `Core.registerRows` classified through a row at ordinal `n`. The consumer received a positive reply and its receipt callback returned normally for every selected occurrence on earlier rows and a prefix of the selections on this row. The next registry call raised `cause` on an intent from this row citing the same attempt and ordinal. Later rows may still conflict.

Assume a represented registry after polling. Each positive reply followed by a normal receipt callback return must preserve earlier bindings and record the returned pair in a represented registry. For any further selections and any checkpoint guard, the ordered trace stops with a request and a `lost` event. No extension of this pass can checkpoint. The event records a local call without a reply. The error could have occurred before the caller sent a message.

There is a registry state represented just before the failed call whose bindings suffice for exact model replay of the confirmed prefix. In any state retaining those bindings, at any allocation limit, this replay can include the unanswered request with a given key without changing the registry exactly when that state already records that intent and key. An earlier occurrence may have supplied the binding.
:::

The ordinal alone cannot recover the prefix. Select one output twice from a single row. Losing the first reply or the second can give the same error and leave the same key in the registry. In the second case a receipt callback has already returned. Replaying both occurrences can invoke that callback twice more.

:::theorem "ordered-runtime-resumed" (parent := "report-registration-protocol") (uses := "ordered-runtime-lost-reply, ordered-runtime-page") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Unanswered.request_prefix, Hydra.Controller.ReportMaterialization.Runtime.Keeps.binding_at_entry, Hydra.Controller.ReportMaterialization.Runtime.Unanswered.resumed")
After an unanswered registration, suppose `Core.step` succeeds from the same checkpoint. Keep the interpretation, job observation, selection and evidence functions fixed. The new poll must repeat the fresh rows through the interrupted row. Later rows and terminal observations may differ. Both passes must satisfy the registry representation and preservation conditions above. For each registry state represented immediately before the failed call, the new poll must leave a represented state that retains all its bindings.

The retry repeats the confirmed intent and key pairs in order, including repeated occurrences. The unanswered intent comes next, followed by the remaining selections of its row. The receipt callbacks return in this order, even if the reader, registry, callback or poll limit changed.

There is such a model state after the new poll in which the unanswered intent's origin was either unbound or already bound to the exact intent and returned key. The final model records that pair. At every allocation limit the model after polling admits unchanged replay of the confirmed prefix. That replay can include the next pair exactly when the origin was already bound there.
:::

Suppose a three-row page loses a reply on its second row. A one-row retry can succeed without reaching that request. A successful retry with the same first two rows reaches it even if the omitted third row would conflict. The final page notification can still fail.

The preservation premise covers bindings from before the failed call. A binding created during that call could be lost. Finding a binding after retry still leaves the writer unknown. Another client could have registered the intent while a repeated callback was running.

:::theorem "ordered-runtime-hidden-receipt" (parent := "report-registration-protocol") (uses := "ordered-runtime-resumed") (lean := "Hydra.Controller.ReportMaterialization.Runtime.history, Hydra.Controller.ReportMaterialization.Runtime.history_keeps, Hydra.Controller.ReportMaterialization.Runtime.hidden_receipt, Hydra.Controller.ReportMaterialization.Runtime.reflects_of_history, Hydra.Controller.ReportMaterialization.Runtime.replay_hidden")
A finite sequence of reference registry calls preserves every existing binding, even when other clients intervene or allocation limits change. This gives one way to justify the callback law. For each positive reply followed by a normal callback return, require a reference history from the represented state before the call to a state represented at callback return. That history must contain a successful registration matching the intent and returned key.

Take the same interrupted pass and successful retry as in the {bpref "ordered-runtime-resumed"}[resumed step]. Strengthen the preservation premise across the interruption. Fix a key. From each state represented immediately before the unanswered call, require a reference history ending in a state represented after the new poll. Somewhere in this history a registration of the unanswered intent must succeed with that key. The retry's list of receipts then starts with the entire confirmed prefix followed by that exact intent and key.
:::

The successful registration in this history could be a replay by another client. The {ref "verification"}[SQLite fork test] shows that a replacement can agree on every confirmed receipt and the last allocated request number while assigning a different key to the unanswered intent. Proving that a particular database supplies the required history across failures remains part of the {bpref "report-materialization-runtime"}[runtime correspondence].

## Reconstructing work from the inventory

The {bpref "selection-registration-interface"}[registry interface] supplies one row per binding in a complete observation. The {bpref "sql-realization-registry"}[SQL adapters] return rows in increasing request order. The following check uses this order, which the generic interface leaves unspecified. Repeated calls can return the same key many times. Its binding appears once in the inventory.

:::theorem "ordered-runtime-inventory" (parent := "report-registration-protocol") (uses := "selection-registration-interface, ordered-runtime-hidden-receipt") (lean := "Hydra.Controller.ReportMaterialization.Inventory.check, Hydra.Controller.ReportMaterialization.Inventory.check_valid, Hydra.Controller.ReportMaterialization.Inventory.check_exact, Hydra.Controller.ReportMaterialization.Inventory.continues, Hydra.Controller.ReportMaterialization.Inventory.continues_history, Hydra.Controller.ReportMaterialization.Inventory.explains_receipt, Hydra.Controller.ReportMaterialization.Inventory.confirm, Hydra.Controller.ReportMaterialization.Inventory.confirm_result")
Fix an inclusive request range. Starting with an empty reference registry, `check` requires each row to introduce a fresh origin and supply the exact key allocated by the model. On success, origins and keys are unique. The next request number equals the first number plus the row count and is at most one past the upper bound. The reconstructed registry records an intent and key exactly when that pair occurs in the inventory, including the report ordinal and evidence.

`continues` checks both inventories under the same bounds and requires the entire earlier inventory as an exact prefix of the later one. On success, registering the added rows in order takes the earlier model to the later model. Any pair in the later inventory can then be recovered by a final replay without changing that model.

If the diagnostic `confirm` returns `some rows`, the registry's `observe` operation returned exactly those rows. They pass the comparison with the supplied earlier inventory and contain the requested pair. This gives a possible reference history ending with that receipt.
:::

:::theorem "ordered-runtime-observations" (parent := "report-registration-protocol") (uses := "ordered-runtime-inventory, ordered-runtime-retry") (lean := "Hydra.Controller.ReportMaterialization.Inventory.Observed, Hydra.Controller.ReportMaterialization.Inventory.reflects_of_observations")
Supply a relation that associates inventories with states of the Lean IO computation. A state represents a registry when one of its associated inventories reconstructs that registry. Consider each positive registration reply followed by a normal receipt callback return, including repeated registrations. For every inventory associated with the state before the call, require an inventory at callback return that passes `continues` against it and contains the returned intent and key. Then the callback law holds for this representation. Earlier bindings survive and the returned pair is recorded.
:::

Using this law requires an initial observation. The {bpref "report-materialization-runtime"}[adapter correspondence] must justify the supplied observations at the required points. Calling `confirm` later cannot establish which bindings were visible when a callback returned.

Two observations can agree even when the registry changed in between. Suppose request 3 names `out`. A temporary replacement binds 3 to `other`. Restoring the original registry and adding `debug` at 4 gives a valid extension of the first observation. Comparing either endpoint with the intervening inventory would expose the substitution. The endpoint comparison alone cannot establish continuous retention.

## Retrying after a notification failure

:::theorem "ordered-runtime-retry" (parent := "report-registration-protocol") (uses := "ordered-runtime-page, ordered-registration-retry") (lean := "Hydra.Controller.ReportMaterialization.Runtime.Keeps, Hydra.Controller.ReportMaterialization.Runtime.Reflects, Hydra.Controller.ReportMaterialization.Runtime.Rounds.retained, Hydra.Controller.ReportMaterialization.Runtime.model_retry, Hydra.Controller.ReportMaterialization.Runtime.interrupted")
Suppose `Core.step` succeeds and the final page notification fails. Assume the state after polling represents a registry. Each positive registration reply followed by a normal receipt callback return must leave a represented registry that preserves all previous bindings and records the exact intent and key.

The failed notification leaves the previous checkpoint and the page has at least one registration. There is a registry state represented just before notification such that every model state preserving its bindings admits replay of the full ordered list at every allocation limit, including zero, with no new allocations. This conclusion needs no second delivery.

Now suppose a second `Core.step` succeeds from the previous checkpoint. The reader, poll limit, registry, receipt callback and representation relation may change. Require the same fresh rows, interpretation, job observation, selector and evidence function. The second registry and callback must satisfy the same local preservation law. For each registry state represented before the failed notification, require a state represented after the second poll that retains all its bindings. Then the returned lists of intents and keys agree exactly, including order and repeats. The theorem requires no second page notification.
:::

A replacement registry that loses a binding can issue a new key for the same report. It can even allocate the original number again. The replay test in `lean-tests/ReportMaterialization.lean` checks the returned keys, the retained bindings and the allocation cursor separately. Retaining the checkpoint alone cannot recover the bindings for earlier rows.

Consider a page notification that appends an entry to a log and then throws. The caller can retry from the previous checkpoint, recover the same registration key and append a second log entry. A registry that preserves every binding can still permit repeated notifications. The {bpref "report-materialization-runtime"}[recovery obligation] includes relating the Lean operations to durable effects across failures.

## Selecting work on an open page

:::theorem "ordered-runtime-selection" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, selection-from-open-prefix") (lean := "Hydra.Controller.ReportMaterialization.Runtime.requests_iff")
Fix the producer's named selection rules and evidence function. Start from an open table and suppose classification succeeds through the current Iets row. An intent belongs to this row's request list exactly when the name is absent from both the initial table and earlier rows, the row reports a job with a matching requested output, and the intent cites the attempt, name, output and row ordinal with evidence computed from that job and the original input observation.

This membership test needs no later row, seal or resolved output path. The order and multiplicity of registrations on a successful pass follow from the {bpref "ordered-runtime-rows"}[row computation].
:::

:::theorem "open-report-pass" (parent := "report-registration-protocol") (uses := "open-report-materialization, ordered-runtime-page, selection-from-open-prefix") (lean := "Hydra.Controller.ReportMaterialization.Streaming.Run, Hydra.Controller.ReportMaterialization.Streaming.firstRow, Hydra.Controller.ReportMaterialization.Streaming.intents, Hydra.Controller.ReportMaterialization.Streaming.rebuild, Hydra.Controller.ReportMaterialization.Streaming.Exact, Hydra.Controller.ReportMaterialization.Streaming.Run.exact, Hydra.Controller.ReportMaterialization.Streaming.Exact.first_callback, Hydra.Controller.ReportMaterialization.Streaming.Run.replay, Hydra.Controller.ReportMaterialization.Streaming.Run.applied, Hydra.Controller.ReportMaterialization.Streaming.changed_prefix")
Start at ordinal zero. Consider a finite run of successful steps, each pulling one report under the {bpref "open-report-materialization"}[relay and storage premises]. Its protection cut must cover the encoded source and all earlier bytes as well as the new row. Keep the attempt, source and encoding, journal predicate, optional authority, producer-specific rules and evidence function fixed. Carry each accepted checkpoint into the next step. The page notification must return normally for a nonempty batch and is skipped for an empty one.

After any finite number of these steps, the cursor contains exactly the decoded reports, and the table equals classification from zero. Only the first report at a name can contribute intents. A diagnostic there contributes none. For a matching job, the consumer keeps repeated selections in order and constructs evidence at the original ordinal. Each returned intent and key has a matching positive registration call and receipt callback return. This witness alone does not count distinct external effects. Two successful passes over the same bytes recover the same checkpoint and ordered intents even if their readers, registries and callbacks differ. Key equality still requires registry evidence.

With one matching output, two identical reports give a single intent citing ordinal zero. Replacing the first report with a diagnostic for another name moves the citation to ordinal one while preserving the prefix length and last report. For a nonempty pass, the first range of the last pull witnesses an open snapshot containing the whole consumed prefix. The producer may already have sealed by the time a notification returns.
:::

The proof links pages by checkpoint. It orders IO within each page and leaves intervening actions unspecified. Relating this pass to the persistent consumer remains part of the {bpref "report-materialization-runtime"}[runtime correspondence].

## Replaying the named queue’s journal

:::theorem "named-report-visit" (parent := "report-registration-protocol") (uses := "ordered-runtime-rows, selection-from-open-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.returned, Hydra.Controller.NamedEvaluationMaterialization.Visit.Checked, Hydra.Controller.NamedEvaluationMaterialization.Visit.Observed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended, Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified, Hydra.Controller.NamedEvaluationMaterialization.Visit.Classified.exact, Hydra.Controller.NamedEvaluationMaterialization.Visit.demand, Hydra.Controller.NamedEvaluationMaterialization.Visit.due, Hydra.Controller.NamedEvaluationMaterialization.Visit.due_congr, Hydra.Controller.NamedEvaluationMaterialization.Visit.due_append, Hydra.Controller.NamedEvaluationMaterialization.Visit.Confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.parent, Hydra.Controller.NamedEvaluationMaterialization.Visit.rekey, Hydra.Controller.NamedEvaluationMaterialization.Visit.build, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.confirmed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Confirmed.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.false_prior")
Consider one normal return of the named queue's report worker for a grant. The enrollment check passed with rules filtered by the decoded authority and profile. Scheduled bindings must carry selections. Older bindings with neither selections nor evaluation placement pass without a comparison. No matching rule leads to a separate finish call. Otherwise the worker confirmed the descriptor and retained assignment before polling. An unknown attempt or empty unmarked page permits an idle return. A marker alone takes the append path.

On that path the worker restored the answers returned by the journal, each below the observed frontier. Every output due from the first occurrence of a name received a positive registry response in order before append. The worker checked the producer and passed the evidence, ordinal, name and output under the parent request and generation. The append received the observed frontier and exactly the polled rows and marker.

To identify the ordered requests of a successful append with those of an independent prefix, prior lookup need only agree on membership of names capable of selecting outputs on this page. Splitting a page preserves request order when the next part remembers earlier names and retains the same ordinals and policy. At frontier one, inventing a matching answer at ordinal zero satisfies the ordinal bound but suppresses the request.
:::

This establishes the local call order. Authenticate the poll and prior lookup and establish lasting receipt and append effects separately. A provider could acknowledge a registration without storing it or acknowledge an append without moving the frontier. An interrupted append can leave committed receipts with either the old or the new cursor. Advancing the outer inventory scan does not establish the progress of any particular grant.

:::theorem "named-sqlite-replay" (parent := "report-registration-protocol") (uses := "named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened, Hydra.Controller.NamedEvaluationMaterialization.Visit.priorQuery, Hydra.Controller.NamedEvaluationMaterialization.Visit.Cell, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.prior, Hydra.Controller.NamedEvaluationMaterialization.Visit.Lookup, Hydra.Controller.NamedEvaluationMaterialization.Visit.Lookup.agrees, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.replayed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.consecutive, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay.ordinals, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.omitted")
The SQLite consumer asks for the first answer to each name on the fresh page. Suppose the nonblank result cells decode to exactly those matches in the replayed prefix, possibly extended by concurrent appends. The parser restores those answers. The ordinal guard on a successful visit rules out any answer from the extension. The restored names therefore agree with the prefix on this page. The ordered registration calls agree with replay from the prefix.

Chain returned page appends from zero for one grant, descriptor, policy and registry. Pass each resulting frontier and marker to the next visit. The replayed rows cover each ordinal below the frontier exactly once. Each request due on a single pass over these rows has a positive registration response. Dropping the first answer to a selected name prevents classifying its duplicate at ordinal one as an empty list of requests.
:::

Identify the contributing visits, producer history and pinned policy separately. This result assumes the stated SQL response contract. A successful read checks only the names requested. It cannot detect the loss of an unrelated report or of a previously registered intent. Recovering a commit hidden by an error requires independent storage evidence.

# Advisory placement exchange
%%%
tag := "placement-protocol"
%%%

:::group "placement-protocol"
Placement request and reply
:::

:::definition "placement-caller-session" (parent := "placement-protocol") (lean := "Hydra.Protocol.RequestReply.Phase, Hydra.Protocol.RequestReply.Message, Hydra.Protocol.RequestReply.caller")
The shared request and reply session retains one request and a relation that determines which replies the caller accepts. In placement, the request is a snapshot and each successful reply proposes a plan. The caller can decline the request before invoking the planner. After attempting the call, it can observe a transport cut, an unsuccessful status, an invalid reply, or a proposal that satisfies the relation for that request. A cut ends this exchange without an observed reply. The caller can start a fresh advisory exchange with a request of its choice.
:::

{session_fsm Hydra.Protocol.RequestReply.Phase Hydra.Protocol.RequestReply.Message "The request and reply session used for a placement call or a single range read"}

:::theorem "accepted-placement-exchange" (parent := "placement-protocol") (uses := "placement-caller-session") (lean := "Hydra.Protocol.RequestReply.request_step, Hydra.Protocol.RequestReply.response_step, Hydra.Protocol.RequestReply.accepted_trace, Hydra.Protocol.RequestReply.response_trace")
An accepted CSLib caller trace has exactly two events. It submits the retained request and accepts a reply related to that request. Each reply satisfying the relation gives such a trace.
:::

## Checking a proposal against its snapshot

:::theorem "snapshot-placement-exchange" (parent := "placement-protocol") (uses := "accepted-placement-exchange, snapshot-placement-validation") (lean := "Hydra.Protocol.Placement.caller, Hydra.Protocol.Placement.accepted_in_model, Hydra.Protocol.Placement.plan_trace")
The snapshot adapter uses exact validation as its acceptance relation. An accepted trace submits the complete original snapshot and returns a plan that satisfies its interpreted placement contract. A successful reference plan yields such a trace. Correlating a reply with the exact offers and held charges requires the full observation, even when identifiers coincide.
:::

:::theorem "snapshot-placement-service" (parent := "placement-protocol") (uses := "snapshot-placement-exchange, authority-call-exchange") (lean := "Hydra.Protocol.Placement.Service.Producer, Hydra.Protocol.Placement.Service.initial, Hydra.Protocol.Placement.Service.network, Hydra.Protocol.Placement.Service.labels, Hydra.Protocol.Placement.Service.completed_trace, Hydra.Protocol.Placement.Service.Delivered, Hydra.Protocol.Placement.Service.exchange_iff, Hydra.Protocol.Placement.Service.caller_trace, Hydra.Protocol.Placement.Service.firstFit, Hydra.Protocol.Placement.Service.firstFit_iff, Hydra.Protocol.Placement.Service.admissible_omission")
A producer relates each snapshot to its possible proposals. Every synchronous trace that finishes both programs consists of the snapshot request and a reply for that same snapshot. The planner retains the request and the client retains the answer.

An exchange delivering a particular plan exists for every initial planner cell exactly when the producer can propose that plan and it passes the snapshot's validity check. Delivery gives an accepted caller trace.

For the reference planner, delivery is equivalent to returning that plan from `Snapshot.plan`. Suppose it selects at least one request. On the same snapshot a producer that selects nothing can deliver an empty plan the caller accepts. The reference planner cannot have supplied that answer.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.placement "One completed placement exchange. The snapshot includes the supplied offers and held charges. Individual upload calls are omitted."}

The reply label cites the whole snapshot. The transport must establish that correlation. The producer can be partial or nondeterministic. The exchange guarantees neither a response nor optimality.

## Correlating a load observation

:::theorem "scoped-load-exchange" (parent := "placement-protocol") (uses := "accepted-placement-exchange, phase-advice-effect") (lean := "Hydra.Protocol.Placement.Scope.caller, Hydra.Protocol.Placement.Scope.advise, Hydra.Protocol.Placement.Scope.check_iff_trace, Hydra.Protocol.Placement.Scope.accepted_unique, Hydra.Protocol.Placement.Scope.changed_trace, Hydra.Protocol.Placement.Scope.unchanged_of_mismatch")
An observation of held load uses the same caller phases shown above. The caller retains the offers and their local grant calls. Its request carries a tag identifying the authority domain, ledger, capacity pool and a challenge for this comparison. The reply pairs an echo with the observation.

The local check returns the payload exactly when the caller admits the two-event trace for that request and reply. The three names must be nonblank, the challenge must contain 32 bytes and the echo must match the whole tag. One echo cannot satisfy distinct request tags. In the pure model, a mismatched echo leaves the first plan in place regardless of the comparison policy. A different plan requires an accepted trace and a `changed` result from comparing that exact payload.
:::

The {bpref "scoped-load-observation"}[observation adapter] must use a fresh challenge even when a snapshot repeats. Equal snapshots can refer to different local grant calls. Correlation alone cannot establish who supplied the payload, whether it describes current demand, or whether a live exchange followed this trace. The {bpref "stale-placement-race"}[reservation race] still requires a separate grant decision.

## Uploading a snapshot in pages

:::theorem "placement-upload-preserves-snapshot" (parent := "placement-protocol") (uses := "placement-snapshot-interface") (lean := "Hydra.Protocol.Placement.Upload.assemble_exact, Hydra.Protocol.Placement.Upload.assemble_position")
The upload model assembles one snapshot from a header and ordered pages of offers. A completed upload must supply its declared number of requests. It preserves the header's identity and resource vector and the pages' exact request order. Repartitioning the request sequence into positioned pages yields the original snapshot.
:::

:::theorem "placement-upload-session" (parent := "placement-protocol") (uses := "placement-upload-preserves-snapshot, snapshot-placement-exchange") (lean := "Hydra.Protocol.Placement.Upload.Session.Phase, Hydra.Protocol.Placement.Upload.Session.Message, Hydra.Protocol.Placement.Upload.Session.Event, Hydra.Protocol.Placement.Upload.Session.caller, Hydra.Protocol.Placement.Upload.Session.append_exact, Hydra.Protocol.Placement.Upload.Session.read_exact, Hydra.Protocol.Placement.Upload.Session.Phase.project, Hydra.Protocol.Placement.Upload.Session.Event.project, Hydra.Protocol.Placement.Upload.Session.project, Hydra.Protocol.Placement.Upload.Session.accepted, Hydra.Protocol.Placement.Upload.Session.history, Hydra.Protocol.Placement.Upload.Session.history_trace")
Every finite upload path projects to the placement caller, including paths that have yet to return a plan. Begin exposes the original request. Each Append and Read keeps the handle and snapshot ID and advances its prefix by a nonempty page at the next position. Append preserves request order. Read respects the selection count declared at Finish. A path from ready to done projects to exactly the request and a valid plan for that snapshot.

Conversely, choose nonempty pages that assemble to the snapshot and reconstruct a validated plan in order. Require the plan’s snapshot ID to match and its selection count to equal the declared count, bounded by the number of requests. These pages admit a path from ready to done.
:::

{session_fsm Hydra.Protocol.Placement.Upload.Session.Phase Hydra.Protocol.Placement.Upload.Session.Message "A successful placement upload as seen by the caller. Append and Read advance their respective prefixes within a phase. Release is an attempt."}

Finish requires all input rows and declares the number of selections. A count of zero skips Read. Hiding Append, Finish and Read leaves the outer call awaiting its reply until the validated plan returns. No Release acknowledgement is required. The {bpref "placement-upload-lifetime"}[service] can expire an idle upload while receiving input or retaining a finished result. Active planning survives the idle check.

:::theorem "projected-upload-session" (parent := "placement-protocol") (uses := "placement-upload-session, projected-dialogue, snapshot-placement-service") (lean := "Hydra.Protocol.Placement.Upload.Global.Supplies, Hydra.Protocol.Placement.Upload.Global.service, Hydra.Protocol.Placement.Upload.Global.Agrees, Hydra.Protocol.Placement.Upload.Global.project, Hydra.Protocol.Placement.Upload.Global.lift_trace, Hydra.Protocol.Placement.Upload.Global.completed_iff, Hydra.Protocol.Placement.Upload.Global.mixed_impossible, Hydra.Protocol.Placement.Upload.Global.messages, Hydra.Protocol.Placement.Upload.Global.exchange, Hydra.Protocol.Placement.Upload.Global.Projects, Hydra.Protocol.Placement.Upload.Global.exchange_trace")
Fix a producer relation and one retained plan. The service model restricts the caller’s events. Finish requires a valid producer result with the original snapshot ID and the declared selection count. Each Read supplies the exact slice of that result at the requested offset.

Every service path from ready gives a caller path. While reading, the accumulated selections are a prefix of the retained plan. Conversely, agreement at the end of a caller path suffices to reconstruct the service path. A complete caller path admits some retained plan exactly when the {bpref "snapshot-placement-service"}[single planner exchange] can deliver the caller’s final plan. Even individually authentic pages cannot justify a combination outside the producer relation.

For each such service path from ready, including an unfinished one, project the same message list onto both roles. Begin, Append, Finish and Read each contribute a request and a reply. The endpoints can terminate after that list, even for a short path. Interrupting a longer transcript at the same point instead leaves the programs for its suffix. Release is a local cleanup attempt in the caller diagram and contributes no guaranteed communication.
:::

## Where the native upload proof stops

:::definition "native-placement-upload" (parent := "placement-protocol") (uses := "placement-upload-preserves-snapshot, scheduler-payload-envelopes, snapshot-placement-validation") (lean := "Hydra.Scheduler.Grpc.Upload.Policy, Hydra.Scheduler.Grpc.Upload.register, Hydra.Scheduler.Grpc.Upload.handler, Hydra.Scheduler.Grpc.Upload.planBefore")
`SnapshotUpload` uses bounded unary RPCs to exchange one logical snapshot. Begin selects a handle absent from the active table and associates it with the declared header and request extent. Each append carries its exact position and complete requests. It can replay the same accepted page until sealing. A gap, changed replay, or incorrect close cannot invoke the planner. An exact finish uses the checked assembly operation before calling the planner and retains its validated result for positional reads.

The client checks the initial handle format and verifies the handle, snapshot identity and positions on Begin, Append, Finish and result pages. It reads the declared result in consecutive pages and validates the combined selections against the original snapshot before exposing advice. These calls share one deadline. On ordinary return after obtaining a well-formed handle, the client attempts Release with at most 250 milliseconds of the remaining budget. It discards the returned result of that call. Authorization and grant remain separate exchanges.
:::

:::theorem "grpc-placement-session-refinement" (parent := "placement-protocol") (uses := "snapshot-placement-service, grpc-snapshot-planner, placement-upload-handler, placement-upload-recovery, placement-upload-table, placement-upload-input") (tags := "open-obligation")
*Open obligation.* Relate native preflight, refusal and transport cuts to the caller session. Correlate a successful unary reply with the producer and the full request. For {bpref "placement-upload-delivery"}[paged delivery], match Begin to its allocation and each Append to the edit for the exact page. The {bpref "placement-upload-input"}[input proof] needs one generation and faithful decoding. Matching acknowledgments alone can conceal a different request order.

Identify the solve for the assembled snapshot, including when Finish returns a retained answer. The {bpref "placement-upload-table"}[table proof] assumes a serialized history without reallocation at that key. Pair each decoded Read with its copy in that history and preserve the validated selections through decoding. For {bpref "placement-upload-recovery"}[recovery], justify a zero count independently. A false zero can hide nonempty advice without a Read. A copy taken before Release can still arrive later. Verify cleanup separately and account for delayed releases against a reused key.

The {bpref "remote-queue-placement"}[headless queue caller] bounds each owned connection by the invocation deadline. A reusable gRPC channel can produce an unsuccessful status locally or retry a logical call. Account for every attempt, including concurrent ones, when attributing the reply. The {bpref "reserved-grant-planner-session"}[reservation and grant exchange] separately checks current eligibility, assignment and capacity.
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

:::theorem "reserved-grant-runtime-trace" (parent := "reservation-grant-protocol") (uses := "reserved-grant-planner-session, unit-reserved-completion-store") (lean := "Hydra.Controller.ReservationGrantTrace.Run, Hydra.Controller.ReservationGrantTrace.run, Hydra.Controller.ReservationGrantTrace.Run.retry, Hydra.Controller.ReservationGrantTrace.Run.events, Hydra.Controller.ReservationGrantTrace.Run.plannerTrace")
The wrapper records the result or I/O error in a `Run` indexed by the proposal. A retry after a reservation refusal or I/O error derives the call from that proposal and uses the stored authority handle. The resulting events form a typed local trace if the caller supplies the observation premise for each returned reply. A cut needs no reply witness and leaves the timing of any commitment unknown.
:::

For a {bpref "prepared-grant-recovery"}[pending proposal], the caller can also look up the comparison and attempt local settlement. The caller can retry the same saved run more than once. Relating these replies to one advancing authoritative history under concurrent calls or writer promotion remains an adapter obligation. Recovery after planner process loss also needs access to the original proposal and authority scope. The {bpref "grant-proposal-journal-interface"}[proposal journal contract] specifies retention at that boundary.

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

:::definition "completion-waiter" (parent := "protocols") (uses := "persistence-contract, notification-contract") (lean := "Hydra.Protocol.CompletionRecovery.Exposed, Hydra.Protocol.CompletionRecovery.Waiter, Hydra.Protocol.CompletionRecovery.Waiter.Received, Hydra.Protocol.CompletionRecovery.Waiter.Correlated, Hydra.Protocol.CompletionRecovery.Waiter.Reconciles, Hydra.Protocol.CompletionRecovery.Waiter.Responsive")
A commit receipt, an agreeing replay receipt or a terminal read exposes a decision. A waiter watches one generation. For each answered read it started strictly after exposure, require a covered finite history containing the exposure, the read and that reply. Timer opportunities and notification counts can trigger reads. A responsive service delivers a definitive reply in finite time to each read submitted while connected. This condition leaves the answer unspecified.
:::

:::theorem "recover-committed-completion" (parent := "protocols") (uses := "completion-waiter, completion-read-trace, persistent-terminal-visibility, completion-preserves-decisions") (lean := "Hydra.Protocol.CompletionRecovery.recovered_read, Hydra.Protocol.CompletionRecovery.recovered_conflict, Hydra.Protocol.CompletionRecovery.retained_retry, Hydra.Protocol.CompletionRecovery.Waiter.eventual, Hydra.Protocol.CompletionRecovery.overlapping_poll, Hydra.Protocol.CompletionRecovery.no_timer")
In a covered linearizable history, every answered authoritative read of that generation started strictly after exposure returns the decision. At the read's position in one legal order, both projected networks admit a complete trace delivering that answer, with or without a wake-up. A later retry proposing a different decision gets a conflict if answered. Even if the reply is lost, the retry leaves the history unchanged in any legal order that includes it.

After exposure, suppose the waiter starts a read at each position with a timer opportunity or one or more hints, unless a terminal reply to a post-exposure read has already arrived. With timer opportunities arbitrarily late, eventual continuous connectivity and responsive service, the waiter eventually receives the exposed decision. The hint count is unrestricted, including zero and duplicates. This progress result uses only terminal visibility and correlation for the read values.
:::

:::proof "recover-committed-completion" (uses := "persistent-terminal-visibility, completion-read-trace, completion-preserves-decisions")
Response precedence puts the exposure before the later call. Preserve the decision up to that position and apply the sequential read or conflict law. Pick a timer opportunity after exposure and connectivity. Either a qualifying reply already arrived or the waiter submits a read and receives an answer. Terminal visibility fixes its value in both cases. An overlapping read may still return pending after a commit. A waiter relying solely on a missed wake-up can wait forever even with continuous connectivity and a responsive service. The model assumes the polling and service conditions and does not verify a running listener.
:::

## Which assignment can report completion?

:::definition "worker-completion-session" (parent := "protocols") (lean := "Hydra.Protocol.CompletionSession.Phase, Hydra.Protocol.CompletionSession.Message, Hydra.Protocol.CompletionSession.Path")
The local session for one assignment issues an identity and accepts a matching terminal report. A transition's message type carries its source and target phases. The identity can include the request generation and its assignment. Queries and identical retries observe the recorded phase in the surrounding protocol.
:::

{session_fsm Hydra.Protocol.CompletionSession.Phase Hydra.Protocol.CompletionSession.Message "Worker completion session generated from the Lean phase and message constructors"}

Each box represents a phase constructor. Each arrow comes from the source and target indices of a message constructor. The types carry the assignment identity and outcome, and the {bpref "worker-completion-paths"}[checked paths] establish which identities the messages can connect.

:::theorem "worker-completion-paths" (parent := "protocols") (uses := "worker-completion-session") (lean := "Hydra.Protocol.CompletionSession.completion_requires_assignment, Hydra.Protocol.CompletionSession.completion_keeps_identity, Hydra.Protocol.CompletionSession.completion_path, Hydra.Protocol.CompletionSession.completion_path_middle, Hydra.Protocol.CompletionSession.terminal_has_no_path")
The two-step path reaches completion after issuing the identity carried by the report. There is no direct transition from ready to completed, and every intermediate phase of a path to completion carries that same assignment. The completed phase has no outgoing transition path. Authenticating the worker and retaining authoritative assignment state are obligations of the surrounding protocol.
:::

:::theorem "worker-report-replay" (parent := "protocols") (uses := "worker-guarded-completion, worker-completion-paths, guarded-completion-preserves-decisions, current-dispatch-recovery") (lean := "Hydra.Agent.ExecutionAuthority.Worker.Report, Hydra.Agent.ExecutionAuthority.Worker.Report.identity, Hydra.Agent.ExecutionAuthority.Worker.Report.pending_dispatch, Hydra.Agent.ExecutionAuthority.Worker.Report.superseded, Hydra.Agent.ExecutionAuthority.Worker.Report.retry, Hydra.Agent.ExecutionAuthority.Worker.Report.session, Hydra.Agent.ExecutionAuthority.Worker.Report.other_work")
Consider ordinary worker proposals that return guard receipts. Interpret each installed guard call at its position in one legal history of recoverable grants and decisions. After a higher assignment appears for that generation, an older proposal returns stale.

Suppose the first proposal commits. A later proposal for the same generation leaves the grant and decision state unchanged. It returns `alreadyCommitted` exactly when the report is a legal completion message for the original pending dispatch’s generation, claimant and assignment and the outcome agrees. Changing the outcome alone produces a conflict. Changing the claimant or assignment produces a stale receipt. The decision remains readable, with no pending dispatch and no further session transition.

Different operations and descriptors can have the same guard identity. Check the full handle separately. The model does not authenticate the worker or establish which effects survived a lost reply.
:::

:::theorem "completion-session-refinement" (parent := "protocols") (uses := "completion-read-trace, worker-completion-paths, worker-report-replay, guarded-outcome-refinement, assignment-grant-recovery") (tags := "open-obligation")
*Open obligation.* Relate authenticated runtime calls and replies to the request and result history across disconnects, retries, conflicting reports, and replacement assignments. Account for correlation between each call and its interpreted identity and receipt. Establish that recovery can retrieve the original durable grant and terminal answer under the persistence, notification, and transport assumptions. Establish eventual dispatch and response separately under assumptions on the live services and retrying participants.
:::

:::proof "completion-session-refinement" (uses := "recover-committed-completion")
*Proof plan.* For {bpref "worker-report-replay"}[ordinary proposals], justify the order and interpretation of the installed guard calls, the issued dispatch and the decision policy. An IO error can hide a committed decision. For an authoritative read started after exposure, place its reply in a covered history containing that exposure. Justify the timer, connectivity and response assumptions of the {bpref "completion-waiter"}[waiter] for the deployed caller and service.
:::

# Worker execution control
%%%
tag := "worker-control-protocol"
%%%

:::group "worker-control-protocol"
Worker control and settlement
:::

:::definition "worker-control-session" (parent := "worker-control-protocol") (uses := "worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Command, Hydra.Protocol.WorkerControl.Evidence, Hydra.Protocol.WorkerControl.Step, Hydra.Protocol.WorkerControl.Trace, Hydra.Protocol.WorkerControl.trace_iff_mtr")
The interpreter supplies one fixed dispatch for this local session. The phase and command indices omit its identity. Commands can bind, start, observe, propose completion, revoke, seek quiescence, or settle. An observation or a completion proposal leaves the execution phase unchanged. Even two different completion proposals at an already settled phase form a legal local trace. Acceptance of either proposal requires a separate decision by the completion authority. A positive quiescence step carries evidence about the entire attempt from its execution boundary.

For one cache and a fixed confirmation premise, a local trace exists exactly when the CSLib session admits a multi-step transition with the same commands and the same initial and final phases. A pending Start can stay pending or enter the active phase. Identifying what actually ran requires evidence from the execution authority and the delivery history.
:::

{worker_control_fsm "Phase-changing commands of the typed worker execution session"}

Each arrow is witnessed by a local `WorkerControl.Step`. The arrows marked `[verified]` require the interpreter to supply positive quiescence evidence for the entire attempt. The diagram omits self-loops to show which commands can change the execution phase. The coverage proof checks every phase-changing step. Exact rebinds, active Start replays and failed launch checks can all leave the phase unchanged.

Two arrows lead from pending to quiescent. Revoke can fence an unused permission. But a cache can still report pending after another supervisor consumes the permission. Revoke can then leave the cache pending. Confirmation backed by whole-attempt evidence permits the second transition.

:::definition "worker-pending-start" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.pendingStart")
A pending cache can report refusal before any claim or after another supervisor wins the claim. A positive branch here includes successful authorization to exercise the permission. A transport cut or a generic unavailable reply alone cannot establish where the operation stopped.
:::

:::theorem "worker-rebind-retry" (parent := "worker-control-protocol") (uses := "worker-pending-start, worker-start-replay") (lean := "Hydra.Protocol.WorkerControl.bind_iff, Hydra.Protocol.WorkerControl.rebind_stutters, Hydra.Protocol.WorkerControl.pending_start_iff, Hydra.Protocol.WorkerControl.refusal_preserves_permission, Hydra.Protocol.WorkerControl.advance_outcomes, Hydra.Protocol.WorkerControl.retry_and_defer")
For one exact live binding, repeating Bind preserves the phase, charge and result of the model's `Phase.start` operation. A concrete Start can still fail its launch check, and a recovered worker that lacks the local action can report it unavailable. A preflight refusal leaves the local phase pending and charged. A later sweep can recover that binding, launch once and observe active work on a subsequent visit. A managed retirement request can leave that work active pending an independent boundary observation.
:::

Omit the observations and the same four commands, Bind, Observe, Start and Observe, can end in either `pending` or `active`. In the first case a retry can exercise the permission if the durable claim is still unused. In the second case it can only recover the existing execution. The native worker dispatch fixture reads the SQLite hold and unclaimed permission after a refused check, then loses the successful retry's reply. It checks the claimed permission, one action, a conflicting claimant and a disabled Start after settlement.

:::theorem "worker-trace-no-rearm" (parent := "worker-control-protocol") (uses := "worker-rebind-retry, worker-execution-authority") (lean := "Hydra.Protocol.WorkerControl.Trace.effects, Hydra.Protocol.WorkerControl.no_second_start, Hydra.Protocol.WorkerControl.retired_stays_disabled")
Every finite local trace admits a sequence of events in the execution model with the same phase endpoints. This establishes reachability only. For example, the proof can insert a Start before confirmation to account for a claim already consumed elsewhere. From active execution, no suffix enables a second fresh start. Once the phase records retirement, every later Start remains unavailable, even across rebinds and settlement. A deferred revocation still needs evidence that retirement took effect.
:::

These claims assume that all commands refer to one execution identity. A stale local `pending` observation at a competing supervisor cannot certify that the durable claim remains unused. A managed worker's decision about a joined failure belongs to the logical completion authority. It supplies no phase transition here.

:::theorem "worker-control-verified-settlement" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-start-replay, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.verified_settlement_trace")
With an explicit positive quiescence observation for the fixed attempt, there is a trace from a held dispatch to settlement. It binds, starts, repeats the exact start, observes the action, proposes completion, and revokes. The quiescence step precedes release of the hold.
:::

:::theorem "worker-control-live-without-quiescence" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.live_without_quiescence")
When the initial local phase is active or stopping and no positive quiescence observation is available, every finite typed trace leaves it potentially active and charged. Logical completion, revocation, and a settlement command without that observation leave the hold charged.
:::

## Which worker supplied the observation?

Two ledgers can assign the same dispatch handle. Suppose worker A revokes an unused permission and caches the quiescent phase. Worker B starts work under the same handle in the other ledger. Redirecting A's database path to B can make a check of B's current route token succeed while A still answers from its cache. In a test of the earlier SQLite worker, this released B's hold while its action was still blocked.

:::definition "worker-scoped-session" (parent := "worker-control-protocol") (uses := "worker-control-session") (lean := "Hydra.Protocol.WorkerControl.Scoped.Origin, Hydra.Protocol.WorkerControl.Scoped.Route, Hydra.Protocol.WorkerControl.Scoped.Route.cache, Hydra.Protocol.WorkerControl.Scoped.Route.target, Hydra.Protocol.WorkerControl.Scoped.Delivery, Hydra.Protocol.WorkerControl.Scoped.Delivery.apply, Hydra.Protocol.WorkerControl.Scoped.State, Hydra.Protocol.WorkerControl.Scoped.session, Hydra.Protocol.WorkerControl.Scoped.Aligned")
An origin pairs a ledger lineage with a dispatch handle. The model keeps one phase per origin. Distinct caches can share that origin, so combining their observations requires a separate continuity argument. The session interleaves completed local steps. Each step can change only the phase at the worker's cache origin. Its destination identifies the history where the observation is used or the command takes effect. A route policy is aligned when every accepted delivery has the same origin at both ends.
:::

:::theorem "worker-scoped-trace" (parent := "worker-control-protocol") (uses := "worker-scoped-session, worker-control-live-without-quiescence") (lean := "Hydra.Protocol.WorkerControl.Scoped.Delivery.commandFor, Hydra.Protocol.WorkerControl.Scoped.project_trace, Hydra.Protocol.WorkerControl.Scoped.observed_at_target, Hydra.Protocol.WorkerControl.Scoped.live_protected, Hydra.Protocol.WorkerControl.Scoped.no_live_release")
Under an aligned policy, filtering an interleaved trace by destination yields a legal local command trace at that origin. Each delivered step reports the destination's actual phases in the model. If that origin starts live and lacks positive quiescence evidence, its phase remains live and charged even when other origins have such evidence. The trace contains no successful settlement directed at that origin.
:::

:::theorem "worker-scope-substitution" (parent := "worker-control-protocol") (uses := "worker-scoped-trace") (lean := "Hydra.Protocol.WorkerControl.Scoped.substituted_release, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_no_false_release")
For a policy that inspects only the route, alignment is equivalent to excluding a settlement from quiescent to settled directed at an active destination in every state without positive attestations. Any accepted mismatch permits the example above. Bind followed by Revoke can reach quiescence at A, while Bind followed by Start can reach active at B. The model records the settlement directed at B and advances A's cache. B's phase stays active. Actual deletion of a charge is a ledger effect outside this phase model.
:::

:::theorem "worker-route-validation" (parent := "worker-control-protocol") (uses := "worker-scope-substitution") (lean := "Hydra.Protocol.WorkerControl.Scoped.Route.correlated, Hydra.Protocol.WorkerControl.Scoped.Route.permitted, Hydra.Protocol.WorkerControl.Scoped.aligned_iff_stable, Hydra.Protocol.WorkerControl.Scoped.origin_exact, Hydra.Protocol.WorkerControl.Scoped.cache_substitution, Hydra.Protocol.WorkerControl.Scoped.effect_substitution")
For a provisioned lineage, the worker guard compares the identity pinned when opening the cache with the ledger identity read for this call. Among policies enforcing that guard, alignment holds exactly when the observed lineage is also the destination of each accepted command. With this continuity and an activated route, the submitted token and claimant also match. Before activation, the guard still checks lineage but requires only an empty token and makes no claimant comparison.

Substitution before the read can pass the token and claimant checks but fails the cache comparison. Substitution after the read can pass the entire guard and still direct settlement to another history.
:::

The {bpref "worker-ledger-continuity"}[worker interpreter] must establish who supplied the cached state and which history receives the effect. An optional route token can be activated within a lineage. Trust in the responder and a single writable history per lineage must survive restart. A copied identity on two independent writers defeats that assumption.

## Exchanging commands with one worker

:::theorem "worker-control-exchange" (parent := "worker-control-protocol") (uses := "mech-syntax, worker-scoped-session") (lean := "Hydra.Protocol.WorkerControl.Exchange.Value, Hydra.Protocol.WorkerControl.Exchange.exchange, Hydra.Protocol.WorkerControl.Exchange.project, Hydra.Protocol.WorkerControl.Exchange.endpoints, Hydra.Protocol.WorkerControl.Exchange.endpoint_projection, Hydra.Protocol.WorkerControl.Exchange.network, Hydra.Protocol.WorkerControl.Exchange.labels, Hydra.Protocol.WorkerControl.Exchange.reports, Hydra.Protocol.WorkerControl.Exchange.completed, Hydra.Protocol.WorkerControl.Exchange.initial, Hydra.Protocol.WorkerControl.Exchange.realizes, Hydra.Protocol.WorkerControl.Exchange.sound, Hydra.Protocol.WorkerControl.Exchange.last_observation")
Fix one origin (ledger lineage and dispatch), an initial worker phase, a quiescence predicate and a finite command list. Projection gives one endpoint for the controller and one for the worker. Each round sends a command, takes a permitted local step at the worker and returns a phase observation. The worker uses the resulting phase for the next command.

Every legal trace for those commands admits a terminating synchronous execution of the endpoints. Conversely, every execution from the initial configuration that leaves both programs empty follows the local session in order. Each reply echoes the origin and command and reports the phases before and after the step. After a nonempty exchange, both roles retain the last observation.
:::

:::theorem "worker-control-interruption" (parent := "worker-control-protocol") (uses := "worker-control-exchange, worker-pending-start") (lean := "Hydra.Protocol.WorkerControl.Exchange.wrong_origin, Hydra.Protocol.WorkerControl.Exchange.discontinuity, Hydra.Protocol.WorkerControl.Exchange.incomplete")
A nonempty exchange cannot finish if the worker starts with a different origin. Even with matching origins, two legal steps can fail to compose. Start can take a pending permission to active, and settlement can take a quiescent one to settled. Without positive quiescence evidence, Start followed by settlement from pending cannot end in settled.

After the Start request and the worker's local step, the same two labels allow the worker to remain pending or become active. Before the reply, the controller still records pending in both executions.
:::

The {bpref "grpc-worker-control"}[native reply] carries the dispatch, operation, reservation scope and status. Only a `FOUND` reply to Observe, Revoke or ConfirmQuiescence reports a phase. The wire omits the modeled phase pair and internal ledger lineage. Every `COMPLETE` result in a `ControlReply` echoes the submitted evidence, including a negative result. This identifies the proposal. A preliminary gRPC refusal can leave the caller without a reply body. Relating statuses, cuts and later retries to one execution history still requires the {bpref "controller-worker-trace-refinement"}[worker correspondence].

## From worker handlers to the local session

The worker core accepts an execution action and a separate quiescence check. A returned action alone cannot justify releasing the hold. A direct Nix adapter can use successful return as evidence only under an explicit guarantee that the action joins all delegated work.

The local session specifies how commands may change a phase. The next two results concern the journaled Lean worker. They use its Bind, Start and Observe handlers to relate actual calls to the session and to a shared launch journal.

:::theorem "worker-cache-traces" (parent := "worker-control-protocol") (uses := "worker-cache-start, worker-control-exchange") (lean := "Hydra.Agent.ExecutionAuthority.Caches.Action, Hydra.Agent.ExecutionAuthority.Caches.Event.Ran, Hydra.Agent.ExecutionAuthority.Caches.Event.step, Hydra.Agent.ExecutionAuthority.Caches.Continuous, Hydra.Agent.ExecutionAuthority.Caches.log, Hydra.Agent.ExecutionAuthority.Caches.projection, Hydra.Agent.ExecutionAuthority.Caches.Continuous.take, Hydra.Agent.ExecutionAuthority.Caches.Event.handoff, Hydra.Agent.ExecutionAuthority.Caches.unanswered")
Fix one journaled worker cache and one dispatch origin. Record successful Bind, Start with a cache hit and Observe with a reported phase. Include completed handlers whose replies were lost. A restored binding can begin in its recovered phase. Require each successive action to start in the phase left by the preceding action.

The synchronous endpoints admit the full command sequence with the same phases. Ordering and delivery flags are supplied externally. The proof checks phase continuity without linking adjacent IO states.

Suppose the first action is a fresh Start whose reply was lost. The event is absent from the delivered replies, but the handler acquired the claim and handed off the action. No subsequent prefix of this continuous history ends in a phase that permits another fresh Start. An interruption inside a handler still requires a separate account of durable effects.
:::

:::theorem "worker-shared-start" (parent := "worker-control-protocol") (uses := "worker-cache-traces") (lean := "Hydra.Agent.ExecutionAuthority.Caches.consumed, Hydra.Agent.ExecutionAuthority.Caches.Shared, Hydra.Agent.ExecutionAuthority.Caches.Shared.excludes, Hydra.Agent.ExecutionAuthority.Caches.Shared.unique_start, Hydra.Agent.ExecutionAuthority.Caches.Shared.stale_pending")
Across caches at one origin, supply a common journal history and assign distinct invocation occurrences distinct positions. For each completed Start returning `started`, the acquisition used for handoff must take the permission from unrecorded to claimed at that position. Consumption must persist, including through retirement.

Once the journal shows consumption, even by a call that never returned, no handler at that or a later position can report a fresh Start. A completed Start that still reads pending at such a position must return `unavailable`. At most one completed handler can report `started`, even if several caches saw pending and every reply was lost. This needs no global continuity of cached phases. The adapter must justify the journal history and the correspondence of calls to positions.
:::

## Applying the session to a named realization

:::theorem "worker-dispatch-observation" (parent := "worker-control-protocol") (uses := "worker-control-port, read-only-grant-receipt") (lean := "Hydra.Controller.WorkerDispatch.Grant, Hydra.Controller.WorkerDispatch.Grant.handle, Hydra.Controller.WorkerDispatch.current_iff, Hydra.Controller.WorkerDispatch.recover_iff")
There are two ways for the {bpref "controller-worker-dispatch"}[controller] to obtain a grant through the public interface. The current lookup returns a given grant exactly when the supplied store returns a dispatch for the requested generation and the grant's handle pairs that generation with that dispatch.

Recovery returns a given grant exactly when the store reports a recorded win for the original generation, operation and request, and the handle combines that assignment with the original operation, claimant, descriptor and generation. Each equivalence relates the Lean IO operations at the same initial and final states.
:::

:::theorem "worker-advance-projection" (parent := "worker-control-protocol") (uses := "worker-advance-observation, worker-cache-observation, worker-route-validation, worker-control-exchange") (lean := "Hydra.Controller.WorkerDispatch.Projected.NamedClient, Hydra.Controller.WorkerDispatch.Projected.named_client, Hydra.Controller.WorkerDispatch.Projected.observed_scope, Hydra.Controller.WorkerDispatch.Projected.Matched, Hydra.Controller.WorkerDispatch.Projected.advance_projection, Hydra.Controller.WorkerDispatch.Projected.overlapping_observations")
A named ledger and scoped transport supply a client. Suppose its `Client.advance` returns a snapshot. The ledger check before the final Observe send reads the expected history and the valid scope submitted to the transport.

Supply a relation between caller and worker IO boundaries. Assume each such successful Observe send returning this snapshot has a related worker call for the same handle and phase. The activated route guard must permit that call for the intended ledger history. Then the worker's pinned lineage, activation and allowed claimant agree with the ledger history, submitted scope and grant claimant. The related call’s locked cache read contains the handle and reported phase together. The projected endpoints admit a single Observe exchange at that origin with the phase unchanged.

Every phase admits such a singleton exchange. Yet no aligned scoped session can report active and later pending for the same origin, even with arbitrary commands between the observations. Two caches can therefore give individually valid replies that cannot be composed into one such session.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.workerObserve "One matched Observe at a single worker cache. Between the messages the worker reads its phase without changing it. The diagram shows only communications."}

A relation that ignores its arguments permits reuse of an earlier observation. The adapter must justify delivery, the result payload and the link to any earlier Start or later completion proposal. The phase can change before the reply arrives. A transport cut need not reveal a phase at all.

The caller must still choose a trustworthy store and the corresponding worker scope. The {bpref "headless-named-realization-consumer"}[named realization consumer] sends the descriptor, including its resource demand, to the worker. The worker interprets the enclosed selection to check which derivation and output to realize. A fresh launch requires a current held assignment, matching charge rows and a successful single-use claim. A recovered receipt alone cannot authorize a new start.

A checked output can support logical success while the session remains in `active`. Revocation can leave it in `stopping`, with every named charge still held. The {bpref "worker-control-live-without-quiescence"}[live trace theorem] explains this case. An unused permission can instead be fenced before any launch. With a consumed permission the deployment must account for the entire attempt, including delegated work, before release. Even a lost reply after a committed claim can leave a charge that a replacement cannot safely release.

The worker can also protect the selected output from garbage collection with a provisional Nix root. The {bpref "named-output-handover"}[retention adapter] checks the registry's protection before removing that root. A cut can leave both roots in place. This handoff lies outside the worker control session. A root supplies no evidence that the execution has stopped, and settling a charge says nothing about which roots still protect the output.

The {bpref "controller-worker-trace-refinement"}[native trace correspondence] remains open. It must relate the durable claim, observations from each cache, accepted result and eventual release, if any, to the same dispatch and execution occurrence. The generated diagram describes the worker's local phase changes. It does not establish that the observed command joined every physical action.

## Calling the reservation authority

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedAuthority "One delivered direct worker call. A refusal also completes both roles."}

:::theorem "named-authority-exchange" (parent := "worker-control-protocol") (uses := "authority-call-exchange, authority-call-retry") (lean := "Hydra.Protocol.NamedAuthority.Request, Hydra.Agent.NamedAuthority.Command.accepts, Hydra.Protocol.NamedAuthority.network, Hydra.Protocol.NamedAuthority.Delivered, Hydra.Protocol.NamedAuthority.completed_trace, Hydra.Protocol.NamedAuthority.exchange_iff, Hydra.Protocol.NamedAuthority.error_cut, Hydra.Protocol.NamedAuthority.claim_iff")
A direct worker sends the history, reservation scope, claimant and command. Every terminated projection delivers exactly that request and a matching reply. For any initial service cell, delivery is possible exactly when the supplied typed call returns that reply at the specified IO boundaries and its constructor matches the command.

The worker’s journal returns a claim outcome exactly when that exchange delivers the outcome for the same route and dispatch. The dispatch stays fixed in both forms. A bound journal sends the configured instance in its claim command. A refusal is an answer. An IO error rules out every completed reply at that input. A cut while waiting is a possible local observation. The error alone cannot identify a physical disconnect or locate it relative to commitment.
:::

:::theorem "named-authority-served-claim" (parent := "worker-control-protocol") (uses := "named-authority-exchange") (lean := "Hydra.Protocol.NamedAuthority.served_claim")
When the configured capacity service answers a claim, the submitted route matches its configuration. The direct journal has the configured scope and the dispatch has the configured claimant. The service observed the expected history and scope and passed the resulting IO state to the launch journal. An ordinary claim called the direct journal. A bound claim called `claimAt` with precisely the submitted instance. Each returned the given outcome for the exact dispatch.
:::

:::theorem "named-instance-claim" (parent := "worker-control-protocol") (uses := "named-authority-served-claim, named-worker-claim-source, worker-cache-start") (lean := "Hydra.Protocol.NamedAuthority.start_claim, Hydra.Protocol.NamedAuthority.blind_claim")
Opening a direct worker fixes the claim source. Installing a local launch check preserves it. When Start returns `started`, the worker’s typed exchange delivered `acquired` for that source, route and exact dispatch. The exchange uses the same IO boundaries as the claim in the local handoff. For a bound worker, that request includes its instance.

Two different instances yield different commands. A call that ignores its request and always returns `acquired` still makes either journal report acquisition.
:::

The worker’s Start result witnesses local task submission. To apply the service theorem across hosts, establish that the configured authority answered this exact invocation. The instance field alone cannot authenticate the caller. The launch ledger must compare the instance with its binding in the transaction granting fresh permission.

:::theorem "named-replacement-bind" (parent := "worker-control-protocol") (uses := "named-instance-claim, named-authority-exchange, worker-cache-start") (lean := "Hydra.Protocol.NamedAuthority.Uncached, Hydra.Protocol.NamedAuthority.bind_uncached, Hydra.Protocol.NamedAuthority.Cached, Hydra.Protocol.NamedAuthority.bind_cached")
Suppose a direct worker uses the named journal and dispatch guard for the same route. Under its local lock, verification succeeds and the cache has no entry for this request, generation and assignment. If the authority reports the exact permission unrecorded and then confirms the dispatch is current, Bind inserts a pending entry. A negative current reply makes Bind unavailable. An unknown, claimed or retired-claimed permission also makes Bind unavailable. Retirement of an unused permission instead restores a quiescent entry.

After successful verification, an exact cache hit returns bound in the existing phase without requiring either reply. Even after a cache miss, another worker can consume the permission between the two observations while the dispatch remains current. The replacement can then bind pending. Only a fresh claim authorizes a new launch.
:::

Neither a staging error nor a lost connection tells a replacement which permission it will observe. A consumed permission can still cover work whose physical outcome is unknown.

:::theorem "named-staged-start" (parent := "worker-control-protocol") (uses := "named-instance-claim, worker-prelaunch-check, nix-advertised-staging-trace, nix-advertised-staging-closure") (lean := "Hydra.Protocol.NamedAuthority.Staged, Hydra.Protocol.NamedAuthority.staged_start, Hydra.Protocol.NamedAuthority.Staged.at_target")
Consider an instance-bound direct Nix worker with the named launch check installed. Suppose the dispatch’s named reservation selects a descriptor routed to a dynamic scope with a direct cache. If Start returns `started`, the typed authority first answered `current` positively for that dispatch. The worker staged the exact derivation from the configured cache into the scope’s origin and checked the launch there. The worker found the handle pending again, obtained `acquired` for the same dispatch and instance and submitted the task.

When origin and target selectors coincide, the receipt names the target and the reported derivation. The origin inspection passed the configured system check. The missing score for the received table against the advertised table is zero. Under a coherent interpretation of the received table the derivation has a usable addressed closure at that observation.
:::

The current check concerns the dispatch. The instance gate applies later, at the claim. Keep the authenticated route, Nix trust policy, publisher attribution, physical store mapping and retention through use as separate requirements. The action’s resolver must still honor the checked selection. Submission alone cannot establish successful realization, the number of bytes fetched or that other workers never fetched inputs.

### Retrying a claim after a cut

:::theorem "named-authority-lost-claim" (parent := "worker-control-protocol") (uses := "named-authority-exchange, authority-call-retry") (lean := "Hydra.Protocol.NamedAuthority.claimOnce, Hydra.Protocol.NamedAuthority.lost_claim")
Consider a single held permission, a fixed claim source and no intervening gate change. The authority consumes it, the reply is lost and an identical retry observes `alreadyClaimed`. Feeding that result to the worker’s journal reports the prior claim. Replaying the first answer instead makes the journal return `acquired` for the very same request.
:::

:::theorem "named-authority-receipt" (parent := "worker-control-protocol") (uses := "named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Grpc.decodeReply_exact")
If the native gRPC decoder accepts a reply, the request decodes to a route and command. The reply matches the command and its bytes equal the canonical encoding of that answer with the entire request echoed.
:::

A bound claim uses operation 8 (`CLAIM_AT`) with field 8 carrying the exact worker instance. A legacy claim uses operation 4 without that field. The decoder reconstructs the typed command and requires its canonical encoding. Attaching an optional identifier to operation 4 alone could allow an old decoder to ignore it. An old handler rejects operation 8.

The client draws 32 bytes for each invocation, including a retry. The `NamedAuthorityGrpc.lean` driver checks all 21 result tags. Changing only the invocation token makes the old receipt fail. In a separate case a simulated authority records a claim and then raises an error. The handler reports the outcome as unavailable with an empty body. A retry with a new token observes `alreadyClaimed`.

A typed call that ignores the route can still return a matching constructor. The {bpref "controller-worker-trace-refinement"}[deployment correspondence] requires authenticated routing, fresh invocation tokens and a link from each receipt to the particular call on one protected history. The byte check alone cannot establish that the service ran the operation or retained its effect.

## Recovering a managed launch

:::definition "managed-worker-recovery-session" (parent := "worker-control-protocol") (uses := "worker-control-session, worker-replacement-settlement") (lean := "Hydra.Protocol.WorkerControl.Managed.Binding, Hydra.Protocol.WorkerControl.Managed.Quiescence.Exact, Hydra.Protocol.WorkerControl.Managed.Retained, Hydra.Protocol.WorkerControl.Managed.Label, Hydra.Protocol.WorkerControl.Managed.session")
The recovery session begins after a managed launch permission is consumed. A replacement can attach to the recorded attempt and execution occurrence. That reply leaves the durable claim and its physical phase unchanged. An unconfirmed occurrence stays charged. The session distinguishes retention of exact quiescence evidence from delivery of the confirmation reply, so a replacement can recover the evidence after losing its attachment.
:::

:::theorem "managed-worker-recovery-traces" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-settlement-quiescence") (lean := "Hydra.Protocol.WorkerControl.Managed.attachment_preserves_execution, Hydra.Protocol.WorkerControl.Managed.consumed_never_rearms, Hydra.Protocol.WorkerControl.Managed.settlement_requires_exact_evidence, Hydra.Protocol.WorkerControl.Managed.settlement_accounts_for_occurrences, Hydra.Protocol.WorkerControl.Managed.recover_committed_quiescence, Hydra.Protocol.WorkerControl.Managed.project_trace")
No finite recovery trace can arm a fresh start. Every released hold retains quiescence evidence for the exact attempt, occurrence, and epoch, covering the declared scope and a closed launch boundary. With a faithful inventory and complete scope, the evidence excludes outstanding work and launch permissions. A checked trace recovers settlement after the evidence commits and the supervisor loses its attachment. Erasing attachment changes projects the recovery trace to the physical-phase diagram.
:::

:::theorem "worker-pending-retirement" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session, worker-trace-no-rearm") (lean := "Hydra.Protocol.WorkerControl.Managed.Stale.phase, Hydra.Protocol.WorkerControl.Managed.Stale.Step, Hydra.Protocol.WorkerControl.Managed.Stale.session, Hydra.Protocol.WorkerControl.Managed.Stale.Step.project, Hydra.Protocol.WorkerControl.Managed.Stale.project_trace, Hydra.Protocol.WorkerControl.Managed.Stale.no_launch, Hydra.Protocol.WorkerControl.Managed.Stale.exact_or_pending, Hydra.Protocol.WorkerControl.Managed.Stale.retire, Hydra.Protocol.WorkerControl.Managed.Stale.phase_only_ablation")
Consider one stale cache after another worker has consumed the managed claim. Start leaves the retained state unchanged. Every finite session from that consumed state either still displays pending or retains exact whole-attempt evidence. The commands project to a local worker trace. Given exact evidence, one trace has Start refused. Revoke still reports pending, confirmation learns the evidence and settlement keeps it.

Forgetting the shared claim admits two spurious continuations after a deferred Revoke. The phase rules alone permit Start to reach active, or a second Revoke followed by settlement to release the hold without confirmation. Neither continuation is justified for this consumed claim.
:::

:::definition "cold-worker-result-observation" (parent := "worker-control-protocol") (uses := "managed-worker-recovery-session") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Readback, Hydra.Protocol.WorkerControl.ColdResult.Terminal, Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe, Hydra.Protocol.WorkerControl.ColdResult.Readback.propose")
A replacement worker can observe the local attachment phase, the managed claim, and the execution boundary's terminal record. A joined execution may retain evidence about its result. The dispatch, occurrence, and selected work must match the request before the adapter's interpretation can yield evidence. A completion request supplying the same evidence proposes logical success to the guarded authority.
:::

:::theorem "cold-worker-result-correspondence" (parent := "worker-control-protocol") (uses := "cold-worker-result-observation, managed-worker-recovery-traces") (lean := "Hydra.Protocol.WorkerControl.ColdResult.Request.checkTranscript_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_exact, Hydra.Protocol.WorkerControl.ColdResult.Readback.observed_success_iff, Hydra.Protocol.WorkerControl.ColdResult.Readback.observe_bind, Hydra.Protocol.WorkerControl.ColdResult.Readback.quiescence_without_result, Hydra.Protocol.WorkerControl.ColdResult.Readback.result_and_phase_cuts")
A successful observation carries the interpreted evidence from the joined record for the exact claim and work. Projecting that evidence again preserves the earlier local phase read and agrees with composing both interpretations before observation. A joined record with no result permits a quiescent observation without a success proposal. A checked historical result can be available while the local hold still appears active. Changing the binding or selection refuses the same record even at a quiescent phase.
:::

*Open correspondence.* The {bpref "worker-execution-refinement"}[execution correspondence] must relate replies from the {bpref "grpc-worker-control"}[native worker] or the {bpref "managed-worker-recovery"}[managed worker] to these typed steps. For the {bpref "worker-retirement-observation"}[retirement calls], a deployment must establish the fidelity of the reads and whole-attempt quiescence. It must also account for transport cuts and reply loss and relate proposal acceptance to the completion authority. The {bpref "managed-nix-cold-result-interpretation"}[Nix interpretation] is one concrete result projection.

# Resizing a named worker
%%%
tag := "worker-scaling-protocol"
%%%

:::group "warm-pool-sessions"
Worker pool sessions
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.contractWorker "Worker 7 has no charge. Grant count 3 guards closure and provider version v5 guards the write. The local clock read is hidden."}

:::theorem "warm-pool-projection" (parent := "warm-pool-sessions") (uses := "mech-syntax") (lean := "Hydra.Protocol.WarmPool.Message, Hydra.Protocol.WarmPool.exchange, Hydra.Protocol.WarmPool.project, Hydra.Protocol.WarmPool.endpoint, Hydra.Protocol.WarmPool.endpoint_projection, Hydra.Protocol.WarmPool.network, Hydra.Protocol.WarmPool.trace, Hydra.Protocol.WarmPool.residual, Hydra.Protocol.WarmPool.completed_trace")
For a single turn the scaler, ledger and provider project the same list of messages. The scaler participates in every communication. Each synchronous run consumes a prefix in order and leaves exactly the programs for the suffix. Any supplied list admits a terminating run from arbitrary local stores. A terminating run exchanges the entire list.
:::

:::theorem "warm-pool-contraction" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.contraction, Hydra.Protocol.WarmPool.scaledDown_trace, Hydra.Protocol.WarmPool.refused_close")
A reconciliation returning `scaledDown` supplies a transcript for one claimant. The ledger observation precedes a local clock sample and the provider read. The ledger accepts closure against the observed grant count. The provider accepts zero desired replicas against the observed version. The Lean IO equations thread the intermediate states through those calls.

Omit the closure check and the projected roles can exchange a refusal followed by a write and acknowledgment. With that same demand read, clock sample, provider read and refused close, no output state gives this reconciliation a `scaledDown` result.
:::

The acknowledgment can concern a worker already at zero desired replicas. Conversely, a lost reply can leave the next turn observing zero without a `scaledDown` report. Neither observation establishes that a process stopped. Closing the gate still permits grants. A new charge can require this worker again.

{choreography_sequence HydraDocs.ChoreographyDiagramData.activateWorker "A fourth grant needs worker 7. The scaler requests one replica, observes a changed version with instance B ready and reopens launches for B."}

:::theorem "warm-pool-activation" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.activation, Hydra.Protocol.WarmPool.activated_trace, Hydra.Protocol.WarmPool.wrong_instance")
A reconciliation returning `activated` supplies a transcript for a worker requested warm for that turn or one with a charge. After the conditional write, the provider reports one desired replica, a serving instance and a version different from the first read. The ledger reopens the gate for that claimant and exactly that instance. A changed version can still name the same instance.

A transcript that reopens for a different instance still admits a terminating projection. It differs from every activation transcript that binds the instance supplied by its second read.
:::

:::theorem "warm-pressure-activation" (parent := "warm-pool-sessions") (uses := "warm-pool-pressure-evidence, warm-pool-activation") (lean := "Hydra.Controller.WarmPool.Sampled, Hydra.Controller.WarmPool.prewarmed_trace, Hydra.Controller.WarmPool.stale_ready")
Consider a standby outside the warm floor whose own ledger observation shows no charge. Feed the scheduler’s pressure check result into reconciliation at the returned IO state. If reconciliation reports `activated`, the configured sample ended after the supplied startup time. The check read that pair, observed the source claimant and took the UTC cut in order. The pair and source observation satisfy the pressure rule.

The projected activation still addresses the standby. Its conditional write is followed by a second read showing a changed version, one desired replica and a serving instance, then the ledger reopens that standby’s gate for the observed instance. For a closed standby, let a provider acknowledge the write and return the same ready version twice. Even with a warm signal the controller reports `warming`.
:::

The source charge need not span the sample. The interval measures a population and cannot identify which job consumed CPU. The operator must bind the meter to the source and preserve its clock, the file contents and the per-rule watermark. The projected exchange starts at reconciliation. The preceding telemetry reads are local IO observations.

## Interleaving scaling decisions

:::theorem "warm-pool-lane-projection" (parent := "warm-pool-sessions") (uses := "warm-pool-projection, warm-pool-lanes") (lean := "Hydra.Protocol.WarmPool.Fleet.inLane, Hydra.Protocol.WarmPool.Fleet.parallel, Hydra.Protocol.WarmPool.Fleet.initial, Hydra.Protocol.WarmPool.Fleet.run_iff, Hydra.Protocol.WarmPool.Fleet.lane_prefix, Hydra.Protocol.WarmPool.Fleet.complete_iff, Hydra.Protocol.WarmPool.Fleet.crossed_closes")
Give each serial lane its own ordered transcript. Tag each rendezvous with the lane whose task observed it. These tags record provenance in the model. They add no wire fields.

An interleaved recording follows the projected networks exactly when each lane’s subsequence follows its own network. Every prefix leaves each lane with the programs for its remaining messages. All roles can finish on that recording exactly when every lane has its full transcript in order.

Two lanes can ask to close gates for claimants 19 and 20. The replies carry only a Boolean. Swapping which lane receives the positive reply leaves the untagged messages unchanged but breaks the original projection.
:::

:::theorem "warm-pool-fleet-turn" (parent := "warm-pool-sessions") (uses := "warm-pool-lane-projection, warm-pool-activation, warm-pool-contraction") (lean := "Hydra.Controller.WarmPool.Fleet.turn, Hydra.Protocol.WarmPool.Fleet.turn_result, Hydra.Protocol.WarmPool.Fleet.Alone, Hydra.Protocol.WarmPool.Fleet.activation_alone")
A returned turn preserves its worker descriptor. It carries forward the watermark returned by the supplied pressure check, or the previous watermark when there is no rule. It exposes the reconciliation result for the effective worker. A returned reconciliation error discards idle evidence. A pressure callback that throws before reconciliation falls outside this result. On activation the controller uses the instance confirmed by the second provider read. That turn’s projected activation can finish with every other lane still at its initial program.

The argument assumes correct attribution and ordered transcripts within each lane. A pressure check can read a source assigned to another lane before reconciliation. The projection alone gives no independence of ledger effects, response-time bound or guarantee that the runtime will schedule a particular interleaving.
:::

These IO equations describe the supplied operations. A provider that ignores the write and returns a different version can satisfy the observation checks. To interpret the transcripts as physical actions, establish exclusive control of each worker, atomic exclusion of competing launches, version checks on a stable identity and accurate readiness reads that reflect completed writes. Include delayed writes and lost replies in that argument.

## Does an inspection establish readiness?

:::theorem "warm-pool-inspection-match" (parent := "warm-pool-sessions") (uses := "warm-pool-inspection, warm-pool-projection, warm-pool-turns") (lean := "Hydra.Protocol.WarmPool.Inspection.matched_iff, Hydra.Protocol.WarmPool.Inspection.observed_iff, Hydra.Protocol.WarmPool.Inspection.unavailable_iff, Hydra.Protocol.WarmPool.Inspection.provider_trace, Hydra.Protocol.WarmPool.Inspection.running_iff, Hydra.Protocol.WarmPool.Inspection.separate_cuts, Hydra.Protocol.WarmPool.Inspection.signal_iff")
A successful provider read determines the two projected messages `inspect` and `inspected` in order. A read error gives no view. The ledger observation is a separate input. The gate matches exactly when one replica is desired and both observations name the same instance. Two absent identities never match.

Suppose reconciliation for the same worker reads the same demand and view and its clock succeeds. It returns `running` with no idle sample exactly when the identities match as above and the worker has an effective baseline or a charge.

For the same rule, worker, source charge, sample pair and time, the pressure predicate signals a rate exactly when inspection marks that rate as a candidate and the last sample is newer than the watermark. The scaler separately checks its startup cutoff.
:::

First the gate admits a Pod but no instance is serving. Later the gate is closed and that Pod is serving. The first gate and second provider view match even though neither simultaneous pair does.

## Polling the latest baseline

{choreography_sequence HydraDocs.ChoreographyDiagramData.baselinePoll "One successful poll. A new challenge can return the same interval as an earlier poll."}

:::theorem "baseline-latest-exchange" (parent := "warm-pool-sessions") (uses := "authority-call-exchange, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Grpc.handle_ok, Hydra.Controller.Planning.Baseline.Grpc.network, Hydra.Controller.Planning.Baseline.Grpc.exchange_trace, Hydra.Controller.Planning.Baseline.Grpc.completed_trace")
Use the gRPC handler’s successful returns as the service relation for the request and reply bodies. Each return admits a terminating exchange from any initial service cell. Every terminating projection delivers the original request and a response for its challenge. The latest-value read at the handler’s IO boundaries returned a pair. Decoding the reply with that challenge returns the same pair, including its meter identity and timestamps.
:::

An empty cell or a failed read cannot support this successful exchange. The projection assumes the relay receives the handler’s actual response. A sender that knows the challenge can encode a different pair. The operator must protect the route and bind the producer to the intended population.

:::theorem "baseline-paired-poll" (parent := "warm-pool-sessions") (uses := "baseline-latest-exchange, baseline-rpc-body") (lean := "Hydra.Controller.Planning.Baseline.Grpc.fetch, Hydra.Controller.Planning.Baseline.Grpc.same_nonce, Hydra.Controller.Planning.Baseline.Grpc.read_ok, Hydra.Controller.Planning.Baseline.Grpc.Correlation, Hydra.Controller.Planning.Baseline.Grpc.Paired, Hydra.Controller.Planning.Baseline.Grpc.Delivered, Hydra.Controller.Planning.Baseline.Grpc.read_trace, Hydra.Controller.Planning.Baseline.Grpc.expired, Hydra.Controller.Planning.Baseline.Grpc.old_reply")
A successful client poll draws a challenge, fetches the response to the encoded request and decodes the pair. Its final monotonic clock sample is strictly before the client deadline. Even a valid body cannot rescue a poll at the deadline.

Assume every successful fetch at this endpoint has a related invocation of the configured handler with the same request, the same response and a successful status. The relation records the endpoint, deadline, both bodies and both calls’ IO boundaries. Then the handler decoded the very 32 bytes the client drew. Its latest-value read returned the client’s pair, and the projected sessions terminate with those bodies.
:::

The deployment must supply that pairing. A previous response still decodes if the challenge repeats, even when the current source has changed and the handler cannot give that response now. Matching bytes alone cannot establish which invocation served the poll. The random draw does not prove uniqueness or sample freshness.

:::theorem "baseline-published-poll" (parent := "warm-pool-sessions") (uses := "baseline-paired-poll, baseline-publication-trace") (lean := "Hydra.Controller.Planning.Baseline.Grpc.published_trace")
Apply the pairing assumption to the client at the relay’s configured host, port and timeout. When one relay turn returns a published pair, its poll and publication share the same pair and the same poll boundaries. The handler read that pair and the relay staged its encoded bytes before renaming the file.
:::

:::theorem "baseline-relay-replay" (parent := "warm-pool-sessions") (uses := "baseline-latest-exchange, warm-pool-pressure-evidence") (lean := "Hydra.Controller.Planning.Baseline.Grpc.advances, Hydra.Controller.Planning.Baseline.Grpc.eligible, Hydra.Controller.Planning.Baseline.Grpc.repeated_read")
When a relay has a retained pair, acceptance requires the same meter, a strictly later elapsed endpoint and a UTC endpoint no earlier than before. Without a retained pair, a pair that produces a positive pressure signal passes `Relay.accepts` for the same policy at the same cut.

Suppose another successful poll reads that same pair. Even with a new challenge, the response decodes to the old observation. Keeping the previous file rules out accepting it again at any cut. Keeping the scheduler’s elapsed watermark independently rules out a second positive signal for that rule, even if demand changes. Remove both records and the checks can pass again at the original cut.
:::

Passing the relay policy alone says nothing about deadlines, file size limits or successful publication. The relay and scheduler can check the pair at different times. A pair can expire between file publication and the {bpref "warm-pressure-activation"}[scheduler’s read]. The {bpref "baseline-file-relay"}[relay] must preserve the original observation through file replacement.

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

:::definition "dispatch-reconciliation-observations" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-session, bounded-dispatch-reconciliation") (lean := "Hydra.Controller.ReconciliationTrace.Observation, Hydra.Controller.ReconciliationTrace.run, Hydra.Controller.ReconciliationTrace.normalizeScope, Hydra.Controller.ReconciliationTrace.normalize, Hydra.Controller.ReconciliationTrace.Recorded, Hydra.Controller.ReconciliationTrace.Witness")
The instrumented sweep records inventory and dispatch calls and replies, entry to the work callback, evidence acceptance, and guarded resolution calls and replies. Observations for different generations can interleave. The scope checker distinguishes a successful inventory, including an empty reply, from a read failure. The per-key checker validates the observed order and correlation of the selected key, dispatch, and resolution arguments. A witness records one typed path from the ready phase. Each message determines both the next phase and the payloads it appends. The checker interprets accepted evidence as a success report for the issued assignment. A callback that stops before evidence acceptance can leave an assigned prefix. The sweep result retains worker and evidence failures. A resolution reply retains the exact receipt. A resolution I/O error yields an uncertain phase.
:::

:::theorem "dispatch-reconciliation-observed-trace" (parent := "reconciliation-protocol") (uses := "dispatch-reconciliation-observations") (lean := "Hydra.Controller.ReconciliationTrace.Witness.path, Hydra.Controller.ReconciliationTrace.Witness.starts, Hydra.Controller.ReconciliationTrace.Recorded.submission, Hydra.Controller.ReconciliationTrace.Recorded.resolved, Hydra.Controller.ReconciliationTrace.Recorded.uncertain, Hydra.Controller.ReconciliationTrace.Witness.exchangeTrace, Hydra.Protocol.Reconciliation.payloadsExchangeTrace")
Every witness starts with the inventory request. A lone commit receipt cannot witness a reconciliation, even though a synchronous network can deliver it. A resolved path appends the receipt for its own key to the submitted proposal. An uncertain resolution keeps the transcript through submission without a reply. Projecting the recorded payloads gives synchronous endpoints that admit this finite trace in order and terminate.
:::

The {ref "verification"}[verification chapter] describes the bounded sweep fixture and its checks for stale and committed receipts, a missing dispatch, and a successful empty inventory.

The deployment supplies the scoped authority and establishes who may act for a recorded claimant. A worker's evidence is accepted under the supplied policy. Relating the observed calls and their effects to one permitted advancing authoritative history across asynchronous executions remains a {bpref "completion-session-refinement"}[protocol obligation]. Preserving that history across writer promotion requires a {bpref "database-failover-refinement"}[separate refinement].

# Replay and delivery recovery

:::group "protocol-delivery-recovery"
Protocol delivery and replay
:::

A delivery protocol reconstructs pending obligations and associates acknowledgments with committed occurrences. An advisory wake-up can help a consumer decide when to look for pending work. A {bpref "standing-delivery-recovery"}[standing subscription] can leave an occurrence pending after its service window expires. A worker deciding whether to interrupt shared work must recheck the {bpref "standing-execution-races"}[remaining demand] and its authority to interrupt.

:::theorem "delivery-record-refinement" (parent := "protocol-delivery-recovery") (uses := "dispatch-obligation") (lean := "Hydra.Delivery.Journal.recover, Hydra.Delivery.Journal.recover_record, Hydra.Delivery.Journal.recover_acknowledge, Hydra.Delivery.Journal.recover_applyChanges")
Interpret occurrence and acknowledgment records as the explicit pending set of unacknowledged occurrences together with the acknowledgment records. Computing this interpretation after a record or acknowledgment operation agrees with applying the corresponding operation to the explicit representation. The equation extends to every finite sequence of those operations.
:::

Acknowledging an unrecorded occurrence leaves the journal's acknowledgment set unchanged. A protocol that receives an acknowledgment early can preserve it until the occurrence is visible or recover it by retry. Under a per-occurrence delivery contract, evidence of partial batch success can discharge each occurrence it covers. An atomic batch can discharge them together when its acknowledgment covers every occurrence.

:::theorem "replay-unacknowledged-delivery" (parent := "protocol-delivery-recovery") (uses := "notification-contract, recoverable-dispatch, delivery-record-refinement") (tags := "open-obligation")
*Open obligation.* State which occurrence and acknowledgment records survive the covered failures. A claim can record a durable occurrence identity or commit durable information that determines it. Show that recovery returns the same outstanding occurrences and acknowledgments as the model, including when a crash occurs between applying the external effect and recording its acknowledgment.
The {bpref "exactly-once-recovery-counterexample"}[recovery counterexample] shows that a pending obligation is compatible with either an unapplied effect or an applied effect whose acknowledgment was lost. If the destination must apply each effect once, relate the retry key to its deduplication state and specify the failures that state survives.
Reassignment changes dispatch eligibility. Acknowledgments still need evidence of the corresponding effect. Progress applies to outstanding obligations that remain owed and eligible.
:::

# Confirming retention at another store
%%%
tag := "receipt-handoff"
%%%

:::theorem "receipt-handoff-session" (parent := "protocols") (uses := "authority-call-exchange") (lean := "Hydra.Protocol.ReceiptHandoff.Request, Hydra.Protocol.ReceiptHandoff.Ack, Hydra.Protocol.ReceiptHandoff.Accepts, Hydra.Protocol.ReceiptHandoff.Message, Hydra.Protocol.ReceiptHandoff.exchange, Hydra.Protocol.ReceiptHandoff.endpoints, Hydra.Protocol.ReceiptHandoff.delivered_iff, Hydra.Protocol.ReceiptHandoff.caller_iff")
A caller asks a receiving registry to retain a subject or to observe it under a known reference. An acknowledgment is possible in the completed projected exchange exactly when the typed caller can accept it. It must carry the same subject and match any supplied reference. This equivalence quantifies over possible receiving states. It leaves the state of the chosen receiver open.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.receiptHandoff "One projected exchange. Supplying a receiving reference requests observation only. The reply carries either an acknowledgment or a refusal."}

:::theorem "receipt-handoff-retry" (parent := "protocols") (uses := "receipt-handoff-session, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.perform, Hydra.Protocol.ReceiptHandoff.install_cut, Hydra.Protocol.ReceiptHandoff.retained_retry, Hydra.Protocol.ReceiptHandoff.observe_read_only, Hydra.Protocol.ReceiptHandoff.observe_iff, Hydra.Protocol.ReceiptHandoff.replaced, Hydra.Protocol.ReceiptHandoff.stale")
The caller sees the same interrupted trace before and after installation. If the receiver preserves the installed binding, a repeated request can recover the same reference with the current observation tag. An observation leaves the model state unchanged and succeeds exactly for the active subject and reference, returning the current tag. Replacing the binding can defeat recovery. Even with the binding intact, an old tag can pass the caller's checks while the receiver now returns a different tag.
:::

A {bpref "named-receipt-handoff"}[successful Lean receive or observe call] supplies a possible exchange. To rely on it, identify the receiving authority and match the reply to the current request. Protecting a result through collection requires additional evidence about the lifetime of the receiving roots.

:::definition "receipt-retention-phase" (parent := "protocols") (uses := "receipt-handoff-session") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.Phase, Hydra.Protocol.ReceiptHandoff.Retention.history, Hydra.Protocol.ReceiptHandoff.Retention.attempt, Hydra.Protocol.ReceiptHandoff.Retention.Change, Hydra.Protocol.ReceiptHandoff.Retention.handle, Hydra.Protocol.ReceiptHandoff.Retention.session")
Can a caller retry after losing the reply that installed its roots? Fix one receiving registry and one binding. Its subject and reference describe a possible installation until prepared, then identify that immutable binding. A lookup finds the reference even after release. A receive can install, repair or replay. A check using a known reference can only observe an active binding.

This extension of the {bpref "receipt-handoff-retry"}[retry session] allows preparation, root loss, repair and authorized release while disconnected. A supplied tag stands for an independently successful store check for that attempt. An absent tag or a refusal gives no positive evidence. The tag text alone cannot establish that a check occurred.
:::

:::theorem "receipt-retention-retry" (parent := "protocols") (uses := "receipt-retention-phase, authority-call-retry") (lean := "Hydra.Protocol.ReceiptHandoff.Retention.observe_iff, Hydra.Protocol.ReceiptHandoff.Retention.repair, Hydra.Protocol.ReceiptHandoff.Retention.projected, Hydra.Protocol.ReceiptHandoff.Retention.answered, Hydra.Protocol.ReceiptHandoff.Retention.closed, Hydra.Protocol.ReceiptHandoff.Retention.after_release, Hydra.Protocol.ReceiptHandoff.Retention.distinguish, Hydra.Protocol.ReceiptHandoff.Retention.lost_reply, Hydra.Protocol.ReceiptHandoff.Retention.rollback")
With successful checks available, lookup and the two requests distinguish all four phases. After the same installation and lost reply, loss of a root permits repair under the original reference. Release instead prevents repair. Every trace prefix from a tombstone preserves it, even when the operation ended before its first root was installed. No new call or disconnected retry then yields a positive answer. Each positive answer from a fresh call or retry projects to the caller session and describes an active binding at the decision.

An earlier acknowledgement can still match the request. Restoring an earlier pending snapshot can even allow a repair with the same reference. Preserve the registry history without rollback or forks. The session models decisions and changes between attempts. It leaves delayed delivery after release outside the model. The {bpref "named-receipt-active-retry"}[adapter checks] concern separate reads. Neither an atomic receive nor permission to release the source follows.
:::

## When does delivery require an upload?

A receiver might already hold the output, even after an installation reply was lost. Without a known receiving reference, the {bpref "named-delivery-controller"}[sender] probes first. With a known reference it only observes.

{choreography_sequence HydraDocs.ChoreographyDiagramData.namedDelivery "One successful installation. The sender orders three separate exchanges. The publisher can be a local callback. Its return alone says nothing about the receiving store."}

:::theorem "named-delivery-session" (parent := "protocols") (uses := "authority-call-exchange, named-delivery-confirmation") (lean := "Hydra.Protocol.NamedDelivery.Exchange, Hydra.Protocol.NamedDelivery.exchange_iff, Hydra.Protocol.NamedDelivery.Conversation, Hydra.Protocol.NamedDelivery.perform_iff, Hydra.Protocol.NamedDelivery.Routed, Hydra.Protocol.NamedDelivery.send_origin, Hydra.Protocol.NamedDelivery.delivered, Hydra.Protocol.NamedDelivery.refused_probe, Hydra.Protocol.NamedDelivery.retry_hit")
The controller’s typed loop returns a confirmation or refusal exactly along the corresponding sequence of projected calls. Each returned report comes from a prepared session for the original order and any pinned reference. Each receiving call that returns a typed answer checks the echoed order, challenge and action.

A refusal at the probe stops the attempt, even if publication and installation could succeed separately. Only a request for publication permits a push. An installation error after a successful push leaves the effect uncertain. If a later probe confirms the same order, that retry succeeds independently of the publisher.
:::

This accounts for calls made directly by the controller. A callback could have private effects. A lost reply can lead to another upload if the next probe still requests one.

:::theorem "named-delivery-echo" (parent := "protocols") (uses := "named-delivery-controller") (lean := "Hydra.Controller.NamedDelivery.Grpc.decodeReply_exact")
An accepted reply is for the caller’s exact request. Its complete bytes equal the canonical encoding of that answer and the controller’s reply check succeeds. A nonce alone would miss an answer for another assignment if the same nonce were reused. For example, two selections can have the same retained artifact and different descriptors. Replaying one confirmation for the other fails the full echo check.

This implication covers the reply decoder. Replaying a previously valid answer against its original request under the same byte limit satisfies the decoder. The parties still need a fresh challenge, a trusted channel and evidence that the receiver actually made its observation.
:::

:::theorem "named-delivery-retention" (parent := "protocols") (uses := "named-delivery-session, receipt-retention-retry") (lean := "Hydra.Protocol.NamedDelivery.lookup, Hydra.Protocol.NamedDelivery.receiving_iff, Hydra.Protocol.NamedDelivery.handoff")
Treat the protected order as the subject and the report as evidence of one fresh check. A positive probe uses the reference in the reply. Like an observation under a pinned reference, it requires an active binding. An installation can also complete an absent or pending binding. Once the lookup sees a release marker it cannot confirm or reinstall that key. A reply based on an earlier check can still arrive after release.

Each such decision projects to the unary handoff and its accepting caller. A matching message alone cannot identify the receiver’s phase. The deployment must establish the binding, the actual lookup and the fresh store check independently.
:::

## Observing a selection together
%%%
tag := "joint-observation-protocol"
%%%

A receiver can have the first output on Monday and the second on Tuesday without ever having both. Two {bpref "receipt-handoff-session"}[single handoffs] can then succeed, even with the same observation label. A caller that needs both together requests one certificate covering its entire selection.

:::theorem "joint-observation-exchange" (parent := "protocols") (uses := "authority-call-exchange, accepted-placement-exchange") (lean := "Hydra.Protocol.JointObservation.exchange, Hydra.Protocol.JointObservation.endpoints, Hydra.Protocol.JointObservation.Accepts, Hydra.Protocol.JointObservation.Message, Hydra.Protocol.JointObservation.Delivered, Hydra.Protocol.JointObservation.delivered_iff, Hydra.Protocol.JointObservation.caller_iff, Hydra.Protocol.JointObservation.exchange_iff, Hydra.Protocol.JointObservation.covered")
The projected endpoints can finish and the caller can accept the same reply exactly when both traces exchange the retained request and its correlated reply, the service permits that reply and the caller’s checker accepts it. Even a service allowed to send anything cannot make a rejected certificate pass. If the checker requires exact root coverage, every accepted certificate has precisely the requested roots.
:::

{choreography_sequence HydraDocs.ChoreographyDiagramData.jointObservation "One joint exchange. Here the recipient requires the whole selection at one cited receiving observation. The arrows omit the recipient’s evidence checks."}

The {bpref "joint-capture-transfer"}[store checker] compares the selection and its closure against one receiving view. The caller still needs evidence of the view’s origin and coherence. An old certificate may pass the same checks after the outputs disappear. The exchange models successful communication and gives no progress guarantee.

# Progress
%%%
tag := "protocol-progress"
%%%

Trace inclusion checks safety of visible interactions. A progress claim also accounts for maximal executions, including deadlock and divergence, under explicit transport and fairness assumptions.
[Lynch and Tuttle, Input/Output Automata](https://groups.csail.mit.edu/tds/i-o-automata.html)

:::theorem "trace-equivalence-allows-deadlock" (parent := "protocols") (lean := "Hydra.Protocol.Progress.traceEq_with_request_deadlock")
Two initial states of a labelled transition system have the same finite traces. Every request transition from one enables a reply. A request transition from the other can reach a terminal state without replying.
:::

The {bpref "scheduler-progress"}[scheduler progress obligation] connects those assumptions to eligibility, capacity, and service for outstanding work.
