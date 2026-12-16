import HydraDirectoryApi.ExecutorDirectory
import HydraWorker.NamedAuthority
import HydraAuthority.Discovery
import HydraCompletionApi.Evidence
import HydraCompletionApi.LaunchRecovery
import HydraCompletionApi.ManagedRetention
import HydraCompletionApi.Reserved
import HydraCompletionApi.ReservedEvidence
import HydraCompletionApi.Store
import HydraRegistryLaws.DecisionRecovery
import HydraAdmission.GrantProposalJournal
import HydraRegistryLaws.GrantRecoveryTrace
import HydraRegistryApi.JobsetRunRegistry
import HydraNotifications.Notifications
import HydraWebLaws.Jobsets.NotificationBackend
import HydraNotifications.Notifications.Inbox
import HydraNotifications.Notifications.Observation
import HydraNotifications.Notifications.Runtime
import HydraNotifications.Notifications.Subscribers
import HydraRegistryRealizationApi.RealizationRegistration
import HydraQueueLaws.NamedEvaluationMaterialization.Recovery
import HydraRegistryLaws.ReportMaterialization.Ordered
import HydraRegistryLaws.ReportMaterialization.Recovery
import HydraRegistryLaws.ReportMaterializationRefinement
import HydraRegistry.StandingEvaluation
import HydraWorker.WorkerDispatch
import HydraExecutionLaws.BackendContract
import HydraExecutionLaws.BackendSubstitution
import HydraExecutionLaws.BackendSubstitution.Ports
import HydraExecutionLaws.CompletionContext
import HydraExecutionLaws.GrantAuthorization.Handoff
import HydraExecutionLaws.GrantAuthorization.History
import HydraExecutionLaws.GrantAuthorization.Release
import HydraExecutionLaws.GrantAuthorization.Replay
import HydraExecutionLaws.InvocationHistory
import HydraAuthority.InvocationNamespace
import HydraExecutionLaws.JobPublication.Substitution
import HydraExecutionLaws.ObservationKeys
import HydraExecutionLaws.Persistence
import HydraExecutionLaws.ScopedCompletionObservations
import HydraEvaluationApi.Backend
import HydraEvaluationApi.Journal
import HydraJobsetApi.ActivityObservation
import HydraJobsetApi.Service
import HydraNixReportApi.Report
import HydraPlacement.Snapshot
import HydraStoreApi.Capabilities
import HydraMetering.PhaseSampler
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Interfaces" =>
%%%
tag := "interfaces"
file := "Interfaces"
%%%

Each interface defines operations, observable results and obligations after interruption. The Lean signature gives the types. You can {ref "interface-client-check"}[check a client] against a compiled interface. A conforming adapter must also satisfy the laws for its operations.

:::table +header
* * Interface
  * Input or scope
  * Observable result
* * {bpref "jobset-service-interface"}[Jobsets]
  * Configured scope and command
  * Jobset summaries, detail or trigger result
* * {bpref "scoped-jobset-registration"}[Invocation]
  * Scoped trigger
  * Original binding and invocation
* * {ref "evaluation-interface"}[Evaluation]
  * Invocation and job name
  * Attributed job or diagnostic. Absence requires coverage
* * {ref "realization-registration-interface"}[Build registration]
  * Attempt, job and selection
  * Stable completion key
* * {bpref "phase-measurement-source"}[Load samples]
  * Execution, population and clock
  * CPU counters when available
* * {ref "executor-directory-interface"}[Executor membership]
  * Role, reservation history and expected revision
  * Advertised route, instance and revision
* * {ref "placement-snapshots"}[Placement]
  * Offers, limits and charges
  * Proposal feasible in that snapshot
* * {ref "admission-interface"}[Admission]
  * Eligible work and shared capacity
  * Authorized allocation
* * {bpref "worker-control-port"}[Worker control]
  * Command and dispatch
  * Worker observation or refusal
* * {ref "realization-interface"}[Realization]
  * Derivation and requested names
  * One admissible bundle
* * {ref "completion-interfaces"}[Completion]
  * Request and generation
  * Authority, decision or historical receipt
* * {ref "artifact-store-interface"}[Publication]
  * Destination and selected roots
  * Joint usability in one view
* * {bpref "store-retention-versus-closure"}[Retention]
  * Protected roots and lifetime
  * Usability in each promised view
* * {ref "delivery-interfaces"}[Notifications]
  * Occurrence and destination
  * Receipt or unconfirmed delivery
:::

{ref "semantics"}[Request semantics] defines admissible answers. {ref "protocols"}[Protocols and sessions] constrain exchanges. {ref "implementations"}[Adapters] must establish {ref "backend-conformance"}[conformance] under stated failures and progress assumptions. The {ref "external-realization-ingress"}[external submission contract] includes a local implementation for configured targets.

# Evaluation and discovery
%%%
tag := "evaluation-interface"
%%%

An {tech}[evaluation invocation] produces {bpref "discovery-observation"}[reports] for one {tech}[input observation]. The {bpref "accepted-report-prefix"}[accepted prefix] permits early use. {bpref "evaluation-reuse"}[Reuse] requires compatible inputs and freshness policy. Preserve the original invocation, provenance and scope of any certificate.

Terminal status records how evaluation ended. A missing name establishes {bpref "absence-requires-coverage"}[absence] only inside certified coverage.

:::group "evaluation-contracts"
Evaluation interface
:::

:::definition "jobset-service-interface" (parent := "evaluation-contracts") (lean := "Hydra.Jobset.Service, Hydra.Jobset.Detail, Hydra.Jobset.History, Hydra.Jobset.RunHandle, Hydra.Jobset.RunDetail, Hydra.Jobset.TriggerResult, Hydra.Jobset.Operations, Hydra.Jobset.Topology, Hydra.Jobset.Machine, Hydra.Jobset.StepSummary")
Every provider supplies `list`, `read` and `trigger`. History, operations and step queries can fail as unavailable. The catalog can report unsupported. Logs and restart are optional.

Callers can group the summaries from `list` by project name. `read` reports whether the jobset exists. For a configured jobset it gives the enabled flag, source, selected outputs and latest run if available. The latest run can have an earlier source and different selections.

`operations` pairs one listing with the configured execution routes. When available, `topology` describes how the gateway delegates evaluation, realization and placement. An evaluator command and a store selector can suffice to execute work with no separate executors in `machines`.

When supplied, `realizationRoutes` lists the scheduler’s configured worker claimant IDs in route order. A result reader for a past build supplies no evidence of a current route. Neither a route nor a free slot establishes eligibility.

A route can advertise systems or fixed profiles without being reachable. A direct worker’s `inUse` counts outstanding calls from this gateway’s pool. A failed call can release a slot while remote work continues. Shared reservation limits apply across routes. The listing and the counters can come from different instants.

When available, `resources` covers the whole pool, including charges outside the listed jobsets. Each named resource reports its capacity, charged units and uncharged remainder. Missing readings differ from a successful read with no resources.

`steps` reports the latest run for each configured jobset where available. Registration alone leaves the build list unknown. Earlier runs may still be active.

`history` lists retained run numbers for the project and jobset. A handle with an epoch supports an exact `run` request using both fields. The reply includes the original selections. A missing epoch leaves the number visible without a stable link. Retention depends on the provider. A failed read cannot establish absence.

The caller authorizes `trigger` for the project, jobset, force flag and optional trigger identity. An I/O error can hide a committed trigger. The {bpref "jobset-gateway-session"}[gateway] distinguishes reuse of an active run from replay of a durable registration. Only the latter requires recovery by trigger identity.

An optional `restart` command adds an exact parent run handle to a scoped submission. A durable response identifies the new run, its epoch and whether the request was already committed. The new run’s detail can carry the retained parent handle. Registration preserves the parent’s reports and charges.
:::

:::definition "jobset-work-catalog" (parent := "evaluation-contracts") (uses := "jobset-service-interface") (lean := "Hydra.Jobset.CatalogQuery, Hydra.Jobset.CatalogCursor, Hydra.Jobset.Catalog, Hydra.Jobset.CatalogRun, Hydra.Jobset.CatalogBuild, Hydra.Jobset.Work, Hydra.Jobset.WorkKey, Hydra.Jobset.Catalog.valid")
`catalog` pages through retained invocations across visible jobsets in decreasing admission number, including earlier runs of the same jobset. Each page reports evaluation and admitted builds separately. An empty build list cannot establish that all selections were handled. Use the project, jobset and history handle with its epoch for run detail.

A direct status records the caller’s observation. A registry alone supplies no outcome. A scheduled observation can report a decision or an assignment on pending work. Interpret request and generation together within the role and authority. A current assignment can change before display.

For scheduled work, an optional `grant` identifies the winning operation, claimant and assignment for that request and generation. The grant can remain visible after a decision. Its `held` flag reports the reservation at the time of the read. A released reservation can coexist with pending work. Omission alone cannot establish that no grant exists. None of these observations establishes worker occupancy or a stop time. Two jobs can finish in either order and leave identical results.

A continuation requests smaller numbers under the same catalog scope. A replacement service can expire it. An unsupported query, expiry, a failed read and a successful empty page are distinct. Page checks enforce order, width, scope and evidence shape. The provider must justify attribution and coverage. A later commit can fill a gap above a cursor that has already passed it.
:::

:::theorem "jobset-activity-attribution" (parent := "evaluation-contracts") (uses := "jobset-service-interface") (lean := "Hydra.Jobset.Build, Hydra.Store.Realization.Activity, Hydra.Jobset.RunDetail.activity_iff, Hydra.Jobset.Build.scheduled_no_activities")
In one run detail, a step lookup returns an activity exactly when the project, jobset, nonblank epoch and run number match, the original selection includes the segmented job name and output, exactly one build matches that selection and its trace contains that activity at the requested position. Repeated starts for the same subject have distinct positions. Using a position across reads requires the provider to preserve it.

A scheduled decision alone supplies no trace. An empty trace records zero observed starts. Observing an activity end leaves its outcome open unless the provider reports a result.
:::

:::theorem "jobset-list-projections" (parent := "evaluation-contracts") (uses := "jobset-service-interface, jobset-activity-attribution") (lean := "Hydra.Jobset.Run.summary_build_iff, Hydra.Jobset.StepSummary.ofLatest_build_iff")
For a local run the build at each position in the summary has the original selection, status and worker. The steps view preserves that selection and its optional activity trace in order. A missing selection can fail the run without creating a build record.
:::

Each local list or steps request takes one snapshot of the jobsets. A new run can replace an earlier one between requests. A durable listing shows a registration when available and omits progress. Use the run link to request detail. An older registration may lack an epoch.

:::definition "evaluator-report-interface" (parent := "evaluation-contracts") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Backend")
*Operation.* `interpret` gives each event a segmented job name and a job or diagnostic. For one invocation, `run` delivers events to a callback and returns the outcome.

*Adapter obligations.* Deliver events serially and finish all callbacks before returning or raising an I/O error. If a callback throws, stop delivery and report the exception in the outcome or propagate it as an I/O error. Preserve meaning and invocation attribution when normalizing reordered events. The workflow supplies source identity and separate coverage evidence.
:::

:::definition "nix-evaluator-report" (parent := "evaluation-contracts") (uses := "evaluator-report-interface") (lean := "Hydra.Evaluator.Iets.Job, Hydra.Evaluator.Iets.Diagnostic, Hydra.Evaluator.Iets.Report")
The {bpref "durable-jobset-evaluator-adapter"}[Iets and `nix-eval-jobs` adapters] share the `nix-report-api` schema. Other backends can supply their own event type to `interpret`. Each Nix record gives a segmented name and a job or diagnostic. A job gives its derivation and reported output entries. An output can have an unknown path. A diagnostic records its message and fatality. Consumers interpret repeated entries and establish coverage from invocation evidence.
:::

{bpref "evaluator-input-staging"}[Staging] binds the resolved root path, NAR hash and size in the profile. Each route must supply that artifact, justify its references and preserve its closure through use. An input binding alone proves neither transfer nor use.

## Registering an invocation

:::definition "standing-trigger-interface" (parent := "evaluation-contracts") (uses := "standing-evaluation-evidence") (lean := "Hydra.Controller.StandingEvaluation.Journal, Hydra.Controller.StandingEvaluation.Registration")
Accept a trigger atomically. An exact retry confirms it. A changed request at that identity conflicts. Observe all accepted occurrences once each and the qualifying source pairs at one committed state. The {bpref "standing-evaluation-snapshot-plan"}[outstanding request calculation] assumes those pairs are exact.

Register the resolved input by source occurrence. Bind the effective inputs, provenance and specification. Exact retries recover the original completion key and initial attempt. Fresh bindings receive distinct identities or fail on exhaustion. Changed bindings conflict. Either write can commit before reply loss.
:::

:::definition "scoped-jobset-registration" (parent := "evaluation-contracts") (lean := "Hydra.Controller.JobsetRunRegistry.Registry")
*Write.* Within a scope, `ensure` binds a trigger to its request, candidate launch binding and allocated invocation. The same request recovers the original binding even if the candidate changes. A changed request conflicts. Exhaustion prevents new allocations.

*Read.* `lookup` selects by trigger, `latest` selects the latest run in scope and `inventory` lists the scope’s registrations.

*Page.* `page` returns committed receipts strictly after the cursor, in ascending invocation order. The registry declares a fixed positive row ceiling in `pageCeiling`, or `none` for uncapped reads. Use the smaller of the request and that ceiling, or the request itself when uncapped. Return that many entries or the entire suffix if shorter. A zero request returns no rows and says nothing about exhaustion. New registrations extend the ordered history. An empty page at a positive limit exhausts only that snapshot. Later pages can see new commits. Restart from the beginning to revisit unresolved work.
:::

Replicas must agree on retries and receipt order within a scope. The deployment specifies persistence, failover and availability. Independent allocators require distinct downstream attempt identities.

:::theorem "journal-invocation-namespace" (parent := "evaluation-contracts") (uses := "scoped-jobset-registration") (lean := "Hydra.Evaluation.InvocationNamespace.key_injective_iff, Hydra.Evaluation.InvocationNamespace.disjointIntervals, Hydra.Evaluation.InvocationNamespace.disjointIntervals_strictMono")
In a shared journal, each permitted invocation number identifies its allocator exactly when the allocator ranges are pairwise disjoint. Overlap lets two allocators issue the same number. Disjoint bounded intervals preserve each allocator’s local order. Distinct journal authorities can reuse numbers.
:::

Attempts within one invocation still need distinct attempt numbers.

## Durable evaluation journal
%%%
tag := "evaluation-journal-interface"
%%%

The {ref "remote-evaluation-protocol"}[report stream] lets callers read prefixes from {ref "evaluation-implementations"}[different evaluators] before discovery ends.

:::definition "durable-evaluation-journal" (parent := "evaluation-contracts") (uses := "input-does-not-identify-membership, absence-requires-coverage") (lean := "Hydra.Evaluator.Journal.Store, Hydra.Evaluator.Journal.Reader")
*Begin.* Bind an attempt to one producer’s effective input observation. Exact retry confirms the binding. Changed input conflicts. A new run needs a new identity even for identical inputs.

*Append.* Assign the next immutable ordinal. At an occupied ordinal, confirm the same report and reject a different one, even after sealing. Each write compares and updates one committed state. The calling protocol must establish write authority.

*Read.* Given a starting ordinal and a positive count limit, `readPage` returns attribution, contiguous reports and terminal state from one committed view. Include the requested report if retained. An empty unsealed tail permits both a running producer and one that stopped silently.

Distinguish unknown attempt, cursor ahead of the prefix (return its end) and expired cursor (return the first available ordinal). An I/O error leaves a read unobserved or a write uncertain.

*Seal.* Record the outcome and exact final count at commit. Confirm an identical repeat. A reader may see the seal before all rows or use a positive row before the seal. Absence still requires coverage.
:::

{bpref "job-membership"}[Citations] keep the original invocation. Specify which reports and markers survive each covered failure. A later lookup needs sufficient retention or a separate copy.

## Report materialization

:::group "report-materialization-refinement"
Report materialization
:::

:::definition "report-materialization-contract" (parent := "report-materialization-refinement") (uses := "durable-evaluation-journal, accepted-report-preservation, selection-registration-interface") (lean := "Hydra.Controller.ReportMaterialization.acceptReports, Hydra.Controller.ReportMaterialization.Checkpoint")
*Checkpoint.* Keep cursor and accepted table together. Advance only on matching encoded source, acceptance of the entire page and evidence securing every selected registration. The first answer binds the name. Equal repeats preserve it. Conflicts block advancement.

The policy defines selection and acceptable evidence, which may include retained data sufficient to reconstruct a registration. Coverage of distinct intents can suffice for registration. The {bpref "ordered-registration-pass"}[ordered consumer] additionally tracks each occurrence.

The {bpref "report-receipt-checkpoint-counterexample"}[contradictory page] separates registration coverage from report acceptance.
:::

:::theorem "report-materialization-checkpoint" (parent := "report-materialization-refinement") (uses := "report-registration-checkpoint, report-materialization-contract") (lean := "Hydra.Controller.ReportMaterialization.acceptReports_append, Hydra.Controller.ReportMaterialization.Checkpoint.project")
Folding consecutive segments preserves the accepted prefix or first rejection. Given a path to the working state, the source, page acceptance and registration guards justify appending a checkpoint message to the registration session.
:::

:::theorem "report-receipt-checkpoint-counterexample" (parent := "report-materialization-refinement") (uses := "report-materialization-checkpoint, realization-registration-replay") (lean := "Hydra.Controller.ReportMaterialization.receipt_checkpoint_can_contain_conflicting_report")
A contiguous terminal page answers one name twice. Ordinal zero earns a registration receipt, sufficient for the receipt-only session to checkpoint. A contradiction at ordinal one blocks the guarded checkpoint. The first answer stands and its registration replays to the same key.
:::

### Processing each occurrence in order

:::definition "ordered-registration-pass" (parent := "report-materialization-refinement") (uses := "report-materialization-contract, realization-registration-replay") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Calls, Hydra.Controller.ReportMaterialization.Recovery.Exit, Hydra.Controller.ReportMaterialization.Recovery.Pass, Hydra.Controller.ReportMaterialization.Recovery.Pass.confirmed, Hydra.Controller.ReportMaterialization.Recovery.Pass.committed, Hydra.Controller.ReportMaterialization.Recovery.Run, Hydra.Controller.ReportMaterialization.Recovery.advance")
For a fixed framed page and ordered selections with stable evidence, wait for each receipt and callback before the next selection. A nonempty pass also waits for the final page callback.

Track commits, observed receipts and completed callbacks separately. Commit may precede reply loss. A callback may act before failing. A failed pass yields no checkpoint.
:::

:::theorem "ordered-registration-retry" (parent := "report-materialization-refinement") (uses := "ordered-registration-pass, report-materialization-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Pass.prefixes, Hydra.Controller.ReportMaterialization.Recovery.Calls.recorded_all, Hydra.Controller.ReportMaterialization.Recovery.Run.confirmed, Hydra.Controller.ReportMaterialization.Recovery.Run.retry, Hydra.Controller.ReportMaterialization.Recovery.blocked_retry, Hydra.Controller.ReportMaterialization.Recovery.projected, Hydra.Controller.ReportMaterialization.Recovery.retry_complete_iff")
Returned callbacks form a prefix of confirmed receipts, themselves a prefix of commits. Interruption, source mismatch or report rejection preserves the previous checkpoint. Replaying the exact committed prefix recovers its keys without allocation even at capacity.

After successful callbacks, that prefix alone permits advancement exactly when it covers every selected occurrence in order, the source matches and the page passes. Advancement projects to a session checkpoint. Notification effects can repeat.
:::

:::theorem "repeated-registration-loss" (parent := "report-materialization-refinement") (uses := "ordered-registration-retry, report-registration-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.duplicate_loss")
Select one intent twice and lose the second reply. The first receipt covers the distinct intent. The ordered pass still waits. Exact replay can supply the same key twice and advance on matching source, accepted page and successful callbacks.
:::

:::theorem "ordered-registration-correspondence" (parent := "report-materialization-refinement") (uses := "ordered-registration-retry, ordered-report-checkpoint, ordered-registration-projection") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Pass.proposal, Hydra.Controller.ReportMaterialization.Recovery.Pass.checkpoint_mem, Hydra.Controller.ReportMaterialization.Recovery.Pass.ordered_returns, Hydra.Controller.ReportMaterialization.Recovery.ReportGuard, Hydra.Controller.ReportMaterialization.Recovery.Run.failure_trace, Hydra.Controller.ReportMaterialization.Recovery.advance_iff_ordered, Hydra.Controller.ReportMaterialization.Recovery.ordered_replay")
For fixed registry history and selected occurrences, advancement corresponds exactly to a successful ordered session with the recorded keys and report guard. The trace determines receipt order. Interrupted passes project to prefixes, possibly with one unanswered request. Even a complete exchange cannot override a failed guard.

A final registry justifying the session permits a fresh replay. Earlier writes and callback effects remain undetermined.
:::

### Recovering after an interrupted page

:::theorem "named-report-history" (parent := "report-materialization-refinement") (uses := "named-report-visit, named-sqlite-replay, named-report-interruption, named-report-hidden-key, named-report-append-retry, ordered-runtime-selection") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.submit, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Linear, Hydra.Controller.NamedEvaluationMaterialization.Visit.Linear.retained, Hydra.Controller.NamedEvaluationMaterialization.Visit.Hidden, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.CheckpointWrite, Hydra.Controller.NamedEvaluationMaterialization.Visit.poll_continuity, Hydra.Controller.NamedEvaluationMaterialization.Visit.History, Hydra.Controller.NamedEvaluationMaterialization.Visit.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovered.unique, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.first, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.drained, Hydra.Controller.NamedEvaluationMaterialization.Visit.fork_after_confirmation")
For one grant, producer and selection policy, consider finite visits in checkpoint order. Authenticate each page against one producer sequence, including pages that never commit. Supply the SQLite prior cells and the registry transitions for returned and hidden positive calls. Intervening clients may register other requests. The page limit and journal handles may change.

Every committed frontier has consecutive ordinals from zero. Its returned parent requests agree in order and count with one scan. A selected output supplied by the first answer has a receipt before the append. Earlier diagnostics occupy names too. Each positive registration represented by these visits, even one whose reply was lost, retains its original ordinal, evidence and key. Once the consumer has the seal and reaches its count, each such call has a matching returned receipt on a committed page. An early seal alone leaves unread rows possible.

*Counterexample.* Register A at key 8. One branch commits B at 9 and loses the reply. Another commits C at 9 instead. Both retain A and have the same allocation cursor. Retrying B on the second branch allocates 10. On the first, exact replay recovers 9 even at capacity, while renumbering B conflicts.
:::

:::theorem "named-report-readback" (parent := "report-materialization-refinement") (uses := "named-report-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.positionQuery, Hydra.Controller.NamedEvaluationMaterialization.Visit.PositionCell, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.position, Hydra.Controller.NamedEvaluationMaterialization.Visit.frontier, Hydra.Controller.NamedEvaluationMaterialization.Visit.advanced, Hydra.Controller.NamedEvaluationMaterialization.Visit.advanced_frontier, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.readback, Hydra.Controller.NamedEvaluationMaterialization.Visit.competing_writer")
Consider an immediate read of the same grant on the same opened SQLite journal after a checkpoint append error. The production visit exits on error. Applying the test on a later sweep requires persistence through the intervening calls. Assume an atomic append, faithful SQL cells and no competing successor before the read. From an unfinished cursor the actual poll must advance the ordinal or introduce a marker on every active page. The decoded position therefore distinguishes rollback from commit even on a marker-only page.

A second writer can install the same successor. The resulting cursor cannot identify which writer succeeded.
:::

:::theorem "named-report-same-checkpoint" (parent := "report-materialization-refinement") (uses := "named-report-history, named-report-readback") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.History.same_checkpoint")
For two histories of the same authenticated producer with the same grant and policy, matching next ordinals and marker presence determine the same prefix and terminal observation. If the two registry states extend to a common state by registration operations, the ordered receipts also agree. The contributing writer and page boundaries can differ.
:::

:::theorem "ordered-runtime-stop" (parent := "report-materialization-refinement") (uses := "ordered-runtime-rows, ordered-report-session") (lean := "Hydra.Controller.ReportMaterialization.Runtime.FinalCall, Hydra.Controller.ReportMaterialization.Runtime.Stopped, Hydra.Controller.ReportMaterialization.Runtime.registerRows_stopped, Hydra.Controller.ReportMaterialization.Runtime.registerRows_callback")
The registration loop distinguishes a rejected row, a refused registration, a registration I/O error and a throwing receipt callback. Earlier positive replies have returned callbacks. A throwing callback follows a positive reply with its own key. Given the recorded bindings, the ordered session stops there without advancing the page.

*Counterexample.* Select A twice, then B and C. Refusing B and losing its reply after commit both leave two returned callbacks for A. Neither reaches C. A callback can publish an event and then throw. Replaying the registration can repeat publication.
:::

:::theorem "named-report-stop" (parent := "report-materialization-refinement") (uses := "ordered-runtime-stop, named-report-history, named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejection, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.diagnostic, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.aborts, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.calls, Hydra.Controller.NamedEvaluationMaterialization.Visit.failed_visit, Hydra.Controller.NamedEvaluationMaterialization.Visit.linear_rounds, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.linear")
For a checked enrollment, route and confirmed assignment, take the actual position, active poll and bounded prior answers. A rejection, registration error or append error escapes the visit. The page identifies the producer, source and starting ordinal. Earlier positive calls retain their order. A conflicting report starts no registration for that row. A conflict or exhausted allocator refuses a specific parent request.

The named consumer’s receipt callback returns immediately. Supply the registry transitions for each positive reply and the possible effects of a parent call that raised an error. Only such a call can contribute an unanswered positive registration. Local evidence failure and refusal cannot. An unconfirmed effect can remain unattributed even if the binding exists. A generic visit exception alone does not identify a stopping point.
:::

:::theorem "named-report-range" (parent := "report-materialization-refinement") (uses := "named-report-readback, named-report-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Snapshot, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recorded, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.recorded, Hydra.Controller.NamedEvaluationMaterialization.Visit.WriteError, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.append_error")
On a checkpoint write or validation error the SQLite adapter checks the submitted range and still reports failure. An unavailable check or a negative answer leaves the original error in place. A positive read uses one statement for the grant, policy, completion state and every submitted ordinal, name and encoded report. The decoder checks contiguous ordinals and enough rows at the observed frontier. It preserves the supplied seal, including on a marker-only page.

The position may include a later suffix. Two writers can supply identical rows. Use the actual read result as evidence. An error message alone cannot establish what the database returned.
:::

:::theorem "named-report-concurrent-recovery" (parent := "report-materialization-refinement") (uses := "named-report-range, named-report-stop, named-report-same-checkpoint, named-sqlite-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Forwarded, Hydra.Controller.NamedEvaluationMaterialization.Visit.at_call, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovery, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.compare, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.recovery, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.readback")
Fix the grant, work, selection and evidence policy, producer sequence and outcome. Justify the earlier checkpoint and the position returned by readback with contributing visit histories, the failed page by the same stream and its prior query by the SQLite cell contract. Supply a linearization of the attempt’s positive replies and any attributed hidden commit. Require the registry after the attempt and the observed registry to have a common continuation through registration operations.

Start with the earlier checkpoint’s receipts. Append the confirmed pairs from this attempt and any attributed positive registration whose reply was lost. This list is a prefix of the observed receipts exactly when the observed list is long enough. Order, repeated occurrences, citation bytes and keys all agree. A matching range read supplies sufficient coverage even when a different writer splits the page and continues farther.

A crash inside a parent call needs evidence of the classifier through the current row, the earlier replies, the selected intent and any hidden commit. The adapter forwards that exact request. The comparison needs no reply from that call and no classification of later rows.

*Counterexample.* Register A, then reject a conflicting answer for A. A writer that commits just the first row can recover the receipt despite the conflict. Requiring a successful append of the full page would miss this case.
:::

:::theorem "report-materialization-runtime" (parent := "report-materialization-refinement") (uses := "ordered-registration-correspondence, report-receipt-checkpoint-counterexample, selection-from-open-prefix, ordered-runtime-retry, ordered-runtime-lost-reply, ordered-runtime-resumed, ordered-runtime-selection, open-report-pass, named-report-visit, named-first-report-receipt, named-replayed-start-delivery, named-sqlite-replay, named-report-interruption, named-report-hidden-key, named-report-append-retry, named-report-history, named-report-readback, named-report-same-checkpoint, named-report-concurrent-recovery, ordered-runtime-stop") (tags := "open-obligation")
*Open obligation.* Relate deployed storage and concurrent visits to the {bpref "named-report-history"}[finite recovery history]. Establish one authenticated producer sequence and outcome, faithful prior and range queries, registry linearization through failover and the durable order of competing appends. Identify the actual call reached on process death and the transactions that survived. Establish delivery of external callbacks independently.

The {bpref "named-report-concurrent-recovery"}[prefix comparison] allows competing writers under these authority assumptions. {bpref "named-report-readback"}[Exclusive readback] can additionally distinguish commit from rollback before any competing successor. The {bpref "ordered-runtime-stop"}[callback trace] locates a failure after the registry reply. It does not imply that an external destination received the callback exactly once.

*Established.* The {bpref "ordered-runtime-page"}[successful step] relates a proposed checkpoint to its poll, classification and ordered registrations. The {bpref "ordered-runtime-selection"}[selection rule] uses the first report for a name when it supplies the requested output. A {bpref "named-first-report-receipt"}[first unmarked page] can produce registration receipts before the consumer observes a seal.

*Lost page notification.* {bpref "ordered-runtime-retry"}[Retry] from the old checkpoint with identical fresh rows, interpretation, job observations, selection and evidence functions. The same intents and keys follow if successful registrations and callbacks record each returned pair, preserve earlier bindings and those bindings survive interruption and polling.

*Lost registration reply.* An {bpref "ordered-runtime-lost-reply"}[I/O error] leaves a confirmed prefix and no checkpoint. The request may have committed. A retained exact binding, possibly from an earlier occurrence, permits replay through that request without allocation.

*Resumption.* Under the same functions and operation laws, a {bpref "ordered-runtime-resumed"}[successful retry] need repeat fresh rows only through the interrupted row. The poll must preserve bindings represented immediately before that call.

Confirmed pairs recur in order. A binding present after the new poll fixes the interrupted request’s key without identifying who allocated it.

A {bpref "open-report-pass"}[pass from zero] reconstructs checkpoints for successful single-report pulls starting on an open journal. The {bpref "named-report-visit"}[named consumer] registers due requests before appending each page. Successful classification respects page splits given fixed policy, work, ordinals and agreement on relevant prior names. A {bpref "named-report-interruption"}[retry through an interrupted row] can confirm the same parent intent. Confirming {bpref "named-report-hidden-key"}[the same key] also requires a common prior prefix and a surviving registry history containing the hidden binding.

After a {bpref "named-report-append-retry"}[checkpoint append error], a successful retry at the same frontier preserves all returned receipt pairs in order if it repeats the page prefix and the registry retains the bindings.

*Provider obligations.* For {bpref "named-sqlite-replay"}[durable replay], authenticate the producer and prefix, justify each first-answer query against that prefix and establish which append committed. Unique callback delivery needs independent evidence.
:::

# Realization
%%%
tag := "realization-interface"
%%%

Success supplies one admissible bundle for the derivation, output names and acceptance context. A {bpref "dynamic-output-lookup"}[lookup] yielding another derivation {bpref "compose-output-lookups"}[continues] in the same interpretation. Independent choices can yield an {bpref "mixed-output-counterexample"}[impossible pair].

:::table +header
* * Report entry
  * {bpref "ordered-runtime-selection"}[Selection] and result check
* * Name missing
  * No citation for that output
* * Name and path
  * Match the path in the same store namespace
* * Name only
  * Cite immediately. Bind the realized path to the same derivation and name
:::

New work, imports and cached evidence must satisfy the same {bpref "realization-acceptance-policy"}[acceptance policy], including any requirement for a fresh {tech}[attempt].

The {bpref "realization-witness"}[witness model] assumes a supplied interpretation. A realizer must justify that witness and specify possible effects after refusal or interruption. {bpref "joint-artifact-capabilities"}[Destination verification] establishes usability separately.

# Store access and publication
%%%
tag := "artifact-store-interface"
%%%

A logical destination interprets locators in a store namespace. Artifact identity and trust policy determine which objects the caller accepts.

An index locates candidates. A {bpref "resolved-store-observation"}[usable destination] must support readable artifacts and complete reference resolution in one view. A known reference belongs to the {tech}[reference closure] even when its target is unavailable. Multiple endpoints serving one destination must justify a coherent interpretation.

* {tech}[Publication] requires usable roots for all selected names in one observation.
* {tech}[Retention] requires usability at every promised observation. {bpref "store-retention-versus-closure"}[Exact closure stability] additionally fixes the reachable identities.

A {bpref "reference-closure-certificate"}[closure certificate] checks a supplied observation. The adapter must show that separate reads describe that observation.

## Keeping outputs available

{bpref "publication-retention-contract"}[Retention] can start after realization. Identify the winning result and check its closure. Removal and restoration before the first check are indistinguishable from continuous protection without further evidence.

A {bpref "named-output-handover"}[provisional root] can bridge that interval if the store honors both sets of roots and the deployment preserves the links. An interrupted handover can leave the root indefinitely. Progress requires resumption and responsive store and registry operations.

After reply loss, {bpref "receipt-handoff-retry"}[retry installation] against the retained binding to recover its reference. With a known reference, observe without reinstalling. Check freshness separately. An old tag can match the same reference.

A {bpref "named-receipt-transfer"}[receiving receipt] can establish agreement on the reachable closure given an authenticated selection and linked store observations. Establish {bpref "retained-job-transfer"}[transfer conditions] at each promised observation. Before releasing worker protection, justify continued protection at the receiver.

## Choosing store capabilities

A deployment can expose each capability independently.

:::table +header
* * Operation
  * Required evidence
* * Read
  * Identity and availability at this destination
* * Realize
  * One admissible interpretation
* * Transfer
  * Correct resolution across namespaces. Recheck the destination after partial or uncertain transfer
* * Retain
  * Usability throughout the promised lifetime
* * Update a mutable name
  * Authority to update and meaning of the acknowledgement
:::

:::group "artifact-capabilities"
Realization and destination evidence
:::

:::definition "artifact-capability-interfaces" (parent := "artifact-capabilities") (uses := "realization-witness, addressed-closure-certificate") (lean := "Hydra.Store.Capabilities.Realizer, Hydra.Store.Capabilities.DestinationReader, Hydra.Store.Capabilities.Failure")
`realize` takes a context, root derivation, chain and selected names. It returns a candidate interpretation. `read` takes a store context, destination and exact roots. It returns a certificate for one identified view.

A refusal precedes any effect of that call. Uncertainty or interruption leaves effects unresolved.
:::

:::theorem "joint-artifact-capabilities" (parent := "artifact-capabilities") (uses := "artifact-capability-interfaces") (lean := "Hydra.Store.Capabilities.observePublication, Hydra.Store.Capabilities.Request.select_eq_some_iff, Hydra.Store.Capabilities.RealizationView.resolveChain_of_classified, Hydra.Store.Capabilities.CertifiedView.usable, Hydra.Store.Capabilities.selected_and_usable")
Resolve the chain even for an empty selection. An incomplete answer prevents the read. A failed read preserves the checked selection. Given a policy-admitted interpretation, successful selection, sound classification of generated derivations and a closure certificate, the selected result is admissible and usable in that view.
:::

# Admission and dispatch
%%%
tag := "admission-interface"
%%%

Admission identifies permitted work and cites accepted discovery. A policy may admit it during evaluation. The {bpref "selected-job-admission"}[one-selection rule] covers a matching report and output name. General {bpref "early-job-admission"}[early admission] remains open.

*Inputs.* Preserve source context across handoffs. Stage before or after admission, or reuse an accepted witness. Establish usability in the consumer’s context at use.

*Reservation.* A proposal states work and requested allocations. The {bpref "scoped-reservation"}[authority] checks current permission, eligibility and capacity and installs the reservation in one legal transition. Competing grants must respect shared limits. {bpref "scoped-capacity-composition"}[Disjoint scopes] can compose independently.

*Recovery.* Count committed allocations according to the {bpref "reservation-capacity-preservation"}[capacity policy]. A lost reply requires an authoritative read or receipt recovery. Release and physical termination are separate observations.

*Concurrency.* Count overlapping allocations per resource. Successive uses of one slot can satisfy a joint request if their evidence remains usable together.

*Progress.* The {bpref "scheduler-progress"}[open obligation] depends on eligibility, availability, retry and fairness assumptions for each covered work class.

## Executor membership
%%%
tag := "executor-directory-interface"
%%%

:::group "executor-directory-contracts"
Executor membership
:::

:::theorem "executor-directory" (parent := "executor-directory-contracts") (lean := "Hydra.Agent.ReservationIdentity, Hydra.Controller.ExecutorDirectory.Identity, Hydra.Controller.ExecutorDirectory.Address, Hydra.Controller.ExecutorDirectory.Role, Hydra.Controller.ExecutorDirectory.Entry, Hydra.Controller.ExecutorDirectory.Change, Hydra.Controller.ExecutorDirectory.Change.next, Hydra.Controller.ExecutorDirectory.Snapshot, Hydra.Controller.ExecutorDirectory.Snapshot.empty, Hydra.Controller.ExecutorDirectory.Snapshot.lookup, Hydra.Controller.ExecutorDirectory.Snapshot.revision, Hydra.Controller.ExecutorDirectory.Snapshot.apply, Hydra.Controller.ExecutorDirectory.Snapshot.apply_some_iff, Hydra.Controller.ExecutorDirectory.Snapshot.apply_stale, Hydra.Controller.ExecutorDirectory.Snapshot.revision_apply, Hydra.Controller.ExecutorDirectory.Snapshot.lookup_apply, Hydra.Controller.ExecutorDirectory.Snapshot.update, Hydra.Controller.ExecutorDirectory.Provider")
A caller can register a node as an evaluator, a builder or both. The directory keeps a route and an asserted worker lifetime per role. Evaluation also names the journal authority. Within one reservation history and activation, a matching revision permits registration. Draining or withdrawing requires an existing entry. A successful change advances that role’s revision and preserves other roles. Withdrawal retains the advanced revision, so an old comparison fails even after the same address returns.

Routes inform eligibility. Capacity and launch permission have separate authorities. Shared writers must preserve revisions and agree on changes for each role. Authentication and fresh worker identities remain provider obligations.
:::

:::theorem "executor-directory-observation" (parent := "executor-directory-contracts") (uses := "executor-directory") (lean := "Hydra.Controller.ExecutorDirectory.Observation, Hydra.Controller.ExecutorDirectory.Observation.Advances, Hydra.Controller.ExecutorDirectory.Observation.Advances.trans, Hydra.Controller.ExecutorDirectory.Observation.routes, Hydra.Controller.ExecutorDirectory.Observation.routes_iff, Hydra.Controller.ExecutorDirectory.Observation.routes_eq, Hydra.Controller.ExecutorDirectory.Snapshot.observation, Hydra.Controller.ExecutorDirectory.Snapshot.advances")
A deployment chooses how to identify a directory history, resolve a call to a role and approve an entry. A route passes exactly when the resolved role in the requested history has an approved entry. Admission can also take a route predicate directly.

Across accepted changes in one history, each role keeps its revision and entire entry or advances its revision. This includes absent entries. With fixed resolution and approval, the same revision preserves that role’s routing decision. Registering another role at the same address leaves this check unchanged.
:::

In `lean-tests/ExecutorDirectory.lean`, a second provider reuses the history identifier and revision with a different worker at the same address. The address still passes the roster, while a policy requiring the original worker rejects it. The reset provider then accepts an old drain. Providers must preserve the history behind each comparison.

## Realization registration
%%%
tag := "realization-registration-interface"
%%%

:::group "registration-contracts"
Realization registration
:::

:::definition "selection-registration-interface" (parent := "registration-contracts") (uses := "realization-intent-registration, realization-registration-replay") (lean := "Hydra.Controller.RealizationHandoff.Registry")
*Register.* An intent is keyed by attempt, segmented job name and policy-defined selection within an allocation scope. `ensure` atomically binds its canonical report ordinal and attributed evidence (or immutable reference) to a completion-generation key. Distinct origins get distinct keys.

*Retry.* Return the original key even after completion or exhaustion. Changed ordinal or evidence conflicts. Exhaustion refuses new bindings. An I/O error may hide a commit.

*Inventory.* `observe` returns every binding once at one committed state of the finite scope, including ungranted intents. Empty means no bindings there. A failed read supplies no inventory. A replacement planner can recover without notifications.

Registration may precede reservation. Recheck demand and eligibility. {bpref "current-grant-discovery-interface"}[Discovery] enumerates current grants. {bpref "recoverable-completion-store"}[Dispatch] retrieves authority and work for a generation. Backends must justify identity, unique allocation, atomicity and recovery.
:::

### Submissions from external evaluators
%%%
tag := "external-realization-ingress"
%%%

The trusted {ref "headless-admission-deployment"}[headless route] provides {ref "local-build-ingress-deployment"}[local gRPC submission] for approved inputs. A wider ingress would authorize each caller and account for separate delivery obligations when requests share execution.

* `Submit` binds a scoped token in one protected history. Persist token and request before sending. The local service requires a configured immutable build and a pre-provisioned closure. A delivery destination belongs to a separate policy and effect.
* `Observe` reads without allocation. Supplying an expected key constrains a registered reply. To {bpref "build-ingress-receipt-recovery"}[recover the receipt for the saved submission], check the scoped identity and the full submitted build as well. The caller can also {ref "build-ingress-protocol"}[repeat `Submit` exactly]. Absence describes one read. Pending confirmation can hide registration.

The {bpref "selection-registration-interface"}[registry] binds request, alternatives and demands under a fresh origin disjoint from evaluator invocations. Resume that binding after interruption. Return a receipt after key commitment. Work may start before acknowledgement. Exact retries recover the receipt even at capacity. Changed requests conflict under one token.

Bind results to key, assignment, operation and output. Observe grants, decisions, holds and {bpref "completion-without-publication"}[current availability] separately.

## Placement snapshots
%%%
tag := "placement-snapshots"
%%%

The {ref "placement-protocol"}[placement exchange] carries a snapshot and its proposal. {ref "placement-implementations"}[Planners] can differ in how they choose among feasible batches.

:::group "placement-contracts"
Placement contracts
:::

:::definition "placement-snapshot-interface" (parent := "placement-contracts") (uses := "scoped-capacity, scoped-reservation") (lean := "Hydra.Scheduler.Snapshot, Hydra.Scheduler.Snapshot.Plan, Hydra.Scheduler.Snapshot.validate")
*Input.* A fixed finite snapshot contains evaluation and realization work, eligible alternatives, resource dimensions, capacities and all counted charges. Each alternative identifies a machine and supplies one nonnegative charge per dimension in resource order. Check all offers, including unselected ones.

*Output.* A batch echoes the snapshot identifier. It may omit feasible work. Check at most one selection per request, matching its kind and complete offered alternative. Add demands to held charges in order and check cumulative capacity. No dimensions means no bound.

The {bpref "validated-placement-candidates"}[controller] recovers grant calls from the original offers. Feasibility applies only to that snapshot. The authority rechecks current assignment, eligibility and charges at grant. Expiry, readiness, locality, history and store evidence inform policy only where justified.
:::

## Interpreting resource measurements

Providers must agree on scope, units, time basis and availability. Process CPU and delegated build CPU can share units while measuring different work.

The caller supplies a policy for missing measurements before deriving offers and charges.

:::definition "phase-measurement-source" (parent := "placement-contracts") (uses := "scoped-cpu-accounting, aligned-memory-samples") (lean := "Hydra.Usage.PhaseProfile.Scope, Hydra.Usage.PhaseProfile.RetainedProfile, Hydra.Usage.PhaseSampler.Source, Hydra.Usage.PhaseSampler.Reading, Hydra.Usage.PhaseSampler.interval, Hydra.Usage.PhaseSampler.collect")
*Read.* Attach to one execution. Identify population, metric basis, clock and physical incarnation. Report time, cumulative CPU and any sampled runnable demand and memory. Distinguish unavailable from zero.

*Sample.* Stop the finite prefix on source loss or incarnation change. An ordered pair yields a CPU delta only for present, nondecreasing counters. Process, supervised population and resource group scopes differ. Whole-attempt claims require coverage of all work. Launch and settlement need separate evidence.
:::

## Worker control

:::group "dispatch-contracts"
Worker dispatch interfaces
:::

:::definition "worker-control-port" (parent := "dispatch-contracts") (uses := "worker-control-session") (lean := "Hydra.Controller.WorkerDispatch.Client, Hydra.Agent.Control.Reply, Hydra.Agent.Control.Failure")
*Controller to worker.* Submit a command for an exact held dispatch. A reply reports the worker’s observation. Selection and scope refusals precede action. An unobserved command may have taken effect.

The dispatch library defines the port and the grant it accepts. The gRPC adapter checks the dispatch, command and scope echoed in a successful reply. A preliminary refusal status omits those fields. The caller needs evidence that the configured worker refused this call before acting.

Replacement routes must preserve the ledger, execution scope, selected derivation, output name and any known path through result recovery. The {bpref "worker-control-session"}[worker session] constrains command order and physical observations.
:::

:::definition "named-authority-port" (parent := "dispatch-contracts") (uses := "worker-control-port, named-authority-exchange") (lean := "Hydra.Agent.NamedAuthority.Route, Hydra.Agent.NamedAuthority.Command, Hydra.Agent.NamedAuthority.Reply, Hydra.Agent.NamedAuthority.Call, Hydra.Agent.NamedAuthority.Command.accepts")
*Direct worker to authority.* The route fixes ledger history, reservation scope and claimant. Verify the route alone. Supply the original dispatch handle to inspect permission or ownership, claim or retire launch, resolve a decision or release a hold.

Only fresh acquisition permits launch. A lost reply can hide a consumed claim. Repeating the original positive answer could authorize two launches. Recheck uncertain releases. An unobserved hold may still exist.
:::

The {bpref "worker-control-exchange"}[dispatch exchange] and {bpref "named-authority-exchange"}[authority exchange] constrain the two directions independently.

# Completion history and authority
%%%
tag := "completion-interfaces"
%%%

:::group "completion-contracts"
Completion history and authority
:::

The {bpref "request-resolution"}[outcome policy] specifies principals and evidence for each terminal proposal. Scheduling determines allocations. If a worker’s {tech}[assignment] can change, resolution must check authority when it commits.

:::table +header
* * Observation
  * What it establishes
* * {bpref "grant-proposal-journal-interface"}[Prepared call]
  * Which comparison to recover
* * Recorded receipt
  * The original comparison result, even after replacement
* * {bpref "recoverable-completion-store"}[Current dispatch]
  * Pending assignment and work at the read, subject to any required hold
* * Terminal decision
  * Outcome for the generation, independent of remaining physical use
:::

## Reading the decision and current assignment

:::definition "completion-store-interface" (parent := "completion-contracts") (uses := "sequential-completion-history") (lean := "Hydra.Completion.Store")
*Operations.* Reserve a generation, resolve a terminal proposal and read the committed observation. The backend must explain replies and uncertain effects after I/O failure by the sequential model and its persistence contract.
:::

:::definition "guarded-completion-store" (parent := "completion-contracts") (uses := "guarded-completion-history") (lean := "Hydra.Completion.GuardedStore")
*Guard.* Reserve without assigning. Grant a successor only while pending and on a matching expectation. Resolve under the recorded assignment. Read the generation’s completion observation.

*Lost reply.* Retrying the comparison can fail after either the caller’s grant or a concurrent advance. Refusal alone leaves ownership uncertain.
The {bpref "shared-work-cancellation"}[withdrawal policy] governs cancellation even before assignment.
:::

:::definition "recoverable-completion-store" (parent := "completion-contracts") (uses := "grant-receipt") (lean := "Hydra.Completion.RecoverableStore")
*Grant and replay.* Within a logical generation, bind an operation identity to the claimant, expected assignment and work descriptor. The calling protocol must authenticate claimants and establish grant authority.

*Dispatch and resolution.* Query the current pending grant. Check claimant and assignment at resolution. The {bpref "grant-receipt-replay"}[grant laws] separate receipt recovery from current eligibility.
:::

:::definition "current-grant-discovery-interface" (parent := "completion-contracts") (uses := "current-dispatch-keys") (lean := "Hydra.Completion.DispatchDiscovery")
*Inventory.* At one committed state return each eligible key in scope exactly once, in any order. Empty means none eligible there. I/O failure leaves the inventory unknown. The backend justifies the {bpref "current-dispatch-keys"}[scope and observation]. The protocol must authorize access.

*Use.* Repeat discovery after missed hints. A {bpref "recoverable-completion-store"}[dispatch read] may already show replacement or ineligibility. Recheck authority at resolution.
:::

A {bpref "recoverable-generation-runner"}[runner] retrieves a {tech}[dispatch], requests publication evidence and attempts success only on acceptance. The deployment must authenticate the worker, validate evidence and account for concurrent or repeated effects.

## Charging and releasing capacity

:::definition "unit-reserved-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, atomic-reservation-and-grant, read-only-grant-receipt") (lean := "Hydra.Completion.ReservedStore")
*Grant.* Reserve the generation to establish demand. Check held count against capacity and compare the expected assignment. A fresh grant atomically installs one hold, dispatch authority and the receipt.

*Replay.* Capacity refusal leaves the operation fresh. Comparison records a receipt even on refusal. Recover a matching receipt before checking capacity, preserving holds and dispatch.

*Reads.*

* Dispatch requires a pending generation with a current hold. Discovery lists these keys once each at one committed state. {bpref "current-grant-discovery-interface"}[Base discovery] can include settled assignments.
* Held inventory includes unsettled assignments even after replacement or resolution.

* Authority retains the committed entry, including a pending assignment stamp after settlement. A planner can propose a successor with a fresh operation and that expectation. Grant rechecks it at commit.

* Receipt lookup compares the original call in the same scope without resubmitting. Return the recorded comparison, claimant mismatch, conflict or absence. An in-flight call can commit after an absent read.

*Settlement.* Remove the exact generation and assignment hold and report whether removal occurred. Repetition preserves state and all other holds. Grant or settlement can commit despite an I/O error. Authenticate the claimant and establish that use ended before settling. Delayed results still require guarded resolution.

The capacity law bounds held identities. Two runners can see the same hold and both attempt launch. Distinct coverage of physical starts and settlement at actual cessation remain deployment obligations.
:::

:::definition "launch-recovery-journal-interface" (parent := "completion-contracts") (uses := "unit-reserved-completion-store") (lean := "Hydra.Agent.Recovery.Journal, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.Recovery.ExecutionIdentity, Hydra.Agent.Recovery.Quiescence")
The journal reads, claims and retires launch permission for one exact dispatch. Launch requires a fresh, successful acquisition. After consumption, a read or exact retry cannot reissue that permission. Retirement of an unused permission bars later acquisition for that dispatch.

The managed extension binds one execution occurrence at claim time. It reads retained evidence and lists held occurrences in the protected scope. The executor supplies trusted evidence that all work for that occurrence has drained and further starts are excluded. The completion store still controls release of the charge.
:::

:::definition "grant-proposal-journal-interface" (parent := "completion-contracts") (uses := "ambiguous-grant-retry") (lean := "Hydra.Controller.GrantProposalJournal.Journal")
*Prepare.* Before submission bind the generation and operation to the exact claimant, expectation and descriptor in the caller’s journal scope. Repeat or look up the call to recover the preparation and any receipt. Inventory lists all preparations awaiting receipts in one committed view.

*Settle.* Authenticate the logical authority across endpoint replacement. Match its recorded comparison to the exact preparation, including refused comparisons. Capacity refusal, conflict and claimant mismatch leave the journal unchanged.

*Retry.* Confirm identical settlements. Conflicting calls or receipts preserve the original. After uncertain preparation or settlement retry exactly. Query current dispatch separately.
:::

The {bpref "sqlite-grant-proposal-journal"}[SQLite] and {bpref "postgres-grant-proposal-journal"}[PostgreSQL] adapters persist caller proposals separately from the grant authority.

## Keeping the winning evidence

:::definition "evidenced-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, evidenced-terminal-history") (lean := "Hydra.Completion.EvidenceStore, Hydra.Completion.EvidenceStore.readStatus")
*Commit.* Preserve reservation, grant replay and dispatch. Guard the full decision and commit success with its immutable evidence reference atomically. Authenticate the claimant and validate the cited observation under the caller’s policy.
*Read and retry.* Recover the decision and reference together or project status alone. After an uncertain write, an exact retry under the recorded authority confirms the decision. Changing the reference conflicts even at identical status.

{bpref "sqlite-evidenced-completion"}[SQLite] persists the reference. Preserve access to the cited record through recovery. Later availability, retention and mutable name authority need separate evidence.
:::

:::definition "managed-publication-retention" (parent := "completion-contracts") (uses := "evidenced-completion-store, store-retention-release") (lean := "Hydra.Completion.ManagedRetention.Authority, Hydra.Completion.ManagedRetention.Releaser, Hydra.Completion.ManagedRetention.reclaim")
*Acquire.* Fresh success requires confirmed retention of an open reference for the winner. Preserve that reference in history. Admit distinct durable holds per use while open, including published views. Replay an admitted hold after closure. End it only on positive evidence of cessation. Refuse delayed reacquisition of an ended identity.

*Retire.* Keep admission open while the grant can still commit fresh success. Otherwise close permanently to new holds. After all uses end, identify the exact dispatch for physical release. Retry uncertain operations with the same reference and identity. Preserve release decisions against delayed preparation.

A {bpref "managed-release-acknowledgment"}[release acknowledgement] removes one reason for protection. {bpref "retention-release-authority-refinement"}[Collection] must account for every live root, including other consumers’ roots.
:::

:::definition "reserved-evidence-store" (parent := "completion-contracts") (uses := "unit-reserved-completion-store, evidenced-completion-store, reserved-evidence-settlement") (lean := "Hydra.Completion.ReservedEvidenceStore, Hydra.Completion.ReservedEvidenceStore.readStatus")
One authority admits against a shared pool and records the full decision under that grant. Success binds the evidence reference. Read the projected status or recover the decision by retry. A changed reference conflicts. Terminal decisions leave holds charged until exact physical settlement. The deployment defines hold scope, evidence acceptance and settlement authority.
:::

## Accounting for calls in a recovered history

:::theorem "invocation-history" (parent := "completion-contracts") (uses := "concurrent-grant-history") (lean := "Hydra.InvocationHistory.Explains, Hydra.InvocationHistory.Explains.bounds, Hydra.InvocationHistory.Explains.admits, Hydra.InvocationHistory.unanswered_of_surplus")
Given an initial state and sequential command semantics, an explaining order respects response precedence, reproduces every observed reply and projects to the exact logical journal. Replay yields a final state admitted by that history.

Count retries separately. For every command, answered calls ≤ journal entries ≤ submitted calls. Excess entries over answered calls in any command class force an unanswered call of that class in every explanation.
:::

:::theorem "protected-invocation-history" (parent := "completion-contracts") (uses := "invocation-history, protected-authority-promotion-history") (lean := "Hydra.InvocationHistory.schedule_append, Hydra.InvocationHistory.agrees_append, Hydra.InvocationHistory.Explains.append, Hydra.InvocationHistory.Explains.served")
Explain the suffix from the state after the protected prefix. Concatenation preserves precedence and replies if start positions are disjoint and no suffix reply precedes a prefix start. Calls may overlap.

After finitely many authority steps, each eligible serving snapshot extends the protected prefix. Under these conditions only the suffix needs a new explanation. Supply calls available at each cut. A later retry cannot fill an earlier gap.
:::

:::theorem "invoked-grant-receipt" (parent := "completion-contracts") (uses := "protected-invocation-history, completion-journal-refinement, read-only-grant-receipt") (lean := "Hydra.InvocationHistory.completion, Hydra.InvocationHistory.receipt_invoked, Hydra.InvocationHistory.protected_receipt")
In an explained completion journal replayed from empty, each receipt witnesses a grant invocation with the same generation, operation, claimant, expectation and descriptor. Several retries may match. Protection preserves the exact replay answer at every later serving snapshot, including refusals and lost replies. Replay leaves authority unchanged.
:::

:::theorem "uninvoked-promotion" (parent := "completion-contracts") (uses := "protected-invocation-history, invoked-grant-receipt") (lean := "Hydra.InvocationHistory.promotion_requires_invocation")
Protect only an answered reservation. A successor adds a grant of assignment zero. An unanswered grant expecting no assignment explains the extension. Removing that call preserves the prefix but destroys the explanation. Restoring it with expected assignment zero restores the count alone.
:::

## Which decisions survive failure?

:::definition "persistence-contract" (parent := "completion-contracts") (uses := "sequential-completion-history, invocation-history") (lean := "Hydra.Persistence.Trace, Hydra.Persistence.Linearizable, Hydra.Persistence.Call, Hydra.Persistence.Reply, Hydra.Persistence.step, Hydra.Persistence.Exposes, Hydra.Persistence.Retains, Hydra.Persistence.Durable")
*Scope.* Fix one authority, initial state and sequential operation effects and replies. Specify possible finite traces and covered failure sequences. Record distinct starts, definitive reply positions and values, failures and recoveries. A failure alone puts no deadline on an unanswered call’s effect.

*Linearizability.* Each covered trace admits one legal order across failures. Include every answered call and optionally unanswered calls. Replies must follow or coincide with their starts. Order included calls by strict reply-before-start precedence where applicable. Sequential execution must reproduce every observed reply. The {bpref "invocation-history"}[logical journal] counts retries separately even when storage combines writes.

*Visibility.* In {bpref "sequential-completion-history"}[basic completion], one order covers reserve, resolve and authoritative read. A terminal read or a reply confirming a fresh or prior commit exposes the decision.

*Durability.* Every answering authoritative read of that generation started strictly after exposure must return the decision. Overlapping reads can finish later with an earlier answer. Durability alone leaves decision formation unspecified.
:::

:::theorem "persistent-terminal-visibility" (parent := "completion-contracts") (uses := "persistence-contract, completion-preserves-decisions") (lean := "Hydra.Persistence.retains_of_explains, Hydra.Persistence.Linearizable.durable")
For basic completion, linearizability implies durability. Even after a lost commit reply, a terminal read fixes the answer for reads that start after its reply.
:::

:::theorem "unprotected-terminal-read" (parent := "completion-contracts") (uses := "persistent-terminal-visibility, protected-authority-promotion-history") (lean := "Hydra.Persistence.unprotected_read")
A reservation is confirmed, success commits without a reply, then an authoritative read reports success. Protect only the reservation. A promoted replica can return pending to a later read. The original calls admit a legal order. The combined history loses an exposed decision and admits none.
:::

:::theorem "protected-decision-recovery" (parent := "completion-contracts") (uses := "protected-authority-promotion-history, invoked-grant-receipt, recoverable-generation-runner") (lean := "Hydra.Controller.DecisionRecovery.origin, Hydra.Controller.DecisionRecovery.attributed, Hydra.Controller.DecisionRecovery.survives, Hydra.Controller.DecisionRecovery.replay, Hydra.Controller.DecisionRecovery.Returned, Hydra.Controller.DecisionRecovery.recovery, Hydra.Controller.DecisionRecovery.invented_suffix, Hydra.Controller.DecisionRecovery.unprotected_winner_ambiguous")
An explained protected journal from empty with a terminal read contains a successful grant and a matching guarded proposal among the supplied calls. The proposal received a first-commit receipt or went unanswered. Identical retries can obscure which call committed.

At serving cuts extending that prefix, successfully interpreted reads preserve the outcome. Retrying under the same claimant and assignment confirms it or conflicts on a changed outcome. A fresh classified controller attempt ends after a successful poll with no dispatch. An empty dispatch answer alone cannot establish a decision.

If only the reservation is protected, two overlapping grant requests to the same claimant can go unanswered. Either operation can win assignment zero. The same calls explain both orders and the same successor journal. Even knowing the former assignment and successful outcome leaves the original winning operation ambiguous. The former decision was never protected for exposure.

The provider justifies calls, protection, fencing and port interpretations. Poll effects, outstanding work and availability remain open. Prefix preservation permits a successor to invent another generation’s decision unless the suffix has its own explanation.
:::

*Backend obligation.* Justify the initial state, in-scope calls, authoritative replies, acknowledgement points and legal order for every covered trace. Recovery must preserve exposed decisions.

{bpref "sql-completion-refinement"}[SQL] and {bpref "database-failover-refinement"}[failover] remain open. Eventual {bpref "recover-committed-completion"}[recovery] additionally needs connectivity, responses, reply correlation and polling opportunities without hints.

[Herlihy and Wing, Linearizability](https://www.cs.cmu.edu/~wing/publications/HerlihyWing90.pdf)

## Recovering a proposal after a lost reply

The {bpref "reserved-grant-runtime-trace"}[grant caller] prepares the exact comparison for replacement callers.

:::theorem "prepared-grant-recovery" (parent := "completion-contracts") (uses := "prepared-reserved-grant, reserved-grant-exchange, invoked-grant-receipt, current-dispatch-recovery") (lean := "Hydra.Controller.GrantRecoveryTrace.live, Hydra.Controller.GrantRecoveryTrace.uncertain_iff, Hydra.Controller.GrantRecoveryTrace.cut_iff, Hydra.Controller.GrantRecoveryTrace.Ordered.Covered, Hydra.Controller.GrantRecoveryTrace.Ordered.Covered.historical, Hydra.Controller.GrantRecoveryTrace.recover, Hydra.Controller.GrantRecoveryTrace.retry, Hydra.Controller.GrantRecoveryTrace.dispatch, Hydra.Controller.GrantRecoveryTrace.freshness_matters")
Live admission reserves before granting. Either call can return an I/O error. Suppose one legal order includes the confirmed reserve, intervening commands and unanswered comparison under a fresh identity. It must preserve precedence, occurrence counts and definitive replies. Any serving extension preserves that grant or refusal.

With matching port observations after a lost grant reply, lookup recovery attempts local settlement with the receipt. A normal reserve and grant retry with the same binding recovers the receipt without changing modeled grant state. Recomputing a comparison under a reused operation can give the wrong answer.

Given a current pending assignment and an explanation of the whole serving history, dispatch filtered by the hold at that cut returns the assignment exactly when held. Its grant has an invoked origin.

Authenticate the proposal, associate calls with occurrences, preserve comparisons and justify served reads. Capacity refusal precedes comparison. Interruption or local preparation alone leaves commitment uncertain.
:::

## Which grant retries survive every handoff?

:::theorem "protected-replay-criterion" (parent := "completion-contracts") (uses := "grant-receipt-replay, authority-handoff-history") (lean := "Hydra.AuthorityHandoff.protected_replay_iff, Hydra.AuthorityHandoff.replay_iff_changed_expectation, Hydra.AuthorityHandoff.protected_replay_replies_iff, Hydra.AuthorityHandoff.repeated_refusal_without_record")
Fix a generation, operation and exact request at a fenced cut. The protected journal returns a given recorded grant or refusal on lookup if and only if every snapshot eligible for authorization in every continuation of the handoff model returns that receipt on retry without changing the recovered state.

Every such snapshot extends the protected prefix. Conversely, the model permits a successor that serves exactly that prefix. A missing comparison there would make the retry write a new record.

There is an equivalent test using only modeled replies. At every such snapshot, inserting the retry before any finite continuation adds exactly the original reply and preserves all subsequent replies. At a single snapshot, check that the retry returns the specified receipt. One hypothetical follow-up then suffices. Keep the operation, claimant and descriptor and change the expected assignment. Compare its reply with and without the retry from that same snapshot. If the record was absent, the retry creates it and turns the follow-up from a fresh comparison into a conflict. This comparison concerns two continuations of the same state. It does not require a client to change a live request.

A reservation with no comparison illustrates the omission. Expect assignment zero when none has been granted. Two identical calls both return rejection. A follow-up expecting no assignment now conflicts, but would have won assignment zero directly from the reservation.
:::

:::theorem "fresh-comparison-same-reply" (parent := "completion-contracts") (uses := "authority-handoff-history") (lean := "Hydra.AuthorityHandoff.same_reply_fresh_comparison")
A writer applied a grant but protected only the reservation. A successor serves the protected prefix and finds no grant receipt. Retrying yields assignment zero again and changes the successor’s state.
:::

:::theorem "recurring-grant-replay" (parent := "completion-contracts") (uses := "protected-replay-criterion") (lean := "Hydra.AuthorityHandoff.recurring_replay")
Follow one handoff history sampled across finite intervals. Suppose a fenced cut protects the receipt and arbitrarily late retry attempts use a snapshot and epoch the authority can authorize at that tick. At arbitrarily late such attempts, the epoch exceeds the fenced one and replay yields the protected receipt without changing state. Different attempts can use different successors.

The premise requires joint opportunities. The result concerns the comparison at that cut. Delivery, current launch permission and the hold on capacity require separate evidence.
:::

## Open obligations for grants and terminal decisions

:::theorem "assignment-grant-recovery" (parent := "completion-contracts") (uses := "recoverable-completion-store, dispatch-obligation, persistence-contract") (tags := "open-obligation")
*Open obligation.* Exact replay by the same authenticated claimant under the same operation must recover the recorded grant or refusal, even after replacement. Replay leaves current authority unchanged. A superseded receipt cannot authorize a fresh launch.

For a pending generation, return the current grant and descriptor only while the current assignment is held. Establish this equivalence under concurrency and covered failures.
:::

:::proof "assignment-grant-recovery" (uses := "protected-replay-criterion, fresh-comparison-same-reply, recurring-grant-replay, grant-receipt-replay, current-dispatch-recovery, invoked-grant-receipt, uninvoked-promotion, prepared-grant-recovery, interrupted-grant-handoff, postgres-dispatch-after-close, postgres-replay-after-close, recovered-dispatch-interval, named-start-grant-interval, recovered-worker-report")
*Proof plan.* Locate the reserve and any comparison in the {bpref "prepared-grant-recovery"}[serving history]. Reserve failure may leave no comparison. Establish {bpref "protected-replay-criterion"}[protection at the fence] and justify {bpref "recurring-grant-replay"}[joint retry opportunities] for any promised progress. Authenticate the preparation and justify lookup and settlement. Explain assignment and hold at one cut. Relate separate reads to the {bpref "recovered-dispatch-interval"}[same grant interval]. Exclude {bpref "uninvoked-promotion"}[uninvoked successor commands] across concurrency and recovery.
:::

:::theorem "guarded-outcome-refinement" (parent := "completion-contracts") (uses := "guarded-completion-store, request-policy-refinement, persistence-contract") (tags := "open-obligation")
*Open obligation.* Authenticate worker reports for the generation and assignment. Admit only decisions allowed by outcome policy. Authority validation and commitment must form one legal transition. Order overlapping replacements and resolutions to preserve sequential meaning, observed receipts and decisions across covered failures.
:::

:::proof "guarded-outcome-refinement" (uses := "guarded-completion-preserves-decisions, worker-report-replay, worker-report-authority-cut, recovered-worker-report")
*Proof plan.* Map committed assignments and receipts to the guarded model. For {bpref "worker-report-replay"}[ordinary proposals] returning guard receipts, justify the dispatch, decision policy and order of installed guard calls in one history. Include hidden commits after I/O errors in the concurrent recovery argument.
:::

# Delivery and notifications
%%%
tag := "delivery-interfaces"
%%%

:::group "delivery-contracts"
Delivery and notifications
:::

:::definition "notification-contract" (parent := "delivery-contracts") (uses := "dispatch-obligation") (lean := "Hydra.Controller.Notifications.Store, Hydra.Controller.Notifications.Receiver")
*Record.* Bind an occurrence identity to destination, payload and any exact acknowledgement. A receipt must identify the promised effect. A wake-up prompts inspection. Missed or duplicate hints leave records unchanged.
*Recover.* Enumerate the complete scoped {bpref "recoverable-dispatch"}[pending set]. An {bpref "exactly-once-recovery-counterexample"}[external effect] can precede acknowledgement. Specify record survival, receipt meaning and conditions for delivery progress.
:::

:::theorem "notification-inventory-reconciliation" (parent := "delivery-contracts") (uses := "notification-contract, recoverable-dispatch") (lean := "Hydra.Controller.Notifications.State.mem_pending_iff, Hydra.Controller.Notifications.State.journal_acknowledge, Hydra.Controller.Notifications.State.acknowledge_replay, Hydra.Controller.Notifications.prioritize_perm, Hydra.Controller.Notifications.historical_hints_insufficient")
Typed pending entries match the delivery journal. Exact acknowledgement replay preserves state. Hints permute entries without changing multiplicity. Their historical union can cover the final pending set even if each earlier sweep missed an occurrence.
:::

# Backend conformance
%%%
tag := "backend-conformance"
%%%

:::group "backend-correctness"
Backend refinement and substitution
:::

A replacement must preserve promised observations across retries. Finite histories constrain permitted effects. Progress needs separate assumptions.

## Replaying notifications for each subscriber

:::theorem "notification-sweep-runtime" (parent := "backend-correctness") (uses := "notification-inventory-reconciliation") (lean := "Hydra.Controller.Notifications.Runtime.Walk, Hydra.Controller.Notifications.Runtime.reconcile_trace, Hydra.Controller.Notifications.Runtime.Walk.ids, Hydra.Controller.Notifications.Runtime.Walk.attempted, Hydra.Controller.Notifications.Runtime.complete_sweep, Hydra.Controller.Notifications.Runtime.acknowledgement_iff, Hydra.Controller.Notifications.Runtime.Walk.acknowledged")
A failed inventory read returns its error before any attempt. Given a complete committed inventory with unique keys, a returned sweep attempts each row once. Hints affect only order. Row errors stay with their keys and processing continues. Changed or acknowledged bindings can stop an attempt before delivery.

An acknowledgement result, including refusal, occurs exactly when lookup finds the exact pending binding, delivery returns a receipt, verification succeeds and the journal answers for that receipt. Each such result traces to an inventoried row.
:::

:::theorem "notification-replacement-sweep" (parent := "backend-correctness") (uses := "notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Runtime.Update, Hydra.Controller.Notifications.Runtime.retained_receipt")
After a commit with lost reply, finite modeled sender updates preserve binding and receipt. Exact retry returns `replayed` without mutation. A returned sweep over the complete current pending inventory with unique keys omits that key. A delivered occurrence still pending gets another attempt.
:::

Listener failure permits an empty hint list. A blocked listener can prevent a sweep and a blocked recipient can delay later rows. Hints cannot repair omissions. A guarantee of one external effect requires recipient deduplication or reconciliation.

:::theorem "notification-inbox-replay" (parent := "backend-correctness") (uses := "notification-replacement-sweep, notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Inbox.receiver, Hydra.Controller.Notifications.Inbox.Accepts, Hydra.Controller.Notifications.Inbox.verified_iff, Hydra.Controller.Notifications.Inbox.attempt_iff, Hydra.Controller.Notifications.Inbox.interrupted, Hydra.Controller.Notifications.Inbox.present, Hydra.Controller.Notifications.Inbox.recover")
The receipt identifies the submitted occurrence. Verification independently reads matching key, destination and payload from the inbox. Subsequent actions such as sending mail need separate evidence.

After admission commits without a reply, retry the same pending sender entry. Given faithful inbox operations through modeled updates, the deposit replays without changing state, even after downstream acknowledgement. The read supports the typed reply.

If the sender sees the binding pending or already acknowledged with that receipt, the attempt records or replays the acknowledgement. Further modeled updates preserve the receipt and exclude the occurrence from pending inventory.

Supply the ordering, lost reply’s actual commit and continuity of both histories. The executions alone cannot identify which call caused admission. Scope identities across senders. An empty replacement inbox permits duplicate admission. A shared sender and recipient ledger can mistake recording for delivery.
:::

:::theorem "notification-subscriber-recovery" (parent := "backend-correctness") (uses := "notification-inbox-replay, notification-sweep-runtime") (lean := "Hydra.Controller.Notifications.Subscribers.occurrence, Hydra.Controller.Notifications.Subscribers.receiver, Hydra.Controller.Notifications.Subscribers.routed, Hydra.Controller.Notifications.Subscribers.acknowledged, Hydra.Controller.Notifications.Subscribers.after_cut")
Each subscriber has a distinct key even for the same event and payload. A returned sweep’s acknowledgement result traces an inventoried occurrence through pending lookup, inbox deposit or replay, confirming read and sender response. The typed exchange permits sender refusal.

Start with both pending and commit one exact acknowledgement. After modeled sender updates, a returned sweep over the complete current inventory with unique keys skips that subscriber and attempts the other once if still pending, even without hints. An intervening lookup change can prevent inbox contact.

Register subscriptions, preserve routes and independent histories and schedule further sweeps. An event key alone conflates subscribers. An empty replacement inbox can admit a duplicate.
:::

:::theorem "notification-sweep-observation" (parent := "backend-correctness") (uses := "notification-sweep-runtime, notification-hint-journal-refinement") (lean := "Hydra.Controller.Notifications.Runtime.hint_invariant_iff, Hydra.Controller.Notifications.Runtime.returned_observation, Hydra.Controller.Notifications.Runtime.ordered_results_distinguish")
For an inventory with unique keys, invariance under every hint list at every input order is equivalent to invariance under permutation. A client with that invariance sees the reference observation when the sweep reads those rows and each result projects to the fixed report for its row. Reports may include errors.

A client that reads the first result can distinguish two sweeps with the same pending inventory and no receipts. Continued service requires persistent sender and recipient histories and further service opportunities.
:::

:::theorem "notification-journal-decoding" (parent := "backend-correctness") (uses := "notification-lookup-codec") (lean := "Hydra.Controller.Notifications.JournalJson.Canonical, Hydra.Controller.Notifications.JournalJson.Canonical.injective, Hydra.Controller.Notifications.JournalJson.encodeScope_injective, Hydra.Controller.Notifications.JournalJson.Represents, Hydra.Controller.Notifications.JournalJson.Represents.unique, Hydra.Controller.Notifications.JournalJson.Represents.record, Hydra.Controller.Notifications.JournalJson.Represents.acknowledge, Hydra.Controller.Notifications.JournalJson.Represents.lookup, Hydra.Controller.Notifications.JournalJson.scopedEntries_scan, Hydra.Controller.Notifications.JournalJson.selected_inventory, Hydra.Controller.Notifications.JournalJson.PendingAnswer.of_table, Hydra.Controller.Notifications.JournalJson.Represents.pending_ordered, Hydra.Controller.Notifications.JournalJson.Represents.pending")
Assume each journal field round trips through its JSON codec and the encoded table represents the typed entries. Then the table determines a unique typed state. Comparing encoded bindings and receipts gives the same write decisions and preserves that representation.

Start with one table scan covering exactly the stored rows with unique scope and key pairs. Select the requested scope and filter for missing receipts. With faithful count and line framing, decoding preserves scan order and returns every pending occurrence once. A lookup distinguishes absence, a pending binding and a binding with its first receipt.
:::

:::theorem "notification-sqlite-refinement" (parent := "backend-correctness") (uses := "notification-journal-decoding, sqlite-notification-journal") (lean := "Hydra.Controller.Notifications.SQLite.resume_pinned, Hydra.Controller.Notifications.SQLite.commit_scope, Hydra.Controller.Notifications.SQLite.effect_record, Hydra.Controller.Notifications.SQLite.effect_acknowledge, Hydra.Controller.Notifications.SQLite.Lookup.result, Hydra.Controller.Notifications.SQLite.Pending.inventory, Hydra.Controller.Notifications.SQLite.Record.result, Hydra.Controller.Notifications.SQLite.Record.effect, Hydra.Controller.Notifications.SQLite.Record.committed, Hydra.Controller.Notifications.SQLite.Acknowledge.result, Hydra.Controller.Notifications.SQLite.Acknowledge.effect, Hydra.Controller.Notifications.SQLite.Acknowledge.committed, Hydra.Controller.Notifications.SQLite.LostRecord.result, Hydra.Controller.Notifications.SQLite.LostRecord.effect, Hydra.Controller.Notifications.SQLite.LostRecord.committed, Hydra.Controller.Notifications.SQLite.LostAcknowledge.result, Hydra.Controller.Notifications.SQLite.LostAcknowledge.effect, Hydra.Controller.Notifications.SQLite.LostAcknowledge.committed")
SQLite rechecks the pinned lineage on each command. Supply one read transaction for the count and rows, the actual command responses and the committed table for each write. Under SQLite’s immediate write transaction, the affected row count and the subsequent read distinguish recording, replay, conflict and a missing key. The change stays in the requested scope. A commit can preserve the binding or receipt even when the client reports an error.
:::

:::theorem "notification-postgres-transactions" (parent := "backend-correctness") (uses := "notification-journal-decoding, postgres-notification-journal") (lean := "Hydra.Controller.Notifications.Postgres.resume_pinned, Hydra.Controller.Notifications.Postgres.Locked.stable, Hydra.Controller.Notifications.Postgres.Mutation.refines, Hydra.Controller.Notifications.Postgres.Committed.effect, Hydra.Controller.Notifications.Postgres.Committed.scoped, Hydra.Controller.Notifications.Postgres.Lookup.result, Hydra.Controller.Notifications.Postgres.Pending.inventory, Hydra.Controller.Notifications.Postgres.Record.result, Hydra.Controller.Notifications.Postgres.Record.effect, Hydra.Controller.Notifications.Postgres.Record.committed, Hydra.Controller.Notifications.Postgres.Acknowledge.result, Hydra.Controller.Notifications.Postgres.Acknowledge.effect, Hydra.Controller.Notifications.Postgres.Acknowledge.committed, Hydra.Controller.Notifications.Postgres.LostRecord.result, Hydra.Controller.Notifications.Postgres.LostRecord.effect, Hydra.Controller.Notifications.Postgres.LostRecord.committed, Hydra.Controller.Notifications.Postgres.LostAcknowledge.result, Hydra.Controller.Notifications.Postgres.LostAcknowledge.effect, Hydra.Controller.Notifications.Postgres.LostAcknowledge.committed, Hydra.Controller.Notifications.Postgres.LostAcknowledge.retry, Hydra.Controller.Notifications.Postgres.record_aborted, Hydra.Controller.Notifications.Postgres.acknowledge_aborted, Hydra.Controller.Notifications.Postgres.stale_snapshot")
PostgreSQL checks the pinned writer in each transaction. Supply the single inventory statement’s snapshot and the actual command responses. For writes, cooperating peers take the same transaction lock for a key. A fresh statement snapshot after locking makes the returned row or fallback read agree with the scoped change at commit. Other keys can change concurrently. A pre-lock snapshot can miss the winner of a conflicting insert and yield `unknown` where retry should report `replayed`.

An aborted write and a committed write with a lost reply can both raise an error. The commit determines which state survives.
:::

:::theorem "notification-backend-refinement" (parent := "backend-correctness") (uses := "notification-replacement-sweep, notification-inbox-replay, notification-subscriber-recovery, notification-projection-cut, build-decision-handoff, build-decision-acknowledgement, build-decision-retention, build-decision-inbox-conflict, notification-retry-observations, notification-publisher-identity, notification-hint-journal-refinement, notification-sweep-observation, notification-replay-remaining, notification-sqlite-refinement, notification-postgres-transactions, build-decision-sweep-boundary, replay-unacknowledged-delivery") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Format, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Configured, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Resumed, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.reopened, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Tables, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Models, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Incoming, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Commit, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.project, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Snapshot, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Round, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.configured, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Round.visit, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.replacement, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.retry, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Lost, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.lost, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.Opportunity, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.available, Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend.recurring")
For a configured build-decision subscription, choose SQLite or PostgreSQL independently for the sender and inbox. Each returned gateway sweep reopens both pinned handles. Its scoped SQL inventory determines the pending attempts. Failure to reopen either journal or to read the inventory fails the sweep. A successful empty inventory returns no results. An attempt error appears under its occurrence key.

Order the actual committed writes in both protected histories, including commits with lost replies. Each sender submission must follow verification against the continuing inbox. A finite sequence of these writes preserves a pending binding or leaves its first exact acknowledgement and a matching admission. A replacement attempts the pending row and skips the acknowledged one. Retrying a committed fresh inbox deposit replays even after downstream processing. Suppose the sender reply is lost after a fresh deposit, verification and committed acknowledgement with no intervening writes. The sweep reports a row error and every subsequent complete sweep skips that row.

For a correctly routed row that stays pending, require recurring eligible visits where the journals respond together at the row’s actual position. A peer receipt at recheck suffices. Otherwise the inbox must accept or replay the deposit and allow verification, and the sender must answer the submission. Eventually the receipt and admission persist and the row disappears from all further results.

The deployment must supply the SQL semantics and framing above, canonical codecs, durable commit order and authorized writers. A copied journal can pass the pin check after diverging. Fencing, continued service during an outage and deduplication of external processing remain separate concerns.
:::

## Replacing a backend under a fixed client

:::theorem "backend-refinement" (parent := "backend-correctness") (tags := "open-obligation")
*Open obligation.* For deterministic operations, interpretation must commute with execution on arguments and state. For concurrent or failure-dependent operations, each covered execution must yield a permitted observable history. Specify failures, visibility and progress assumptions.
:::

:::theorem "finite-backend-substitution" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.observes_iff_erases, Hydra.BackendSubstitution.observations_connect_eq, Hydra.BackendSubstitution.projected_observations_connect_mono, Hydra.BackendSubstitution.joint_prefixes, Hydra.BackendSubstitution.protected_completion_reads, Hydra.BackendSubstitution.changed_completion_read_distinguished")
A finite client trace is possible exactly when its shared actions match a backend trace after erasing private steps. Trace inclusion survives synchronization and further projection.

Under finite backend trace inclusion, one specification trace explains the public events of each finite implementation trace in order. At every public prefix, a common cut of that same trace explains all callers’ views when projections filter and relabel individual events.

Covered promotion preserves finite read-client traces in the protected terminal scope. One read can distinguish a changed in-scope outcome.
:::

:::theorem "two-port-substitution" (parent := "backend-correctness") (uses := "finite-backend-substitution") (lean := "Hydra.BackendSubstitution.ports, Hydra.BackendSubstitution.observes_ports_iff, Hydra.BackendSubstitution.Portwise, Hydra.BackendSubstitution.portwise_sound_iff, Hydra.BackendSubstitution.refines_ports_iff, Hydra.BackendSubstitution.portwise_independent, Hydra.BackendSubstitution.ports_substitution, Hydra.BackendSubstitution.completionPorts, Hydra.BackendSubstitution.read_before_commit")
For two independent ports, a finite interleaving reaches a given pair of states iff each port can follow its own projection to its corresponding state. Private steps stay local. If each replacement admits only traces of its original port, the same inclusion holds for a fixed synchronized client and public projection. To apply this theorem during live replacement, check the inclusions at the handoff states.

Checking the ports separately suffices for every candidate language iff the specification admits every ordering whose two projections each have a legal explanation from the same starting state. An independent specification satisfies this condition even for a coupled implementation.

A shared completion history can impose an order. Start pending with one port committing success and the other reading success. A read before the only commit passes both separate checks on every prefix. Even matching both projections to the same legal run loses the order between them.
:::

:::definition "backend-language" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.contract")
Fix a client, its initial state, a public projection and a set of permitted public traces. A backend trace belongs to the contract when every client trace that can synchronize with one of its prefixes has a permitted public projection.
:::

:::theorem "backend-contract" (parent := "backend-correctness") (uses := "backend-language, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.contract_greatest, Hydra.BackendSubstitution.connect_safe_iff")
The contract is the greatest prefix-closed language satisfying the public constraint after synchronization. A backend from a fixed state meets every configured context exactly when its finite traces belong to the intersection of their contracts. A forbidden client trace with no shared action makes the contract empty.
:::

:::theorem "contextual-contract-adjunction" (parent := "backend-correctness") (uses := "backend-language, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.contextualView, Hydra.BackendSubstitution.contextualView_contract, Hydra.BackendSubstitution.contextualView_observations_connect, Hydra.BackendSubstitution.contract_iInter")
The contextual view and contract form a Galois connection under language inclusion. Fix the client, initial state and publication map. The contextual view of a backend’s traces is exactly the connected system’s public language. Intersecting public rules gives the intersection of their contracts.
:::

:::theorem "separate-charge-checks" (parent := "backend-correctness") (uses := "backend-language, last-slot-history") (lean := "Hydra.BackendSubstitution.separate_charge_checks")
After two unanswered calls for one slot, a backend announces held allocations at one cut. Every announcement sequence passes each caller’s check of its own allocation. No admissible order explains the announcement that both are held.
:::

### Which inputs may share a key?

:::definition "observation-key" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.RefinesBy")
For an input `u`, let `I(u)` and `S(u)` be the implementation and specification trace sets. A check retaining only the input key `κ` accepts a trace in `I(u)` if some `v` with `κ v = κ u` admits that whole trace in `S(v)`. The witness can vary by trace.
:::

:::theorem "observation-key-soundness" (parent := "backend-correctness") (uses := "observation-key, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.refinesBy_sound_iff, Hydra.BackendSubstitution.refinesBy_sound_iff_factorsThrough, Hydra.BackendSubstitution.refinesBy_connect")
For a family of legal languages `L`, the key check implies `I(u) ⊆ L(u)` for every language family `I` and input `u` iff `κ u = κ v → S(v) ⊆ L(u)` for all inputs. When `S = L`, this says `L` factors through `κ`.

For a fixed client and projection, the check follows if each input has a matching input with the same key whose backend admits all the implementation’s backend traces.
:::

## Comparing output observations

:::theorem "publication-read-substitution" (parent := "backend-correctness") (uses := "publication-reads") (lean := "Hydra.JobPublication.reads_subset_iff, Hydra.JobPublication.covering_reads_iff, Hydra.JobPublication.separate_reads_miss_correlation")
Fix the cited source and ask for every selected output in one order. If the original permits every reply sequence the replacement allows for that order, it does so for every finite order, including repeated names and prefixes of replies. The converse holds too. Even an empty selection requires an original answer whenever the replacement permits one.

One original answer must match all the names read together. For example, suppose two Boolean outputs must agree. A replacement allowing any pair passes every test that reads only one name, even repeatedly. Reading both exposes the difference.
:::

### When do finite reads determine the whole answer?

:::theorem "publication-read-closure" (parent := "backend-correctness") (uses := "publication-read-substitution") (lean := "Hydra.JobPublication.reads_subset_iff_subset_closure, Hydra.JobPublication.reads_determine_answers_iff")
Fix a source. Give artifact identities the discrete topology, so each read tests exact equality. A replacement passes every finite read order precisely when each of its answer tables lies in the closure of the original tables in the product topology. This means one original table agrees on any chosen finite set of names. The witness may depend on that set.

Passing these tests forces a single original witness for each whole answer, for every replacement, exactly when the original set of tables at that source is closed.
:::

:::theorem "finite-reads-miss-answer" (parent := "backend-correctness") (uses := "publication-read-substitution") (lean := "Hydra.JobPublication.finite_reads_miss_answer")
Index outputs by natural numbers. Require each original table to contain a false entry. A table returning true everywhere passes every finite read order because the original can put a false entry beyond all the names read. No original table matches the whole answer.
:::

## Comparing completion authorities

:::theorem "completion-context-substitution" (parent := "backend-correctness") (uses := "completion-store-interface, persistence-contract, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.CompletionContext.Correct, Hydra.BackendSubstitution.CompletionContext.Legal, Hydra.BackendSubstitution.CompletionContext.protocol, Hydra.BackendSubstitution.CompletionContext.explains, Hydra.BackendSubstitution.CompletionContext.outcomes, Hydra.BackendSubstitution.CompletionContext.contextual, Hydra.BackendSubstitution.CompletionContext.writes_substitution, Hydra.BackendSubstitution.CompletionContext.Recorded, Hydra.BackendSubstitution.CompletionContext.projected, Hydra.BackendSubstitution.CompletionContext.answered_only, Hydra.BackendSubstitution.CompletionContext.retry_distinguishes")
Fix a generation scope and restrict reserve, resolve and read to it. Assume both serial implementations agree initially and satisfy the specified replies and successor observations throughout the scope.

The same explaining log, including unanswered effects, works for both and gives identical scoped observations. Under a common rule for unanswered effects, finite traces coincide for every synchronized client. This includes direct history and newest-first writes when unanswered calls can take effect.

Policies allowing and excluding unanswered effects agree on isolated fully answered histories. Prefixes can distinguish them. A pending generation’s proposal can commit silently and its retry return `alreadyCommitted`. Requiring every effect to have a reply excludes that prefix.

*Provider refinement.* Start with empty history. Record each start and reply, preserve history through private steps and supply a covered linearizable run per visible prefix. Each prefix may use its own explanation. Client traces remain within the alternative contract allowing unanswered effects, even after public projection. Inclusion need only hold in this direction.
:::

:::theorem "scoped-completion-substitution" (parent := "backend-correctness") (uses := "finite-backend-substitution, recoverable-completion-store") (lean := "Hydra.BackendSubstitution.querySnapshot_observations_eq_iff, Hydra.Completion.ScopedObservations.lookup_agrees_of_record, Hydra.Completion.ScopedObservations.replace")
At one authoritative cut, scope each entry or first-receipt query by generation. Two snapshots have identical finite query languages exactly when their available queries and answers agree. Scoped equality preserves every connected read client’s finite traces. A first receipt fixes exact replay and classification of changed claimants or parameters. An absent record differs from an unavailable query.

Availability covers the specified queries at that cut. Excluding former writers and progressing through outages remain deployment obligations. Later writes require history refinement.
:::

:::theorem "generation-swap" (parent := "backend-correctness") (uses := "observation-key, scoped-completion-substitution") (lean := "Hydra.BackendSubstitution.generation_swap")
A client reads once and exposes only the reply. Generation 0 of request 7 is pending and generation 1 succeeded. Swapping the two passes the request-number check and reports success for generation 0.
:::

:::theorem "scoped-completion-ablations" (parent := "backend-correctness") (uses := "scoped-completion-substitution") (lean := "Hydra.Completion.ScopedObservations.compacted_journal_indistinguishable, Hydra.Completion.ScopedObservations.omitted_receipt_distinguished")
Consolidating a retry and reordering an unrelated reservation can shorten the journal while preserving all scoped reads. Prefix extension fails. Conversely, preserving a terminal entry while dropping a rejected first receipt changes one query answer.
:::

:::theorem "release-then-grant" (parent := "backend-correctness") (uses := "live-grant-history, atomic-reservation-and-grant") (lean := "Hydra.GrantAuthorization.ReleaseProbe, Hydra.GrantAuthorization.afterRelease, Hydra.GrantAuthorization.afterRelease_eq, Hydra.GrantAuthorization.afterRelease_eq_iff")
Compare two full pools with the same slot limit and one unit charged per allocation. Fix one grant request for a new allocation outside both held sets. For each identity in scope, start from the original snapshots, release that identity and immediately submit the same request. Observe only the grant reply. The operation must be fresh in both histories. Both policies must admit the request after release and both assignment comparisons must yield the same assignment.

The replies agree for every such client exactly when the held sets agree on the tested identities. If release removes a hold, the grant succeeds. Otherwise the pool remains full and refuses the reservation.

For example, both three-slot pools hold the current attempts for A and B. The remaining slot holds superseded attempt 0 of A in one pool and superseded attempt 1 in the other. Releasing attempt 0 makes room for C only in the first pool. Matching assignments, grant receipts and total charges alone miss this difference. The caller must justify settlement independently.
:::

:::theorem "grant-handoff-capacity" (parent := "backend-correctness") (uses := "release-then-grant, authority-handoff-history") (lean := "Hydra.GrantAuthorization.grant_after_handoff, Hydra.GrantAuthorization.unprotected_release")
Interpret one protected journal of grant attempts and releases from a common initial pool. At closure the protected log ends in a successful fresh grant of one allocation. Take a later snapshot eligible for authorization. It extends the protected log, and the closed epoch cannot admit commands. This does not require the route to remain published.

Suppose intervening grants concern other generations or exactly retry that grant, and releases leave its allocation untouched. The exact receipt, pending dispatch and charge survive. At the later snapshot require a full pool with unit charges and a {bpref "release-then-grant"}[fresh operation] that would otherwise succeed after release. Release the old allocation and retry the original operation. The replay returns its receipt and leaves one free slot. The fresh operation installs its dispatch and fills the pool with the old allocation absent. A further old retry still returns the original receipt without changing state. The fresh operation can replace the assignment on the same generation.

An applied release outside the protected log can disappear on promotion. With one slot, the successor recovers the same completion state but still counts the old charge. The fresh operation would succeed after the applied release and fails after recovery.

An authorized snapshot can lag the writer. Applying this continuation to actual commands requires the same state at the effect and the stated order without intervening interference. Providers still have to justify release after physical quiescence, retain the required journal, fence old writers and serve the operations.
:::

:::theorem "scoped-grant-histories" (parent := "backend-correctness") (uses := "scoped-completion-substitution, concurrent-grant-history, live-grant-history") (lean := "Hydra.GrantAuthorization.Matches, Hydra.GrantAuthorization.covered, Hydra.GrantAuthorization.effect, Hydra.GrantAuthorization.order_agrees, Hydra.GrantAuthorization.admits_iff")
Compare two reservation states with the same policy context and the same held allocation identities across the whole pool. On the tested generations require equal authority entries and equal grant lookup answers for every operation and request. Use common limits, charges, authorization and eligibility rules.

A finite history may interleave grants on those generations with releases of individual allocations. Each explaining order works on both sides, including the same choice of unanswered calls that took effect. Replays, conflicts and refusals keep their exact answers. Each release reports whether it removed a hold. The final states still agree on the specified observations, so any final test respecting that agreement gives the same admissibility.

This result does not compare dispatch indexes or queries on other generations. The caller must establish that each release is safe. Deployed adapters must still justify their histories.
:::

:::theorem "backend-substitution" (parent := "backend-correctness") (uses := "backend-refinement, two-port-substitution, backend-contract, observation-key-soundness, completion-context-substitution, scoped-completion-substitution, release-then-grant, scoped-grant-histories, publication-read-substitution, destination-substitution") (tags := "open-obligation")
*Open obligation.* Establish trace refinement for deployed adapters and their asynchronous composition under covered faults. Basic completion omits grants, guards and evidence receipts. A {bpref "destination-substitution"}[comparison of output replies] leaves later access open. Fixed snapshots exclude subsequent writes. Justify each operation’s histories and fault coverage. Prove promised progress on admissible maximal executions under the same environmental assumptions.
:::
