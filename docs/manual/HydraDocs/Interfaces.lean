import HydraAuthorityLaws.Execution.BackendContract
import HydraDirectoryApi.ExecutorDirectory
import HydraDirectoryLaws.ExecutorDirectory
import HydraElasticityLaws.HostCapacity
import HydraWorker.NamedAuthority
import HydraAuthority.Discovery
import HydraCompletionApi.Evidence
import HydraCompletionApi.LaunchRecovery
import HydraCompletionApi.ManagedRetention
import HydraCompletionApi.Reserved
import HydraCompletionApi.ReservedEvidence
import HydraCompletionApi.Store
import HydraCompletionPostgresLaws.RoutedDispatch
import HydraAdmissionLaws.Registry.DecisionRecovery
import HydraAdmissionLaws.Registry.DecisionRecovery.Guarded
import HydraAdmissionLaws.Registry.DecisionRecovery.Evidenced
import HydraAdmission.GrantProposalJournal
import HydraRegistryLaws.GrantRecoveryTrace
import HydraRegistryApi.JobsetRunRegistry
import HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import HydraSemantics.TwoStageLedger
import HydraNotifications.Notifications.Inbox
import HydraNotificationsLaws.Notifications.Observation
import HydraNotifications.Notifications.Runtime
import HydraNotifications.Notifications.Subscribers
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryRealizationApi.RealizationRegistration
import HydraQueueLaws.NamedEvaluationMaterialization.PlacementSet.Resolution
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.RangeRecovery
import HydraSystemLaws.Queue.NamedRealizationConsumer.CompletionCut
import HydraQueueLaws.Registry.ReportMaterialization.Ordered
import HydraQueueLaws.Registry.ReportMaterialization.Recovery
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraRegistryLaws.ReportMaterializationRefinement
import HydraRegistryLaws.StandingEvaluation
import HydraWorker.WorkerDispatch
import HydraSemantics.BackendContract
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraAuthorityLaws.Execution.BackendSubstitution.Ports
import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import HydraCompletionLaws.Execution.CompletionContext
import HydraAuthorityLaws.Execution.GrantAuthorization.Handoff
import HydraAuthorityLaws.Execution.GrantAuthorization.History
import HydraAuthorityLaws.Execution.GrantAuthorization.Recovery
import HydraAuthorityLaws.Execution.GrantAuthorization.Release
import HydraAuthorityLaws.Execution.GrantAuthorization.Replay
import HydraAuthorityLaws.Execution.InvocationHistory
import HydraAuthority.InvocationNamespace
import HydraAuthorityLaws.InvocationNamespace
import HydraEvaluationLaws.Execution.JobPublication.Substitution
import HydraAuthorityLaws.Execution.ObservationKeys
import HydraCompletionLaws.Execution.Persistence
import HydraAuthorityLaws.Execution.ScopedCompletionObservations
import HydraEvaluationApi.Backend
import HydraEvaluationApi.Journal
import HydraJobsetApi.ActivityObservation
import HydraJobsetApi.Service
import HydraNixApi.Report
import HydraPlacement.Snapshot
import HydraStoreApi.Capabilities
import HydraStoreLaws.Capabilities
import HydraMetering.PhaseSampler
import HydraWebGatewayLaws.Jobsets.NotificationInterleaving
import HydraWebGatewayLaws.Jobsets.NotificationRetry
import VersoBlueprint
import VersoManual
import HydraNotificationsLaws.Notifications.Runtime

open Verso.Genre Manual
open Informal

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

:::theorem "ordered-runtime-stop" (parent := "report-materialization-refinement") (uses := "ordered-runtime-rows, ordered-report-session") (lean := "Hydra.Controller.ReportMaterialization.Runtime.FinalCall, Hydra.Controller.ReportMaterialization.Runtime.Stopped, Hydra.Controller.ReportMaterialization.Runtime.registerRows_stopped, Hydra.Controller.ReportMaterialization.Runtime.registerRows_callback")
The registration loop distinguishes a rejected row, a refused registration, a registration I/O error and a throwing receipt callback. Earlier positive replies have returned callbacks. A throwing callback follows a positive reply with its own key. Given the recorded bindings, the ordered session stops there without advancing the page.

*Counterexample.* Select A twice, then B and C. Refusing B and losing its reply after commit both leave two returned callbacks for A. Neither reaches C. A callback can publish an event and then throw. Replaying the registration can repeat publication.
:::

:::theorem "named-report-range-receipt" (parent := "report-materialization-refinement") (uses := "open-report-materialization, named-report-visit, named-sqlite-replay, named-report-ledger, named-first-report-receipt, protected-authority-promotion-history, sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.openPage, Hydra.Controller.NamedEvaluationMaterialization.Visit.relay_fresh, Hydra.Controller.NamedEvaluationMaterialization.Visit.Admission, Hydra.Controller.NamedEvaluationMaterialization.Visit.Admission.poll, Hydra.Controller.NamedEvaluationMaterialization.Visit.appended_open, Hydra.Controller.NamedEvaluationMaterialization.Visit.Compared, Hydra.Controller.NamedEvaluationMaterialization.Visit.selected_open, Hydra.Controller.NamedEvaluationMaterialization.Visit.Aligned, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.open_receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.protected_retry")
Consider a returned scheduler visit with page size one at an unsealed checkpoint. Fix the parsed grant, selected rules, verified enrollment, resolved route and confirmed assignment. Pair the reader with an open range pull naming that authority, producer attempt and next ordinal. Supply the {bpref "sqlite-report-admission"}[admission] callbacks around that pull or an exact pending replay of its row. Replay needs independent evidence tying the stored row to the earlier pull. Require the protected source and bytes through that ordinal, decoded against one authenticated producer stream including the earlier rows.

When the first answer for the selected name supplies the requested output, the actual poll, prior query, positive parent registration and successful checkpoint append agree on the report. The parent request uses the grant key, segmented name, output, original ordinal and bytes built from the cited answer. This requires the prior cell contract and a matching realization registry transition for the reached request. A successful readback with a contributing history on the same ledger recovers the same key, even if a competitor supplied the range or appended more rows. Both registry observations must belong to one retained order.

Protect that order before relying on it across promotion. Any definitive retry implementing the same request at a later authoritative cut returns the original key. An IO error supplies no receipt. This argument assumes physical pairing, storage comparisons and protection. Matching range bytes alone cannot identify a writer.

The SQLite fixture interrupts a checkpoint after registering opaque evidence, lets another writer append, then reopens the registry. A separate writable copy can issue the same numeric key for different evidence and reject the original request.
:::

:::theorem "named-report-registration-coverage" (parent := "report-materialization-refinement") (uses := "named-report-readback, named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Saved, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.verified, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.coverage")
On an opened SQLite journal, a successful allocation guard reads the position and its saved receipts. A successful append reads the saved receipts and accepts the supplied page receipts. In each case a nonempty requirement needs one observation containing every required receipt, including its exact citation and key. Extra registrations can survive an interrupted page. The two checks may use different observations.

The scheduler restricts each observation to the parent request and generation. In one queue transaction it writes the cursor, reports, one record per selected output and the accumulated receipt array. On recovery the reader compares that array with the ordered receipt bytes and checks the frontier ordinal. A legacy nonzero cursor without the receipt frontier requires recovery from trusted history.

*Counterexample.* The `RegistrationPages.lean` fixture registers x and rolls the registry back before selecting y. The guard refuses allocation even if the accumulated array alone is replaced with an empty array. Deleting the individual records as well lets y reuse x’s key on the fork. Restoring the original queue and registry preserves x and supplies a distinct key for y. Protect the whole queue history and keep the registry continuous from observation through allocation and commit. The guard cannot protect another parent or a registration that never reached a checkpoint.
:::

:::theorem "named-report-submission-replay" (parent := "report-materialization-refinement") (uses := "named-report-registration-coverage, named-sqlite-replay, ordered-runtime-rows") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.returned_submission, Hydra.Controller.NamedEvaluationMaterialization.Visit.Accepted.appended, Hydra.Controller.NamedEvaluationMaterialization.Visit.SubmittedAs, Hydra.Controller.NamedEvaluationMaterialization.Visit.SubmittedAs.encoded, Hydra.Controller.NamedEvaluationMaterialization.Visit.SubmittedAs.snapshot, Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptReplay, Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptReplay.extend, Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptReplay.replay, Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptReplay.covered")
When an active page reaches submission, the named visit supplies the exact pairs returned by its registration loop. Each positive parent call preserves the producer citation and ordinal and contributes its actual key in selection order. This holds for arbitrary page sizes and even for a submission that raises an append error. Only a successful SQLite append supplies the coverage conclusion.

Fix one grant, producer, policy, registry and journal scope. Start with the empty checkpoint. Require the prior lookup contract on each acknowledged page and require its saved array to continue the preceding submission. The accumulated receipt array then encodes exactly the calls due in a single scan of these rows. Whenever the array is nonempty, one observation of the parent inventory covers every receipt. A marker alone adds no receipt and still checks this inventory.

The `RegistrationPages.lean` fixture selects two outputs of x and one of y. It interrupts a wide page after registration and retries one row at a time. The first checkpoint contains both x receipts even though y already has a key. A repeated x leaves the bytes unchanged, y adds its original receipt and an empty final page preserves all three. A reordered policy cannot reopen the checkpoint. The readback case drops an append reply at the caller and checks the retained receipt before retrying.
:::

:::theorem "report-materialization-runtime" (parent := "report-materialization-refinement") (uses := "sqlite-report-admission, postgres-first-report-admission, managed-warm-selection-recovery, named-report-submission-replay, named-report-registration-coverage, named-report-range-receipt, postgres-named-report-checkpoint, ordered-registration-correspondence, report-receipt-checkpoint-counterexample, selection-from-open-prefix, ordered-runtime-retry, ordered-runtime-lost-reply, ordered-runtime-resumed, ordered-runtime-selection, open-report-pass, named-report-visit, named-first-report-receipt, named-replayed-start-delivery, named-sqlite-replay, named-report-interruption, named-report-hidden-key, named-report-append-retry, named-report-history, named-report-readback, named-report-same-checkpoint, named-report-concurrent-recovery, named-report-ledger, ordered-runtime-stop, managed-warm-scheduled-visit") (tags := "open-obligation")
*Open obligation.* For the {bpref "named-report-submission-replay"}[acknowledged SQLite pages], establish that the deployed reads and commits supply the assumed prior and saved arrays, with faithful SQL snapshots and registry continuity through each effect. Establish the physical pairing and provider premises of the {bpref "named-report-range-receipt"}[single open report] and cover larger pages and terminal observations. Relate deployed storage and concurrent visits to the {bpref "named-report-history"}[finite recovery history]. Authenticate one producer sequence and outcome and justify prior and range queries against that sequence. Connect first admission of a page, registration of its selected children and publication of the checkpoint as separate effects. Show that the {bpref "sqlite-report-admission"}[SQLite admission] and {bpref "postgres-first-report-admission"}[PostgreSQL admission] preserve the winner comparison and the exact accepted bytes across lost replies and replacement, including narrower SQLite retries. For a {bpref "managed-warm-scheduled-visit"}[managed visit] or {bpref "managed-warm-selection-recovery"}[explicit recovery], show that the retained observations still justify the selected child when the registry write takes effect. Linearize registry replies across failover and establish the durable order of competing appends, including any attributed hidden commits. For a process that dies inside a call, establish which request it reached. Fence writable copies even when they carry identical ledger identities.

* A successful visit supplies {bpref "ordered-runtime-page"}[ordered registration and checkpoint evidence]. When the {bpref "ordered-runtime-selection"}[first answer] supplies the requested output, it can create a realization receipt {bpref "named-first-report-receipt"}[before sealing]. A {bpref "named-report-stop"}[refusal] preserves confirmed earlier receipts and leaves the visit without a new checkpoint.
* An {bpref "ordered-runtime-lost-reply"}[unanswered registration] may have committed. A {bpref "named-report-hidden-key"}[retained exact binding] fixes its key on replay. A {bpref "named-report-range"}[matching retained range] can recover the same page after a competing writer advances farther. {bpref "named-report-concurrent-recovery"}[Receipt agreement] requires a common registry continuation. On one {bpref "named-report-ledger"}[retained history], a matching range fixes the interrupted request’s key even if the interrupted client never received a reply. Either writer can supply the range.
* The named scheduler uses a no-op receipt callback. For consumers with side effects, the {bpref "ordered-runtime-stop"}[callback trace] locates a failure after the registry reply. Delivery and deduplication of those effects require independent evidence.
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

In `lean-tests/gateways/ExecutorDirectory.lean`, a second provider reuses the history identifier and revision with a different worker at the same address. The address still passes the roster, while a policy requiring the original worker rejects it. The reset provider then accepts an old drain. Providers must preserve the history behind each comparison.

## Host capacity
%%%
tag := "host-capacity-interface"
%%%

:::group "host-capacity-contracts"
Host capacity
:::

:::definition "host-capacity-intent" (parent := "host-capacity-contracts") (lean := "Hydra.Controller.HostCapacity.Intent, Hydra.Controller.HostCapacity.Status, Hydra.Controller.HostCapacity.State, Hydra.Controller.HostCapacity.State.initial, Hydra.Controller.HostCapacity.State.replace, Hydra.Controller.HostCapacity.State.acknowledge, Hydra.Controller.HostCapacity.Member, Hydra.Controller.HostCapacity.State.verify")
A capacity intent binds a pool history, target and revision. Resetting that history requires a fresh pool key. An independently verified receipt confirms provider acceptance. Membership separately attests one host incarnation for the current intent. A registration adapter must compare that intent at commit. Executor readiness, launch permission and work retirement have their own authorities.
:::

:::theorem "superseded-host-capacity" (parent := "host-capacity-contracts") (uses := "host-capacity-intent") (lean := "Hydra.Controller.HostCapacity.State.Step, Hydra.Controller.HostCapacity.State.history, Hydra.Controller.HostCapacity.State.verify_exact, Hydra.Controller.HostCapacity.State.verify_zero, Hydra.Controller.HostCapacity.State.recheck, Hydra.Controller.HostCapacity.State.verify_outstanding, Hydra.Controller.HostCapacity.State.verify_current, Hydra.Controller.HostCapacity.State.superseded")
Verification requires an acknowledged positive target and returns the exact host observation with its matching intent. Across any finite history the acknowledged snapshot either stays unchanged or advances to a revision that rejects that observation. Updating a target consumes the old intent even when the desired count repeats. Every subsequent state in the retained history refuses old acknowledgments and old membership attestations. A known host can qualify again with fresh authorization for an acknowledged positive intent. The provider supplies the attestation and guards external effects separately.
:::

:::proof "superseded-host-capacity"
Induct on successful replacements and acknowledgments. Each replacement advances the revision. A repeated acknowledgment preserves the acknowledged snapshot. An old authorization cannot match a greater revision.
:::

Two distinct hosts can both pass this comparison for a target of one. The comparison checks each authorization independently. A hard admission limit requires coordinated accounting. Reusing the same pool key and revision after losing the history would also admit an old authorization for the same target.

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

The {bpref "sql-completion-refinement"}[decoded SQL proof] requires faithful transactions and a retained database history. {bpref "database-failover-refinement"}[Failover] requires evidence that the replacement preserves that history. Eventual {bpref "recover-committed-completion"}[recovery] additionally needs connectivity, responses, reply correlation and polling opportunities without hints.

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

## Assignment recovery and terminal decisions

:::theorem "assignment-grant-recovery" (parent := "completion-contracts") (uses := "recoverable-completion-store, unit-reserved-completion-store, dispatch-obligation, persistence-contract, protected-invocation-history") (lean := "Hydra.GrantAuthorization.Recovery.available, Hydra.GrantAuthorization.Recovery.available_iff, Hydra.GrantAuthorization.Recovery.serving_history, Hydra.GrantAuthorization.Recovery.replaced, Hydra.GrantAuthorization.Recovery.Pool, Hydra.GrantAuthorization.Recovery.Command, Hydra.GrantAuthorization.Recovery.Answer, Hydra.GrantAuthorization.Recovery.submit, Hydra.GrantAuthorization.Recovery.step, Hydra.GrantAuthorization.Recovery.run, Hydra.GrantAuthorization.Recovery.receipt_origin, Hydra.GrantAuthorization.Recovery.fresh, Hydra.GrantAuthorization.Recovery.replay_iff, Hydra.GrantAuthorization.Recovery.protected_iff, Hydra.GrantAuthorization.Recovery.caller, Hydra.GrantAuthorization.Recovery.dispatch_iff, Hydra.GrantAuthorization.Recovery.current_iff, Hydra.GrantAuthorization.Recovery.served, Hydra.GrantAuthorization.Recovery.superseded, Hydra.GrantAuthorization.Recovery.unanswered, Hydra.GrantAuthorization.Recovery.same_reply_without_hold, Hydra.GrantAuthorization.Recovery.draining_predecessor")
Fix one authority and authenticate the claimant. At each covered failure, require a protected prefix and an authorized snapshot whose continuation has a compatible explanation by actual invocations. Include unanswered effects. The two orders must respect reply precedence across the cut.

Every protected grant or comparison refusal comes from an invoked operation. Replaying the exact generation, operation, claimant, expectation and descriptor returns that receipt without changing authority, even after replacement. The current assignment can belong to a different operation. For a pending assigned generation, recover the winning operation and full descriptor and identify a matching invocation. A capacity-aware dispatch read returns that work exactly when the same generation and assignment are held at the same cut. The base store has no hold filter. A superseded receipt cannot pass a fresh launch check requiring current authority, even while its old hold remains.

In a unit-slot pool one order accounts for overlapping calls, including grants, releases and dispatch reads. Every explanation places the original comparison at an invocation with a free slot and no prior record. A capacity refusal leaves the operation fresh. An exact retry settles an uncertain preparation once the protected receipt returns. A changed request conflicts. A different claimant gets a mismatch.
:::

:::proof "assignment-grant-recovery" (uses := "protected-replay-criterion, fresh-comparison-same-reply, recurring-grant-replay, grant-receipt-replay, current-dispatch-recovery, invoked-grant-receipt, uninvoked-promotion, prepared-grant-recovery, interrupted-grant-handoff, postgres-dispatch-after-close, postgres-replay-after-close, recovered-dispatch-interval, named-start-grant-interval, recovered-worker-report")
Join the protected and serving orders. Use each invocation’s own position to interpret the answer. For a dispatch, join the winning operation to its recorded assignment and check the hold there. For an exact retry, the receipt persists across the whole suffix. At a fence this protection is necessary too. A successor may serve the protected prefix alone.

An unanswered grant admits two histories. A later submission returns assignment zero in both but only one allocates a new slot. Conversely, releasing a current assignment leaves its receipt and pending stamp intact. The dispatch read then returns no work even if a predecessor still holds a slot.

Adapters must justify authentication, the order of effects, protection across failures and settlement. A {bpref "named-start-grant-interval"}[fresh Start] checks authority at acquisition. A delayed reply to an earlier acquisition may still arrive. Delivery progress needs {bpref "recurring-grant-replay"}[joint retry opportunities].
:::

:::theorem "guarded-runner-citation" (parent := "completion-contracts") (uses := "request-policy-substitution, protected-invocation-history, protected-decision-recovery, evidenced-terminal-history") (lean := "Hydra.Controller.DecisionRecovery.Guarded.Report, Hydra.Controller.DecisionRecovery.Guarded.Occurrence, Hydra.Controller.DecisionRecovery.Guarded.FromRunner, Hydra.Controller.DecisionRecovery.Guarded.Attributed, Hydra.Controller.DecisionRecovery.Guarded.proposed, Hydra.Controller.DecisionRecovery.Guarded.terminal, Hydra.Controller.DecisionRecovery.Guarded.retry, Hydra.Controller.DecisionRecovery.Guarded.evidenced, Hydra.Controller.DecisionRecovery.Guarded.crossed_poll")
Fix an original request and a legal order explaining an ordinary journal from empty. For this generation, attribute every included resolution that returned a first-commit receipt or went unanswered to its classified runner call, indexed by invocation start. Require a dispatch poll from the preceding history, authenticated evidence for that request and dispatch, and a classifier implementing the status projection of a policy restriction for the same principal.

A terminal read then identifies a first commitment in that order, even if the runner received an I/O error. Its operation, claimant, assignment and descriptor match the polled work. The callback evidence supports a decision permitted by the original policy. The evidence comes from the attributed call. The status alone cannot identify a success reference.

Once protected, the winning grant and terminal outcome survive authorized replacements. Dispatch returns no work. Repeating the winning claimant and assignment confirms an agreeing outcome and conflicts on a different one. Other claimant or assignment pairs are stale.

For an evidenced runner, require the classifier to return the full proposal and justify the first serialized commitment and any reply. With the poll and commitment in one grant history, the resulting read preserves the full decision, including its success reference.
:::

:::proof "guarded-runner-citation" (uses := "request-evidence-guard, invoked-grant-receipt")
Invert the actual runner call through polling, work, classification and resolution. Locate the first commitment in the explaining order. The unchanged assignment number from poll to commitment fixes the latest grant, whose recorded descriptor survives. Apply policy restriction to the callback observation and replay the protected winner.

Two stores can independently grant assignment zero to the same claimant at the same generation for different operations and descriptors. One store can accept the other’s success. A corrected reference then conflicts even though the status agrees. Adapters must justify the common history and attribution, including hidden effects. A process that disappears before returning a runner result needs separate evidence. A decision gives no guarantee of physical quiescence or capacity release.
:::

:::theorem "named-hidden-completion" (parent := "completion-contracts") (uses := "worker-report-authority-cut, worker-report-replay, request-policy-substitution") (lean := "Hydra.Controller.NamedRealizationConsumer.CompletionCut.Attempted, Hydra.Controller.NamedRealizationConsumer.CompletionCut.advance_cut, Hydra.Controller.NamedRealizationConsumer.CompletionCut.Dropped, Hydra.Controller.NamedRealizationConsumer.CompletionCut.AtCut, Hydra.Controller.NamedRealizationConsumer.CompletionCut.approved_commit")
A named realization advance reporting an unobserved Complete identifies the actual Bind, optional Start, checked Observe, policy acceptance and attempted Complete for one grant. After a successful route preflight, suppose the caller’s transport adapter decoded and discarded a committed reply from the exact installed Control invocation. The worker used its own matching output to propose success. The scoped command session reaches its typed answer at the listener while advance reports an unobserved outcome.

Fix the linked, approved request with neither input nor start cutoff and the exact pending dispatch at the protected comparison. Given the resolver's interpretation at that comparison, the scoped trace establishes a policy-permitted first commitment. Every legal suffix containing the commitment retains the decision. Repeating the agreeing guarded comparison returns the historical receipt and leaves the state unchanged.
:::

:::proof "named-hidden-completion" (uses := "guarded-runner-citation, recovered-worker-report")
The two cuts in `lean-tests/gateways/NamedCompletionCut.lean` exercise the installed scoped callback and named SQLite authority. A discarded committed reply yields an agreeing replay after the controller reopens the ledger and recovers the grant. Failure before the callback leaves the same proposal able to commit freshly. In both cases the hold stays charged and only one realization starts.

Establishing attribution and legal ordering for deployed overlapping replicas, including failures without successful reply decoding, remains part of the guarded outcome refinement.
:::

:::theorem "guarded-evidenced-history" (parent := "completion-contracts") (uses := "guarded-runner-citation, guarded-resolution-retry, reserved-evidence-store, persistence-contract, completion-without-publication") (lean := "Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.Call, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.Reply, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.Rows, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.execute, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.answer, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.still_held, Hydra.Controller.DecisionRecovery.Guarded.EvidencedHistory.observed, Hydra.Controller.DecisionRecovery.Guarded.evidenced_history")
Start with the evidenced runner’s classified resolution. Authenticate its report, justify the policy restriction and place its dispatch poll in the same grant history. The exact dispatch must still be pending at comparison. Independently identify this guard by invocation start. Even two unanswered proposals with identical arguments need separate attribution.

Supply the protected order and decoded transactions from that comparison onward. Include effective unanswered calls. Track reads, guarded resolutions and settlements for this generation with the other projected grant and status rows unchanged. Supply the initial holds and justify each physical settlement separately.

For either SQLite or PostgreSQL comparison order, the first call commits the policy-admitted decision even if its reply is lost. At each later observed call, a read returns that decision. A different claimant or assignment is stale. An authorized retry confirms exactly the original decision and conflicts even on a changed success reference alone. A hold remains precisely when present initially and no included settlement removed that assignment.
:::

:::proof "guarded-evidenced-history"
Use the pending dispatch to identify the first guarded write. Carry the full classified decision through both decoded comparisons. At each reply use the preceding settlements in the supplied order. The provider still has to establish the row interpretation, attribution, serialization and protection across failures.

The separate native worker fixture in `lean-tests/gateways/NativePublication.lean` tests both providers. Abstention leaves the request pending and charged. After success, it discards a reply, recovers publication and collects the receiving closure. Settlement leaves exact completion replay and historical publication acknowledgment intact. Changed evidence conflicts and an incorrect claimant or stamp is stale. A fresh observation withholds the collected artifacts.
:::

:::theorem "guarded-outcome-refinement" (parent := "completion-contracts") (uses := "guarded-completion-store, request-policy-refinement, persistence-contract") (tags := "open-obligation")
*Open obligation.* Authenticate worker reports for the generation and assignment. Admit only decisions allowed by outcome policy. Authority validation and commitment must form one legal transition. Order overlapping replacements and resolutions to preserve sequential meaning, observed receipts and decisions across covered failures.
:::

:::proof "guarded-outcome-refinement" (uses := "guarded-evidenced-history, ordinary-hidden-replacement, named-hidden-completion, placement-resolution, guarded-runner-citation, guarded-completion-preserves-decisions, worker-report-replay, worker-report-authority-cut, recovered-worker-report")
*Proof plan.* Map committed assignments and receipts to the guarded model. For {bpref "worker-report-replay"}[ordinary proposals] returning guard receipts, justify the dispatch, decision policy and order of installed guard calls in one history. Include hidden commits after I/O errors in the concurrent recovery argument.
:::

:::theorem "placement-resolution" (parent := "completion-contracts") (uses := "selected-placement-set, grant-receipt-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.Input.initial, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.resolve_initial, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.resolve_evidenced, Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery.replaced")
For the {bpref "selected-placement-set"}[checked alternatives] at one generation, suppose the pending dispatch at resolution is the first assignment of one index. Only that index can commit at assignment zero. With evidence, its proposal records the exact decision. Every other index receives a stale reply and leaves the state unchanged.

Suppose the ledger also retains the winning operation’s exact original grant. A fresh operation expecting assignment zero can instead take assignment one before resolution. Even if it reuses the claimant and descriptor, every legal continuation replays the old grant while rejecting resolution under assignment zero.
:::

:::proof "placement-resolution"
The pending dispatch identifies the winning claimant and assignment. Distinct claimants separate the indices. The guard checks the claimant and assignment at the key. The original grant record separately fixes the expected assignment omitted from dispatch. After replacement, apply grant replay and persistence of stale assignments.

`PlacementSetResolution.lean` exercises the named capacity stores on SQLite and PostgreSQL. It selects opposite alternatives on distinct keys, reopens each store and checks both orders of replacement and commitment. An old assignment cannot copy even an identical terminal answer. The fixture uses status decisions. Authenticating claimants, restricting allowed outcomes and relating the comparison to the protected SQL history remain obligations of the adapter.
:::

:::theorem "ordinary-hidden-replacement" (parent := "completion-contracts") (uses := "guarded-runner-citation, grant-receipt-replay") (lean := "Hydra.Controller.DecisionRecovery.Guarded.interruptAfterCommit, Hydra.Controller.DecisionRecovery.Guarded.interrupted_replacement")
The ordinary runner polls work, receives evidence and classifies it. Suppose the exact dispatch is still pending at resolution. A fresh replacement expects that assignment. Interpret the installed resolution and the peer’s grant as consecutive transitions in that order.

The replacement would win immediately before resolution. Immediately afterward it receives a recorded refusal. The interruption adapter discards the committed reply at that point. The runner reports the classified proposal with an I/O error. Every legal continuation reads the same terminal outcome. Both the agreeing proposal and the refused replacement replay without changing state.
:::

:::proof "ordinary-hidden-replacement"
In `lean-tests/control/RecoverableResolution.lean`, SQLite and PostgreSQL each run both orders. A replacement during classification makes the older proposal stale and leaves the new dispatch pending. With the committed reply discarded, check the terminal read after reopening. Change the replacement descriptor before exact replay. A missing refusal could otherwise be recorded afresh.

A refusal alone cannot date the comparison. An operation refused before the first assignment could replay that refusal while the dispatch is still pending. The order, shared history and interpretation of the calls remain adapter premises.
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

:::theorem "notification-inventory-reconciliation" (parent := "delivery-contracts") (uses := "notification-contract, recoverable-dispatch") (lean := "Hydra.Semantics.TwoStageLedger.Keyed.State.mem_pending_iff, Hydra.Semantics.TwoStageLedger.Keyed.State.journal_acknowledge, Hydra.Semantics.TwoStageLedger.Keyed.State.acknowledge_replay, Hydra.Controller.Notifications.prioritize_perm, Hydra.Controller.Notifications.historical_hints_insufficient")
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

Replacement must preserve each subscriber’s pending inventory and the first exact acknowledgement. A lost reply leaves the caller uncertain about commitment. Distinguish a failed sweep from an empty inventory and report individual attempt failures by key. The {bpref "notification-backend-refinement"}[checked gateway refinement] relates retries to durable inbox admission and states when continued service settles a pending occurrence.

## Replacing a backend under a fixed client

:::theorem "backend-refinement" (parent := "backend-correctness") (uses := "service-refinement, service-cuts, finite-backend-substitution, completion-context-substitution, routed-completion-substitution") (lean := "Hydra.BackendSubstitution.Refinement.execute, Hydra.BackendSubstitution.Refinement.execute_iff, Hydra.BackendSubstitution.Refinement.Match, Hydra.BackendSubstitution.Refinement.Match.simulation, Hydra.BackendSubstitution.Refinement.admitted, Hydra.BackendSubstitution.Refinement.Match.joint, Hydra.BackendSubstitution.Refinement.Match.service, Hydra.BackendSubstitution.Refinement.Match.omega, Hydra.BackendSubstitution.Refinement.writes_execute, Hydra.BackendSubstitution.Refinement.writes_match, Hydra.BackendSubstitution.Refinement.same_state, Hydra.BackendSubstitution.Refinement.hidden_commit")
For deterministic operations, fix interpretations of arguments, replies and state. Executing any list of interpreted arguments from every interpreted starting state gives exactly the interpreted replies in order and the interpreted final state iff this holds for each operation at every state. Singleton lists show necessity.

For concurrent or failure-dependent operations, fix the actual input and relate the initial states for that input. Use a joint label for each visible event, retaining caller, invocation, arguments and exact results wherever promised. Include errors, refusals and missing replies in the label whenever callers distinguish them. Restrict implementation transitions to the faults under consideration.

For this forward simulation, supply a matching contract successor for each covered transition from related states, preserving its label and the relation. Even a private step needs a permitted private transition. A hidden commit enabling a previously impossible read cannot be simulated by a private self-loop alone.

One permitted contract run then explains the entire finite trace at the same input and all cuts of its joint projection. The local successor choices also construct one infinite contract run for every infinite implementation run. The contract here admits all paths of its transition system. Additional constraints on histories require justifying those paths against the policy.

For completion, interpreting newest-first writes by their latest values preserves serial execution. With reply loss the actual successor still determines the matching history. Resolving an unknown generation can return a refusal, lose its reply or give way to a private step. All three can leave identical state. The {bpref "routed-completion-substitution"}[later read] distinguishes a lost successful resolution from mandatory rollback.
:::

:::theorem "backend-response" (parent := "backend-correctness") (uses := "backend-refinement, finite-prefixes-without-stream, trace-equivalence-allows-deadlock") (lean := "Hydra.BackendSubstitution.Refinement.Response, Hydra.BackendSubstitution.Refinement.Match.terminal, Hydra.BackendSubstitution.Refinement.Match.maximal, Hydra.BackendSubstitution.Refinement.Match.recurring, Hydra.BackendSubstitution.Refinement.countdown, Hydra.BackendSubstitution.Refinement.countdown_response, Hydra.BackendSubstitution.Refinement.countdown_idle, Hydra.BackendSubstitution.Refinement.retries_without_service")
For this sufficient response criterion, start with one pending obligation and identify its answering labels. While pending, require an enabled implementation step. Every step without an answer keeps the obligation pending and cannot increase a natural-number rank on the matching contract state. At a service opportunity for this obligation such a step must strictly decrease the rank.

Every finite run ending in implementation deadlock must have delivered the answer. To infer that its contract witness also ends in a terminal state, require terminal implementation states to relate only to terminal contract states. On infinite implementation runs require recurring service opportunities if the answer never comes. Then an answer occurs, with no bound on intervening steps.

For example, a scheduled turn spends one unit of preparation or answers when none remains. Recurring turns suffice. Private idling can continue forever even at zero remaining work. A stopped implementation can match all its steps while the contract still enables an answer. Even visible retries of a pending resolution can lose every reply before execution while success stays enabled.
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

:::theorem "routed-completion-substitution" (parent := "backend-correctness") (uses := "finite-backend-substitution, completion-context-substitution") (lean := "Hydra.BackendSubstitution.CompletionContext.routed, Hydra.BackendSubstitution.CompletionContext.routed_correct, Hydra.BackendSubstitution.CompletionContext.attempts, Hydra.BackendSubstitution.CompletionContext.attempts_refine, Hydra.BackendSubstitution.CompletionContext.routed_writes_substitution, Hydra.BackendSubstitution.CompletionContext.lost_resolution_read")
Fix one owner per request generation and separate state for each shard. Each shard must implement reservations, resolutions and reads on its own part of the scope. Routing every operation to the owner then implements one serial history. Other shards may retain stale copies.

An attempt exposes its call and either its exact answer or a missing reply. Failure before execution leaves state unchanged. Loss after execution retains the effect. Private steps must preserve all scoped observations. From agreeing snapshots, a correct adapter admits only finite attempt traces of another correct adapter whose policy covers the same losses.

With both losses allowed, newest-first write lists at the owners and one direct history give identical finite traces for every fixed client and public projection. The client synchronizes on each full attempt before projection. Starting from a pending generation, losing a resolution reply and then reading the proposed terminal outcome distinguishes this policy from mandatory rollback on loss.

This model serializes whole attempts. Ownership changes, overlapping calls in the routed implementation, deployed storage faults and progress require separate evidence.
:::

:::theorem "basic-restart-substitution" (parent := "backend-correctness") (uses := "routed-completion-substitution, basic-sql-callbacks, sql-completion-refinement") (lean := "Hydra.BackendSubstitution.CompletionContext.interrupt, Hydra.BackendSubstitution.CompletionContext.retryAfterRestart, Hydra.BackendSubstitution.CompletionContext.Restart, Hydra.BackendSubstitution.CompletionContext.Restart.observed, Hydra.BackendSubstitution.CompletionContext.Restart.paired")
Start with the same pending generation and proposals on SQLite and PostgreSQL. Each provider independently retains its authoritative history through reopen. Interpret consecutive calls at that generation with no competing effects. The caller sees the same I/O error whether interrupted before sending a proposal or after its first commit.

Read before retrying. A hidden commit gives a terminal read and an agreeing replay. An unsent proposal leaves a pending read and a fresh commit. A different proposal conflicts in both cases and the last read returns the original decision. The four answers agree across providers exactly when both interruptions fall on the same side of commitment.
:::

:::proof "basic-restart-substitution"
Reduce each engine’s transaction order to the sequential step. Only the terminal first read requires allowing an unanswered effect in the resolution and read prefix.

The two opens for each provider in `lean-tests/control/RecoverableResolution.lean` connect the {bpref "basic-sql-callbacks"}[installed queries] to the retry law given faithful transaction answers. The fixture reopens SQLite and restarts the same PostgreSQL writer. A third generation shows why the ordering premise matters. After an unsent proposal a peer commits the identical decision. The cold observations then match the hidden commit even though a different call won.
:::

:::theorem "peer-restart-substitution" (parent := "backend-correctness") (uses := "basic-restart-substitution, basic-sql-callbacks") (lean := "Hydra.BackendSubstitution.CompletionContext.Reopened, Hydra.BackendSubstitution.CompletionContext.PeerRestart, Hydra.BackendSubstitution.CompletionContext.PeerRestart.retained, Hydra.BackendSubstitution.CompletionContext.PeerRestart.answers, Hydra.BackendSubstitution.CompletionContext.PeerRestart.observed, Hydra.BackendSubstitution.CompletionContext.PeerRestart.paired")
Start the same generation pending in two independent histories, one on SQLite and one on PostgreSQL. Fix the same original and retry proposals for both callers. In each history, interrupt the caller before sending its proposal or after committing it. Allow a peer to resolve that generation once before the caller reopens the store. The original, peer and reopened handles must refer to the same retained authority within each provider. Assume faithful transaction replies and no other writes to the generation during these calls.

Both callers receive the same interruption error. Their {bpref "basic-restart-substitution"}[four answers after reopen] agree exactly when they return to the same pending or terminal observation. A committed original survives the peer comparison. Otherwise a peer commits its own decision, or the generation stays pending if no peer intervenes. The peer’s receipt can reveal a different committing call even when the recovering callers agree.
:::

:::proof "peer-restart-substitution"
Reduce each transaction to the serial comparison and use the first read to distinguish retained decisions. The next two comparisons and final read depend only on that decision and the caller’s proposals.

`RecoverableResolution.lean` checks the query decoders for three opens per provider. The fixture reopens the same SQLite file and restarts the original PostgreSQL writer. An identical peer proposal commits on one side and replays on the other, leaving the same four answers. When one peer commits failure and another commits cancellation, both retries of success conflict. Only the failure history accepts the changed proposal of failure as a replay. The fixture keeps a generation without a peer as a control. Replacement of the writer and overlapping comparisons need separate evidence.
:::

:::theorem "routed-dispatch-retry" (parent := "backend-correctness") (uses := "postgres-dispatch-after-close, guarded-resolution-retry, authority-handoff-history") (lean := "Hydra.Agent.RecoveryPostgres.resolutionTransaction, Hydra.Agent.RecoveryPostgres.dispatch_retry_after_close, Hydra.Agent.RecoveryPostgres.crossed_dispatch_retry")
A guarded resolution of a pending generation enters the protected prefix before the writer closes. The first reply may be lost. Two clients open the same routed PostgreSQL launch pool. One asks for dispatch and the other retries resolution. Their transactions may be admitted in either order, with further commands or handoffs between them.

Each route must serve its own admitted cut of that history. Assume the dispatch query reports absence for a nonpending row and the resolution query reports the comparison of the locked row and winning grant. Both installed callbacks then agree with the protected decision. Dispatch returns nothing. An exact retry reports prior commitment, a changed decision conflicts and a different claimant or assignment is stale. The winning grant still replays in the recovered history. No slot release follows from these replies.

A dispatch taken before the commit can still show the winner while a later retry reports prior commitment. The protected prefix must cover the write at both cuts. Delivery order alone cannot establish this.
:::

:::proof "routed-dispatch-retry"
Order the two admitted snapshots by prefix. Both extend the deciding command. Apply the guarded retry law to each extension, then reduce the installed callbacks to the selected transactions and decoders.

In `lean-tests/gateways/PostgresGate.lean` the old writer commits after the base backup and the fixture discards its reply. After promotion, one client starts a retry task and another asks for dispatch. The fixture checks both answers, changed proposals, grant replay at full capacity and the retained hold. The live old writer must reject both calls even when its local rows would give the same answers.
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

:::theorem "notification-interleaving" (parent := "backend-correctness") (uses := "backend-refinement, notification-backend-refinement") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Operation, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Call, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Answer, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.write, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Route, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Returned, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Trace, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Trace.refines, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.Swap, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.observe, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.substitute, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.isolated, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.split_winners, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.exclusive, Hydra.Web.Jobsets.BuildNotifications.Subscription.Interleaving.missing_admission")
Compare two finite orders of returned inbox deposits and sender acknowledgements for one publisher and subscriber. Each caller uses a pair of SQLite or PostgreSQL clients. Supply the linearization order, continuing scoped journals, canonical codecs, SQL evidence, verification reads and unchanged other table at each write. Account for every write in this interval. This comparison excludes lost replies, outstanding calls and other mutations.

Starting with the same typed journals, replay explains every tagged answer and both final journals. Swap adjacent writes by different callers when they affect different journals or different occurrence keys. Any finite sequence of these swaps preserves the final journals and each caller’s ordered requests and replies. The projection uses linearization order. It gives return order for a caller that issues one call at a time.

Both orders must independently satisfy the protocol. Moving a sender acknowledgement before the only admission can preserve the storage effects while making the intermediate cut unreachable. On a shared inbox key, two isolated workers could each predict a fresh deposit. Only one can win it in a common history.

The {ref "check-notification-providers"}[journal fixture] pauses the first worker after its deposit. The second worker replays that deposit and wins the acknowledgement. The first resumes and observes acknowledgement replay. All four provider pairs must preserve those replies and the exact retained receipt. Establishing the actual order and protected histories remains a deployment obligation.
:::

:::theorem "notification-cold-retry" (parent := "backend-correctness") (uses := "notification-interleaving, notification-backend-refinement") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Hidden, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Stop, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.post, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Failure, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.distinguish, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.unique, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Contact, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Reply, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.clients, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.Confirmed, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.contact, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.cold, Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.peer_fill")
Start with a pending notification and a vacant inbox slot. The same row error can follow a failed deposit with no effect, a committed deposit with a lost reply or a returned deposit whose confirmation read failed. Supply the protected tables immediately afterwards and an independent inbox lookup before any other write. That lookup distinguishes no effect from either commit. An error alone leaves the choice open.

Reopen both journals and follow authorized writes to the retry position. Require a pending sender recheck and a vacant or exactly matching inbox slot. With faithful SQL calls and no concurrent changes during the recheck, deposit, confirmation and submission, the worker records a fresh sender receipt. The deposit is fresh exactly for a vacancy at retry. Either earlier commit forces replay. Any consumer receipt already present for that binding at restart survives.

A peer can fill the vacancy after a failed deposit. Both complete journals can then agree with the hidden commit case, so even an exact later replay cannot attribute the first deposit. The deployment must supply the ordered cuts, scoped continuity and codec assumptions of the {bpref "notification-backend-refinement"}[SQL refinement].

The {ref "check-notification-providers"}[journal fixture] checks cold retry by injecting errors around store callbacks, including masking a successful deposit. The SQL loss premise requires a failed runner reply and a separately established commit. All four SQLite and PostgreSQL pairs check the immediate reads, reject a redirected inbox after restart and retry against the original scopes.
:::

:::theorem "notification-peer-settlement" (parent := "backend-correctness") (uses := "notification-interleaving, notification-cold-retry") (lean := "Hydra.Web.Jobsets.BuildNotifications.Subscription.Retry.peer_settled")
Start with one pending occurrence and a vacant inbox slot. The first worker eventually reports an error. Read the inbox independently after the possible effect and before the next write. From this same observation a peer checks the pending sender, deposits the original occurrence, confirms it and submits the exact receipt. Order the journal effects even if the peer returns before the first worker receives the error.

An earlier admission forces the peer's deposit to replay. With no earlier effect the peer makes the first deposit. The peer records a fresh sender receipt in both cases. For the same starting state and occurrence, the complete typed journals after this pair of writes agree. Neither these journals nor a later replay can identify which worker admitted the occurrence. The independent read and the peer's deposit status can distinguish the cases under the stated order.

Allow authorized writes and an independent consumer receipt before reopening the protected histories. A complete replacement sweep omits the settled key. A separate delivery through the original route at that snapshot returns the exact occurrence, reports replay at the inbox and leaves the encoded inbox unchanged, including the consumer receipt. This requires faithful SQL calls, canonical encodings and the supplied history continuity. The {ref "check-notification-providers"}[paused SQLite command] checks this order with both sender providers.
:::

:::theorem "backend-substitution" (parent := "backend-correctness") (uses := "backend-refinement, backend-response, two-port-substitution, backend-contract, observation-key-soundness, completion-context-substitution, routed-completion-substitution, basic-restart-substitution, peer-restart-substitution, routed-dispatch-retry, scoped-completion-substitution, release-then-grant, scoped-grant-histories, notification-interleaving, notification-cold-retry, notification-peer-settlement, publication-read-substitution, destination-substitution") (tags := "open-obligation")
*Open obligation.* Establish trace refinement for deployed adapters and their asynchronous composition under covered faults. The {bpref "routed-dispatch-retry"}[two routed calls] assume admitted snapshots and faithful SQL fields. Establish these premises across actual writer changes and cover errors, outstanding calls and evidence receipts. A {bpref "destination-substitution"}[comparison of output replies] leaves later access open. Fixed snapshots exclude subsequent writes. Justify each operation’s histories and fault coverage. Prove promised progress on admissible maximal executions under the same environmental assumptions.
:::
