import HydraDirectoryApi.ExecutorDirectory
import HydraJobsetApi.Service
import HydraElasticityLaws.HostCapacity
import HydraWorker.NamedAuthority
import HydraAuthority.Discovery
import HydraCompletionApi.Evidence
import HydraCompletionApi.LaunchRecovery
import HydraCompletionApi.ManagedRetention
import HydraCompletionApi.Reserved
import HydraCompletionApi.ReservedEvidence
import HydraCompletionApi.Store
import HydraAdmission.GrantProposalJournal
import HydraRegistryApi.JobsetRunRegistry
import HydraNotifications.Notifications
import HydraNotificationsLaws.Notifications
import HydraSemantics.TwoStageLedger
import HydraNotificationsLaws.Notifications.Subscribers
import HydraRegistryRealizationApi.RealizationRegistration
import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import HydraSystemLaws.Queue.ReportMaterializationRuntime
import HydraSystemLaws.Worker.GuardedOutcome
import HydraSystemLaws.Execution.BackendSubstitution
import HydraRegistryLaws.Protocol.ReportMaterialization
import HydraRegistryLaws.StandingEvaluation
import HydraWorker.WorkerDispatch
import HydraSemantics.BackendContract
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import HydraCompletionLaws.Execution.CompletionContext
import HydraAuthorityLaws.Execution.GrantAuthorization
import HydraAuthorityLaws.Execution.ConcurrentGrants
import HydraAuthority.InvocationNamespace
import HydraAuthorityLaws.ExecutionAdmission
import HydraEvaluationLaws.Execution.JobPublication.Reads
import HydraCompletionLaws.Execution.Persistence
import HydraEvaluationApi.Backend
import HydraEvaluationApi.Journal
import HydraPlacement.Snapshot
import HydraStoreApi.Capabilities
import HydraStoreLaws.Capabilities
import HydraMetering.PhaseSampler
import VersoBlueprint
import VersoManual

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

Run details and step summaries (`Hydra.Jobset.RunDetail.activity_iff`, `Hydra.Jobset.Run.summary_build_iff`) attribute each activity to a matching project, jobset, nonblank epoch, run number and selected segmented job and output; an empty trace records zero observed starts, and each local list or steps request captures one snapshot that a newer run can supersede between calls.

:::definition "evaluator-report-interface" (parent := "evaluation-contracts") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Backend")
*Operation.* `interpret` gives each event a segmented job name and a job or diagnostic. For one invocation, `run` delivers events to a callback and returns the outcome.

*Adapter obligations.* Deliver events serially and finish all callbacks before returning or raising an I/O error. If a callback throws, stop delivery and report the exception in the outcome or propagate it as an I/O error. Preserve meaning and invocation attribution when normalizing reordered events. The workflow supplies source identity and separate coverage evidence.

The {bpref "durable-jobset-evaluator-adapter"}[Iets and `nix-eval-jobs` adapters] share the `nix-report-api` schema (`Hydra.Evaluator.Iets.Report`), where each Nix record gives a segmented name and a job (with optional unknown output paths) or a diagnostic (with message and fatality), while other backends supply their own event type to `interpret`.
:::

{bpref "durable-jobset-evaluator-adapter"}[Staging] binds the resolved root path, NAR hash and size in the profile. Each route must supply that artifact, justify its references and preserve its closure through use. An input binding alone proves neither transfer nor use.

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

:::theorem "journal-invocation-namespace" (parent := "evaluation-contracts") (uses := "scoped-jobset-registration") (lean := "Hydra.Evaluation.InvocationNamespace.key_injective_iff, Hydra.Evaluation.InvocationNamespace.disjointIntervals_strictMono")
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

The policy defines selection and acceptable evidence, which may include retained data sufficient to reconstruct a registration. Coverage of distinct intents can suffice for registration; folding consecutive segments preserves the accepted prefix (`acceptReports_append`), while a contradictory report at a later ordinal still blocks the guarded checkpoint even when an earlier ordinal already earned a registration receipt. The {bpref "ordered-registration-pass"}[ordered consumer] additionally tracks each occurrence.
:::

### Processing each occurrence in order

:::definition "ordered-registration-pass" (parent := "report-materialization-refinement") (uses := "report-materialization-contract, realization-registration-replay") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Calls, Hydra.Controller.ReportMaterialization.Recovery.Exit, Hydra.Controller.ReportMaterialization.Recovery.Pass, Hydra.Controller.ReportMaterialization.Recovery.Pass.confirmed, Hydra.Controller.ReportMaterialization.Recovery.Pass.committed, Hydra.Controller.ReportMaterialization.Recovery.Run, Hydra.Controller.ReportMaterialization.Recovery.advance")
For a fixed framed page and ordered selections with stable evidence, wait for each receipt and callback before the next selection. A nonempty pass also waits for the final page callback.

Track commits, observed receipts and completed callbacks separately. Commit may precede reply loss. A callback may act before failing. A failed pass yields no checkpoint.
:::

:::theorem "ordered-registration-correspondence" (parent := "report-materialization-refinement") (uses := "ordered-registration-pass, ordered-report-checkpoint") (lean := "Hydra.Controller.ReportMaterialization.Recovery.Pass.checkpoint_mem, Hydra.Controller.ReportMaterialization.Recovery.Pass.ordered_returns, Hydra.Controller.ReportMaterialization.Recovery.advance_iff_ordered, Hydra.Controller.ReportMaterialization.Recovery.ordered_replay")
For fixed registry history and selected occurrences, advancement corresponds exactly to a successful ordered session with the recorded keys and report guard. Returned callbacks form a prefix of confirmed receipts, themselves a prefix of commits; interruption, source mismatch, duplicate reply loss or report rejection preserves the previous checkpoint, while replaying the committed prefix recovers its keys without allocation even at capacity.

A final registry justifying the session permits a fresh replay. Earlier writes and callback effects remain undetermined.
:::

### Recovering after an interrupted page

In the runtime loop (`RegistrationPages.lean`), throwing callbacks and refused or unanswered registrations stop the page before advancement while preserving confirmed earlier receipts; single-row open range visits, receipt-array coverage guards and multi-row checkpoint replay link each registered child back to the authenticated producer stream and SQLite ledger.

:::theorem "report-materialization-runtime" (parent := "report-materialization-refinement") (uses := "sqlite-report-admission, postgres-first-report-admission, managed-warm-selection-recovery, ordered-registration-correspondence, ordered-runtime-retry, open-report-pass, named-report-visit") (lean := "Hydra.SystemLaws.Queue.ReportMaterializationRuntime.open_run_selected_and_frontier, Hydra.SystemLaws.Queue.ReportMaterializationRuntime.history_drained_replays_all, Hydra.SystemLaws.Queue.ReportMaterializationRuntime.pass_readback_common_continuation, Hydra.SystemLaws.Queue.ReportMaterializationRuntime.ready_acknowledged_advances")
Under the stated SQLite, PostgreSQL, managed-visit, and producer-authentication premises, open report materialization runs preserve selected children and the frontier (`open_run_selected_and_frontier`), drained histories replay every accepted row (`history_drained_replays_all`), pass readbacks share a common registry continuation (`pass_readback_common_continuation`), and ready acknowledged pages advance the checkpoint (`ready_acknowledged_advances`).

* A successful visit supplies {bpref "ordered-runtime-retry"}[ordered registration and checkpoint evidence]. When the first answer supplies the requested output, it can create a realization receipt {bpref "sqlite-report-admission"}[before sealing]. A {bpref "sqlite-report-admission"}[refusal] preserves confirmed earlier receipts and leaves the visit without a new checkpoint.
* An unanswered registration may have committed. A {bpref "sqlite-report-admission"}[retained exact binding] fixes its key on replay. A {bpref "sqlite-report-admission"}[matching retained range] can recover the same page after a competing writer advances farther. {bpref "sqlite-report-admission"}[Receipt agreement] requires a common registry continuation. On one {bpref "sqlite-report-admission"}[retained history], a matching range fixes the interrupted request’s key even if the interrupted client never received a reply. Either writer can supply the range.
* The named scheduler uses a no-op receipt callback. For consumers with side effects, the runtime callback trace locates a failure after the registry reply. Delivery and deduplication of those effects require independent evidence.
:::

# Realization
%%%
tag := "realization-interface"
%%%

Success supplies one admissible bundle for the derivation, output names and acceptance context. A {bpref "dynamic-output-lookup"}[lookup] yielding another derivation {bpref "compose-output-lookups"}[continues] in the same interpretation. Independent choices can yield an {bpref "mixed-output-counterexample"}[impossible pair].

:::table +header
* * Report entry
  * {bpref "ordered-runtime-retry"}[Selection] and result check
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

A {bpref "nix-retention-registry"}[provisional root] can bridge that interval if the store honors both sets of roots and the deployment preserves the links. An interrupted handover can leave the root indefinitely. Progress requires resumption and responsive store and registry operations.

After reply loss, {bpref "receipt-handoff-retry"}[retry installation] against the retained binding to recover its reference. With a known reference, observe without reinstalling. Check freshness separately. An old tag can match the same reference.

A {bpref "retained-selection-transfer"}[receiving receipt] can establish agreement on the reachable closure given an authenticated selection and linked store observations. Establish {bpref "retained-selection-transfer"}[transfer conditions] at each promised observation. Before releasing worker protection, justify continued protection at the receiver.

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

:::theorem "joint-artifact-capabilities" (parent := "artifact-capabilities") (uses := "artifact-capability-interfaces") (lean := "Hydra.Store.Capabilities.Request.select_eq_some_iff, Hydra.Store.Capabilities.RealizationView.resolveChain_of_classified, Hydra.Store.Capabilities.CertifiedView.usable, Hydra.Store.Capabilities.selected_and_usable")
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

*Progress.* The {bpref "scheduler-progress"}[scheduler progress law] depends on eligibility, availability, retry and fairness assumptions for each covered work class.

## Executor membership
%%%
tag := "executor-directory-interface"
%%%

:::group "executor-directory-contracts"
Executor membership
:::

:::theorem "executor-directory" (parent := "executor-directory-contracts") (lean := "Hydra.Controller.ExecutorDirectory.Snapshot.apply_some_iff, Hydra.Controller.ExecutorDirectory.Snapshot.apply_stale, Hydra.Controller.ExecutorDirectory.Snapshot.revision_apply, Hydra.Controller.ExecutorDirectory.Snapshot.lookup_apply")
A caller can register a node as an evaluator, a builder or both. The directory keeps a route and an asserted worker lifetime per role. Evaluation also names the journal authority. Within one reservation history and activation, a matching revision permits registration. Draining or withdrawing requires an existing entry. A successful change advances that role’s revision and preserves other roles. Withdrawal retains the advanced revision, so an old comparison fails even after the same address returns. Across accepted changes in one history, each role either keeps its revision and entire entry or advances its revision, so fixed resolution and approval at the same revision preserve that role’s routing decision.

Routes inform eligibility. Capacity and launch permission have separate authorities. Shared writers must preserve revisions and agree on changes for each role. Authentication and fresh worker identities remain provider obligations.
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
A capacity intent binds a pool history, target and revision. Resetting that history requires a fresh pool key. An independently verified receipt confirms provider acceptance. Membership separately attests one host incarnation for the current intent; verification requires an acknowledged positive target and returns the exact host observation, while updating a target advances the revision and rejects every earlier acknowledgment and membership attestation. A registration adapter must compare that intent at commit. Executor readiness, launch permission and work retirement have their own authorities.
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

Registration may precede reservation. Recheck demand and eligibility. {bpref "recoverable-completion-store"}[Discovery] enumerates current grants. {bpref "recoverable-completion-store"}[Dispatch] retrieves authority and work for a generation. Backends must justify identity, unique allocation, atomicity and recovery.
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

:::definition "recoverable-completion-store" (parent := "completion-contracts") (uses := "grant-receipt, current-dispatch-keys") (lean := "Hydra.Completion.RecoverableStore, Hydra.Completion.DispatchDiscovery")
*Grant and replay.* Within a logical generation, bind an operation identity to the claimant, expected assignment and work descriptor. The calling protocol must authenticate claimants and establish grant authority.

*Dispatch and discovery.* Query the current pending grant or enumerate each eligible key in scope once at one committed state (`DispatchDiscovery`). Check claimant and assignment at resolution. The {bpref "grant-receipt-replay"}[grant laws] separate receipt recovery from current eligibility.
:::

A {bpref "recoverable-generation-runner"}[runner] retrieves a {tech}[dispatch], requests publication evidence and attempts success only on acceptance. The deployment must authenticate the worker, validate evidence and account for concurrent or repeated effects.

## Charging and releasing capacity

:::definition "unit-reserved-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, atomic-reservation-and-grant, grant-receipt") (lean := "Hydra.Completion.ReservedStore")
*Grant.* Reserve the generation to establish demand. Check held count against capacity and compare the expected assignment. A fresh grant atomically installs one hold, dispatch authority and the receipt.

*Replay.* Capacity refusal leaves the operation fresh. Comparison records a receipt even on refusal. Recover a matching receipt before checking capacity, preserving holds and dispatch.

*Reads.*

* Dispatch requires a pending generation with a current hold. Discovery lists these keys once each at one committed state. {bpref "recoverable-completion-store"}[Base discovery] can include settled assignments.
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

:::definition "grant-proposal-journal-interface" (parent := "completion-contracts") (uses := "atomic-reservation-and-grant") (lean := "Hydra.Controller.GrantProposalJournal.Journal")
*Prepare.* Before submission bind the generation and operation to the exact claimant, expectation and descriptor in the caller’s journal scope. Repeat or look up the call to recover the preparation and any receipt. Inventory lists all preparations awaiting receipts in one committed view.

*Settle.* Authenticate the logical authority across endpoint replacement. Match its recorded comparison to the exact preparation, including refused comparisons. Capacity refusal, conflict and claimant mismatch leave the journal unchanged.

*Retry.* Confirm identical settlements. Conflicting calls or receipts preserve the original. After uncertain preparation or settlement retry exactly. Query current dispatch separately.
:::

The {bpref "sql-completion-adapters"}[SQLite] and {bpref "sql-completion-adapters"}[PostgreSQL] adapters persist caller proposals separately from the grant authority.

## Keeping the winning evidence

:::definition "evidenced-completion-store" (parent := "completion-contracts") (uses := "recoverable-completion-store, evidenced-terminal-history") (lean := "Hydra.Completion.EvidenceStore, Hydra.Completion.EvidenceStore.readStatus, Hydra.Completion.ReservedEvidenceStore, Hydra.Completion.ReservedEvidenceStore.readStatus")
*Commit.* Preserve reservation, grant replay and dispatch. Guard the full decision and commit success with its immutable evidence reference atomically. Authenticate the claimant and validate the cited observation under the caller’s policy. A combined `ReservedEvidenceStore` admits against a shared pool and keeps holds charged until exact physical settlement.
*Read and retry.* Recover the decision and reference together or project status alone. After an uncertain write, an exact retry under the recorded authority confirms the decision. Changing the reference conflicts even at identical status.

{bpref "shared-evidenced-realization-lease"}[SQLite] persists the reference. Preserve access to the cited record through recovery. Later availability, retention and mutable name authority need separate evidence.
:::

:::definition "managed-publication-retention" (parent := "completion-contracts") (uses := "evidenced-completion-store, store-retention-release") (lean := "Hydra.Completion.ManagedRetention.Authority, Hydra.Completion.ManagedRetention.Releaser, Hydra.Completion.ManagedRetention.reclaim")
*Acquire.* Fresh success requires confirmed retention of an open reference for the winner. Preserve that reference in history. Admit distinct durable holds per use while open, including published views. Replay an admitted hold after closure. End it only on positive evidence of cessation. Refuse delayed reacquisition of an ended identity.

*Retire.* Keep admission open while the grant can still commit fresh success. Otherwise close permanently to new holds. After all uses end, identify the exact dispatch for physical release. Retry uncertain operations with the same reference and identity. Preserve release decisions against delayed preparation.

A {bpref "named-sender-delivery"}[release acknowledgement] removes one reason for protection. {bpref "retention-release-authority-refinement"}[Collection] must account for every live root, including other consumers’ roots.
:::

## Accounting for calls in a recovered history

:::theorem "invocation-history" (parent := "completion-contracts") (uses := "concurrent-grant-history, protected-authority-promotion-history") (lean := "Hydra.InvocationHistory.Explains.bounds, Hydra.InvocationHistory.Explains.admits, Hydra.InvocationHistory.unanswered_of_surplus, Hydra.InvocationHistory.Explains.append")
Given an initial state and sequential command semantics, an explaining order respects response precedence, reproduces every observed reply and projects to the exact logical journal. Replay yields a final state admitted by that history. Counting retries separately, answered calls ≤ journal entries ≤ submitted calls for every command class.

Across a protected prefix, suffix explanations concatenate when start positions are disjoint and no suffix reply precedes a prefix start; in an explained completion journal from empty, every receipt witnesses a grant invocation with matching generation, operation, claimant, expectation and descriptor.
:::

## Which decisions survive failure?

:::definition "persistence-contract" (parent := "completion-contracts") (uses := "sequential-completion-history, invocation-history") (lean := "Hydra.Persistence.Trace, Hydra.Persistence.Linearizable, Hydra.Persistence.Call, Hydra.Persistence.Reply, Hydra.Persistence.step, Hydra.Persistence.Exposes, Hydra.Persistence.Retains, Hydra.Persistence.Durable")
*Scope.* Fix one authority, initial state and sequential operation effects and replies. Specify possible finite traces and covered failure sequences. Record distinct starts, definitive reply positions and values, failures and recoveries. A failure alone puts no deadline on an unanswered call’s effect.

*Linearizability.* Each covered trace admits one legal order across failures. Include every answered call and optionally unanswered calls. Replies must follow or coincide with their starts. Order included calls by strict reply-before-start precedence where applicable. Sequential execution must reproduce every observed reply. The {bpref "invocation-history"}[logical journal] counts retries separately even when storage combines writes.

*Visibility.* In {bpref "sequential-completion-history"}[basic completion], one order covers reserve, resolve and authoritative read. A terminal read or a reply confirming a fresh or prior commit exposes the decision.

*Durability.* Every answering authoritative read of that generation started strictly after exposure must return the decision. Overlapping reads can finish later with an earlier answer. Durability alone leaves decision formation unspecified.
:::

:::theorem "persistent-terminal-visibility" (parent := "completion-contracts") (uses := "persistence-contract, completion-preserves-decisions, protected-authority-promotion-history") (lean := "Hydra.Persistence.retains_of_explains, Hydra.Persistence.Linearizable.durable, Hydra.Persistence.unprotected_read")
For basic completion, linearizability implies durability. Even after a lost commit reply, a terminal read fixes the answer for reads that start after its reply, provided the terminal read itself is protected before promotion (an unprotected terminal read can revert to pending on a promoted replica).

*Backend obligation.* Justify the initial state, in-scope calls, authoritative replies, acknowledgement points and legal order for every covered trace. Recovery must preserve exposed decisions and relate terminal reads to invocations and retries across {bpref "database-failover-refinement"}[failover].
:::

[Herlihy and Wing, Linearizability](https://www.cs.cmu.edu/~wing/publications/HerlihyWing90.pdf)

## Assignment recovery and terminal decisions

:::theorem "assignment-grant-recovery" (parent := "completion-contracts") (uses := "recoverable-completion-store, unit-reserved-completion-store, dispatch-obligation, persistence-contract, invocation-history, grant-receipt-replay, current-dispatch-recovery") (lean := "Hydra.GrantAuthorization.Recovery.available_iff, Hydra.GrantAuthorization.Recovery.replay_iff, Hydra.GrantAuthorization.Recovery.dispatch_iff, Hydra.GrantAuthorization.Recovery.current_iff")
Fix one authority and authenticate the claimant. At each covered failure, require a protected prefix and an authorized snapshot whose continuation has a compatible explanation by actual invocations. Include unanswered effects. The two orders must respect reply precedence across the cut.

Every protected grant or comparison refusal comes from an invoked operation, and a fenced cut protects that recorded receipt iff every eligible continuation returns it unchanged on retry. Replaying the exact generation, operation, claimant, expectation and descriptor returns that receipt without changing authority, even after replacement. The current assignment can belong to a different operation. For a pending assigned generation, recover the winning operation and full descriptor and identify a matching invocation. A capacity-aware dispatch read returns that work exactly when the same generation and assignment are held at the same cut. A superseded receipt cannot pass a fresh launch check requiring current authority, even while its old hold remains.

In a unit-slot pool one order accounts for overlapping calls, including grants, releases and dispatch reads. Every explanation places the original comparison at an invocation with a free slot and no prior record. A capacity refusal leaves the operation fresh. An exact retry settles an uncertain preparation once the protected receipt returns. A changed request conflicts. A different claimant gets a mismatch.
:::

:::proof "assignment-grant-recovery" (uses := "grant-receipt-replay, current-dispatch-recovery, invocation-history, sql-completion-refinement, registered-worker-start")
Join the protected and serving orders. Use each invocation’s own position to interpret the answer. For a dispatch, join the winning operation to its recorded assignment and check the hold there. For an exact retry, the receipt persists across the whole suffix. At a fence this protection is necessary too. A successor may serve the protected prefix alone.

An unanswered grant admits two histories. A later submission returns assignment zero in both but only one allocates a new slot. Conversely, releasing a current assignment leaves its receipt and pending stamp intact. The dispatch read then returns no work even if a predecessor still holds a slot.

Adapters must justify authentication, the order of effects, protection across failures and settlement. A {bpref "registered-worker-start"}[fresh Start] checks authority at acquisition. A delayed reply to an earlier acquisition may still arrive. Delivery progress needs joint retry opportunities.
:::

Guarded outcome runners (`RecoverableResolution.lean`, `NamedCompletionCut.lean`, `NativePublication.lean`, `PlacementSetResolution.lean`) tie dispatched work and classified policy proposals to committed resolutions, including hidden commits after I/O errors and competing replacements across SQLite and PostgreSQL.

:::theorem "guarded-outcome-refinement" (parent := "completion-contracts") (uses := "guarded-completion-store, request-policy-refinement, persistence-contract, guarded-completion-preserves-decisions, worker-report-replay, worker-native-completion, registered-worker-start") (lean := "Hydra.Completion.GuardedOutcome.atomic_resolve_refines, Hydra.Completion.GuardedOutcome.overlapping_replacement_history, Hydra.Completion.GrantRecovery.postgres_resolve_refines, Hydra.Agent.ExecutionAuthority.CompletionHistory.confirmed")
Authenticated worker reports for the generation and assignment admit only policy-permitted decisions; authority validation and commitment form one legal transition (`atomic_resolve_refines`, `postgres_resolve_refines`). Confirmed completion histories preserve the committed outcome (`CompletionHistory.confirmed`), and overlapping replacements and resolutions linearize to preserve sequential meaning, observed receipts, and decisions across covered failures (`overlapping_replacement_history`).
:::

:::proof "guarded-outcome-refinement" (uses := "guarded-completion-preserves-decisions, worker-report-replay, worker-native-completion, registered-worker-start")
`Hydra.Completion.GuardedOutcome.atomic_resolve_refines` and `Hydra.Completion.GrantRecovery.postgres_resolve_refines` map committed assignments, receipts, and guarded PostgreSQL resolutions into the guarded completion model. `Hydra.Agent.ExecutionAuthority.CompletionHistory.confirmed` connects confirmed execution-authority completion reads to the committed decision, while `Hydra.Completion.GuardedOutcome.overlapping_replacement_history` orders overlapping replacements, resolutions, and hidden commits after I/O errors in one linearizable history.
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

:::theorem "notification-inventory-reconciliation" (parent := "delivery-contracts") (uses := "notification-contract, recoverable-dispatch") (lean := "Hydra.Semantics.TwoStageLedger.Keyed.State.mem_pending_iff, Hydra.Semantics.TwoStageLedger.Keyed.State.journal_acknowledge, Hydra.Semantics.TwoStageLedger.Keyed.State.acknowledge_replay, Hydra.Controller.Notifications.historical_hints_insufficient")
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

A returned notification sweep over a complete committed inventory attempts each unique key once, preserving lost-reply acknowledgement receipts and skipping settled keys on replacement sweeps; hint-invariant clients depend only on per-row results, while inbox replay requires protected sender and subscriber histories so empty replacement inboxes cannot admit duplicates.

:::theorem "notification-subscriber-recovery" (parent := "backend-correctness") (uses := "notification-inventory-reconciliation") (lean := "Hydra.Controller.Notifications.Subscribers.routed, Hydra.Controller.Notifications.Subscribers.acknowledged, Hydra.Controller.Notifications.Subscribers.after_cut")
Each subscriber has a distinct key even for the same event and payload. A returned sweep’s acknowledgement result traces an inventoried occurrence through pending lookup, inbox deposit or replay, confirming read and sender response. The typed exchange permits sender refusal.

Start with both pending and commit one exact acknowledgement. After modeled sender updates, a returned sweep over the complete current inventory with unique keys skips that subscriber and attempts the other once if still pending, even without hints. An intervening lookup change can prevent inbox contact.

Register subscriptions, preserve routes and independent histories and schedule further sweeps. An event key alone conflates subscribers. An empty replacement inbox can admit a duplicate.
:::

Replacement must preserve each subscriber’s pending inventory and the first exact acknowledgement. A lost reply leaves the caller uncertain about commitment. Distinguish a failed sweep from an empty inventory and report individual attempt failures by key. The {bpref "notification-backend-refinement"}[checked gateway refinement] relates retries to durable inbox admission and states when continued service settles a pending occurrence.

## Replacing a backend under a fixed client

:::theorem "backend-refinement" (parent := "backend-correctness") (uses := "service-refinement, service-cuts, finite-backend-substitution, completion-context-substitution") (lean := "Hydra.BackendSubstitution.Refinement.execute_iff, Hydra.BackendSubstitution.Refinement.Match.simulation, Hydra.BackendSubstitution.Refinement.Match.service, Hydra.BackendSubstitution.Refinement.hidden_commit")
For deterministic operations, fix interpretations of arguments, replies and state. Executing any list of interpreted arguments from every interpreted starting state gives exactly the interpreted replies in order and the interpreted final state iff this holds for each operation at every state. Singleton lists show necessity.

For concurrent or failure-dependent operations, fix the actual input and relate the initial states for that input. Use a joint label for each visible event, retaining caller, invocation, arguments and exact results wherever promised. Include errors, refusals and missing replies in the label whenever callers distinguish them. Restrict implementation transitions to the faults under consideration.

For this forward simulation, supply a matching contract successor for each covered transition from related states, preserving its label and the relation. Even a private step needs a permitted private transition. A hidden commit enabling a previously impossible read cannot be simulated by a private self-loop alone.

One permitted contract run then explains the entire finite trace at the same input and all cuts of its joint projection. The local successor choices also construct one infinite contract run for every infinite implementation run. On infinite runs with pending obligations, a natural-number rank strictly decreasing at recurring service opportunities yields eventual response without bounding intervening steps.
:::

:::theorem "finite-backend-substitution" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.observes_iff_erases, Hydra.BackendSubstitution.observations_connect_eq, Hydra.BackendSubstitution.joint_prefixes, Hydra.BackendSubstitution.protected_completion_reads")
A finite client trace is possible exactly when its shared actions match a backend trace after erasing private steps. Trace inclusion survives synchronization and further projection.

Under finite backend trace inclusion, one specification trace explains the public events of each finite implementation trace in order. At every public prefix, a common cut of that same trace explains all callers’ views when projections filter and relabel individual events. Independent ports factor per-port checks precisely when the specification admits all compatible interleavings, and covered promotion preserves finite read-client traces in the protected terminal scope.
:::

:::definition "backend-language" (parent := "backend-correctness") (lean := "Hydra.BackendSubstitution.contract")
Fix a client, its initial state, a public projection and a set of permitted public traces. A backend trace belongs to the contract when every client trace that can synchronize with one of its prefixes has a permitted public projection.
:::

:::theorem "backend-contract" (parent := "backend-correctness") (uses := "backend-language, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.contract_greatest, Hydra.BackendSubstitution.connect_safe_iff")
The contract is the greatest prefix-closed language satisfying the public constraint after synchronization, forming a Galois connection with the contextual view under language inclusion. A backend from a fixed state meets every configured context exactly when its finite traces belong to the intersection of their contracts. Separate per-caller allocation checks can still pass after two unanswered calls for one slot.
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
Fix the cited source and ask for every selected output in one order. If the original permits every reply sequence the replacement allows for that order, it does so for every finite order, including repeated names and prefixes of replies. In the product topology with discrete artifact identities, passing every finite read order places each answer table in the closure of the original tables; closedness of the original set is required for a single witness per whole answer.

One original answer must match all the names read together: reading only one name at a time misses cross-output correlations.
:::

## Comparing completion authorities

:::theorem "completion-context-substitution" (parent := "backend-correctness") (uses := "completion-store-interface, persistence-contract, finite-backend-substitution") (lean := "Hydra.BackendSubstitution.CompletionContext.explains, Hydra.BackendSubstitution.CompletionContext.contextual, Hydra.BackendSubstitution.CompletionContext.routed_correct, Hydra.BackendSubstitution.CompletionContext.lost_resolution_read")
Fix a generation scope and restrict reserve, resolve and read to it. Assume both serial implementations agree initially and satisfy the specified replies and successor observations throughout the scope. Under a common rule for unanswered effects, finite traces coincide for every synchronized client, including routed sharded owners when operations route to the owner.

Policies allowing and excluding unanswered effects agree on isolated fully answered histories, while prefixes can distinguish them (a hidden commit followed by a terminal read or `alreadyCommitted` retry excludes mandatory rollback on loss). Across SQLite and PostgreSQL reopenings (`RecoverableResolution.lean`) and routed PostgreSQL handoffs (`PostgresGate.lean`), protected histories and transaction serialization points preserve the terminal decision, retry classification and held charges.
:::

:::theorem "scoped-completion-substitution" (parent := "backend-correctness") (uses := "finite-backend-substitution, recoverable-completion-store") (lean := "Hydra.BackendSubstitution.querySnapshot_observations_eq_iff, Hydra.Completion.ScopedObservations.lookup_agrees_of_record, Hydra.Completion.ScopedObservations.replace")
At one authoritative cut, scope each entry or first-receipt query by generation. Two snapshots have identical finite query languages exactly when their available queries and answers agree. Scoped equality preserves every connected read client’s finite traces, though generation swaps pass request-number checks and compacted journals break prefix extension. A first receipt fixes exact replay and classification of changed claimants or parameters. An absent record differs from an unavailable query.

Availability covers the specified queries at that cut. Excluding former writers and progressing through outages remain deployment obligations. Later writes require history refinement.
:::

Comparing full pools on release-then-grant, protected grant handoff capacity, scoped grant histories, and multi-provider notification interleavings and cold retries (`check-notification-providers`) requires preserving exact held identities and protected journals across writer changes.

:::theorem "backend-substitution" (parent := "backend-correctness") (uses := "backend-refinement, finite-backend-substitution, backend-contract, observation-key-soundness, completion-context-substitution, scoped-completion-substitution, publication-read-substitution, native-http-historical-publication") (lean := "Hydra.SystemLaws.Execution.BackendSubstitution.scoped_context_substitution, Hydra.SystemLaws.Execution.BackendSubstitution.adapter_refinement_and_terminal_progress, Hydra.SystemLaws.Execution.BackendSubstitution.adapter_recurring_progress, Hydra.SystemLaws.Execution.BackendSubstitution.failover_preserves_history_and_fences_old_writer")
Under the stated snapshot, SQL, fault-coverage, and progress assumptions, deployed adapters refine their contracts under scoped context substitution (`scoped_context_substitution`), satisfy refinement with terminal and recurring progress (`adapter_refinement_and_terminal_progress`, `adapter_recurring_progress`), and preserve history while fencing old writers across failover (`failover_preserves_history_and_fences_old_writer`).
:::
