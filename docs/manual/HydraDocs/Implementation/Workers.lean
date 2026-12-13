import Hydra.Agent
import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.ExecutionAuthority.Completion
import Hydra.Agent.ExecutionAuthority.CompletionHistory
import Hydra.Agent.ExecutionAuthority.Core
import Hydra.Agent.ExecutionAuthority.Launch
import Hydra.Agent.ExecutionAuthority.Observation
import Hydra.Agent.ExecutionAuthority.Origin
import Hydra.Agent.ExecutionAuthority.Prelaunch
import Hydra.Agent.ExecutionAuthority.Retirement
import Hydra.Agent.ExecutionBoundary
import Hydra.Agent.Grpc
import Hydra.Agent.Grpc.Completion
import Hydra.Agent.LaunchDescriptor
import Hydra.Agent.LaunchDescriptor.Core
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Agent.LaunchScope
import Hydra.Agent.LaunchScope.Preparation
import Hydra.Agent.NamedAuthority
import Hydra.Agent.NamedAuthority.Completion
import Hydra.Agent.NamedAuthority.Nix
import Hydra.Agent.NamedAuthority.Worker
import Hydra.Agent.NativeResult
import Hydra.Agent.NixExecutionBoundary
import Hydra.Agent.NixExecutionBoundary.Build
import Hydra.Agent.NixExecutionBoundary.Result
import Hydra.Agent.NixExecutionBoundary.Retirement
import Hydra.Agent.Recovery
import Hydra.Agent.Recovery.Core
import Hydra.Agent.RecoveryPostgres
import Hydra.Agent.RecoveryPostgres.Routing
import Hydra.Agent.RemoteExecution
import Hydra.Agent.ReservationScope
import Hydra.Agent.ReservationScope.Core
import Hydra.Agent.SupervisedExecution
import Hydra.Agent.WorkerInstance
import Hydra.Completion.Reserved
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Completion.Sql
import Hydra.Controller.AdmissionLoop
import Hydra.Controller.AdmissionReport
import Hydra.Controller.DurableQueue
import Hydra.Controller.DurableQueue.Capacity
import Hydra.Controller.DurableQueue.Pins
import Hydra.Controller.DurableQueue.RealizationEligibility
import Hydra.Controller.DurableQueue.SQLiteCursor
import Hydra.Controller.DurableQueue.SQLiteIdentity
import Hydra.Controller.LiveAdmission
import Hydra.Controller.NamedRealizationConsumer
import Hydra.Controller.NamedRealizationConsumer.SQLite
import Hydra.Controller.NamedRealizationConsumer.SQLiteProjection
import Hydra.Controller.Planning
import Hydra.Controller.Planning.Baseline.Grpc
import Hydra.Controller.Planning.Baseline.Json
import Hydra.Controller.Planning.Baseline.Producer
import Hydra.Controller.Planning.Baseline.Relay
import Hydra.Controller.Planning.Baseline.Relay.Core
import Hydra.Controller.Planning.Baseline.Relay.File
import Hydra.Controller.Planning.Baseline.Relay.Pressure
import Hydra.Controller.Planning.Baseline.Relay.Publication
import Hydra.Controller.Planning.SystemdBaseline
import Hydra.Controller.RetiringAdmission
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.SweepWake
import Hydra.Controller.WarmPool
import Hydra.Controller.WarmPool.Command
import Hydra.Controller.WarmPool.Fleet
import Hydra.Controller.WarmPool.History
import Hydra.Controller.WarmPool.Incarnation
import Hydra.Controller.WarmPool.Inspection
import Hydra.Controller.WarmPool.Kubernetes
import Hydra.Controller.WarmPool.Kubernetes.Incarnation
import Hydra.Controller.WarmPool.Pressure
import Hydra.Controller.WarmPool.Pressure.Verified
import Hydra.Controller.WarmPool.SQLite
import Hydra.Controller.WarmPool.SQLite.Inspection
import Hydra.Controller.WarmPool.Verified
import Hydra.Controller.WorkerDispatch
import Hydra.Controller.WorkerDispatch.Grpc
import Hydra.Controller.WorkerDispatch.GrpcHistory
import Hydra.Controller.WorkerDispatch.GrpcObservation
import Hydra.Controller.WorkerDispatch.Observation
import Hydra.Scheduler.Grpc
import Hydra.Scheduler.Visits
import Hydra.Store.DerivationReplica
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Queue and worker execution" =>

A grant can outlive the controller that issued it. Follow the {ref "worker-control-protocol"}[worker protocol] from dispatch through launch and settlement. The {ref "check-worker-recovery"}[replacement tests] check what a successor can learn.

# Queue admission and execution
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

## Checking eligibility before placement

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

## From proposals to durable grants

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

## Paging through registrations and waking the queue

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

## Dispatching a named realization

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

### Who authorizes a direct worker?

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

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

## Checking a launch before claiming it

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

## Binding a dispatch and starting work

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

## From an observed result to a completion decision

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

## Retiring an assignment and checking controller calls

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

## Recovering a launch after worker replacement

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

## Accounting for remote execution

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

## Recovering holds through PostgreSQL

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

## Running Nix under local supervision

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

### CPU arbitration and managed builder routes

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

### Recovering the selected output or a failure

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

# Scaling a pool of named workers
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

## From a meter to a standby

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

## Sampling and forwarding the baseline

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

## When can a delayed contraction commit?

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
