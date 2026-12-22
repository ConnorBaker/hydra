import HydraQueueLaws.DurableQueue.RealizationEnrollment
import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import HydraNixExecution.ExecutionAuthority
import HydraWorker.ExecutionAuthority.Core
import HydraWorkerLaws.ExecutionAuthority.Launch
import HydraWorkerLaws.ExecutionAuthority.Settlement
import HydraWorkerLaws.TerminationEvidence
import HydraElasticityPostgresLaws.Managed.RosterExpansion
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraElasticity.WarmPool.BlockingReason
import HydraCompletionApi.BlockingReason
import HydraEvaluationLaws.BatchAppend
import HydraEvaluationLaws.IetsStats
import HydraRegistryLaws.BatchEnsure
import HydraNotificationsLaws.Batch
import HydraNixExecutionLaws.InputRetention
import HydraWorkerFilesystem.ExecutionBoundary
import HydraWorkerRpc.Grpc
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraNixExecution.LaunchScope.Preparation
import HydraNixExecutionRecovery.Boundary
import HydraManagedBuild.NixExecutionBoundary.Build
import HydraNixExecutionLaws.NixExecutionBoundary.Service
import HydraElasticityLaws.Protocol.WarmPool.Fleet
import HydraWorkerLaws.ExecutionAuthority.CompletionSession
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecovery.Recovery.Core
import HydraWorkerLaws.RemoteExecution
import HydraWorkerLaws.SupervisedExecution
import HydraCompletionSQLite.ResourceReserved
import HydraAdmission.AdmissionLoop
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Capacity
import HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
import HydraAdmission.LiveAdmission
import HydraQueueSQLite.NamedRealizationConsumer
import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
import HydraAdmission.SweepWake
import HydraElasticity.WarmPool
import HydraElasticityKubernetes.WarmPool
import HydraSystemLaws.WarmPool.Kubernetes.Readmission
import HydraElasticityLaws.WarmPool.Pressure
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraWorkerRecovery.Recovery.Admission
import HydraElasticityLaws.Protocol.WarmPool
import HydraWorker.WorkerDispatch
import HydraQueueRpcLaws.WorkerDispatch.Retirement
import HydraPlacementRpc.Grpc
import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import VersoBlueprint
import VersoManual
import HydraPlanningSystemdLaws.SystemdBaseline
import HydraWorkerLaws.ExecutionAuthority.Observation
import HydraWorkerServerLaws.Grpc
import HydraAdmissionLaws.LiveAdmission
import HydraElasticityPostgresLaws.Managed.Registration
import HydraQueueLaws.DurableQueue.RegistrationAdmission
import HydraQueuePostgresLaws.Enrollment
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedRealizationConsumer

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Queue and worker execution" =>

:::table +header
* * Operation
  * Implementation
  * Limit
* * Admit work
  * {bpref "durable-queue-admission"}[Durable queue]
  * Registered offers
* * Plan placement
  * {bpref "remote-queue-placement"}[gRPC planner]
  * Ledger rechecks capacity
* * Report admission
  * {bpref "durable-queue-admission"}[Admission reports]
  * Proposal, authority decision and local receipt settlement are distinct.
* * Dispatch
  * {bpref "headless-named-evaluation-consumer"}[Evaluation] and {bpref "headless-named-realization-consumer"}[realization] consumers
  * Held assignments
* * Start work
  * {bpref "grpc-worker-control"}[Worker control]
  * Local cache per worker
* * Recover a launch
  * {bpref "managed-worker-recovery"}[Managed journal]
  * Exact occurrence
* * Settle work
  * {bpref "managed-worker-recovery"}[Executor fence]
  * All delegated work
* * Scale workers
  * {bpref "warm-pool-controller"}[Pool controller]
  * Fixed roster
:::

A grant can survive controller loss. The {ref "worker-control-protocol"}[worker protocol] separates completion from release. The {ref "check-worker-recovery"}[replacement tests] exercise recovery of the original assignment.

# Queue admission and execution
%%%
tag := "queue-admission-adapters"
%%%

:::group "queue-admission-implementation"
Queue admission and execution
:::

The {ref "named-queue-deployment"}[scheduled gateway] registers triggers and observes runs. The {ref "headless-admission-deployment"}[queue] admits evaluations and realizations. The optional {bpref "named-report-checkpoint"}[report sweep] in `hydra-scheduler execute-evaluations` registers selected outputs from {ref "evaluation-dispatch-adapters"}[evaluation reports].

* *Admission loop and reporting.* At startup and each wake, `AdmissionLoop.reconcile` reads pending proposals first, recovers exact receipts, and excludes initially pending generations from fresh offers for that sweep. Only a pre-submission policy deferral permits replanning a generation; authorization errors and attempts block it for the sweep. Confirmed absence permits {bpref "postgres-named-capacity-ledger"}[retiring] an unanswered pending operation (`RetiringAdmission.run`) without disturbing a concurrent winner. {bpref "validated-placement-candidates"}[Admission reports] separate authority disposition from receipt settlement (`Observation.phaseAdvice` is emitted only for nonempty bound selections; transport or binding failures report `unavailable`).
* *Named capacity and forecasts.* `LiveAdmission` and `DurableQueue` check exact placements against durable evaluation and realization registrations, rechecking held completions (which consume capacity) across batches. Named mode replaces `slots` with `resourceLimits` (`name`, `maximum`) and `demand` vectors (`units`, omitted dimensions cost zero), pinning accounting mode and binding identities in SQLite or PostgreSQL before admission. Inline `forecastConfigured` and remote planners both validate the hard plan first; the {bpref "recording-settled-cpu"}[forecast guard] compares identifiers and nondecreasing wall times inside the validity interval.

:::definition "durable-queue-admission" (parent := "queue-admission-implementation") (uses := "recoverable-generation-runner, validated-placement-candidates, queue-recording-forecast, recording-settled-cpu, postgres-named-capacity-ledger, bounded-prepared-grant-progress, scoped-capacity-composition") (lean := "Hydra.Controller.AdmissionLoop.reconcile, Hydra.Controller.LiveAdmission.run, Hydra.Controller.DurableQueue.run, Hydra.Controller.DurableQueue.Capacity.Mode.bind")
The durable queue admission loop recovers pending journal preparations before planning fresh batches across interleaved evaluation and realization registrations. SQLite binds both registration role identities before admission; the {bpref "web-named-queue"}[scheduled gateway] pins its source to one named ledger and rechecks that pin on every submission. Named capacity admission (`Capacity.Mode.bind`) aligns offered demand vectors to resource limits and requires the authority to recheck capacity, named charges and expected assignments at reservation and grant commit.
:::

:::theorem "fresh-admission-after-error" (parent := "queue-admission-implementation") (uses := "durable-queue-admission") (lean := "Hydra.Controller.AdmissionLoop.recoverPending_covers, Hydra.Controller.AdmissionLoop.after_authorization_error, Hydra.Controller.PreparedGrant.recoverReceipt_recorded")
Before fresh planning, `reconcilePass` covers every call in the initial pending inventory, saving any confirmed receipt separately from authority lookup. When an initial batch offers a single call and authorization throws, the loop excludes that request generation for the next planning read and can admit a subsequent distinct generation in the same sweep while reporting both the error and the preparation result.
:::

In `lean-tests/control/LiveAdmission.lean`, rejecting SQLite settlement twice leaves the original grant pending across restarts until writes resume, and an authorization error on the first evaluation lets a subsequent realization claim the free slot without duplicating the lost-reply grant. Progress under persistent planner refusal or blocked calls remains open under {bpref "scheduler-progress"}[scheduler progress].

## Checking eligibility before placement

* *Derivation reads and citations.* Optional pre-planning filtering precedes planning; authorization rechecks exact calls (recorded grants bypass rechecking). Within each batch, `DerivationReader` caches parsed Nix derivation replies per metadata client, logical store directory and derivation path (`ObservedDerivation.same_entry`), forcing rereads on errors or missing entries and leaving route, output and system checks per offer. For a named registration carrying a decoded `headlessReport`, `RealizationEnrollment.exact_offer_iff` ensures the proposal's operation, claimant, descriptor, job name, ordinal, output, derivation and origin store match the cited entry.
* *Producer attribution and source pins.* PostgreSQL realization enrollment reads retained intent by key and verifies the `firstEvaluation` producer coordinates, authority and profile binding (`RealizationEnrollment.attributed`). Before preparing a proposal, `RegistrationBinding.verified` checks the captured startup registration pair at the source and then at the ledger alongside the reservation lineage and worker scope (`DurableQueueIdentity.lean`). For cross-authority reports, `ReportAssociation.eligible` requires an authenticated association extending the receipt's registry history.

:::theorem "named-realization-eligibility" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, sqlite-report-admission") (lean := "Hydra.Controller.DurableQueue.RealizationEligibility.Policy.allows_iff, Hydra.Controller.DurableQueue.RealizationEnrollment.exact_offer_iff, Hydra.Controller.DurableQueue.RealizationEnrollment.attributed, Hydra.Controller.DurableQueue.RegistrationBinding.verified")
For realization keys, eligibility succeeds iff the descriptor selects a provisioned claimant, profile and route whose resolver returns a checked observation declaring the requested output and a supported system (evaluation keys bypass this check). Eligible named proposals must match the registered alternative, `headlessReport` citation, producer coordinates when present, and captured source-to-ledger registration identities through preparation and grant.
:::

## Paging through registrations and waking the queue

* *Remote windows and bounded pages.* Without paging, `remote-planning-windows` packs whole requests within encoded envelope byte budgets (reporting oversized entries as waiting) and scans generation IDs cyclically (`WindowCursor`). With `registrationPageSize` (`1..256`), each sweep visits one source through a round-fixed upper key cut (`openRegistrationPages`); deferred rows recur on subsequent rounds while appends beyond the cut wait for the next round.
* *Wake hints and registration rotation.* Optional `wakeOnRegistrationChange` (`SweepWake.Gate`) compares registration file modification times to coalesce changes into at most one skipped wait, preserving at least half of configured delays across changing intervals (`SweepWake.bounded`). With `registrationPageSize = 1`, `RegistrationService` rotates turns across sorted evaluation scopes and the realization source (`sqlite-registration-rotation`), visiting any fixed rank `k` within the {bpref "maximal-first-fit-dispatch"}[first-fit bound] under faithful cursor updates (`local-registration-visits`, `one-row-registration-service`), though competing requests or misaligned capacity (`first-fit-contention`, `maximum-count-contention`, `missed-page-budget`) can delay selection.
* *PostgreSQL registration, cursor and early report admission.* In PostgreSQL (`NamedAdmission.lean`, `NamedReconcile.lean`), `PostgresRegistration.checked` and `PostgresCursor` bind the sorted evaluation roster, realization interval, source pin, optional `managed-realization-v2` policy and 16,384-byte caller scope into the cursor revision key. `PostgresAdmission.Enrollment` retains authenticated expectations before admission for both fresh and pending recovery, and `PostgresAdmission.Identity` enforces separate source and ledger role pins per query. Under `NamedEvaluationMaterialization.Postgres`, an open evaluation can admit its first matching positive ordinal-zero answer (`pending bytea` acceptance under row lock in `NamedCheckpoint.lean`) or transfer a selected name across unrelated prefixes to a separate managed warm pool (`ManagedWarm`, `Scheduled`, `ScheduledObservation`) without polling the producer on recovery.

:::definition "remote-queue-placement" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, grpc-snapshot-planner, validated-placement-candidates, jobset-recovery-no-skip") (lean := "Hydra.Scheduler.Grpc.planRemoteBefore, Hydra.Controller.DurableQueue.WindowCursor, Hydra.Controller.DurableQueue.SQLiteCursor.openRegistrationPages, Hydra.Controller.SweepWake.Gate")
Remote placement dials a dedicated native gRPC planner under one sweep deadline, packs whole requests within byte budgets, validates the entire returned plan against snapshot offers, and falls back to the hard plan on unavailable or invalid advice. Bounded registration pages and window cursors track per-source anchors and round cuts under revision comparison so appends do not starve earlier work, while `SweepWake.Gate` hints wakeup on local file changes without carrying authority.
:::

:::theorem "postgres-first-report-admission" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, remote-queue-placement, named-realization-eligibility, sql-completion-adapters, sqlite-report-admission, postgres-named-grant-decision, evaluator-report-interface, headless-named-evaluation-consumer") (lean := "Hydra.Controller.DurableQueue.PostgresEnrollment.checked, Hydra.Controller.DurableQueue.PostgresAdmission.granted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.accepted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.recovered")
Guarded PostgreSQL enrollment and admission verify the pinned source pair, roster, scope and retained intent before reserving or granting capacity, preserving pending recovery across lost replies and restarts. For an ordinary evaluation stream, an acknowledged `pending` acceptance locks the winner and admits the selected realization report before stream sealing (`Postgres.accepted`), and managed or scheduled warm transfer pairs the exact parent coordinates and checkpoint ordinal with a destination child registration recoverable without re-polling the producer (`ManagedWarm.recovered`).
:::

## Revisiting held grants

* *Bounded held-grant scans.* Held rounds (`heldRound`) scan each role's held requests numerically up to the highest held request ID observed at round start, sorting `(request, generation, operation)` and saving the cursor marker and upper bound under optimistic revision comparison even if individual visits fail (`HeldPage.lean`). Empty suffixes wrap to a fresh upper bound so later arrivals cannot starve earlier grants.
* *Evaluation and realization held service.* Both `NamedEvaluationConsumer` (`held-evaluation-start`, `held-evaluation-service`) and `NamedRealizationConsumer` (`sqlite-held-first-page`, `sqlite-held-submission`, `sqlite-held-service`, `sqlite-held-roster`, `sqlite-held-pairs`) revisit held rows in bounded batches (`1..32` in SQLite; `1..1024` in PostgreSQL). Under faithful cursor advances, recurring winning windows with worker service on odd-separated rounds guarantee worker contact (`check-paired-held-visits`), while {bpref "scheduler-progress"}[progress under churn] remains subject to provider and scheduling assumptions.
* *Direct, managed and diagnostic adapters.* `hydra-scheduler execute-realizations` (`runFile`) pins SQLite lineage and active scope, verifies routes (`named-route-verification`, `named-queue-pin-observation`), settles retired-unused holds offline (`settleUnusedNamedSQLite`), and optionally records build/copy/substitution diagnostics in a bounded 32-entry cache (`worker-activity-read`). On PostgreSQL, `hydra-scheduler-postgres execute-realizations` (`postgres-realization-command`) visits held realization pages against a pinned route (`postgres-named-child*` guest checks). Direct workers serve `NamedAuthority.Invoke` without managed claims (`DirectJournal`, rejecting `CLAIM_AT` or accepting bound claims via operation 8 with 32-byte challenges in `NamedAuthorityGrpc.lean`); managed listeners route claims through `ManagedAuthority.Invoke` or `ManagedAdmission.Invoke` (`ManagedAdmissionGrpc.lean`, `hydra-managed-admission-postgres`).

:::definition "headless-named-realization-consumer" (parent := "queue-admission-implementation") (uses := "durable-queue-admission, remote-queue-placement, jobset-recovery-no-skip, postgres-named-capacity-ledger, named-authority-exchange, authority-history-safety, named-authority-port, grpc-method-lookup") (lean := "Hydra.Completion.ResourceReservedSQLite.heldRound, Hydra.Controller.NamedRealizationConsumer.runFile, Hydra.Agent.Recovery.DirectJournal, Hydra.Agent.ExecutionAuthority.openManagedWorkerAt")
The headless named realization consumer pages through held grants (`heldRound`) with pinned ledger lineage and active scopes, dispatches matching claimants to direct (`DirectJournal`) or managed (`openManagedWorkerAt`) worker authorities, compares observed outputs against the granted derivation and output constraints before proposing completion, and retires stale or unused grants while leaving consumed permissions charged until verified quiescence.
:::

:::theorem "sqlite-held-service" (parent := "queue-admission-implementation") (uses := "headless-named-realization-consumer, jobset-recovery-no-skip, maximal-first-fit-dispatch, postgres-named-grant-decision, validated-placement-candidates, snapshot-placement-validation, managed-start-recovery, grant-receipt-replay, evaluation-start-session, bounded-prepared-grant-progress, recoverable-completion-store, worker-scoped-trace") (lean := "Hydra.Controller.DurableQueue.HeldRound.run_ok, Hydra.Completion.ResourceReservedSQLite.held_progress, Hydra.Controller.NamedEvaluationConsumer.Sweep.recurring, Hydra.Completion.ResourceReservedSQLite.Scan.Wins.contact")
A successful held round considers every row in the bounded cursor window and updates its revision-checked marker after per-row tasks join (`HeldRound.run_ok`), guaranteeing revisit within the page budget (`held_progress`) across both SQLite and PostgreSQL held cursors. Under recurring winning windows and available worker service (including odd-offset scan pairs), both evaluation starts (`Sweep.recurring`) and watched realization dispatches (`Scan.Wins.contact`) repeatedly make contact with their configured authorities.
:::

## Dispatching a named realization

* *Joint report registration and visits.* Explicit-family reads (`joint-report-registration` in `RegistrationPages.lean`) require one matching intent and complete requested output coverage at the checkpoint before admission. `JointRealizationConsumer` (`joint-scheduler-visit`, `joint-scheduler-projection`, {ref "check-joint-scheduler"}[packaged scheduler check]) recovers the winning grant, binds and observes readiness, requests retention, saves the successor before settlement, and verifies historical readback across retries and lost replies.
* *Registered grants, direct launches and managed groups.* `ReportGrant` (`registered-report-grant`, `registered-direct-launch`) pairs the registered intent and citation with dynamic direct staging on a named worker. On PostgreSQL, `ManagedWarm.Group` (`managed-group-dispatch` in `ManagedWarmGroup.lean`) and `NamedRealizationConsumer.Postgres` (`postgres-child-worker-binding`, `postgres-child-settlement`, `postgres-held-realization`) bind claimant zero slots to original named grants, recheck enrollment and dispatch on every command, and settle the parent grant only after terminal success, exact receipt verification and positive quiescence.
* *Grant recovery intervals and named completion.* Grant recovery laws (`recovered-dispatch-interval`, `interrupted-grant-handoff`, `named-start-grant-interval`, `recovered-worker-report`) preserve assignment zero and pending holds across lost reserve/start replies while rejecting stale guards after supersession. Named worker clients (`named-worker-selected-client`, `named-worker-ordinary-observation`, `named-held-completion`, `named-held-retirement`, {ref "named-result-handoff"}[result handoff]) validate pin/scope snapshots, resolve native evidence via `NamedAuthority.Grpc`, commit exact dispatch receipts, and retire only after dispatch transition and quiescent/settled confirmation (`NamedRealizationScope.lean`, `NamedCompletionCut.lean`).

:::theorem "registered-worker-start" (parent := "queue-admission-implementation") (uses := "named-realization-eligibility, postgres-first-report-admission, headless-named-realization-consumer, named-report-checkpoint, report-materialization-contract, sqlite-report-admission, managed-warm-selection-recovery, postgres-named-grant-decision, worker-locality-roster-execution, authority-handoff-history, worker-advance-projection, authority-history-safety, named-authority-exchange, named-worker-completion-exchange, unary-caller-projection, evidenced-completion-store, fixed-executor-admission") (lean := "Hydra.Controller.JointRealizationConsumer.Client.visit_settled, Hydra.Controller.DurableQueue.ReportGrant.Submitted.receipt, Hydra.Controller.NamedRealizationConsumer.poll_started, Hydra.Controller.NamedRealizationConsumer.poll_ok_iff")
Recovering a registered realization grant and checking its held charge, enrollment, route and launch scope projects both fresh Start and joint-retention visits (`visit_settled`, `ReportGrant.Submitted.receipt`, `poll_started`) to the exact granted dispatch without permitting scalar or cross-claimant confusion. Completion and retirement (`poll_ok_iff`) require the post-commit dispatch read to supersede the original pending assignment and the checked client to report either `settled` or `unconfirmed` with a present phase; a task return alone never authorizes release.
:::

:::theorem "named-realization-eligibility-correspondence" (parent := "queue-admission-implementation") (uses := "registered-worker-start") (tags := "open-obligation")
*Open obligation.* Authenticate the registration for the key, its cited evaluator grant and report, and the metadata used for the worker origin. Supply binding continuity between admission and grant recovery, and tie the paired callback to the physical worker. Establish stable capabilities through commit, fresh authorization across replans and retention from receipt to use. A successful check alone cannot guarantee reachability or build features.

For {bpref "registered-worker-start"}[grouped PostgreSQL dispatch], establish that the evaluator inspection and the destination reads refer to the protected histories at deployment. Relate the checked command to the actual serving instance and its launch claim, including attempts that lose their replies.
:::

# Live worker control

:::group "worker-control-implementation"
Live worker authority and transport
:::

## Serving a static named selection

Static v2 `Joint` listeners validate the claimant, expected selection, route, activation and protected reference before committing a single occurrence and guarding retention handoff under the registry lock. Sharing one SQLite ledger and execution directory across multiple listener addresses fences delayed permissions (`joint-worker-alias-fence`): a terminal decision read prevents any later claim insertion for that dispatch, and quiescence requires covering empty inventories across all scopes after that read.

:::theorem "joint-worker-command" (parent := "worker-control-implementation") (uses := "nix-static-terminal, nix-retention-registry, worker-settlement-quiescence, evidenced-terminal-history") (lean := "Hydra.Protocol.WorkerControl.Joint.accepted_iff, Hydra.Agent.Grpc.Joint.Installed.accepted, Hydra.Agent.Grpc.Joint.Aliases.fenced")
A projected static joint commitment succeeds iff the claimant, expected selection and command validation match, with the installed listener verifying the route, descriptor, activation and protected reference before completing that occurrence (`accepted_iff`, `Joint.Installed.accepted`). Sharing one terminal history across listener aliases prevents new permission insertions once the terminal decision is read (`Aliases.fenced`), leaving physical execution pairing and lock duration beyond the command as open deployment obligations.
:::

## Checking routes, launches and starting work

* *Route checking and launch verification.* `RouteCheck` (`hydra-realization-worker --check-route`, `WorkerGzip.lean`) challenges the worker with a 32-byte nonce (`matchesRoute_iff`) and confirms the pinned history, claimant and active scope without claiming work. Before Bind or Start, `LaunchDescriptor` and `LaunchScope` validate versioned profiles or dynamic `(origin, target, directory, derivation, output)` descriptors against eligible systems (`resolve_exact`, `LaunchScope.resolve_exact`); `Preparation.checkLaunches` stages derivations (`DerivationReplica.observeAndStage`) outside the claim lock and rechecks pending status inside it (`Handoff.checked`).
* *Ledger continuity and Control gRPC.* SQLite pins separate lineage IDs for status-only, evidenced and named capacity namespaces (`LedgerLineage`, `SQLiteHistory.pin`). `Control` decodes requests strictly (`Routes.rejects` rejects malformed varints, UTF-8 or empty evidence with `INVALID_ARGUMENT`), binds handles in a per-worker cache, distinguishes `NOT_FOUND` (launch selection) and `FAILED_PRECONDITION` (scope/claimant) refusals (`paired_refusal`), and verifies echoed dispatch, command and scope on every reply (`Client.viaGrpc_answered`, `NamedControl.Paired.control`).
* *Advancing, observing and managed fallback.* `Client.advance` sequences Bind, Observe, Start and policy-gated Complete (`advance_observed_iff`). Ordinary Observe reads the local cache; when it misses, a managed worker falls back to the launch journal and retired execution boundary (`observeRetired_source` in `NamedObservationSQLite.lean`) to return quiescent evidence without populating the serving cache. Optional `Activities` fetches (`worker-activity-exchange`) return bounded diagnostic captures from the cache.

:::definition "grpc-worker-control" (parent := "worker-control-implementation") (uses := "worker-control-port, worker-control-session, unit-reserved-completion-store, nix-exact-publication-selection, nix-cited-publication-bridge, grant-receipt, worker-scoped-trace, headless-named-realization-consumer") (lean := "Hydra.Agent.ExecutionAuthority.openNix, Hydra.Agent.Grpc.registerControl, Hydra.Agent.LaunchScope.Preparation.checkLaunches, Hydra.Controller.WorkerDispatch.Client.advance")
Native worker `Control` checks pinned ledger lineage, active scope, claimant and launch descriptor/scope (`Preparation.checkLaunches`), maintains a per-worker cache over Bind/Observe/Start/Complete/Revoke/ConfirmQuiescence/Settle, and pairs controller sends (`Client.advance`) with canonical gRPC request/reply echoes. Because the default packaged Nix verifier declines quiescence after launch, started holds stay charged until independent whole-attempt drain is recorded.
:::

:::theorem "worker-cache-start" (parent := "worker-control-implementation") (uses := "grpc-worker-control, named-authority-exchange, grpc-method-lookup, unary-reply-observation, worker-advance-projection, worker-control-session, joint-observation-exchange") (lean := "Hydra.Agent.Grpc.RouteCheck.matchesRoute_iff, Hydra.Agent.ExecutionAuthority.Worker.Handoff.checked, Hydra.Agent.ExecutionAuthority.Worker.ManagedLaunch.start, Hydra.Agent.ExecutionAuthority.Worker.observeRetired_source")
A valid route check confirms the worker's pinned history, claimant and active scope (`matchesRoute_iff`), and a fresh journaled `started` reply requires two pending cache reads around prelaunch checks (`Handoff.checked`) followed by atomic acquisition of the dispatch claim for the exact operation, claimant, descriptor and occurrence before task handoff (`ManagedLaunch.start`). On an ordinary cache miss, a managed worker observes a retired execution only if the journal confirms the winning dispatch, retired claim and retained quiescence reference (`observeRetired_source`).
:::

## Completion, replacement and retirement

* *Guarded completion and native receipts.* Execution authority installs a per-handle completion guard (`complete_proposed`) that classifies local observations against the current pending dispatch (`Report.after_dispatch`: stale iff superseded by a higher assignment). Evidenced native completion (`NativeResult`, `NamedNativeResult`) writes version-2 root-plus-closure-digest receipts (or version-1 demand-bound receipts in named mode) within the 16,384-byte SQL limit, returning `committed` on first commit and `alreadyCommitted` on terminal readback or concurrent win (`WorkerDispatch.lean`, `WorkerCompletionEcho.lean`), while rejecting mismatched outputs (`conflict`) or assignments (`unknown`).
* *Controller replacement and retirement sequence.* Across dropped Start or Complete replies, a replacement controller (`Replacement.after_recovery`, `Replacement.Ordered.linked`) recovers the winning proposal, binds and observes the active cache, and reads historical completion bytes without re-launching. Retirement (`Client.retire`) sequences Bind, Revoke (`revoke_pending` records a claimed dispatch and keeps pending cache entries unstartable under `after_pending_revoke`), ConfirmQuiescence (`confirm_pending_quiescent`), and Settle (`settlement_effect` invokes ledger release once when transitioning from quiescent to settled). On PostgreSQL, `WarmPool.Postgres.Managed.Effects` checks instance-bound acquisition, retirement and release per assignment.

:::theorem "worker-native-completion" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-cache-start, nix-realization-agent, unit-reserved-completion-store, shared-evidenced-realization-lease, recoverable-completion-store, unary-reply-observation") (lean := "Hydra.Agent.ExecutionAuthority.Worker.complete_proposed, Hydra.Agent.ExecutionAuthority.Worker.Report.after_dispatch, Hydra.Agent.Grpc.interpreted_completion, Hydra.Controller.WorkerDispatch.Client.Completion.Paired.terminal_projection")
Every returned completion guard receipt follows an exact local observation, policy classification and authority decision for the full dispatch (`complete_proposed`), which becomes stale iff a higher assignment has superseded the dispatch (`Report.after_dispatch`). Under evidenced native `Control`, `committed` and `alreadyCommitted` replies bind the exact captured NAR/closure receipt to the committed ledger bytes (`interpreted_completion`), and a terminal decision read replays `alreadyCommitted` across empty caches and controller restarts without re-running local observation (`Paired.terminal_projection`).
:::

:::theorem "worker-retirement-calls" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-cache-start, managed-worker-recovery-traces, worker-control-session, worker-control-exchange, worker-advance-projection, worker-scoped-trace") (lean := "Hydra.Controller.WorkerDispatch.Client.Replacement.after_recovery, Hydra.Agent.ExecutionAuthority.Worker.confirm_pending_quiescent, Hydra.Agent.ExecutionAuthority.Worker.settlement_effect, Hydra.Controller.WorkerDispatch.GrpcHistory.retire_paired")
A replacement controller advancing a journaled worker after a lost Start reply recovers the active binding, observed task result and `alreadyCommitted` receipt without a second launch (`Replacement.after_recovery`). Confirming quiescence from pending requires matching execution identity and retained boundary evidence (`confirm_pending_quiescent`), and a positive `settled` reply (`retire_paired`, `settlement_effect`) witnesses Bind, Revoke, quiescent/settled confirmation and the single ledger release transition from `quiescent` to `settled`.
:::

:::theorem "controller-worker-trace-refinement" (parent := "worker-control-implementation") (uses := "registered-worker-start, worker-cache-start, worker-native-completion, worker-retirement-calls, managed-worker-recovery-traces, worker-advance-projection, worker-scoped-trace, worker-control-exchange, worker-execution-refinement") (tags := "open-obligation")
*Open obligation.* Relate commands and replies, including effects with lost replies, to one dispatch and occurrence. Preserve scope across controller replacement. Establish phase continuity per cache, effect destinations and one shared launch history. Show quiescence covers physical work at settlement and logical reports leave physical phase unchanged. For {bpref "managed-worker-recovery-traces"}[eventual settlement], justify visits that reach the authority with the matching attachment and the availability of whole-attempt evidence. Cut tests leave trace refinement and endpoint selection open.

For {bpref "registered-worker-start"}[joint scheduler projection], establish the invocation pairings and link the observed grant, worker replies, saved successor and final release observation to the same protected histories. Authenticate the serving worker and establish that the successor protects the selected family through settlement and use.
:::

:::proof "controller-worker-trace-refinement" (uses := "worker-retirement-calls, worker-cache-start, managed-nix-lifetime, grpc-worker-control")
*Proof plan.* Match controller calls to worker reads and attribute each checked reply and refusal to its serving invocation. For Start retries and replacement advances, establish ordered cache continuity and decision readback relative to earlier commits, considering both effect and non-effect on lost replies. For supervised confirmation and reattachment, trace retained evidence to the original paired join and justify physical coverage through settlement. For PostgreSQL and managed Nix, discharge history continuity across writer changes and tie retained transcripts to the original occurrence and boundary.
:::

## Launch recovery, remote accounting and PostgreSQL journals

* *Durable launch permissions and supervised settlement.* SQLite launch journals (`openSQLite`, `openEvidenceSQLite`) consume held permissions once before execution (`ManagedExecution`), pinning scope and lineage in `ledger.json` and guarding release on retired-unused or retired-claimed-plus-quiescent state (`ManagedWorkerRecovery.lean`). An independent {bpref "managed-worker-recovery"}[supervised executor] (`SupervisedExecution.Executor.managed`) binds boundary, occurrence and grant, closes admission with a fence and requires a matching whole-work join before recording quiescence.
* *Remote execution accounting.* `RemoteExecution` adopts live work across reconnects by scope, epoch and binding (`adopts_iff`), counts distinct launches once across overlapping authorities (`Launch.capacity`), and requires closed admission plus fenced empty observations across all retained routes before retirement (`History.quiet`). Provider surveys of [Tribuchet](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L50-L83) (`RunId` vs hub build ID, [deduplication](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/submit.rs#L164-L186), [re-adoption](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume.rs#L98-L135), [reconnect fixture](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/tests/reconnect.rs#L35-L70), [start/resume](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L144-L202), [cleanup](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/build/agent_exec.rs#L398-L471), [expiry](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery.rs#L44-L77), [sandbox agent](https://github.com/ConnorBaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/proto/agent.proto#L63-L140)) and [nix-grpc-store](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L51-L64) ([inventory](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L210-L237), [coordinator](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/coordinator.cc#L76-L123)) show why pre-Start grant binding and whole-work fences cannot rely on worker inventory or builder exit alone.
* *PostgreSQL launch and recovery sweeps.* `ManagedScan` (`recoverUnsettled`, `reconcileManagedPage`) sweeps held managed claims from startup (`reconciled_page`). `RecoveryPostgres` and `ResourceReservedPostgres.Launch` combine named grants, resource charges, single-use occurrence claims and evidence-bearing decisions under one `READ COMMITTED` writer and optional routed cluster locator (`HydraCompletionRouting.Provider`, `NamedLaunchPostgres.lean`), with detached readback (`Detached.readLaunchable`) verifying eligibility before local boundary entry.

:::definition "managed-worker-recovery" (parent := "worker-control-implementation") (uses := "grpc-worker-control, worker-settlement-quiescence, launch-recovery-journal-interface, fixed-executor-admission, authority-history-safety, sql-completion-adapters, postgres-routed-transaction, promotion-route-authority, postgres-named-capacity-ledger, postgres-named-grant-decision, web-native-worker-realization") (lean := "Hydra.Agent.ExecutionAuthority.ManagedExecution, Hydra.Agent.ExecutionAuthority.openManagedWorker, Hydra.Agent.Recovery.ManagedJournal, Hydra.Agent.ExecutionBoundary.Boundary.pinLedger, Hydra.Agent.ExecutionBoundary.Boundary.requireLedger, Hydra.Agent.ExecutionBoundary.Boundary.managed, Hydra.Agent.ExecutionBoundary.Boundary.retire, Hydra.Agent.Recovery.openNamedSQLite, Hydra.Agent.Recovery.prepareNamedSQLite")
Managed recovery (`ManagedExecution`, `ManagedJournal`) atomically binds each consumed launch permission to a unique occurrence, refuses duplicate Starts across replacements, settles holds only on retired-unused permission or retained whole-attempt quiescence, and sweeps unsettled rows at startup. Supervised, remote and PostgreSQL routed adapters (`Executor.managed`, `RemoteExecution.History`, `LaunchAuthority.routed`) require closing admission and verifying drained inventories before release.
:::

:::theorem "remote-executor-correspondence" (parent := "worker-control-implementation") (uses := "worker-retirement-calls, managed-nix-lifetime, fixed-executor-admission") (tags := "open-obligation")
*Open obligation.* Bind grant to run before Start. Arbitrate across aliases. Register routes before granting authority. Charge independent overlapping runs separately. Authenticate scoped samples covering delegated work and delayed starts. Preserve fences through replacement. Claims leave activity uncertain. Hold through drain and durable confirmation. Recover by full binding after lost replies or cleanup.

The {bpref "worker-retirement-calls"}[accepted Start] reaches task handoff even when the reply is lost. The {bpref "managed-nix-lifetime"}[completed executor path] orders a successful admission read before the manager call. Derive the {bpref "managed-worker-recovery"}[history] from actual effects. Prove the protected association existed before use. A retained record alone cannot date its creation. Require one serialized authority across aliases. Copies with identical pins can each issue independently. Establish registration at issue and justify the route through use. A directory update can leave earlier work running at a replaced endpoint.
:::

:::theorem "worker-termination-evidence" (parent := "worker-control-implementation") (uses := "managed-worker-recovery") (lean := "Hydra.Agent.TerminationEvidence.parse_render, Hydra.Agent.TerminationEvidence.render_injective, Hydra.Agent.TerminationEvidence.parseFor_boundActor, Hydra.Agent.TerminationEvidence.parse_rejects_nonTermination")
Typed termination evidence (`Hydra.Agent.TerminationEvidence`) restricts automatic replacement of vanished workers to explicit Pod- or host-termination proofs bound to the expected `WorkerInstance`, with injective bijective wire serialization (`parse_render`, `render_injective`, `parseFor_boundActor`). Timeout, health-check, readiness, liveness, and unreachable tokens fail validation (`parse_rejects_nonTermination`) before consulting or mutating PostgreSQL launch state.
:::

:::theorem "postgres-worker-launch-refinement" (parent := "worker-control-implementation") (uses := "managed-worker-recovery, managed-nix-lifetime, postgres-named-grant-decision, fenced-route-refinement, worker-execution-refinement, worker-termination-evidence") (tags := "open-obligation")
*Open obligation.* Relate grants, claims, occurrences and settlements to one authoritative PostgreSQL history. Across writer changes require a common fence, preserved applied prefix and exclusion of consumed permissions despite partial replies. Relate the {bpref "postgres-named-grant-decision"}[decision and comparison read] to that same history. Permission to launch requires the separate claim. Fixed-writer tests assume retained storage and trusted evidence.
:::

## Running Nix under local supervision

* *Systemd cgroup execution and helper isolation.* `NixExecutionBoundary` runs transient `systemd` units (`--wait`, `ExitType=cgroup`) invoking a pinned build helper (`buildCommand_child`) with remote builders, substitution, build hooks and Nix cgroup management disabled, recording quiescence only after `systemd` confirms an empty build cgroup. Selectorless Kubernetes Services (`kubernetes-managed-builder-endpoints`) route control to one node's build cgroup, and routed pre-entry retries (`routed-worker-pre-entry-retry`) restart only on pending-route expiry.
* *Exclusive hard-link fence and result/failure recovery.* Within the protected execution directory (`ExecutionBoundary.lean`, `ManagedWarmEntry.lean`), `NixExecutionBoundary` arbitrates admission against retirement via an exclusive hard-link decision file (`Linked.hardLink`, `Observed.fences`, `Admitted.ordered_entry`), blocking delayed handoffs even after replacement (`managed-nix-before-admission`). After cgroup join, `Result.Payload.interpret` verifies floating or fixed outputs (`BuildMode.floating_requires_declaration`) and writes immutable version-2 terminal records supporting taskless recovery and replay (`nix-positive-taskless-recovery`, `nix-taskless-claim-order`, `nix-taskless-replay`), while `ledger.terminalJoinedFailure` allows bounded `reconcileManagedPage` to settle nonzero helper exits (`managed-nix-joined-failure`, `managed-worker-terminal-page`, `nix-joined-failure-record`).
* *CPU arbitration and watchdog bounds.* The {ref "cpu-arbitration-deployment"}[Linux arbiter] monitors two registered managed services, spending a single-use lease (`Watchdog.Spent`) before opening a pinned freezer descriptor (`subprojects/hydra-cpu-arbitration/test.py`, {ref "check-cpu-arbitration"}[Linux tests]). Under a monotonic clock with issue delay `issue`, stop deadline `stop`, wakeup `wake`, restore attempt bound `attempt`, retry interval `retry` and failure rank `failures`, cleanup finishes by:

```
max (checked + issue) stop + wake + attempt + failures * (retry + attempt)
```

ensuring eligibility or disappearance once physical lag elapses (`Watchdog.Accepted.unique`, `Watchdog.Progress.finishes`, `Watchdog.WrongPin`), provided the descriptor is not reused and the control handle remains exclusive.

:::definition "managed-local-nix-execution" (parent := "worker-control-implementation") (uses := "managed-worker-recovery, cold-worker-result-correspondence") (lean := "Hydra.Agent.NixExecutionBoundary.supports, Hydra.Agent.NixExecutionBoundary.openExecution, Hydra.Agent.NixExecutionBoundary.buildCommand, Hydra.Agent.NixExecutionBoundary.buildHelper?, Hydra.Agent.NixExecutionBoundary.execute, Hydra.Agent.NixExecutionBoundary.LaunchLedger.readClaim")
The managed local Nix boundary checks the exact grant, ledger binding, durable claim and exclusive filesystem decision before launching a sandboxed `nix` helper inside a transient `systemd` build cgroup (or subreaping local manager). It captures derivation metadata before execution, persists immutable version-2 success or joined-failure transcripts only after whole-group exit (`Result.Payload.interpret`), and reconciles unsettled failures only when `terminalJoinedFailure` policy permits (`reconcileManagedPage`).
:::

:::theorem "managed-nix-lifetime" (parent := "worker-control-implementation") (uses := "worker-retirement-calls, managed-worker-recovery, managed-local-nix-execution, worker-settlement-quiescence, authority-history-safety, worker-start-replay, named-authority-exchange, cold-worker-result-correspondence, reserved-grant-cut-replay") (lean := "Hydra.Agent.SupervisedExecution.checked_quiet_at_effect, Hydra.Agent.RemoteExecution.Launch.capacity, Hydra.Agent.NixExecutionBoundary.completed_admission, Hydra.Agent.NixExecutionBoundary.ManagerReply.authorized")
In a safe launch history, every live execution traces to a unique prior permission issue and consumes a distinct hold covering capacity across overlapping runs (`Launch.capacity`), while an exclusive hard-link decision file prevents delayed handoffs after retirement (`completed_admission`). When a trusted supervisor fence and whole-group join match the exact dispatch and occurrence (`checked_quiet_at_effect`, `ManagerReply.authorized`), settlement frees only that run's capacity while keeping sibling holds charged until their own closure.
:::

:::theorem "cpu-arbitration-refinement" (parent := "worker-control-implementation") (uses := "managed-local-nix-execution, worker-execution-refinement, recording-settled-cpu") (tags := "open-obligation")
*Open obligation.* Tie registration and cgroup lifetime to a grant across replacement. Preserve one spent marker per invocation and exclusive control of its pinned freezer handle. Establish the runtime bounds, independent watchdog progress under controller failure and bounded physical thaw or disappearance. Include suspended work in recovery. Align meter intervals before attribution. Even a correct pause can delay peers through a store lock.
:::

# Scaling a pool of named workers
%%%
tag := "pool-scaling-adapters"
%%%

:::group "warm-pool-implementation"
Worker pool scaling
:::

Scheduling assigns work to stable worker identities, including workers with no Pod. Scaling follows grants. Optional pressure rules can start a standby before assignment.

* *Warm launch gates, PostgreSQL scalers and election.* `WarmPool` serializes turns per worker, keeps baseline and charged workers at one replica, and closes idle nonbaseline workers only at an observed cumulative grant count with zero holds (`warm-worker-launch-gate`, `WarmLedgerPostgres.lean`). Plain managed scalers (`hydra-managed-warm-scaler-postgres`, `ManagedWarmScaler.py`, `kubernetes-warm-postgres-scaler`) advance a writer epoch, refuse to displace controlled-intake or leased fleets, and coordinate failover via `scalerElection` (`electionQuietMs > intervalMs` in `ManagedWarmScalerTakeover`). Kubernetes scaling (`kubernetes-warm-worker-scaling`) pins Deployment UID, sets `hydra.io/activation` on zero-to-one growth, sets `hydra.io/scale-revision` on keep-one/contraction, and checks `Pod -> ReplicaSet -> Deployment` ownership (`Running`, `Ready=True`).
* *Versioned contraction, rebind and readmission.* To exclude delayed contractions (`warm-pool-history`, `warm-pool-commit-safety`, `warm-pool-zero-commit`, `warm-pool-zero-fence`, `warm-pool-deployment-takeover`), every Kubernetes patch carries observed `resourceVersion` and UID (`WarmPool.py`), advancing the version on every change so an earlier zero write fails commit comparison once a successor writes one. Under `TwoPhaseCAS` (`Systemd.install`, `managed-warm-actuator`), a fixed-host systemd actuator holds a permanent `.lock` file across intent observation, PostgreSQL enrollment (`install-managed-host`, `reconcile-managed-host`), synchronous `systemctl` Start/Stop (`managed-warm-host-stop`), and explicit lease handoff (`transfer-managed-host`, `confirm-managed-host` in `managed-warm-lease`).

:::definition "warm-pool-controller" (parent := "warm-pool-implementation") (uses := "headless-named-realization-consumer, postgres-named-capacity-ledger, warm-pool-fleet-turn, warm-pool-inspection-match, destination-publication-authority, worker-execution-authority") (lean := "Hydra.Controller.WarmPool.reconcile, Hydra.Controller.WarmPool.Postgres.Managed.openLedger, Hydra.Controller.WarmPool.Postgres.Managed.Intake.provision, Hydra.Controller.WarmPool.Kubernetes.provider")
The warm-pool controller (`WarmPool.reconcile`) reconciles desired worker replicas per claimant from baseline policy, held charges and pressure signals while enforcing instance-bound launch gates (`WarmPool.Postgres.Managed.openLedger`) and optional controlled intake (`Intake.provision`). Kubernetes and systemd actuators serialize writes with epoch-fenced ledger updates, Deployment UID/version preconditions or locked actuator journals, and read-only inspection (`inspectPrepared`).
:::

:::theorem "warm-pool-turns" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-fleet-turn, worker-settlement-quiescence, named-authority-exchange") (lean := "Hydra.Controller.WarmPool.running, Hydra.Controller.WarmPool.grace, Hydra.Agent.Recovery.Admission.acquired_iff, Hydra.Controller.WarmPool.Kubernetes.readmission")
Each warm-pool turn preserves active service for running instances (`running`), permits idle contraction only after uninterrupted monotonic grace with atomic close at the cumulative grant count (`grace`), and gates launch permission on a fresh instance-bound claim (`acquired_iff`), requiring closure of prior instances before admitting a replacement. Under non-reused provider versions and guarded SQLite/PostgreSQL epochs, readmission (`Kubernetes.readmission`) fences delayed zero-replica patches before reopening the gate for the eligible serving Pod.
:::

## Managed warm worker services, scheduling and input retention

* *Worker packages and execution modes.* `hydra-managed-warm-worker-postgres` runs with `HYDRA_WORKER_INSTANCE` and a private execution lock file, serving `Control`, `RouteCheck` and detached readback (`managed-warm-worker-stock`), while `hydra-managed-warm-worker-postgres-local` runs sandboxed builds via an internal subreaping `ProcessManager` without `systemd` (`ExecutionConfig.joinBuild`). On Kubernetes, {ref "postgres-managed-pod-deployment"}[Pod workers] (`kubernetes-warm-postgres-execution`) bind Pod UID to the launch authority and require fresh Pods for replacement supervisors.
* *Route advertisement, scheduler commands and controlled intake.* Operators and plain fleets advertise serving actors via `refresh-managed-warm` or continuous `advertise-managed-warm` / `advertise-managed-warm-group` (`ManagedWarmRefresh.lean`), challenging the listener's instance-aware `RouteCheck` before locked directory update. `visit-managed-warm` and `schedule-managed-warm` (`--once` or polling with `interval` ms, `admissionBatch` 1..256, `realizationBatch` 1..1024, optional `remotePlanner` and `reserveWhileCold`) recheck enrollment and route gates before each command (`ManagedWarmCommand` / `Owner.command_checked`, `ManagedWarmAdmission.lean`, `ManagedWarmWorkerService.lean`), while `controlledIntake` (`Managed.Intake`) and `Lease.Term` (`managed-lease`) stamp winning grant transactions with the current intake revision and holder term.
* *Advertised input staging and cleanup.* When `advertisedDerivationCaches` is configured (with optional `importAdvertisedSignatures`), fresh Start transfers and verifies the advertised closure, roots inputs in the local registry (`retained_start`), and frees roots (`--retry-inputs`) only after unused retirement or confirmed execution quiescence (`DerivationReplica.lean`).

:::definition "managed-warm-worker-service" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, managed-local-nix-execution, managed-nix-lifetime, worker-cache-start, postgres-named-grant-decision") (lean := "Hydra.Controller.WarmPool.Postgres.Managed.ScopedPool.openWorker, Hydra.Agent.NixExecutionBoundary.ExecutionConfig.joinBuild, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.runOnce, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.runOnce")
The managed warm worker service opens one scoped PostgreSQL pool and protected execution directory per claimant (`ScopedPool.openWorker`, `joinBuild` for subreaping local builds), exposing `Control`, `RouteCheck` and instance-bound claim readback. Companion `hydra-scheduler-postgres` subcommands drive bounded admission (`PostgresAdmission.ManagedWarm.runOnce`), held visits (`ManagedRealizationConsumer.Postgres.ManagedWarm.runOnce`), controlled intake, directory advertisement and read-only historical observation.
:::

:::theorem "managed-warm-input-retention" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, managed-warm-worker-service, worker-cache-start, postgres-first-report-admission, named-sender-delivery, fixed-executor-admission, worker-instance-check-exchange, worker-control-exchange, postgres-named-grant-decision") (lean := "Hydra.Protocol.NamedAuthority.retained_start, Hydra.Controller.WarmPool.Postgres.Managed.refreshed, Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_checked, Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Target.granted")
Fresh Start on an advertised profile roots the staged derivation inputs in the local registry before consuming the occurrence claim, cleaning up only on permanent unused retirement or verified quiescence (`retained_start`). Managed refresh (`refreshed`), command routing (`Owner.command_checked`) and managed registration admission (`Target.granted`) check the pinned history, claimant, admitted instance and eligibility policy under lock before advertising endpoints, dispatching worker commands or committing grants.
:::

## Metering, baseline relay and warm-pool correspondence

* *Systemd baseline export and pressure lanes.* `SystemdBaseline` samples one unit's cgroup (`--allow-memory-only` fallback on missing CPU counters, calibrated Unix millisecond endpoint and cgroup epoch pinning in `RealizationTelemetry.lean`). `WarmPool.Pressure` partitions the fleet into balanced lanes (`lanes_balanced`), evaluates minimum-duration positive rate rules above the elapsed watermark (`accepted_iff`), and resets idle grace on extra-target turns.
* *gRPC sampling and atomic file relay.* A dedicated `Baseline.Producer` samples outside the lock and serves 32-byte challenged `Baseline.Grpc` replies (<= 16 KiB protobuf). `Baseline.Relay` (`relayOnce`) verifies monotonic CPU counters, nondecreasing UTC, strictly advancing elapsed end and <= 65,536-byte atomic file rename before the scheduler reads the published pair (`Relay.publication`).

:::theorem "warm-pool-pressure-evidence" (parent := "warm-pool-implementation") (uses := "queue-recording-forecast, phase-measurement-source, authority-call-exchange") (lean := "Hydra.Controller.Planning.SystemdBaseline.accepts_iff, Hydra.Controller.WarmPool.Fleet.lanes_balanced, Hydra.Controller.WarmPool.Pressure.accepted_iff, Hydra.Controller.Planning.Baseline.Relay.publication")
Baseline export accepts only matching cgroup epochs with advancing elapsed time and nondecreasing CPU counters (`SystemdBaseline.accepts_iff`). Fleet pressure partitions workers into balanced lanes (`lanes_balanced`), triggers an uncharged standby only when a relay-published baseline pair (`Relay.publication`) meets duration, rate, age and watermark bounds against active source demand (`Pressure.accepted_iff`), and prevents replay of consumed intervals via the retained elapsed watermark.
:::

:::theorem "warm-pool-roster-and-host-group" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, managed-warm-worker-service") (lean := "Hydra.Controller.WarmPool.Postgres.expandClaimants_mem_left, Hydra.Controller.WarmPool.Postgres.expandClaimants_rejects_overlap, Hydra.Controller.SchedulerPostgresHost.Group.held_never_closed, Hydra.Controller.SchedulerPostgresHost.Group.duplicate_member_claimants_rejected")
Online logical-slot expansion (`WarmPool.Postgres.expandClaimants` and `WarmPool.Postgres.Managed.expandRoster`) rejects overlapping, duplicate, or empty claimant additions (`expandClaimants_rejects_overlap`) and preserves all existing fleet members (`expandClaimants_mem_left`) and admitted holders while bumping the warm fleet epoch. The elected multi-host lifecycle controller (`PostgresHostGroup`) rejects duplicate member claimants (`duplicate_member_claimants_rejected`) and never closes a currently held claimant (`held_never_closed`), updating idle or closed gates only under an active elected epoch.
:::

:::theorem "batched-sql-equivalence" (parent := "warm-pool-implementation") (uses := "durable-queue-admission, sql-completion-adapters") (lean := "Hydra.Evaluator.Journal.Batch.appendBatch_eq_appendSeq, Hydra.Realization.Registration.Batch.ensureBatch_append, Hydra.Controller.Notifications.Batch.recordBatch_append, Hydra.Controller.Notifications.Batch.acknowledgeBatch_append")
The abstract batch specification for evaluation report journals matches sequential appends (`appendBatch_eq_appendSeq`), and the abstract batch specifications for realization intent registration (`ensureBatch_append`) and notification journal recording and acknowledgement (`recordBatch_append`, `acknowledgeBatch_append`) satisfy list-append homomorphism laws matching chunked execution.
:::

:::theorem "blocking-reason-completeness" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, sql-completion-adapters") (lean := "Hydra.Reservation.State.diagnose_isEmpty_iff_admissible, Hydra.Reservation.State.reserve_succeeds_iff_diagnose_isEmpty, Hydra.Completion.ResourceReservation.diagnoseNamedDemand_isEmpty_iff, Hydra.Controller.WarmPool.diagnoseHostMember_isEmpty_iff")
Blocking-reason diagnostics are sound and complete across reservation admission (`diagnose_isEmpty_iff_admissible`, `reserve_succeeds_iff_diagnose_isEmpty`), named-capacity demand snapshots (`diagnoseNamedDemand_isEmpty_iff`), and warm-pool host readiness (`diagnoseHostMember_isEmpty_iff`): diagnostics are empty exactly when the underlying operation or launch gate is admissible.
:::

:::theorem "local-worker-input-retention" (parent := "worker-control-implementation") (uses := "managed-warm-input-retention, managed-local-nix-execution") (lean := "Hydra.Agent.LaunchScope.Preparation.InputRetention.retainsLocalInputs_direct, Hydra.Agent.LaunchScope.Preparation.InputRetention.retainsLocalInputs_of_localStore")
Local input retention pins `expected.derivationPath` through physical quiescence not only for `.direct` cache profiles (`retainsLocalInputs_direct`), but also for `.managed` and local `.none` profiles sharing one local store (`retainsLocalInputs_of_localStore`), preventing pre-build garbage collection of staged derivations.
:::

:::theorem "host-group-registration-and-iets-determinism" (parent := "warm-pool-implementation") (uses := "warm-pool-roster-and-host-group, managed-warm-input-retention") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.reopen_admits_verified_worker, Hydra.Controller.SchedulerPostgresHost.Group.unconfirmed_live_never_reopens, Hydra.Evaluator.IetsStats.canonicalizeReportJson_ignores_stats, Hydra.Evaluator.IetsStats.decodeReport_canonicalizeReportJson")
Under `PostgresHostGroup`, reconciliation reopens an unheld, non-draining gate only for a route-confirmed live `WorkerInstance` (`reopen_admits_verified_worker`) and never reopens when liveness is unconfirmed (`unconfirmed_live_never_reopens`). Under deterministic `iets` report canonicalization, removing volatile `stats` leaves canonical report bytes independent of producer telemetry (`canonicalizeReportJson_ignores_stats`) and preserves the decoded `Iets.Report` (`decodeReport_canonicalizeReportJson`).
:::

:::theorem "warm-pool-correspondence" (parent := "warm-pool-implementation") (uses := "warm-pool-controller, warm-pool-turns, managed-warm-worker-service, managed-warm-input-retention, warm-pool-pressure-evidence, warm-pool-inspection-match, warm-pool-fleet-turn, named-authority-exchange, worker-execution-refinement, host-capacity-intent, warm-pool-roster-and-host-group") (tags := "open-obligation")
*Open obligation.* Identify inspected histories and prove read-only observation. Derive ordered histories from {bpref "warm-pool-turns"}[projected turns], SQLite enrollments, claims and provider writes across uncertainty and restart. Charge all pending permissions and attempts. Justify version, readiness and template transitions. Restrict deletion to intended old instances. Bind permission issue through use to the current worker and SQL history. Establish the {bpref "warm-pool-turns"}[retained gate and matching claim] at handoff. Cover delayed calls reaching old listeners and competing claims between {bpref "named-authority-exchange"}[replacement] permission and dispatch reads. Attribute and preserve imported or reused inputs. Account for repeated staging by superseded Pods and daemon work surviving worker loss.

For Deployment takeover, match each ledger and epoch to the same complete roster. Establish that every writer follows this protocol, that neither history rolls back and that Kubernetes compares the pinned UID and version at commit. Show how each installation acknowledgment witnesses the change in the comparison theorem.

For the {bpref "managed-warm-worker-service"}[scoped worker Pod], connect the trusted launch identity to the scaler’s admitted Pod and the directory’s serving endpoint. Exercise a stale process during the current Pod’s hold. Exclude delegated execution and reconcile loss before durable join separately from a normally completed occurrence.

For elastic host capacity, authenticate the caller, provider receipt and host incarnation. Recheck the retained intent when committing membership. Delay a previously submitted scaling call across takeover. Checking the owner before sending the call still permits late effects. Fence or reconcile outstanding provider writes before the successor can act.

The {bpref "warm-pool-turns"}[charged turn] covers a charge already observed. A new grant after an idle close can still precede a delayed zero write before the version fence. Excluding even a desired zero during that new hold requires ordering grants against provider commits or fencing the pending write. Another demand read alone leaves a gap.

For {bpref "warm-pool-turns"}[conditional zero], align the slot history with the actual SQLite transactions and serialize gate effects through reply loss. A Deployment read and a later Pod list can straddle another writer’s scale-down. Justify readiness at use and keep all provider writers within the protocol.

For {bpref "warm-pool-turns"}[fixed-host stop], show that the observed actuator lifetime and acquired writer epoch continue to govern the actual unit and ledger through the manager effect. Show that suspending intake preserves service for existing grants and that withdrawal waits for whole-attempt quiescence. For {bpref "warm-pool-controller"}[explicit holder handoff], connect the {bpref "warm-pool-turns"}[term comparison] to the actual transaction and manager histories. Establish the external fence over the former host controller, admission scheduler and outstanding manager effects. Require positive readback after an uncertain transfer and preserve the confirmed successor through the next admission.

For each {bpref "managed-warm-worker-service"}[managed scheduler pass], match the reopened registration and ledger histories to their persisted cursors across restart. Pair concurrent turns with requests and replies. Justify pressure population, clocks and restart continuity. Match network exchanges and file reads to writes across publication failure, stale reads and lost replay state. Prove service under explicit provider, routing, retry and settlement assumptions.
:::
