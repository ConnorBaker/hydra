import HydraElasticityLaws.HostCapacity.Hosted
import HydraElasticityPostgresLaws.Managed.Registration
import HydraElasticityPostgresLaws.Managed.Service
import HydraElasticitySchedulerPostgresLaws.GroupFleet.Inspection
import HydraElasticitySchedulerPostgresLaws.WarmPool.Expanded
import HydraElasticitySchedulerPostgresLaws.WarmPool.Incident
import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import HydraQueueLaws.DurableQueue.EvaluationProgress
import HydraQueueLaws.GroupEvaluationBudget.Coverage
import HydraQueuePostgresLaws.FleetObservation
import HydraQueuePostgresLaws.GroupEvaluationBudget.Handoff
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.GroupExpansion
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraQueuePostgresLaws.Progress
import HydraQueuePostgresLaws.Setup
import HydraSystemLaws.Delivery.ManagedPublication.IndependentReader
import HydraSystemLaws.Delivery.ManagedPublication.LateCompletion
import HydraSystemLaws.Delivery.ManagedPublication.Sustained
import HydraSystemLaws.EvaluationRpc.GroupedPages
import HydraSystemLaws.Execution.DatabaseFailover
import HydraSystemLaws.Execution.DeployedConformance
import HydraSystemLaws.Execution.ReplicatedController
import HydraSystemLaws.Execution.WorkerHandoff
import HydraWebGatewayLaws.Jobsets.NativeAttribution.HistorySession
import HydraWebGatewayLaws.Jobsets.ScopedRegistration
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Recovery across authorities" =>
%%%
tag := "recovery-across-authorities"
%%%

After a lost reply, what may the next caller do? A session limits the next message. Authority comes from the installed writer and the history it protects. An earlier successful reply is not a new permission.

Read each theorem with its premises. Each *open* definition names an acceptance test in Lean, not a proved property of the implementation. Some deliberately exclude behavior the adapter still permits. Supply observations from the same execution, including hidden commits, every live writer and later effects. A process exit, timeout or partition is never that evidence.

The review register in `docs/plans/recovery-contracts.md` identifies the owners, paths, distinguishing controls and external obligations. The {ref "completion-plan"}[completion plan] lists the open claims.

# May this installation continue?

:::group "recovery-installation"
May this installation continue?
:::

:::theorem "installation-call-order" (parent := "recovery-installation") (uses := "postgres-named-capacity-ledger") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.precommitted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.applyInterrupted, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.distinctInterruptions, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.verifiedBeforeResume")
Managed intent precedes source and ledger. A source transaction that committed before its reply was lost can leave the same prefix as a ledger transaction that rolled back. The interrupted calls differ. Verification failure stops continuation.
:::

:::theorem "installation-identity-check" (parent := "recovery-installation") (uses := "installation-call-order") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.plannedMatch, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.replacementControl, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.wrongLookup, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.recovered")
Where pinned, compare system, name and database OID. Replacing only the OID defeats the original match. A recovered payload passed the request comparisons; changed kind or intent cannot authorize that receipt.
:::

:::definition "installation-crash-replay" (parent := "recovery-installation") (uses := "installation-identity-check") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.InterruptedRetry, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.InterruptedRefusal, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.LostReceipt, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.CommittedRedirect")
*Open.* Require the original plan, independently drained effects and one exact receipt after restart. An empty replacement for the only database holding an intent may appear uninitialized. That is not authenticated refusal. Equal pins cannot identify a fork of the history. Withhold continuation without independent continuity.
:::

:::theorem "attachment-preflight" (parent := "recovery-installation") (uses := "installation-identity-check") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.attachmentGate, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.attachChecked, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.preflightStops, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.pooledPreflight")
Omission inherits the barrier. Explicit conflicts fail its gate. A failing preflight prevents application, not necessarily every hook effect. Presence of a shared budget is weaker than agreement on policy and lane.
:::

:::definition "attachment-no-write" (parent := "recovery-installation") (uses := "attachment-preflight") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.CorrectedAttachment, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.RejectPooledAttachment")
*Open.* Compare identities, dumps, intents and receipts across both mismatch directions. The original installation must replay, and changing only the flag must allow one attachment. The separate pooled incompatibility check is required before writes, not merely at eventual enrollment.
:::

:::theorem "migration-seeding" (parent := "recovery-installation") (uses := "group-charge-reindexing") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.activationSeed_exact, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.activationSeed_gap, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.sameConfigRetry, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.guardBeforeMigration")
Seed new claimants. For `19 → 19,20` this does not reconstruct a missing row for 19. A same-configuration retry after the roster switch can skip insertion. A schema probe failure prevents migration.
:::

:::theorem "migration-caller-history" (parent := "recovery-installation") (uses := "migration-seeding") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.callerReplay, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.reindexChargeVector_descriptor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.returnedTargets, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.aliasSubstitution")
Preserve recorded proposal answers and validated reindexed charges under their stated hypotheses. The returned receipts preserve each lane’s own destination while updating its rule and limits. Sharing a protected history does not make service aliases interchangeable.
:::

:::definition "migration-commit-cuts" (parent := "recovery-installation") (uses := "migration-caller-history") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.ActivationUpgrade, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.MigrationCut, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.MigratedInventory, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.HistoricalChild")
*Open.* Require complete closed openings or early refusal, including older barrier schemas. Check pending and answered calls, retained holds, protected cursors, policy chain and original child through the managed commit and every lane retry. The operator must pin the complete roster and allowed aliases. This is not live resize.
:::

:::theorem "historical-transfer-check" (parent := "recovery-installation") (uses := "migration-caller-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.authenticated")
A successful admission check reads a singleton registration page with the cited attempt and observes the selected item and child key. This implication does not grant permission from inspection alone.
:::

:::theorem "recorded-successor-discovery" (parent := "recovery-installation") (uses := "migration-caller-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.identified, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.requested")
Point discovery returning a transfer reconstructs the original request and the same replacement token. A live transfer match, or a definite mismatch followed by successful history lookup with the renderer supplied, precedes the recorded assignment-one comparison. These are ordered adapter observations, not a joint SQL snapshot or fresh launch authority.
:::

:::definition "historical-child-transfer" (parent := "recovery-installation") (uses := "historical-transfer-check, recorded-successor-discovery, migration-commit-cuts") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.HistoricalChild, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.HistoricalTransfer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.RejectHistorical")
*Open.* After cutover require the same migrated link, original trigger, producer, renderer, selected item and key at recovery, inspection and the scheduler’s transfer check. Reject changed or unavailable predecessor evidence. Seeing the child is not authorization to transfer it.
:::

# Which observation survived the outage?

:::group "recovery-reads"
Which observation survived the outage?
:::

:::theorem "recovered-trigger-identity" (parent := "recovery-reads") (uses := "jobset-registration-protected-replay") (lean := "Hydra.Web.Jobsets.NativeAttribution.fresh_handle, Hydra.Web.Jobsets.NativeAttribution.protected_handle, Hydra.Web.Jobsets.NativeAttribution.no_fresh_retry, Hydra.Web.Jobsets.NativeAttribution.lookup_refusals")
Recovery is a lookup, not a fresh submission. Given the same audited writer history, a committed acceptance excludes another fresh acceptance even when its reply was lost. Check the original token, force, epoch and invocation.
:::

:::theorem "gateway-outage-projection" (parent := "recovery-reads") (uses := "recovered-trigger-identity, jobset-gateway-exchange") (lean := "Hydra.Web.Jobsets.NativeAttribution.OutageReads.coverage, Hydra.Web.Jobsets.NativeAttribution.OutageRead.status, Hydra.Web.Jobsets.NativeAttribution.OutageReads.exchangeAt, HydraWebGateway.ManagedWarm.successor_fallback")
Given the ordered outage observations, both gateways cover each of three registrations in both phases. The command-indexed checked detail has a projected exchange. After a cut, retry requires a new invocation. Terminal fallback can use a historical policy; pending successor inspection still needs current decoding.
:::

:::theorem "journal-outage-control" (parent := "recovery-reads") (uses := "gateway-outage-projection") (lean := "Hydra.Web.Jobsets.ScheduledRead.FailedPull.inspected, Hydra.Web.Jobsets.ScheduledRead.missing_route_error, Hydra.Web.Jobsets.ScheduledRead.JournalBranch.unique_route")
An absent evaluator route can produce an error without a transport call. To count as the offline observation, require a unique route and the assigned producer’s first page request, with the same transport error through the reader and inspection. The deployment still owes wire attribution.
:::

:::theorem "shared-invocation-owners" (parent := "recovery-reads") (uses := "scoped-jobset-registration") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin.shared_iff, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin.apart_disjoint, HydraWebGateway.ManagedWarm.portfolio_separated")
The shared invocation check passes exactly when every pair selects distinct assigned owners of the same ordered manifest. Their inclusive ranges are disjoint. The scheduler checks all lanes, even without a shared budget. In an accepted gateway portfolio the resulting allocations of any two successfully assigned members are disjoint if they share a configured journal (original or successor in either role) or realization ledger. Sharing is not transitive: the first and last of three lanes can reuse an owner when only their respective neighbors share a journal. Equal endpoints with crossed owners are not sufficient.
:::

:::definition "protected-gateway-observations" (parent := "recovery-reads") (uses := "gateway-outage-projection, shared-invocation-owners") (tags := "open-obligation") (lean := "Hydra.Web.Jobsets.NativeAttribution.OutageReads, Hydra.Web.Jobsets.NativeAttribution.ProtectedAcceptances, HydraWebGateway.ManagedWarm.GroupedReadRefinement")
*Open.* Prove the read and commit audits complete. Check all twelve occurrences, including exact worker evidence. Preflight does not prove that two services installed the checked manifest or retained their original databases.
:::

:::theorem "strict-assignment-bracket" (parent := "recovery-reads") (uses := "managed-warm-selection-recovery") (lean := "Hydra.Controller.SchedulerPostgresHost.GroupFleet.bracketed, Hydra.Controller.SchedulerPostgresHost.Group.laterGeneration, Hydra.Controller.SchedulerPostgresHost.Group.obligations_perm, Hydra.Controller.SchedulerPostgresHost.Group.journal_erased")
A successful strict inspection reads the same trigger stamp and child on both sides of the ledger query and checks the printed identity. Demand counts every generation: one binding with successful generation zero and pending generation one contributes one pending, independent of row order. The six route fields omit the evaluator journal.
:::

:::definition "bounded-group-observations" (parent := "recovery-reads") (uses := "strict-assignment-bracket") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.GroupFleet.SingleSelection, Hydra.Controller.SchedulerPostgresHost.Group.Capacity")
*Open.* The SQL reader must reject extra trigger rows across scopes, bindings or generations without a partial report. Require the pinned pulse, counts and complete bounded directory projection at one statement. Absent bindings mean no measurement. More than 4096 roles must not produce a truncated success. Gate reads and probes are separate.
:::

:::theorem "guarded-observation-client" (parent := "recovery-reads") (uses := "sql-completion-adapters") (lean := "Hydra.Controller.WarmPool.Postgres.Service.branch, Hydra.Controller.WarmPool.Postgres.Service.guarded, Hydra.Controller.WarmPool.Postgres.Service.observation, Hydra.Controller.WarmPool.Postgres.Service.ReachedSql.refuses")
The selected client does not retry a failed transaction on the other route. Primary guard submission and restricted reads are distinct. The latter request read-only primary, refusal of filtered rows and a statement timeout. An authenticated server-side refusal propagates through the scaler storage call.
:::

:::definition "authenticated-observation" (parent := "recovery-reads") (uses := "guarded-observation-client") (tags := "open-obligation") (lean := "Hydra.Controller.WarmPool.Postgres.Service.RemotePrimary, Hydra.Controller.WarmPool.Postgres.Service.ReachedSql")
*Open.* The operator must identify the peer and writer epoch on the actual connection, including pooled reuse. On an empty database, distinguish reaching a server-side SQL refusal from failing to connect. A statement timeout is not a whole-call deadline.
:::

# What protects another grant?

:::group "recovery-coverage"
What protects another grant?
:::

:::theorem "handoff-caller-session" (parent := "recovery-coverage") (uses := "authority-call-exchange, group-evaluation-budget") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.fresh_projects, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.Issued.alternatives, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.Observed.caller")
For a fresh pooled takeover, one candidate supplies the lease, generated lane statement and finalization coordinates. Project this three-role exchange to coordinator, managed writer and lane. At the caller, the same cut can precede or follow application. This is not SQL atomicity across databases.
:::

:::theorem "takeover-fence-origin" (parent := "recovery-coverage") (uses := "handoff-caller-session") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.Attribution.evidence, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.issued")
The pooled fresh call uses the original trigger and producer. Its retirement evidence comes from the actual resolver before staging: journal arbitration with the stated checks, or the rendered external attestation. Authentication and physical exclusion are not consequences of rendering.
:::

:::theorem "hold-coverage-induction" (parent := "recovery-coverage") (uses := "handoff-caller-session") (lean := "Hydra.Controller.GroupEvaluationBudget.Cut.Step.preserves, Hydra.Controller.GroupEvaluationBudget.Cut.bracket, Hydra.Controller.GroupEvaluationBudget.Cut.bounds, Hydra.Controller.GroupEvaluationBudget.Cut.withinPolicy")
Derive coverage of exact committed and still-possible charges by induction from an empty obligation set. With unique keys, flat swaps and exclusive local replacement, inject live rows into effective bills. One injection bounds both lane counts and per-resource sums. To bound admission the managed state must also fit policy.
:::

:::theorem "lease-removal-continuations" (parent := "recovery-coverage") (uses := "hold-coverage-induction") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.Next.preserves, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.waitForResolution, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.survivor, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.cleanup")
A continuation is indexed by this invocation, caller phase, staged pair and managed comparison. No destructive continuation is available after loss of the sole token’s reply while its write remains possible. A surviving token or definitive absence of obligations permits safe cancellation under the respective conditions.
:::

:::theorem "managed-coverage-limits" (parent := "recovery-coverage") (uses := "lease-removal-continuations") (lean := "Hydra.Controller.GroupEvaluationBudget.Cut.last_token_gap, Hydra.Controller.GroupEvaluationBudget.Postgres.WriterCuts.safety, Hydra.Controller.GroupEvaluationBudget.Postgres.WriterCuts.inflight, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.AfterLoss.noLast")
Removing the sole token can uncover the successor. Given faithful writer cuts and pending permissions, even an unanswered operation stays covered. A later commit precludes an earlier last-token removal only under the actual removal correspondence.
:::

:::theorem "billing-commit-granularity" (parent := "recovery-coverage") (uses := "managed-coverage-limits") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.ManagedBatch.path, Hydra.Controller.GroupEvaluationBudget.Postgres.Billed.unique, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.Removal.continuation, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.twoTokens")
One managed commit may have a finite internal explanation without any intermediate admission opportunity. Keep all active lease rows, not just charges. Given the actual removal audit, derive a safe continuation from independent pending-writer and local facts or a surviving lease. Deleting both tokens is not equivalent to cancelling one.
:::

:::theorem "retiring-billing-batches" (parent := "recovery-coverage") (uses := "billing-commit-granularity") (lean := "Hydra.Controller.GroupEvaluationBudget.acquire_retired, Hydra.Controller.GroupEvaluationBudget.Cut.retirement, Hydra.Controller.GroupEvaluationBudget.Cut.retirement_pressure, Hydra.Controller.GroupEvaluationBudget.Cut.leases_preserve")
A retained inactive comparison cannot grant again. For ordinary retired keys with no remaining rights and matched swap finalizations, derive the exact surviving rows and coverage from the initial cut. With pairing, no resource sum or effective lane count increases. Changing only tokens preserves both. Restoration of a missing legacy row and cancellation are not retirement batches.
:::

:::theorem "checked-lease-revocation" (parent := "recovery-coverage") (uses := "lease-removal-continuations") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.cancel_order")
The cancellation continuation receives the same writer, predecessor, successor and token. Its managed call follows both the veto reply and a separate observation of that veto with no local comparison, including when the managed reply fails. This proves call order, not durability or exclusion.
:::

:::definition "managed-writer-correspondence" (parent := "recovery-coverage") (uses := "managed-coverage-limits, retiring-billing-batches, checked-lease-revocation") (tags := "open-obligation") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.WriterCuts, Hydra.Controller.GroupEvaluationBudget.Postgres.Pending, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.AfterLoss, Hydra.Controller.GroupEvaluationBudget.Postgres.Repair")
*Open.* Require every actual commit and late effect to project to an allowed step or a managed-only batch. Managed fit and pairing are separate obligations. Check released comparisons, missing legacy successors, terminal absences and immutable vetoes across writer replacement. The former stale fifth charge and equal counts covering different keys are regression controls, not evidence about physical Starts.
:::

:::definition "managed-billing-actions" (parent := "recovery-coverage") (uses := "managed-writer-correspondence") (tags := "open-obligation") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.Acquisition, Hydra.Controller.GroupEvaluationBudget.Postgres.Staging, Hydra.Controller.GroupEvaluationBudget.Postgres.Cancellation, Hydra.Controller.GroupEvaluationBudget.Postgres.Completion")
*Open.* The database adapter must preserve canonical demand, caller leases and exact predecessor and successor identity, including on error. A failed local transaction reply does not establish rollback. Prove that every possible submitter uses the correct locked lane, sees a committed veto, and keeps its permission until exclusion or definitive completion.
:::

:::definition "funded-lease-observations" (parent := "recovery-coverage") (uses := "managed-billing-actions, checked-lease-revocation") (lean := "Hydra.Controller.GroupEvaluationBudget.Cut.LeaseChange, Hydra.Controller.GroupEvaluationBudget.Postgres.Funded, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.CheckedVeto, Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff.VetoOrder")
The funded caller needs a separately billed successor, not a swap. Require its token on acquisition and retain the exact comparison even after release. A fenced withdrawal preserves other callers; the last withdrawal needs an idle key. These definitions refine the open writer checks above. A visible token alone does not prove permission.
:::

:::theorem "roster-coverage-boundary" (parent := "recovery-coverage") (uses := "scheduler-progress, group-evaluation-budget") (lean := "Hydra.Controller.DurableQueue.PagePosition.even_roster_misses, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.unfiltered, Hydra.Scheduler.Snapshot.plan_all_singletons, Hydra.Controller.DurableQueue.HeldRound.scheduled")
Two advancing cursors can forever miss half an even roster if their filters are coupled. The ordinary grouped branch uses the whole local plan. When each request offers one alternative and the aggregate fits, the checked local plan selects them all in order. Distinct request IDs follow from schema validation. Scheduling each held task is not executing it.
:::

:::theorem "saturation-control" (parent := "recovery-coverage") (uses := "roster-coverage-boundary") (lean := "Hydra.Controller.GroupEvaluationBudget.ninth_after_release, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.no_old_launch, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.late_effect, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.submitted_within")
For the specified fresh unit charges and no swaps or lane cap, one release permits the ninth acquisition. Old launches do not demonstrate new service. The callback result assumes actual dispatch and communication; retained late effects defeat a claim of no previous attempt.
:::

:::definition "roster-physical-opportunities" (parent := "recovery-coverage") (uses := "saturation-control") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.TaskService, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.RosterCoverage, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.WaitingNinth, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconciler.ActivationEvidence")
*Open.* Relate winning visits, enrollment, actual held tasks and fresh journal evidence to independent launch records. Enrollment and saturation can occur on different turns. Check eight held producers and one waiting, then release and launch without changing seven neighbors. A claimant-level scaler sample alone cannot identify a child.
:::

:::theorem "nullable-backlog" (parent := "recovery-coverage") (uses := "roster-coverage-boundary") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.count_json, Hydra.Controller.GroupEvaluationBudget.Postgres.measured_zero, Hydra.Controller.GroupEvaluationBudget.Postgres.wrong_reader, Hydra.Controller.GroupEvaluationBudget.Postgres.registry_failure")
A measured zero is not an unavailable count. A missing or mismatched reader does not authorize reporting zero. Persistent registry failure cannot produce a measurement. Labels do not authenticate a connection.
:::

:::definition "backlog-correspondence" (parent := "recovery-coverage") (uses := "nullable-backlog") (tags := "open-obligation") (lean := "Hydra.Controller.GroupEvaluationBudget.Postgres.BacklogExact, Hydra.Controller.GroupEvaluationBudget.Postgres.InspectionFailure")
*Open.* For each lane audit its actual registry and ledger reads separately. Prove correct rejection or unavailable count on the failed route, preserving every known count. Two successful reads are not an atomic backlog snapshot.
:::

# When is an evaluation finished?

:::group "recovery-evaluation"
When is an evaluation finished?
:::

:::theorem "grouped-page-exchange" (parent := "recovery-evaluation") (uses := "remote-evaluation-page-session") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.grouped_page, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.grouped_progress, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.grouped_cut, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.grouped_rows")
A successful grouped pull supplies an indexed session message and both projections of the same exchange. The raw response and the cursor with an inherited seal differ. A short page may end a visit even when the session permits another pull. A failed call gives no evidence of remote rollback.
:::

:::theorem "grouped-page-service" (parent := "recovery-evaluation") (uses := "grouped-page-exchange") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.protected_readback, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.recurrent_progress, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.recorded_progress")
Under protected history and qualified reads, each covered report agrees byte for byte. Recurring positive reads below the retained frontier give advancing candidates. Distinct scheduled occurrences additionally require ordered invocation evidence.
:::

:::definition "grouped-page-provider" (parent := "recovery-evaluation") (uses := "grouped-page-service") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.QualifiedPages, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.OrderedPulls, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.ParallelPrefix")
*Open.* The provider owes positive progress on unread rows, the same original attempt and stable prefix under restart, sharding and replay. The scheduler owes recurring service. Reusing the same successful observation at every index does not establish distinct visits.
:::

:::theorem "selection-before-marker" (parent := "recovery-evaluation") (uses := "named-report-checkpoint, grouped-page-exchange") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.firstAcrossPages, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.selectedBeforeEnd, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.selectedBeforeSeal, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.openNotSealed")
The first selected row can be the resume point even if a tail remains. Selecting ordinal 127 before the marker is known can leave `128/open`. This is not `128/128`. A completed evaluation, a drained cursor and an enrolled child are different observations.
:::

:::theorem "grouped-child-binding" (parent := "recovery-evaluation") (uses := "selection-before-marker") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.firstBinding, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm.groupWrite, Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation.groupAssociation, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.differentReleaseCuts")
Successful grouped registration exposes the original binding and the ordered write and comparison witnesses. Checkpoint and child evidence cannot replace the independent release observation. An old binding is not permission for a second enrollment.
:::

:::definition "sealed-group-checkpoint" (parent := "recovery-evaluation") (uses := "grouped-child-binding") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.SealedDelivery, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.LostFirstPage, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.SelectedLast, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.LateReport")
*Open.* Distinguish interruption at resolution, at release, and after a first append whose reply disappeared. Require the independent transition counts, complete committed prefix and exact selected child or no match on replay. Keep 127, 128 and 129 rows, including selected-last before seal. A repaired read is not evidence that the previous visit delivered.
:::

:::definition "open-producer-holds" (parent := "recovery-evaluation") (uses := "grouped-child-binding") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.BeforeReport, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.OpenRetention, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.PriorHolds, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Reconcile.FirstDelivery")
*Open.* Do not infer death from silence after Start, Begin or first selection. An ordinary, non-probing visit to an open, bound attempt does not issue Start. Check the exact old holds while new work progresses under available capacity. A child may succeed while the original producer still requires a charge.
:::

:::theorem "transfer-prefix-disposition" (parent := "recovery-evaluation") (uses := "pinned-transfer-recovery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.takeoverPrefix, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.evidenceRequired, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.dispositionRequired, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.emptySuffixAllowed")
Inspect the unselected prefix and require the stated predecessor evidence. Settlement needs repair or an explicit absent-ticket test. An empty suffix may pass the gate without comparing the replacement’s first row. It does not establish prefix equality.
:::

:::definition "producer-handoff-history" (parent := "recovery-evaluation") (uses := "transfer-prefix-disposition, managed-billing-actions") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.FencedTransfer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.FencedProducer, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.RefuseSelected, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.AbandonedSelection")
*Open.* Only an unselected predecessor qualifies for the specified takeover. Exclude its delayed entry after fencing. For a selected abandoned predecessor preserve the original child and retirement evidence; do not transfer it as new work. The ordinary and pooled paths have different writer obligations.
:::

:::definition "successor-recovery-order" (parent := "recovery-evaluation") (uses := "transfer-prefix-disposition") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.TerminalDelivery, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.NoTicket, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.PassiveRepair, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement.InFlight")
*Open.* Check the original and replacement journals independently. Require frozen prefix agreement or refusal, not suffix agreement alone. Observe delivery before any corrective call. Include a stale visitor overtaken by a late winner, separate explicit settlement and a reply lost during repair.
:::

:::definition "drain-listener-boundary" (parent := "recovery-evaluation") (uses := "evaluation-start-session") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Listener.Drain, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Listener.Detached, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Listener.PinnedRetry, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Listener.StaleInstance")
*Open.* Authenticate the exact listener and epoch. A drain can exclude entry on that listener without stopping already detached work. A replacement must reject the old identity without closing itself. Do not substitute a partition for a drain.
:::

# Who may grant or start?

:::group "recovery-workforce"
Who may grant or start?
:::

:::theorem "indexed-member-errors" (parent := "recovery-workforce") (uses := "warm-pool-fleet-turn") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.indexed, Hydra.Controller.SchedulerPostgresHost.Group.rendered, Hydra.Controller.SchedulerPostgresHost.Group.duplicate_member_claimants_rejected")
Parsing keeps each independent field diagnostic at the original member index, including when the full configuration fails. A well-formed roster still needs the separate claimant uniqueness check.
:::

:::theorem "hosted-member-evidence" (parent := "recovery-workforce") (uses := "warm-pool-controller") (lean := "Hydra.Controller.HostCapacity.current, Hydra.Controller.HostCapacity.stale, Hydra.Controller.HostCapacity.stopped, Hydra.Controller.HostCapacity.noTermination")
Independent provider authorization and acknowledgment of the current positive intent support membership at that cut. An old intent cannot survive supersession by repeating the desired count. A fixed-host stop decision and attested termination are distinct; even a well-formed token alone is insufficient.
:::

:::theorem "elected-registration-cut" (parent := "recovery-workforce") (uses := "hosted-member-evidence, indexed-member-errors") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.registered_under_election, Hydra.Controller.SchedulerPostgresHost.Group.drained_under_election, Hydra.Controller.SchedulerPostgresHost.Group.attempted_write_uncertain, Hydra.Controller.SchedulerPostgresHost.Group.RegistrationResult.changed")
Registration checks the serving instance and compares demand, revision and actor across the election hook. Targeted drain checks the idle member. Once mutation was attempted, a failed gate write is uncertain. Under the stated output correspondence a changed revision precludes success.
:::

:::definition "worker-election-correspondence" (parent := "recovery-workforce") (uses := "elected-registration-cut") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.RegistrationResult, Hydra.Controller.SchedulerPostgresHost.Group.ContestedDrain, Hydra.Controller.SchedulerPostgresHost.Group.DiscardUncertainEpoch, Hydra.Controller.SchedulerPostgresHost.Group.DrainAfterContention")
*Open.* Keep pending, unadvertised and registered results distinct. Check supersession of either owner, including after acquiring the epoch. Discard an uncertain handle. Progress needs a new authorized opportunity during stable quiet; there is no guarantee under perpetual contention.
:::

:::theorem "replayed-worker-incident" (parent := "recovery-workforce") (uses := "elected-registration-cut") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.incident_replay_or_conflict, Hydra.Controller.SchedulerPostgresHost.Group.cutover_distinguishes_rescan, Hydra.Controller.SchedulerPostgresHost.Group.hidden_incident_retry")
Replay concerns the original batch, not a fresh inventory. Retiring 301 and 302 must not retire a later 303 or close the replacement. A hidden commit can be recovered under both writer refinements and immutable retained evidence.
:::

:::definition "incident-recovery-writer" (parent := "recovery-workforce") (uses := "replayed-worker-incident") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.IncidentReplay, Hydra.Controller.SchedulerPostgresHost.Group.ClaimedIncidentRefusal, Hydra.Controller.SchedulerPostgresHost.Group.RetireUnusedIncident, Hydra.Controller.SchedulerPostgresHost.Group.TargetedDrain")
*Open.* Audit exact immutable coordinates and payload across restart and upgrade. Supply the missing legacy flag convention. A new incident needs fresh termination evidence. A competing claim must prevent a partial sibling retirement. Neither evidence syntax nor loss of contact suffices.
:::

:::theorem "opening-token-replay" (parent := "recovery-workforce") (uses := "elected-registration-cut") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.reopen_requires_new_token, Hydra.Controller.SchedulerPostgresHost.Group.replay_pins_generation, Hydra.Controller.SchedulerPostgresHost.Group.wrong_winner_preserves_receipt, Hydra.Controller.SchedulerPostgresHost.Group.pending_route_disabled")
Reopening the same actor requires a new token. Replaying the original activation after the count advances still uses its original generation. Even an unchanged receipt can hide a different current winner. A pending opening is disabled, not cold capacity.
:::

:::definition "worker-standby-recovery" (parent := "recovery-workforce") (uses := "opening-token-replay, migration-commit-cuts") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.RegisterPending, Hydra.Controller.SchedulerPostgresHost.Group.InspectPending, Hydra.Controller.SchedulerPostgresHost.Group.RetainBeforeActivation, Hydra.Controller.SchedulerPostgresHost.Group.StandbyReadback")
*Open.* Retain the checked opening and original generation off-host. Recover across owner loss after registration, archival or activation and a grant before reply. Compare exact pending dispatches separately from retained historical charges. Stable reads must refer to the actual installed route and gate.
:::

:::theorem "standby-winner-check" (parent := "recovery-workforce") (uses := "opening-token-replay") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.StandbyReadback.advanced")
In the positive standby control an advancing grant count requires a designated current dispatch and its exact held row. Empty or peer-only expected inventory cannot certify that case.
:::

:::definition "expanded-opening-start" (parent := "recovery-workforce") (uses := "standby-winner-check, migration-commit-cuts") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.ExpandedAdmission")
*Open.* Follow one added claimant from the same expansion through pending registration, inspection, archival, activation, grant, wrapped Start and spent retry. Preserve charged neighbors with the exact name-based vector migration. This is a stable opportunity, not service under arbitrary interference.
:::

:::definition "fresh-opening-authority" (parent := "recovery-workforce") (uses := "worker-standby-recovery") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.ActivateOpening, Hydra.Controller.SchedulerPostgresHost.Group.GrantFence, Hydra.Controller.SchedulerPostgresHost.Group.BarrierGrant, Hydra.Controller.SchedulerPostgresHost.Group.StartAtOpening")
*Open.* For a fresh grant require some active actor for the chosen claimant at the writer. For a fresh Start require the actual claiming actor at the opening and the exact pending held dispatch. Require activation-specific refusal even for a direct SQL grant. A deferred missing-slot error is not that refusal. Refuse fresh entry after reset without discarding the old held receipt.
:::

:::definition "scoped-supervisor-wiring" (parent := "recovery-workforce") (uses := "worker-cache-start") (lean := "Hydra.Agent.ExecutionAuthority.WorkerHandoff.SupervisorWiring")
Relate the supervisor returned by opening a scoped pool to its exact admission port, supplied actor and physical boundary. Equal history strings alone would not identify that port.
:::

:::theorem "supervisor-claim-port" (parent := "recovery-workforce") (uses := "scoped-supervisor-wiring") (lean := "Hydra.Agent.ExecutionAuthority.WorkerHandoff.supervisor_wiring, Hydra.Controller.WarmPool.Postgres.Managed.claimAt_receipt")
Opening the PostgreSQL supervisor installs that route’s wire history and its actor-indexed claim port, not merely an equal history string. A different claimant is refused locally. A fresh result from the reopened pool requires this actor’s encoded receipt under the fleet guard. Neither equation authenticates the caller or proves that PostgreSQL committed the requested row.
:::

:::theorem "handoff-replay-exclusion" (parent := "recovery-workforce") (uses := "worker-control-exchange, opening-token-replay, supervisor-claim-port") (lean := "Hydra.Agent.ExecutionAuthority.WorkerHandoff.admitted, Hydra.Agent.ExecutionAuthority.WorkerHandoff.replay_excluded, Hydra.Agent.ExecutionAuthority.WorkerHandoff.RecoveryLift.settled, Hydra.Agent.ExecutionAuthority.WorkerHandoff.stale_retirement")
The opened supervisor supplies the wiring for `admitted`. Given independent insertion history and its correspondence to calls, a consumed claim excludes another fresh Start. Relate the caller’s own settlement to its evidence and debit. A completed phase exchange alone can still describe a stale retirement with capacity held.
:::

:::definition "managed-worker-effects" (parent := "recovery-workforce") (uses := "handoff-replay-exclusion") (tags := "open-obligation") (lean := "Hydra.Agent.ExecutionAuthority.WorkerHandoff.ClaimHistory, Hydra.Agent.ExecutionAuthority.WorkerHandoff.ClaimLift, Hydra.Agent.ExecutionAuthority.WorkerHandoff.RecoveryLift, Hydra.Agent.ExecutionAuthority.WorkerHandoff.ReleaseLift")
*Open.* The worker deployment must authenticate the actor and relate insertion, task submission, physical entry, discharge and accounting by invocation. Count effects even when the initiating process cannot return. An unrelated settler’s debit cannot discharge this one.
:::

:::definition "conditional-replacement-cut" (parent := "recovery-workforce") (uses := "fresh-opening-authority, managed-worker-effects") (tags := "open-obligation") (lean := "Hydra.Controller.SchedulerPostgresHost.Group.ConditionalReplacement, Hydra.Controller.SchedulerPostgresHost.Group.RouteAtOpening, Hydra.Controller.SchedulerPostgresHost.Group.WorkerStart, Hydra.Controller.SchedulerPostgresHost.Group.HoldUntilClosed")
*Open.* Check a competing Start and a fallback that closes and reopens after eligibility. An already active new opening can qualify at this same write. Separately test pending refusal followed by activation and a later retry. Recheck activation, winner and residual capacity inside the writer. Quiesced replacement needs affirmative retirement and release. A missing Pod is not a proof of either.
:::

# What can another receiver use?

:::group "recovery-publication"
What can another receiver use?
:::

:::theorem "fleet-local-snapshots" (parent := "recovery-publication") (uses := "guarded-observation-client") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.inspected, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.read_only, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.primary_reads, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.local_not_global")
The observer reads seven services and checks the returned report. Primary and no-write claims depend on the actual SQL interpreter. Even seven valid local snapshots do not establish a single global cut.
:::

:::theorem "fleet-identity-controls" (parent := "recovery-publication") (uses := "fleet-local-snapshots") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.Recorded.unique, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.crossed_retirement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.Tokens.no_duplicate, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.wrong_receiver")
At the actual observation, bind the trigger, producer and selected intent to the winning receipt. Check retirement evidence and multiplicities; replacing a receipt’s receiving scope cannot establish the original recovery.
:::

:::definition "fleet-settlement-evidence" (parent := "recovery-publication") (uses := "fleet-identity-controls") (tags := "open-obligation") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.SnapshotCorrespondence, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.BalanceCorrespondence, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.MatchesFloor, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation.SettlementEvidence")
*Open.* The installer supplies independent pins and a retained progress floor. Audit complete charge pairing and both journal identities. Require the expected nonempty deliveries, exact retirement, and confirmed cold copy in the observation window. An empty balance or skipped lookup cannot establish this.
:::

:::theorem "poll-exit-not-settlement" (parent := "recovery-publication") (uses := "worker-settlement-quiescence") (lean := "Hydra.Controller.ManagedPublication.interrupted_poll, Hydra.Controller.ManagedPublication.failed_evaluation, Hydra.Controller.ManagedPublication.conflicting_disposal, Hydra.Controller.ManagedPublication.PendingSelection.excludes_success")
Stopping a poll loop can return normally without finishing work. Keep unsuccessful evaluation, pending child, disposal evidence and successful child separate. Conflicting evidence cannot replay the original disposal.
:::

:::definition "child-after-disposal" (parent := "recovery-publication") (uses := "poll-exit-not-settlement, successor-recovery-order") (tags := "open-obligation") (lean := "Hydra.Controller.ManagedPublication.Disposal, Hydra.Controller.ManagedPublication.AbandonedChild, Hydra.Controller.ManagedPublication.LateCompletion, Hydra.Controller.ManagedPublication.Settled")
*Open.* Test both orders: completion before disposal and the original child succeeding only afterward. Require a failed evaluation, the one retained selection and the current child’s exact result. Check evaluation and worker settlement and their holds independently of the signed receiving observation.
:::

:::theorem "released-pool-control" (parent := "recovery-publication") (uses := "managed-coverage-limits") (lean := "Hydra.Controller.ManagedPublication.Drained.noRestoration")
A permanently drained isolated workload excludes a later restored shared charge. Checking a single empty snapshot would miss it.
:::

:::definition "contested-writer-cuts" (parent := "recovery-publication") (uses := "managed-writer-correspondence, managed-billing-actions") (tags := "open-obligation") (lean := "Hydra.Controller.ManagedPublication.RecoveryAudit.transaction, Hydra.Controller.ManagedPublication.SaturatedSwap, Hydra.Controller.ManagedPublication.ContestedTakeover, Hydra.Controller.ManagedPublication.ConcurrentSettlement")
*Open.* Keep all victim units charged, replacing exactly the predecessor at commit. Require distinct live leases, a peer refusal and the exact transaction outcomes, not just an error at one caller. Attribute the release to the caller that performed it.
:::

:::definition "sustained-group-recovery" (parent := "recovery-publication") (uses := "released-pool-control, contested-writer-cuts, roster-physical-opportunities, producer-handoff-history, child-after-disposal") (tags := "open-obligation") (lean := "Hydra.Controller.ManagedPublication.Drained, Hydra.Controller.ManagedPublication.FinishedRun, Hydra.Controller.ManagedPublication.LaterService, Hydra.Controller.ManagedPublication.SustainedRecovery")
*Open.* Exercise both saturated lane directions on separate histories. Keep the original producer offline. Overlap two pooled takeover calls. Require an independently recorded rollback, a winning transfer with a lost caller reply, a scheduler restart and overlapping settlement calls with one release. Require coverage throughout and serve more new same-lane triggers than the unit capacity. Check exact child insertions, distinct physical Starts, independent evaluator and worker releases and no stranded charges. One ninth launch is insufficient.
:::

:::theorem "fresh-published-receipt" (parent := "recovery-publication") (uses := "job-output-to-store") (lean := "Hydra.Controller.ManagedPublication.published_proposal, Hydra.Controller.ManagedPublication.SignedCommit.completion, Hydra.Controller.ManagedPublication.Winner.replay, Hydra.Controller.ManagedPublication.SignedCommit.retained")
The fresh guarded RPC uses the checked proposal. Under the stated history extension its recorded winner and selection persist. Replaying this history need not perform a new upload and cannot by itself prove availability on another host.
:::

:::theorem "signed-client-observations" (parent := "recovery-publication") (uses := "fresh-published-receipt") (lean := "Hydra.Store.DurablePublication.published, Hydra.Store.DurablePublication.WriterReadback.pinned, Hydra.Controller.ManagedPublication.recover_checked, Hydra.Controller.ManagedPublication.VerifiedCopy.pinned")
The uploading client checks remote closure metadata after copy. A pinned cold recovery checks remote metadata and invokes verification, copy and local recapture. `--no-contents` is not proof that every NAR can be fetched. Nix acceptance alone is not independent signature evidence for each content-addressed path.
:::

:::theorem "independent-cache-reader" (parent := "recovery-publication") (uses := "signed-client-observations, nix-store-interval") (lean := "Hydra.Controller.ManagedPublication.IndependentReader.checked, Hydra.Controller.ManagedPublication.IndependentReader.distinct, Hydra.Controller.ManagedPublication.IndependentReader.attributed, Hydra.Controller.ManagedPublication.Received.coherent")
With independent cache evidence, the actual publisher and reader are distinct, both use the same release and the captured output is usable at the checked destination. The receiving observation supplies initial coherence for the {bpref "nix-store-interval"}[interval law]. Continued availability needs protection of roots and continued acceptance, not just a prior signature check.
:::

:::definition "signed-grouped-recovery" (parent := "recovery-publication") (uses := "independent-cache-reader, fleet-settlement-evidence") (tags := "open-obligation") (lean := "Hydra.Controller.ManagedPublication.ColdRefusals, Hydra.Controller.ManagedPublication.SignedRecovery, Hydra.Controller.ManagedPublication.HostedRecovery, Hydra.Controller.ManagedPublication.RefusedDownload")
*Open.* Require the exact dispatch, signed closure and one receiving receipt across publisher loss. The provider must show the historical read finishes before import; the supplied order places its start before the receiving read. Import and retention writes are not new orchestration work. At the receiving cut before download, the root and every recorded closure path must be absent, not necessarily unrelated paths. Confirm the copy, lose the installation reply and recover the retained reference. Verify the read-only receiver, independent signer, namespace, version and every fetched object. A file mount or HTTP bridge is not by itself evidence of cloud durability or fencing.
:::

:::definition "retention-after-interruption" (parent := "recovery-publication") (uses := "independent-cache-reader") (tags := "open-obligation") (lean := "Hydra.Controller.ManagedPublication.ResumePending, Hydra.Controller.ManagedPublication.Released, Hydra.Controller.ManagedPublication.Continuous")
*Open.* Distinguish interrupted installation from release. Verify continuity over all relevant provider effects, including collection and delayed writes. The provider must supply the complete order. An IO state token is not a timestamp, and an omitted cut can hide a loss of trust despite matching endpoints. After authorized release, a late installation must not revive the old reference.
:::

# Which writer may act after promotion?

:::group "recovery-promotion"
Which writer may act after promotion?
:::

:::theorem "checked-restart-prefix" (parent := "recovery-promotion") (uses := "database-failover-refinement") (lean := "Hydra.Persistence.Failover.replay_eq, Hydra.Persistence.Failover.Transfer.checkStopped_eq")
Folding SQL reply and state pairs gives the same history as folding the logical transitions. Carrying the audited prefix through the gate gives exactly the decision of separate prefix, gate and full transfer checks, including on rejection. Keep the stopped writer and the activated image distinct: an unanswered commit can lie beyond the gate. This is an offline checker, not a proof of replication or exclusion.
:::

:::theorem "stopped-writer-tail" (parent := "recovery-promotion") (uses := "checked-restart-prefix") (lean := "Hydra.Persistence.Failover.unanswered_suffix, Hydra.Persistence.Failover.Transfer.retry_at_stop, Hydra.Completion.Promotion.SharedWriter.split_commit, Hydra.Execution.DeployedConformance.CompleteActivation.keeps_commits")
A reply gate frozen at 10 can precede a committed but unanswered resolution at 12 and activation at 20. Preserve both images. Matching final per-route observations can still lose transaction grouping. Require the common stopped history before projecting services.
:::

:::theorem "confirmed-writer-retry" (parent := "recovery-promotion") (uses := "stopped-writer-tail") (lean := "Hydra.Execution.DeployedConformance.Confirmed.original, Hydra.Execution.DeployedConformance.confirmed_refresh, Hydra.Execution.DeployedConformance.recovered_retry, Hydra.Execution.DeployedConformance.no_historical_release")
Retain the original standby authorization and consumed decision. Fresh confirmation as writer need not reproduce a standby observation. The draining source protects the gate prefix even if its writer already observed the full pre-stop history. Retry against the recovered successor, not a new authorization from an old receipt.
:::

:::theorem "late-publication-effects" (parent := "recovery-promotion") (uses := "destination-publication-authority") (lean := "Hydra.Execution.DeployedConformance.GuardedWrites.no_phantom, Hydra.Execution.DeployedConformance.GuardedWrites.recorded_on_unlock_error, Hydra.Execution.DeployedConformance.old_rename_excluded, Hydra.Execution.DeployedConformance.crossing_unlock_failure")
Relate actual dispatched intervals to renames, even when unlock fails. A possible but uninvoked update is not a write. Given the installed comparison and exclusion conditions, stale rename cannot cross the switch.
:::

:::theorem "serving-incarnation" (parent := "recovery-promotion") (uses := "late-publication-effects") (lean := "Hydra.Execution.DeployedConformance.issuer_at_cut, Hydra.Execution.DeployedConformance.unrelated_writer_excluded, Hydra.Execution.DeployedConformance.copied_epoch, Hydra.Execution.DeployedConformance.reversed_cuts")
Bind every effect to the serving incarnation on one successive authority history. An unrelated server cannot borrow the candidate’s epoch. Two independently reachable snapshots need not form a legal ordered pair.
:::

:::definition "physical-promotion-boundary" (parent := "recovery-promotion") (uses := "confirmed-writer-retry, late-publication-effects") (tags := "open-obligation") (lean := "Hydra.Execution.DeployedConformance.CompleteActivation, Hydra.Execution.DeployedConformance.GuardedActivation, Hydra.Execution.DeployedConformance.RecoveredService, Hydra.Execution.DeployedConformance.EffectCoverage")
*Open.* Supply complete stopped-source history, independent physical exclusion, all participating writers and effects, consumed authorization and projections through installation and publication. Refuse incomplete replay or unconfirmed exclusion. An acknowledgment, textual attestation, elapsed timeout or partition is not proof of permanent fencing.
:::
