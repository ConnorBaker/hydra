import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueue.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationMaterialization
import HydraQueueLaws.DurableQueue.EvaluationProgress
import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.History
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraQueueLaws.NamedEvaluationMaterialization.OpenPrefix
import HydraQueueLaws.Registry.PositiveDiscovery
import HydraEvaluationRpcLaws.Page.Observation
import HydraEvaluationRpcLaws.ReportRanges.Fallback
import HydraEvaluationRpcLaws.ReportRanges.Origin
import HydraEvaluationRpcLaws.ReportRanges.Serving
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistry.RealizationHandoff
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraEvaluationLaws.BatchAppend
import HydraEvaluationLaws.IetsDiscovery
import HydraSystemLaws.Evaluation.UnrestrictedDiscovery
import HydraSystemLaws.Profiles.ManagedObservation
import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
import HydraWebGatewayLaws.Jobsets.ShardReattachment
import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import HydraQueue.ReportMaterialization.Core
import HydraRegistrySQLite.RealizationRegistration
import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
import HydraRegistryShardSQLiteLaws.ShardAuthority.SQLite
import HydraNixApi.DerivationEvidence
import HydraNixApi.Outputs
import HydraEvaluationLaws.ReportRanges.Reader
import HydraEvaluationNixCache.IetsBackend
import HydraEvaluation.IetsInventoryJournal.Partition
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationLaws.IetsStats
import HydraIngestion.Ingestion
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationLinux.ManagedIets
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
import HydraEvaluationPostgres.Protected
import HydraEvaluationApi.Prelaunch
import HydraEvaluationApi.Profiles.Binding
import HydraIngestion.Remote
import HydraEvaluationLaws.Remote.Poll
import HydraEvaluationSQLite.Journal
import HydraEvaluationLinux.Usage
import HydraEvaluation.Usage.Execution
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.DurableEvaluator
import HydraWeb.Jobsets.EvaluationAdmission
import HydraWeb.Jobsets.Sharded
import HydraWeb.Jobsets.Remote
import VersoBlueprint
import VersoManual
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueueLaws.GroupEvaluationBudget
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.GroupExpansion

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Evaluation and reports" =>
%%%
tag := "evaluation-implementations"
%%%

The {ref "local-evaluator-comparison"}[local comparison] runs both providers on the same inputs. The {ref "report-registration-protocol"}[checkpoint protocol] specifies what must survive replay.

# `iets` evaluation adapter
%%%
tag := "iets-evaluator-adapter"
%%%

:::group "evaluator-backend"
`iets` evaluation
:::

:::definition "iets-evaluation-backend" (parent := "evaluator-backend") (uses := "jobset-service-interface, scoped-cpu-accounting") (lean := "Hydra.Evaluator.Iets.Report, Hydra.Evaluator.Iets.run, Hydra.Evaluator.Iets.backend")
Decodes one JSON line per observation (segmented job name, derivation, named outputs, or diagnostic), waiting for consumer confirmation per line while tracking explicit `IetsStats` and Linux cgroup counters.
:::

:::theorem "iets-controlled-discovery" (parent := "evaluator-backend") (uses := "iets-evaluation-backend, absence-requires-coverage, membership-history") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Evaluator.Iets.Discovery.refines_actual_snapshot, Hydra.Evaluator.DerivationEvidence.Request.agrees_iff")
Hash-table report ingestion refines open-prefix offer and completion semantics (`interpret_offer`); sealing without coverage yields `.unknown` while sealing with a sound coverage certificate refines the actual snapshot pointwise (`refines_actual_snapshot`). For a checked output request, agreement means equality with its reported literal when present (`Request.agrees_iff`). The JSON decoder and provider’s report of dependencies are separate trust boundaries.
:::

# Journal-backed evaluation

:::group "journal-evaluator-implementation"
Journal-backed evaluation
:::

:::definition "durable-jobset-evaluator-adapter" (parent := "journal-evaluator-implementation") (uses := "scoped-jobset-registration, iets-evaluation-backend, named-report-checkpoint") (lean := "Hydra.Evaluator.Capture.run, Hydra.Evaluator.SQLiteJournal.openJournal, Hydra.Evaluator.PostgresJournal.openProtected")
Binds each attempt to an explicit input, 32-byte operation token, profile bytes, and journal identity before launch across SQLite and epoch-guarded PostgreSQL journals, with optional `/nix/store` input staging after a fresh Begin but before producer launch. Checking a route is not copying the input. Replay skips staging. A returned staging failure can seal a rejection; losing the capture during copying can instead leave an open, occupied attempt without reports.
:::

:::theorem "journal-batch-overlap" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter") (lean := "Hydra.Evaluator.Journal.Batch.appendBatch_eq, Hydra.Evaluator.Capture.replay_stops_at_begin")
On one bound attempt the actual fallback over the pure single-row store agrees with comparing the overlapping prefixes and appending just the suffix. An empty request succeeds locally even beyond the end. A mismatching row conflicts even after sealing. This is a final receipt and contents law, not atomicity of a serial call sequence or a proof about SQL interleavings. The `DerivationPublication.lean` fixture separately checks serial callbacks: a later oversized row cannot mask the first rejection. A replayed Begin returns `existing` in the very state returned by Begin, without invoking the producer.
:::

:::theorem "prepared-evaluator-profile" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter, journal-batch-overlap") (lean := "Hydra.Evaluator.Profiles.Service.classifyAttributed, Hydra.Evaluator.Profiles.Service.managed_admission, Hydra.Evaluator.Profiles.Service.managed_failure")
One profile entry retains its checked binding and producer. With both binding and operation supplied, an unknown profile, binding mismatch or invalid token is refused without advancing the service’s IO state. On a configured managed route an admission identifies the actual callback on the named attempt, profile, executable and operation. The callback must still implement the protected Begin and physical ownership protocol.
:::

:::theorem "managed-start-recovery" (parent := "journal-evaluator-implementation") (uses := "unary-reply-observation, evaluation-start-binding, prelaunch-winner") (lean := "Hydra.Evaluator.Grpc.Start.Authority.accepted, Hydra.Evaluator.Grpc.Start.Authority.transport_refinement, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.recovered")
Authority-qualified `StartAtAuthority` and `Prelaunch` calls enforce isolated sockets, status envelopes, and 32-byte tokens (`transport_refinement`); retrying a lost committed Begin at the same authority replays `existing` (or observes a prelaunch seal), whereas changing the token returns `failedPrecondition`.
:::

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "scoped-jobset-registration, bounded-page-delivery-refinement") (lean := "Hydra.Evaluator.SQLiteJournal.readBounded, Hydra.Evaluator.PostgresJournal.Protected.readBounded, Hydra.Evaluator.Grpc.readPage, Hydra.Evaluator.Grpc.PageWire.BlobQuery.Chunk")
Bounded unary journal reads (up to 256 rows within 4 MiB) shrink limits on `RESOURCE_EXHAUSTED` and fall back to 1 MiB ranged blob/component/open-source pulls up to `reportReconstructionBytes` (default 16 MiB) before advancing `Remote.Cursor`. The request determines the chunk type. The decoder still checks the received kind, position and byte bounds.
:::

:::theorem "qualified-acknowledged-range" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, managed-start-recovery, ordered-range-session, report-inbox-exact-retention") (lean := "Hydra.Evaluator.Remote.Poll.fresh, Hydra.Evaluator.ReportRanges.History.protected_pull, Hydra.Evaluator.Grpc.Fallback.acknowledged, Hydra.Evaluator.ManagedIets.Detached.beforeAppend_selected")
Paired handler replies above a common protected cut reconstruct exact acknowledged source, report bytes, and byte-zero seals across retries and limit halving (`protected_pull`, `acknowledged`). For mandatory `beforeAppend`, even a returned rejection of a decoded selected positive follows verified publication of that report. Detached SQLite capture uses best-effort `onAppend` after an append or replay; neither that receipt nor a seal attests publication.
:::

# Durable shard discovery

:::group "shard-discovery-implementation"
Durable shard discovery
:::

:::theorem "sqlite-static-shard-recovery" (parent := "shard-discovery-implementation") (uses := "durable-jobset-evaluator-adapter, qualified-acknowledged-range, evaluation-shard-publication, distributed-evaluator-refinement") (lean := "Hydra.Controller.ShardAuthority.SQLite.static_recovery, Hydra.Evaluator.IetsInventoryJournal.partitionTree_sound, Hydra.Evaluator.IetsInventoryJournal.unrestricted_discovery_coverage")
Static shard checkpoints preserve receipts and first-positive citations across compatible replacements and epoch advances (`static_recovery`). Mixed branch inventories certify closed partitions (`partitionTree_sound`) and unrestricted same-run evaluations (`unrestricted_discovery_coverage`) while `Delegation.Joint.runtime_discovery_refinement` refines concurrent acceptance, settlement, and sealing.
:::

:::theorem "shard-receipt-joins" (parent := "shard-discovery-implementation") (uses := "sqlite-static-shard-recovery") (lean := "Hydra.Controller.ShardAuthority.Ledger.initialPartition_perm, Hydra.Controller.ShardAuthority.Sealing.Observation.certify_reconciles_positives, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify_requires_positive")
Reordering the original scopes preserves the partition decision. Manifest certification requires the first canonical citation for a covered name and a matching physical fact under a settled assignment. The first citation can predate that assignment. Independently, a certified seal supplies a matching child for each retained entry, with the same epoch and worker and exactly the corresponding physical positives by membership. Matching only the job name or parent is insufficient. These are checks of supplied observations, not a guarantee of asynchronous delivery.
:::

:::definition "web-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "durable-jobset-evaluator-adapter, bounded-page-delivery-refinement, realization-registration-replay") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.reattach")
Static partitions reuse durable triggers and realization registration, reattaching moved listeners at ordinal zero without fresh Start and verifying preserved first rows and seals (`Sharded.resolved`, `Sharded.observed`).
:::

# Evaluator admission and report processing
%%%
tag := "evaluation-dispatch-adapters"
%%%

:::group "evaluation-admission-implementation"
Remote evaluation admission
:::

:::definition "headless-named-evaluation-consumer" (parent := "evaluation-admission-implementation") (uses := "atomic-reservation-and-grant, evaluation-prelaunch-race, evaluation-start-binding, postgres-named-capacity-ledger") (lean := "Hydra.Controller.NamedEvaluationConsumer.run, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin, Hydra.Evaluator.ManagedIets.capture")
Scans charged named-capacity grants over a roster-scoped cursor, verifies winning receipts and dispatches before protected `StartAtAuthority`, supports offline prelaunch readback and explicit replacement, and confines managed producers in transient `systemd-cgroup-v2` units (`ManagedIets.capture`).
:::

:::theorem "occupied-producer-visit" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, prepared-evaluator-profile") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.boundOpen, Hydra.Controller.NamedEvaluationConsumer.advance_boundOpen")
Given the exact grant, matching protected route and a successful open poll for that source, an ordinary visit returns at the observation’s final state. It need not retry Start. An unknown attempt, a legacy endpoint and inconclusive prelaunch arbitration retain their separate checks. The `GroupedSuccessorPoll` fixture separately checks the automatic routing probe: a draining listener can answer reads but refuse Start, which can be a replacement signal. Waiting is not an acknowledgement, a producer restart or permission to release capacity.
:::

:::theorem "admission-call-exclusions" (parent := "evaluation-admission-implementation") (uses := "durable-queue-admission") (lean := "Hydra.Controller.AdmissionLoop.policy_exact, Hydra.Controller.AdmissionLoop.recoverPending_covers")
For an ordered bucket of denials at one request generation, the refusal check agrees with scanning all denied calls. Pending and attempted generations exclude alternatives. A policy refusal excludes the whole generation in this batch but only the exact denied calls in later batches. The controller rechecks proposals in order even when the planner ignores its availability predicate. The pending traversal covers its input unless interrupted; the local bucket law is not a proof of the entire reconciliation loop or of eventual service.
:::

:::theorem "managed-replacement-settlement" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, managed-start-recovery, recording-settled-cpu") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.two_owners, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Overlap.released, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred")
Competing detached owners serialize on the journal so at most one matching binding admits (`two_owners`); overlapping replacements retain both charges within headroom until confirmed drain or prelaunch retirement (`Overlap.released`), and PostgreSQL turnover transfers charged vectors with paired citations for offline recovery (`Retry.transferred`).
:::

:::definition "named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, qualified-acknowledged-range, report-materialization-contract") (lean := "Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openWith, Hydra.Controller.NamedEvaluationMaterialization.openRounds, Hydra.Controller.ReportMaterialization.Core.step, Hydra.Controller.ReportMaterialization.Core.registerRowsBatch")
SQLite and PostgreSQL registries allocate or recover keys from exclusive request-ID ranges. The page step uses sequential or batch registration. A batch submits all intents from the valid prefix before processing replies. A conflict stops receipt callbacks and prevents checkpoint advancement, but later intents may already have committed. The {bpref "ordered-registration-correspondence"}[sequential correspondence] does not establish batch atomicity.
:::

:::theorem "bound-report-selections" (parent := "evaluation-admission-implementation") (uses := "named-report-checkpoint") (lean := "Hydra.Controller.NamedEvaluationMaterialization.verifySelections_iff, Hydra.Controller.NamedEvaluationMaterialization.Visit.rulesFor_distinct")
With distinct rule keys, checking an explicitly decoded selection succeeds exactly for a permutation of the segmented names and outputs. SQLite validation implies this distinctness after filtering by authority and profile. PostgreSQL passes a singleton. Without distinctness two rules for `a` could pass against `a,b`. An omitted field is not an explicit empty selection.
:::

:::theorem "report-row-classification" (parent := "evaluation-admission-implementation") (uses := "report-materialization-contract") (lean := "Hydra.Controller.ReportMaterialization.Runtime.selectRow_success, Hydra.Controller.ReportMaterialization.Runtime.selectRow_rejected, Hydra.Controller.ReportMaterialization.Runtime.selectRow_cited_iff")
Successful classification retains the first answer at each name. A rejected row leaves the table unchanged and identifies the conflicting name and ordinal or the ordinal offered after closure. A row supplies a citation exactly when the table is open, the name is fresh and the report is positive.
:::

:::theorem "sqlite-report-admission" (parent := "evaluation-admission-implementation") (uses := "report-row-classification, named-report-checkpoint, report-registration-checkpoint") (lean := "Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offered_iff_required, Hydra.Controller.NamedEvaluationMaterialization.Visit.eventually_complete")
Starting from an open table, if all rows classify successfully, the offered intents are exactly those required by the selected outputs (`offered_iff_required`). A bounded, nondecreasing SQLite checkpoint that retains the seal eventually stays complete if an unfinished grant receives arbitrarily late successful sealed visits and their appends persist (`eventually_complete`).
:::

:::theorem "ordered-output-projection" (parent := "evaluation-admission-implementation") (uses := "selected-job-admission") (lean := "Hydra.Evaluator.Outputs.ordered_iff, Hydra.Controller.NamedEvaluationMaterialization.Joint.project_complete, Hydra.Controller.NamedEvaluationMaterialization.mem_selectedOutputs_iff")
Given a nonempty, strictly increasing request and a witness of exactly one original declaration per requested name, projection returns that very witness in request order. A floating output is a declaration; missing and repeated requested names fail. Repeated unrequested names do not fail the projection. The citation still retains all original declarations. A single-output admission check alone does not establish this joint evidence.
:::

:::theorem "group-evaluation-accounting" (parent := "evaluation-admission-implementation") (uses := "postgres-named-capacity-ledger") (lean := "Hydra.Controller.GroupEvaluationBudget.accounting_global, Hydra.Controller.GroupEvaluationBudget.accounting_lane, Hydra.Controller.GroupEvaluationBudget.accounting_held, Hydra.Controller.GroupEvaluationBudget.accounting_effective")
Indexed demand agrees with charging each effective successor the per-resource maximum of its demand and that of its first held predecessor, if any. Restricting the index to a lane agrees with filtering first. For an ordinary swap pair, inspection counts both held rows but fairness counts only the successor.
:::

:::theorem "group-evaluation-budget" (parent := "evaluation-admission-implementation") (uses := "group-evaluation-accounting, atomic-reservation-and-grant") (lean := "Hydra.Controller.GroupEvaluationBudget.acquire_preserves_fitsPolicy, Hydra.Controller.GroupEvaluationBudget.beginSwap_preserves_fitsPolicy, Hydra.Controller.GroupEvaluationBudget.beginSwap_token_preserves_policy, Hydra.Controller.GroupEvaluationBudget.fitsPolicy_iff")
Fresh grants and freshly staged swaps, including those with a caller token, satisfy `fitsPolicy`. Replay alone does not certify the input state. A state fits exactly when simultaneous demand respects every resource limit and effective holds respect the optional cap in every lane.
:::

:::theorem "group-charge-reindexing" (parent := "evaluation-admission-implementation") (uses := "postgres-named-capacity-ledger") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.reindexChargeVector_preserves_old, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.reindexChargeVector_new_is_none, Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion.mapChargeSources_spec")
The SQL index emitter and vector interpreter select the first old position for each new name. For a charge vector aligned with a duplicate-free old inventory, reindexing preserves the charge of every matching name. A name absent from the old inventory receives `none`, not an explicit zero.
:::
